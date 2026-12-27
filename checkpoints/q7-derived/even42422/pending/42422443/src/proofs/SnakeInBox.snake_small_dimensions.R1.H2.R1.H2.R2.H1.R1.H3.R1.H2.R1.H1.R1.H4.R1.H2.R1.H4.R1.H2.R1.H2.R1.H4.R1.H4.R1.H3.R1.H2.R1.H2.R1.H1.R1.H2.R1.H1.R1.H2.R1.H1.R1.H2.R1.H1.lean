import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34811 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 103365502009386) (lf 90117)) (node (lf 417827) (lf 981877083783626776) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 122606686879780) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 9002677717688710758412) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812045835) (lf 3309933) (lf 129756868476976) (lf 1812045835)) (node (lf 1053944579064422562) (lf 837761893560320040) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 122607492284464) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 1062926485121990668) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 92369915838504) (lf 9003002003250161090620) (lf 12013707411)) (node (lf 133602945163411) (lf 1135023662652096556) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 1062957277017636932) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 115458653700116) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 116559172075604) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136901614297257) (lf 882780300131205128) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585337444088922144) (lf 801715503818375176) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056889) (lf 103361072824356) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1597579) (lf 3342661) (lf 134151828045866) (lf 1597579)) (node (lf 127005875314855) (lf 819750793317302296) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583311200390) (lf 122609103093796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980517101) (lf 765688905688498188) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997286160605194) (lf 3187075) (lf 120958225186866) (lf 9887652997286160605194)) (node (lf 59926672416805) (lf 7822257249148155150376) (lf 59926672416805) (lf 59926672416805)) (node (lf 133605092909203) (lf 1004403883919212594) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863572) (lf 6936723450620822208532) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85771907383428) (lf 116559171977260) (lf 9003074065242245660740) (lf 85771907383428)) (node (lf 7852154901) (lf 837765194645454894) (lf 7852154901) (lf 7852154901)) (node (lf 67626072694859) (lf 13556768842) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 9003074038853966594068) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730837) (lf 1135043456478969976) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399583387) (lf 1004393985764278284) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 765686710423339016) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1769508) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 990893079265738800) (lf 13221568645)) (node (lf 57727649128487) (lf 1080981565829988376) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698537163) (lf 122606686961702) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 1062926485121531916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 89619862126608) (lf 9002920936257845018680) (lf 9731956871)) (node (lf 96218744414351) (lf 927837185984806956) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 1004406083345154104) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 6789203541226405904404) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 963877534318641198) (lf 14765719644) (lf 14429642899)) (node (lf 30239992635415) (lf 954863183003811894) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 15839256684) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872510601273245884) (lf 1062942977795899428) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10551960966120767406094) (lf 9150341744470226436112) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 499757) (lf 105013292859412) (lf 499757) (lf 499757)) (node (lf 6778560549) (lf 828737105206640648) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 846767993437683750) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 1062957271447273520) (lf 13356032135)) (node (lf 12349415590) (lf 1080949679992438812) (lf 12349415590) (lf 12349415590)) (node (lf 129757137682628) (lf 1099000915765919782) (lf 129757137682628) (lf 129757137682628)) (node (lf 17181843692) (lf 972885281047347212) (lf 17181843692) (lf 17181843692))) (node (node (lf 10035244966473436872712) (lf 131954482479128) (lf 882808888037507132) (lf 10035244966473436872712)) (node (lf 62125695688721) (lf 927843783054671916) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206597) (lf 1004411581171810364) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956054201) (lf 9002839851673342902292) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107144219) (lf 1135014320695902262) (lf 6107144219) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 860268901815189512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353237) (lf 630578717038575624) (lf 16980353237) (lf 16980353237)) (node (lf 2056415) (lf 118759201587236) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 8855256889685120040976) (lf 1318945) (lf 1318945)) (node (lf 1564859) (lf 1004413777510744084) (lf 1564859) (lf 1564859)) (node (lf 8121098345) (lf 9127657480) (lf 8121098345) (lf 8121098345)) (node (lf 3211559) (lf 118758396723238) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8707709972986590625834) (lf 77978150488493595035746308)) (node (lf 3020234789) (lf 1134999473395925016) (lf 3020234789) (lf 3020234789)) (node (lf 15369674949) (lf 105015306240036) (lf 15369674949) (lf 15369674949)) (node (lf 68727060930605) (lf 801717702841630732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3457393) (lf 6936804531906789441586) (lf 9597722763)) (node (lf 26941055131685) (lf 981877083783659560) (lf 26941055131685) (lf 26941055131685)) (node (lf 102157552558725185994768402) (lf 122608163455024) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131093) (lf 801722100888141844) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 8707755023276515573828) (lf 12013756563)) (node (lf 1089971177395601554) (lf 1117010363385823276) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061472918) (lf 1004413780866187334) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 129752305074196) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663780156267462668) (lf 1080981571400237142) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 136351858475176) (lf 12818907144) (lf 136351858475176) (lf 136351858475176)) (node (lf 942187) (lf 9127100424) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 13153894436) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3162443) (lf 828760191729549360) (lf 1089541)) (node (lf 6715398561535624495238) (lf 1116988373152940056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047012421) (lf 115461539381284) (lf 7047012421) (lf 7047012421)) (node (lf 7584211023) (lf 93467883945996) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940491) (lf 3539325) (lf 1098997068280528946) (lf 9731940491)) (node (lf 33538124849165) (lf 8043735271623384268840) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206032956583854226) (lf 1004410480989077554) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 93468420816916) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 119857706909740) (lf 134153707094086) (lf 954848892909928580)) (node (lf 3825508373) (lf 8855392014166615818286) (lf 3825508373) (lf 3825508373)) (node (lf 138003542139091) (lf 1099000918181838922) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 11140382756) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939732) (lf 783705503086870544) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001260044443) (lf 860288693293219852) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 882780298319101960) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 16375513124) (lf 3326221) (lf 3326221)))) (node (node (node (lf 882786900221427845) (lf 3424599) (lf 12616958000) (lf 882786900221427845)) (node (lf 26940786647049) (lf 756690502258327580) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246155) (lf 1004403883113906214) (lf 15772246155) (lf 15772246155)) (node (lf 70926084186161) (lf 7305739392490930634764) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13892706443) (lf 107212852920344) (lf 129754720993336) (lf 13892706443)) (node (lf 855780147877691534) (lf 1080959575597105196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 1004411580903374904) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528440393833) (lf 97866467393556) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870385950048390) (lf 1080971124630487086) (lf 14764802140) (lf 963870385950048390)) (node (lf 11437512781245968597014) (lf 9150666024534118629430) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555767837) (lf 16375513183) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 107756703318052) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 927820693310373904) (lf 1564833) (lf 1564833)) (node (lf 8389107757) (lf 1004396185324437524) (lf 8389107757) (lf 8389107757)) (node (lf 134156258156740) (lf 103363220307976) (lf 134156258156740) (lf 134156258156740)) (node (lf 3359007) (lf 6936777503711955402790) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2751602697) (lf 3539297) (lf 108858631045168) (lf 2751602697)) (node (lf 12349415560) (lf 8855220867485170778140) (lf 12349415560) (lf 12349415560)) (node (lf 1062970471896088716) (lf 1004403883382341674) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679219) (lf 972886380558991372) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 89620667007004) (lf 891816087292264508) (lf 720655664502898824)) (node (lf 62125695672337) (lf 1080966172666970156) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834406084) (lf 1098983325056270396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 846758100785922068) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550643867) (lf 981886984287633466) (lf 12550643867) (lf 12550643867)) (node (lf 8120639543) (lf 74773166325768) (lf 8120639543) (lf 8120639543)) (node (lf 1135028616763703452) (lf 972854494452875272) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023615) (lf 846777889042399268) (lf 2023615) (lf 2023615))) (node (node (lf 6509830173) (lf 1116971880478933008) (lf 6509830173) (lf 6509830173)) (node (lf 1441184869865881632) (lf 945860935041040404) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1925227) (lf 118756383457288) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 882798990016774186) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 882798992432857130) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 113254932512792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839118407) (lf 122607894986788) (lf 5839118407) (lf 5839118407)) (node (lf 13429788193594314407980) (lf 891789696731217932) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476787339) (lf 3277173) (lf 103366038880306) (lf 11476787339)) (node (lf 33538124898341) (lf 1134999473395957800) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953392339) (lf 778288) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 891794094777729044) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220629) (lf 1134999476013858856) (lf 134153572876356) (lf 1220629)) (node (lf 3825623077) (lf 1135026961187029036) (lf 3825623077) (lf 3825623077)) (node (lf 14564376788) (lf 945864779774967878) (lf 14564376788) (lf 14564376788)) (node (lf 68727329366109) (lf 9002956945263654748180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 1135026963804553306) (lf 121506572230805) (lf 121506572230805)) (node (lf 32439015923739) (lf 118756383383560) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 747672308155727880) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 1062957271447273508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1098976173398310960) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1116992771199516696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 180326886850568) (lf 120959097602084) (lf 180326886850568) (lf 180326886850568)) (node (lf 16175194343) (lf 9002776796880513089548) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279629) (lf 3539327) (lf 846777891995222072) (lf 10537279629)) (node (lf 1433647) (lf 9298113868637915480104) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 11946156082) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 828743699055116308) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 131948911886371) (lf 1062958370959196230) (lf 1677910023)) (node (lf 7852236837) (lf 8855419035764380090414) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956933029675210) (lf 1769567) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527037) (lf 93461709930532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 1116971880478343184) (lf 270363) (lf 270363)) (node (lf 9224227824150619963546) (lf 1004411577950584844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 118756382998536) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 129756868476964) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 1062952873400696880) (lf 9597689991)) (node (lf 57727112224777) (lf 783712100156801052) (lf 57727112224777) (lf 57727112224777)) (node (lf 13624713357) (lf 1004411579695415334) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323242032) (lf 8707691942095406694412) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7600842263877932630150) (lf 107214061027352) (lf 1062968271664152632) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 927841584031383596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 118760075100216) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259417144) (lf 9002812830075578630164) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345598996) (lf 927841589735833654) (lf 134156257230956) (lf 10330428900450345598996)) (node (lf 101717107859607) (lf 1080980466318442580) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839366271999406669852) (lf 1098993770618060882) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14093889000144529899614) (lf 6979715108) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1564827) (lf 79171280011280) (lf 1564827) (lf 1564827)) (node (lf 68723570745373) (lf 1004400583371014164) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 7305793433487435923464) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 9002857875967457067046) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92918464454789) (lf 3260771) (lf 1769520) (lf 92918464454789)) (node (lf 58827831894059) (lf 7600896313666168111132) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339945998) (lf 12819185706) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662547) (lf 120955675049996) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 954852741669879836) (lf 12617318460) (lf 87970662170760)) (node (lf 7583703057) (lf 113256140750892) (lf 7583703057) (lf 7583703057)) (node (lf 9003002018649834291348) (lf 1004413780731969604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389615707) (lf 972885281584218132) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136281) (lf 1004396184519131144) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 666607514862911496) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 118759604289572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270353) (lf 819740897712504856) (lf 270353) (lf 270353)) (node (lf 1441222253261226016) (lf 990896931314827284) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16040960235) (lf 6272559594774731063308) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 1062942977795948586) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8707755008982864412714) (lf 1335431)) (node (lf 100617059377319) (lf 6442811416) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023109831) (lf 122608700391460) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 1062926485121433612) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 3449251) (lf 9002893911361545863218) (lf 1155085)) (node (lf 59927477723179) (lf 9297942731852075089960) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410819158163) (lf 129755190755376) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641205973) (lf 990873288056274964) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704491029) (lf 107214597963820) (lf 1062968272469459012) (lf 5704491029)) (node (lf 4094058517) (lf 1117024657037197356) (lf 4094058517) (lf 4094058517)) (node (lf 16644776148) (lf 1062972120894373958) (lf 16644776148) (lf 16644776148)) (node (lf 114852675792889672658419772) (lf 1098997066267262996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506840682645) (lf 136352529055840) (lf 121506840682645) (lf 121506840682645)) (node (lf 11585104750433446215706) (lf 860268902083624972) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925351) (lf 6936741458422261956616) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1062958370958917668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 909828284765110320) (lf 4630683653)) (node (lf 22542605918217) (lf 981901273039798296) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 129757338239012) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 9395634188) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 107212047745040) (lf 972885284000137272) (lf 3154255887)) (node (lf 11142049619144025096206) (lf 9150666016837537234984) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 64327135158293) (lf 105015306682418) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 945837291111579668) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 136350381572140) (lf 14497235026) (lf 5838659603)) (node (lf 11363716799950966112276) (lf 9150666020136072118318) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956382669815962) (lf 14967079004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 891806189405683748) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221207) (lf 6715371526736136437776) (lf 221207) (lf 221207)) (node (lf 4094124077) (lf 122610043158540) (lf 4094124077) (lf 4094124077)) (node (lf 7315693637) (lf 97865662087176) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 134148204068900) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3342685) (lf 945863679390810160) (lf 11208351879)) (node (lf 57728185999369) (lf 954848888547016732) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611397) (lf 122610043371558) (lf 15906611397) (lf 15906611397)) (node (lf 140753663541484) (lf 972880883000770572) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 26940249612301) (lf 117660831105048) (lf 1098979471933636664) (lf 26940249612301)) (node (lf 3288719401) (lf 100062001020972) (lf 3288719401) (lf 3288719401)) (node (lf 121510599237781) (lf 1098983324787834936) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775325369) (lf 101165002326036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269787) (lf 107214598307894) (lf 134154915053672) (lf 1269787)) (node (lf 135801968418983) (lf 1080981565830070358) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 1062970471157170268) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105567) (lf 846774590507466788) (lf 2105567) (lf 2105567))) (node (node (lf 1826967) (lf 783705506442493968) (lf 1826967) (lf 1826967)) (node (lf 138551150198940) (lf 1004406080929234964) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 108860778528776) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 14496874534) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92368171745412) (lf 3342697) (lf 16375513136) (lf 92368171745412)) (node (lf 102816082649227) (lf 8855392004271011168284) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 1062954526829281322) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 990910674673303564) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570256915) (lf 1116999920441557020) (lf 118759873118268) (lf 5570256915)) (node (lf 63225878470707) (lf 981901273039798316) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248573974) (lf 945863686705791044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 108861583835156) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 113262784675918) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639513) (lf 1004403881100640264) (lf 8120639513) (lf 8120639513)) (node (lf 1827023) (lf 9002677715489687502856) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 882808885621522468) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805805200) (lf 1116978477548142616) (lf 10805805200) (lf 10805805200)) (node (lf 614467) (lf 1062972117538930708) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 972858892767887372) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 972878685990748202) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 972880885014036522) (lf 90119)) (node (lf 1368227) (lf 92365419511832) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 105014769303588) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 747674506507878412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3342701) (lf 134154915053616) (lf 2885787659)) (node (lf 1053937981793255562) (lf 927833887449907240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 105015708942384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159701) (lf 9003074034455920082956) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161191059) (lf 92363473387560) (lf 1062952873401057340) (lf 14161191059)) (node (lf 133603213598867) (lf 981902372551442476) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 1062972120760156228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 14496727060) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 116561319559252) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12416630952) (lf 1004410478170505224) (lf 12416630952) (lf 12416630952)) (node (lf 843877) (lf 828737101985251336) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 1062952873400696868) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3424585) (lf 1062968270724628522) (lf 1335443)) (node (lf 127004935774343) (lf 954858784151683096) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035941177349128326) (lf 1564708) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484325) (lf 6789167508031340363788) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 11946229810) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 8855274917277769089064) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929206034056162730178) (lf 860290894866645042) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117027414004498644) (lf 8707610881700160389140) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 954848892909928580) (lf 116561319460908) (lf 14497136710) (lf 954848892909928580)) (node (lf 4094107685) (lf 927837187193028654) (lf 4094107685) (lf 4094107685)) (node (lf 104576584825608357357961242) (lf 1004418179181199434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 91262686642212) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730829) (lf 1135043458626453624) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393259) (lf 860280996711710732) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 8707628889501600137224) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 14764703780) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 101162049536048) (lf 10000375941)) (node (lf 57728185999399) (lf 131948912312344) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 860285396503117862) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 1098955282677366796) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 107212048171024) (lf 14497022008) (lf 11745239183)) (node (lf 131403384971431) (lf 954858784151683116) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237843) (lf 882810542673657912) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781943) (lf 6936777493816350752788) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 95668451147822) (lf 1769576) (lf 12282159239)) (node (lf 65424633258023) (lf 8855401025763917086774) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 15838576735) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 97859890708516) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 783705503087034384) (lf 1319067) (lf 1319067)) (node (lf 499741) (lf 122605478903828) (lf 499741) (lf 499741)) (node (lf 16443613413) (lf 9002839845076273135624) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 11140464678) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3473761) (lf 1098986069003108400) (lf 1122313)) (node (lf 11342758024) (lf 1116978477548273692) (lf 11342758024) (lf 11342758024)) (node (lf 120959836651660) (lf 105014769352746) (lf 120959836651660) (lf 120959836651660)) (node (lf 1990771) (lf 882782499758440460) (lf 1990771) (lf 1990771))) (node (node (lf 10035244966473436856328) (lf 136352529055768) (lf 9002893916859104002108) (lf 10035244966473436856328)) (node (lf 3288703017) (lf 954865381221548076) (lf 3288703017) (lf 3288703017)) (node (lf 121510330671253) (lf 12617244732) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284696) (lf 103364025614356) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 6107389979) (lf 6107389979)) (node (lf 1515577) (lf 666607518017028104) (lf 1515577) (lf 1515577)) (node (lf 14832803997) (lf 6272523563778688778248) (lf 14832803997) (lf 14832803997)) (node (lf 2056383) (lf 97863514603556) (lf 2056383) (lf 2056383))) (node (node (lf 2214830105) (lf 9150404794865009737744) (lf 2214830105) (lf 2214830105)) (node (lf 1564855) (lf 12819005460) (lf 1564855) (lf 1564855)) (node (lf 7584161833) (lf 129751499767816) (lf 7584161833) (lf 7584161833)) (node (lf 3424553) (lf 1062940778773151782) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 9002857878166480322602) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 95660598984728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295801989) (lf 122607492284452) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314408036) (lf 828739301008506892) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3482023) (lf 101167015591986) (lf 10403029131)) (node (lf 33538393350187) (lf 92365419544616) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438002440724053245970) (lf 107764957872176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566549) (lf 828743699055018004) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 981877088682983464) (lf 14497120324) (lf 14161240211)) (node (lf 1089973376418857106) (lf 1135024762163740716) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 13289119814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019261) (lf 134150351650836) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736230924) (lf 119857706958938) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16644513960) (lf 9127583752) (lf 16644513960) (lf 16644513960)) (node (lf 876611) (lf 74773770305544) (lf 876611) (lf 876611)) (node (lf 17249050865) (lf 945863679390810148) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3244363) (lf 846774590507466800) (lf 872488965)) (node (lf 8486322024707362447522) (lf 954863182198259736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4765294601) (lf 122609640030244) (lf 4765294601) (lf 4765294601)) (node (lf 7584210991) (lf 972870987395973132) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246859) (lf 3359103) (lf 1098976173398753330) (lf 10537246859)) (node (lf 59927477723173) (lf 954855486422417448) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056095482002) (lf 891817741525762098) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 8117333085738890510356) (lf 8121147507) (lf 8121147507))) (node (node (lf 116558702747780) (lf 119859854393388) (lf 990910678565617734) (lf 116558702747780)) (node (lf 7852204069) (lf 963865984212058158) (lf 7852204069) (lf 7852204069)) (node (lf 138003542139083) (lf 14094426194) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 118758396182564) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939724) (lf 819734300642705424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7010609527555859234970) (lf 1004403881369075724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 891787497708060680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 990907372917112868) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3473751) (lf 118759872757808) (lf 1105927)) (node (lf 57727649128485) (lf 7822176177757792567324) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 860290894061338662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084153393) (lf 101164465455116) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11745222791) (lf 10939105304) (lf 134152767569976) (lf 11745222791)) (node (lf 1071961176664260774) (lf 1116988373152940076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 1004413779926663224) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077753) (lf 972875385979420692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759285257) (lf 1135002774548742190) (lf 134155183489116) (lf 31337759285257)) (node (lf 101717107957927) (lf 8043735281518988918842) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 16376389748) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 393252) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 954842291477250064) (lf 1826977) (lf 1826977)) (node (lf 8389107741) (lf 105013292957716) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 972880882732335112) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 6936804525309719674918) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751668233) (lf 3162467) (lf 13556596784) (lf 2751668233)) (node (lf 1400875) (lf 9297942725255005323292) (lf 1400875) (lf 1400875)) (node (lf 129757137633420) (lf 882810541734133802) (lf 129757137633420) (lf 129757137633420)) (node (lf 7718199347) (lf 891789699013197836) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 107212853051420) (lf 111063291478076) (lf 720655664502898824)) (node (lf 3288670225) (lf 1116994970222805036) (lf 3288670225) (lf 3288670225)) (node (lf 8117540287063797563540) (lf 1099000917242314812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058410315055288) (lf 9002857866071852417044) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698127515) (lf 102265520914490) (lf 14698127515) (lf 14698127515)) (node (lf 3825655849) (lf 122604673597448) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 630578721601978376) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 882806686598234148) (lf 1958111) (lf 1958111))) (node (node (lf 2214797329) (lf 9150666003643397701648) (lf 2214797329) (lf 2214797329)) (node (lf 1441222253529727024) (lf 1004418175557320724) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7315742795) (lf 1098997065461956616) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 11408900138) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 8707746001783609655338) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 116553870049304) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6912860231) (lf 105015977410596) (lf 6912860231) (lf 6912860231)) (node (lf 13429788191944845590572) (lf 9395535884) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476885643) (lf 3252619) (lf 972880885550907442) (lf 11476885643)) (node (lf 24741897609229) (lf 7822203205952626606120) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092925651) (lf 1826864) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 9932406804) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946361877) (lf 95668450738220) (lf 972892981386952772) (lf 1946361877)) (node (lf 3825623061) (lf 131948912312364) (lf 3825623061) (lf 3825623061)) (node (lf 136354006221012) (lf 1004418178912763974) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727329366077) (lf 990910675210174484) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186381) (lf 131952334995552) (lf 103914386186381) (lf 103914386186381)) (node (lf 67623924949035) (lf 122610043125768) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 6789149491433807593480) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 1098986069003108388) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 846777889042399280) (lf 2483134469)) (node (lf 1384489) (lf 1080966172666970136) (lf 1384489) (lf 1384489)) (node (lf 180326886834184) (lf 122610311200804) (lf 180326886834184) (lf 180326886834184)) (node (lf 16175194319) (lf 801717702841729036) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 734172510832263184) (lf 9002857885863061717048) (lf 10537246853)) (node (lf 26941189349415) (lf 8855419032465845207080) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995624981) (lf 945860937054306354) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 846758097833033748) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 131952334995500) (lf 14497169482) (lf 3691192343)) (node (lf 7852236821) (lf 1080959575597514798) (lf 7852236821) (lf 7852236821)) (node (lf 8191345281055680184474) (lf 1827032) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 828755793682972708) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270359) (lf 702640709660016656) (lf 270359) (lf 270359)) (node (lf 9224227823600260169882) (lf 12818939916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 990866690986606600) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 134154915053604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 1098981670956531760) (lf 10134560903)) (node (lf 31339370061833) (lf 819740897712635932) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906611403) (lf 909832139229970470) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323209264) (lf 9002839847275296391180) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1187857) (lf 107214597963800) (lf 1098997068683182136) (lf 1187857)) (node (lf 26941189365801) (lf 954863182198259756) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470319253) (lf 122610043519032) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710125199416) (lf 6936804515414115024916) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428896601853558792) (lf 954870335600754742) (lf 1098993765584797778) (lf 10330428896601853558792)) (node (lf 135802102669479) (lf 9150666041026793046100) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492372788973043740) (lf 122610312216668) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105595) (lf 129749620228132) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 1080943082922672144) (lf 1826971) (lf 1826971)) (node (lf 139100906021021) (lf 860288693830090772) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 107761266884616) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 107763280150566) (lf 3178789) (lf 3178789)))) (node (node (node (lf 756683911430455428) (lf 3342691) (lf 14764703792) (lf 756683911430455428)) (node (lf 90067113590792198824411146) (lf 837755299040804892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12322920488879339913230) (lf 11409285162) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 9396092940) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662154376) (lf 981874339434151964) (lf 129754989428796) (lf 87970662154376)) (node (lf 91882494582086001678942224) (lf 1080977167783411756) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 13154902084) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 8117450179329202356244) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 466985) (lf 105012487651336) (lf 466985) (lf 466985)) (node (lf 778319) (lf 6567707497755597504520) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 101162049536036) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 954848888546885656) (lf 6509830161) (lf 6509830161)) (node (lf 1597507) (lf 1004423673115541524) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 666609713886167052) (lf 16846266603) (lf 16846266603)) (node (lf 3178801) (lf 6936777505910978658346) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 14496907306) (lf 1597575)) (node (lf 96218610196615) (lf 131948911886360) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393151111) (lf 108864469516324) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484331) (lf 1098955282677268492) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740957921293) (lf 3473785) (lf 9002902918560800620594) (lf 24740957921293)) (node (lf 59926403964941) (lf 8855256902879259574312) (lf 59926403964941) (lf 59926403964941)) (node (lf 133604958691475) (lf 129757338239024) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664461525) (lf 81370840072212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980732527781374738436) (lf 102265520603180) (lf 1098997069488488516) (lf 83418980732527781374738436)) (node (lf 7852236851) (lf 1135039055815114796) (lf 7852236851) (lf 7852236851)) (node (lf 1794139) (lf 1098987173548294214) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 990873288862040084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638221) (lf 138549404860512) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399648939) (lf 105012755988492) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 7231889363602151653384) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 1098987168514752548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 12348489776) (lf 4630814725)) (node (lf 57727112241189) (lf 116554675683352) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328513094792527882) (lf 134153237332004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 118756651433996) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 837759150552727568) (lf 9002893914660080746552) (lf 5301739535)) (node (lf 11142328842871013457934) (lf 9298239969427482083368) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 64327672045637) (lf 1062954527366152242) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 118757188304916) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175943) (lf 136352529055788) (lf 120960372670546) (lf 3691175943)) (node (lf 11363716799950965997588) (lf 9298239972726016966702) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1810525) (lf 1564776) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 11408850980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221199) (lf 7822176171160722800656) (lf 221199) (lf 221199)) (node (lf 4094124061) (lf 1062954524816015372) (lf 4094124061) (lf 4094124061)) (node (lf 7315693605) (lf 9002812823478508863496) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 1099008059235991588) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 118760409694256) (lf 13355835527)) (node (lf 89464347826477860678565896) (lf 963856087935975452) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14832672909) (lf 105014501376038) (lf 14832672909) (lf 14832672909)) (node (lf 16175186156) (lf 8707709956493916209164) (lf 16175186156) (lf 16175186156))) (node (node (lf 82208726765350394861289480) (lf 119859854393368) (lf 7305793462074738245692) (lf 82208726765350394861289480)) (node (lf 26941189333009) (lf 1080963973643681836) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704738771141) (lf 1099000916973879352) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303956283609) (lf 7748461254658811691028) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1946378259) (lf 1080963977066709046) (lf 1946378259) (lf 1946378259)) (node (lf 9076653869361651925158) (lf 9150666042126304673878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 1098999268176199772) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 882803388063301668) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 8855220860888101011472) (lf 1564815) (lf 1564815)) (node (lf 138551150198940) (lf 882810540257738772) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 972886380290555912) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 11140923430) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92368641532038) (lf 3178861) (lf 990907372917112880) (lf 92368641532038)) (node (lf 129205167055019) (lf 1080949679992864796) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998051014) (lf 1098983323848310826) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 118756651892748) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 1134996726765027356) (lf 1062968271932588092) (lf 5570453523)) (node (lf 92487031319406406267060242) (lf 116554675683372) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311441748167) (lf 1004418178778546244) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 972886381095862292) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 1135020366734786638) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825541145) (lf 846751503112175624) (lf 3825541145) (lf 3825541145)) (node (lf 1585337444088922204) (lf 747672307484622856) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056893) (lf 12616957988) (lf 1056893) (lf 1056893))) (node (node (lf 303139) (lf 92361929850904) (lf 303139) (lf 303139)) (node (lf 680003) (lf 1098983322371915796) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 8117234002149041668108) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 828755796904312874) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 8117414162626811232298) (lf 155655)) (node (lf 1400995) (lf 1080956277062172696) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 122606955348004) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 765688905285795852) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3285391) (lf 129749620686896) (lf 5033271307)) (node (lf 1053944578863022218) (lf 954855485616783400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 122607894986800) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 765693303332306964) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 107213658357800) (lf 108864805060676) (lf 12013723795)) (node (lf 837769598262853778) (lf 117654187327532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191327264458147414166) (lf 1098986074036666436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 120956211920916) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 117658683703382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16644513974) (lf 1004411577682149384) (lf 16644513974) (lf 16644513974)) (node (lf 876645) (lf 882780298319003656) (lf 876645) (lf 876645)) (node (lf 1056881) (lf 1098981670956531748) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1597587) (lf 3457353) (lf 1062942977796407338) (lf 1597587)) (node (lf 100617059360903) (lf 95663954444312) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 778276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135039063399416036) (lf 6936741460621285212172) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887652997286160605188) (lf 3391869) (lf 129754318340146) (lf 9887652997286160605188)) (node (lf 59927477755949) (lf 7822347321140702724136) (lf 59927477755949) (lf 59927477755949)) (node (lf 8043744303020015894674) (lf 1004406082942500914) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135041812513980628) (lf 6789167512429386874900) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558702747794) (lf 117658683621420) (lf 13288407110) (lf 116558702747794)) (node (lf 4094107669) (lf 8043735274921919152174) (lf 4094107669) (lf 4094107669)) (node (lf 104576584825608357357895706) (lf 122610043666506) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 828753594659684388) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6936696433977169445004) (lf 756683904919994384) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816351084699) (lf 105012756086796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 801715503818473480) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 852004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 1062950674377408560) (lf 13221601413)) (node (lf 57727112241161) (lf 136347495694360) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 1004400584578973734) (lf 13893197963) (lf 13893197963)) (node (lf 62129856913457) (lf 97865930522636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892722831) (lf 1080953530431176720) (lf 120958627840056) (lf 13892722831)) (node (lf 131403384971407) (lf 963865983540641836) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530437) (lf 1004410481391730744) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 7231925398996240449556) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 107214061436974) (lf 15839461484) (lf 14429642887)) (node (lf 11437233557518980268054) (lf 1080963973644025910) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 68725718605853) (lf 15839518828) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 101158828245028) (lf 1056887) (lf 1056887))) (node (node (lf 1319063) (lf 819734300642869264) (lf 1319063) (lf 1319063)) (node (lf 1024061) (lf 860278798225293332) (lf 1024061) (lf 1024061)) (node (lf 15906676933) (lf 7231970428395444469768) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 118758396264486) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 13288128560) (lf 22541666230281)) (node (lf 101166412513416) (lf 1134992876326191132) (lf 101166412513416) (lf 101166412513416)) (node (lf 129755929673868) (lf 860285396771553322) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255348851) (lf 8707745985290935238668) (lf 8255348851) (lf 8255348851))) (node (node (lf 79724190736521) (lf 138549404860440) (lf 108864268189756) (lf 79724190736521)) (node (lf 3288702993) (lf 981886979388424236) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206549) (lf 122610043551804) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284664) (lf 972880883537641492) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 954865386523361338) (lf 10537361555) (lf 10537361555)) (node (lf 466999) (lf 1004384089891045384) (lf 466999) (lf 466999)) (node (lf 139103053717661) (lf 7231754255613330292744) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023663) (lf 1062947375842476068) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 8855391997673941401616) (lf 2214830097) (lf 2214830097)) (node (lf 1564847) (lf 9932890132) (lf 1564847) (lf 1564847)) (node (lf 8121032745) (lf 134149546344456) (lf 8121032745) (lf 8121032745)) (node (lf 3162411) (lf 828755793683021866) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 7305793452179133595690) (lf 1138821)) (node (lf 1368103) (lf 100059182366744) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 105015708942372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110016824881924623630630956) (lf 846753699786424332) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476770955) (lf 3506545) (lf 9002839868166017318962) (lf 11476770955)) (node (lf 26941055131661) (lf 1080956277062205480) (lf 26941055131661) (lf 26941055131661)) (node (lf 102158438020455122562727954) (lf 122609103093808) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 846758097832935444) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 92369916264488) (lf 13154189380) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 119853210615852) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043093) (lf 13288333382) (lf 136903762043093) (lf 136903762043093)) (node (lf 70926889558109) (lf 972892978165727252) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 86322065875085) (lf 119859854442586) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 14966390792) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1062924286098178056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 990899676335603748) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 11945787440) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 100062001020952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047012361) (lf 14497079332) (lf 7047012361) (lf 7047012361)) (node (lf 7449731119) (lf 765688909446594572) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720901) (lf 3383707) (lf 9003074055346641010738) (lf 86321394720901)) (node (lf 59926403915789) (lf 8855392010868080934952) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1004411580500721714) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 8707628896098669903892) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 10939531308) (lf 118760544206918) (lf 1237015)) (node (lf 7852204053) (lf 8855401021365870575662) (lf 7852204053) (lf 7852204053)) (node (lf 138003407855819) (lf 14093639762) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 91266444738596) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414155484147122316) (lf 79171279847440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150620029098) (lf 1004406080392364044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 9127198728) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 120960775323684) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 990895278289027120) (lf 2617319431)) (node (lf 31338833158153) (lf 8043537106642709839900) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832722117) (lf 1004406082137194534) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132323242088) (lf 972878683977482252) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 13086588952) (lf 9002956965054864048184) (lf 13892706439)) (node (lf 1071961176664260750) (lf 1135002771930857516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 12348809272) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515448) (lf 801722104512135188) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84626873552489231146975240) (lf 1135014320159031342) (lf 15838576744) (lf 84626873552489231146975240)) (node (lf 101717107957911) (lf 1080977167783559246) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 122610043732050) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 14495907876) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 963849490866208784) (lf 1269911) (lf 1269911)) (node (lf 8389107757) (lf 122605479002132) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 8117414143935113560072) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 828753597881057318) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 118760812396592) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 8855256896282189807644) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1004410480452206634) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 8707754992490189996044) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724123619464) (lf 837759151358033948) (lf 14497054780) (lf 79724123619464)) (node (lf 7583703081) (lf 1135009369000722476) (lf 7583703081) (lf 7583703081)) (node (lf 9003002018649834406036) (lf 1004411581708681284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410180837560) (lf 107762072190996) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12550627475) (lf 107214866743354) (lf 12550627475) (lf 12550627475)) (node (lf 3825655833) (lf 1004393985495842824) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 8707493781512778776584) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 891813885987192868) (lf 1958079) (lf 1958079))) (node (node (lf 270361) (lf 9298239956233342550032) (lf 270361) (lf 270361)) (node (lf 1441222253529727008) (lf 118760074805268) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7315742763) (lf 1062924286098735112) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 118758664699946) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 108863060230186) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 117653515894808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302181895) (lf 122608163455012) (lf 5302181895) (lf 5302181895)) (node (lf 13429788193594314358828) (lf 118756651335692) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624500363) (lf 3375481) (lf 846774593460338738) (lf 13624500363)) (node (lf 59926403964965) (lf 783718700582027304) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211795902611) (lf 122609640030256) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028069) (lf 945837291111481364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190542357) (lf 107214061027372) (lf 945863680867319876) (lf 46731190542357)) (node (lf 7852204083) (lf 136347495694380) (lf 7852204083) (lf 7852204083)) (node (lf 136354006221012) (lf 118760544133190) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727329235005) (lf 118757188763668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 131954482479200) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584825526706189451290) (lf 1098983321566609416) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876163) (lf 6936723444023752441864) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 13288128548) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 882806686598234160) (lf 4630618117)) (node (lf 26940786663461) (lf 954876376337989656) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 12818645028) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 828739301008605196) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 756694357259911184) (lf 107764488110136) (lf 702640716170477700)) (node (lf 25841409253391) (lf 1080956277062631464) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 122610043469874) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 882786895388868628) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 131948912074796) (lf 13556842570) (lf 5838675991)) (node (lf 7852040213) (lf 1116988373153349678) (lf 7852040213) (lf 7852040213)) (node (lf 9224371956933029675162) (lf 14765514844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 846770192460890148) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270351) (lf 756683905188560912) (lf 270351) (lf 270351)) (node (lf 1548349) (lf 9396019212) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 74773770403848) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 120953259130916) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3244381) (lf 891820483057057840) (lf 11208302727)) (node (lf 57728186064937) (lf 837755296490553372) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832722061) (lf 1004413778718703654) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132188991536) (lf 7231970430594467725324) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 26939175854093) (lf 113262784528408) (lf 9003002001051137835064) (lf 26939175854093)) (node (lf 3288719405) (lf 963870381587218476) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237829) (lf 105015709335608) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775554777) (lf 7231952420594004721684) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10330428900450345598984) (lf 981891933365026870) (lf 120960775422044) (lf 10330428900450345598984)) (node (lf 135802102669463) (lf 9298239993616737894484) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853205) (lf 129757339123820) (lf 14832853205) (lf 14832853205)) (node (lf 2105591) (lf 134148203610148) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 1116971880478507024) (lf 1237135) (lf 1237135)) (node (lf 12685099164) (lf 1004403881905946644) (lf 12685099164) (lf 12685099164)) (node (lf 16040911015) (lf 972885280778911752) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 882796793409601574) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79174032212100) (lf 3211625) (lf 852016) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 8855274910680699322396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717255) (lf 122610043404330) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 129751768203276) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 89620667432988) (lf 134153036005436) (lf 1204243)) (node (lf 1466419) (lf 1117005965339246636) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 13154115652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255135803) (lf 882786897804951572) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 981897979403911246) (lf 14698373275) (lf 14698373275)) (node (lf 466969) (lf 801715506838388744) (lf 466969) (lf 466969)) (node (lf 1827035) (lf 6789068426640514777096) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 1062950674377408548) (lf 8658067577) (lf 8658067577))) (node (node (lf 794657) (lf 85768349646872) (lf 794657) (lf 794657)) (node (lf 565315) (lf 105013293416468) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 6789068428839538032652) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 6936804527508742930474) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 11409358890) (lf 1204363)) (node (lf 127005338443943) (lf 136347495268376) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486173319) (lf 122608834625572) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104396091621) (lf 747674510937079820) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 115460666966066) (lf 9887580933094851559428)) (node (lf 33538393350181) (lf 9150404808059149271080) (lf 33538393350181) (lf 33538393350181)) (node (lf 133605361377491) (lf 134153237332016) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 1062930883167944724) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670547) (lf 113260637044780) (lf 1062957271447568452) (lf 117108525670547)) (node (lf 3422855189) (lf 1135043453861691436) (lf 3422855189) (lf 3422855189)) (node (lf 51133398278219) (lf 1099000917913403462) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 9003001981259928535060) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386137229) (lf 138551552344160) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399648923) (lf 122604942032908) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 7305676339897124077576) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 13556596772) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 945857082320945200) (lf 9463472261)) (node (lf 31339370061863) (lf 1080980466318344216) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175328519691862294538) (lf 134155384815652) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 990868890009862156) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 108863999754296) (lf 5301985295)) (node (lf 11142328842871013425166) (lf 819750793317302316) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51132995510293) (lf 1098983324385181746) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 990873288056373268) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 138549404860460) (lf 14093713490) (lf 5838921751)) (node (lf 1499191) (lf 9298276001523035996206) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 852063) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513899808129212) (lf 118758664650788) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 188431) (lf 756683908678221840) (lf 188431) (lf 188431)) (node (lf 8389107771) (lf 1098983321835044876) (lf 8389107771) (lf 8389107771)) (node (lf 7852564549) (lf 101164197019656) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 6936741474914936373286) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 990899676335603760) (lf 11208417415)) (node (lf 101716168335497) (lf 981870486713892892) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906414733) (lf 1062954526560845862) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541484) (lf 7305793435686459179020) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035172900632860393480) (lf 13087014936) (lf 107764756545596) (lf 10035172900632860393480)) (node (lf 3288719377) (lf 1116992771199516716) (lf 3288719377) (lf 3288719377)) (node (lf 119311307415701) (lf 882810542942093372) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956283577) (lf 8117396136133673811988) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946378251) (lf 1080971125167358006) (lf 1946378251) (lf 1946378251)) (node (lf 9076653869361651925142) (lf 1117024657037197408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 134153237332072) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 891810587452260388) (lf 2056439) (lf 2056439))) (node (node (lf 1826959) (lf 9150368766067990708240) (lf 1826959) (lf 1826959)) (node (lf 138551150198940) (lf 1004410478975811604) (lf 138551150198940) (lf 138551150198940)) (node (lf 1108016365720617126) (lf 8707754990291166740488) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326245) (lf 129753513033766) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92368641532036) (lf 3195245) (lf 120960775323696) (lf 92368641532036)) (node (lf 129204361715851) (lf 783718697226567720) (lf 129204361715851) (lf 129204361715851)) (node (lf 999912930287337614) (lf 1099000916034355242) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 1062968268711362572) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 1098997068951617596) (lf 10134659219)) (node (lf 102816619585683) (lf 1080980466318344236) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 122610043617348) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 9002902902068126203924) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 963886881576763476) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120639529) (lf 1004406080123928584) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450695200) (lf 765686706262540296) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 118759872757796) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 819747494782369816) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1099000914557960212) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 666609717644263436) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 8707691958588081111082) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 846770195413827626) (lf 155659)) (node (lf 1466531) (lf 1116985074618007576) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 12818186276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792478765) (lf 76969035464716) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5033517067) (lf 3375473) (lf 1099008059235991600) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 963862685005742120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 103360468844592) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389599349) (lf 81367081975828) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 972886384317087812) (lf 14161207443)) (node (lf 1089973376620322978) (lf 1080981565829988396) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571222) (lf 1099000917779185732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 9932963860) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 117660831187030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136351858475176) (lf 1004413776705437704) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 891787497707962376) (lf 876647) (lf 876647)) (node (lf 1056865) (lf 891820483057057828) (lf 1056865) (lf 1056865)))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 9003074050948594499626) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1080959575597105176) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 1826852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 7305676342096147333132) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3416479) (lf 134152364916786) (lf 86321394720907)) (node (lf 59926672416781) (lf 8855364989270316662824) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929188018558074372242) (lf 882810542271004722) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982748884) (lf 6936741465019331723284) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558232961156) (lf 117660831105068) (lf 129755660517446) (lf 116558232961156)) (node (lf 7852236857) (lf 954858784957300782) (lf 7852236857) (lf 7852236857)) (node (lf 121510733439179) (lf 1062960575552520266) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 846767993437601828) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117288054694580748428) (lf 79167790186512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001260109995) (lf 860285394758287372) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 828737101985349640) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 15838576676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 1098979471933243440) (lf 13221666949)) (node (lf 31339370061861) (lf 1117024657037197336) (lf 31339370061861) (lf 31339370061861)) (node (lf 14698504331) (lf 860288695038050342) (lf 14698504331) (lf 14698504331)) (node (lf 62129722695729) (lf 7231952416195958210572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222795) (lf 89620666875928) (lf 12348883000) (lf 11745222795)) (node (lf 131403384938639) (lf 95663954444332) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771155) (lf 891817741928415288) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 7305712375291212873748) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 1080959579020197934) (lf 16376332404) (lf 14429905047)) (node (lf 11437512781245968695318) (lf 1116992771199860790) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057749) (lf 16376127604) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 103358119936036) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 837748699420786704) (lf 1319055) (lf 1319055)) (node (lf 4094009373) (lf 860280997248581652) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 7305757404690416893960) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 91266444820518) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1677860873) (lf 3514795) (lf 118760543928368) (lf 1677860873)) (node (lf 101166412513416) (lf 783712103512260636) (lf 101166412513416) (lf 101166412513416)) (node (lf 129757137682572) (lf 860288695306485802) (lf 129757137682572) (lf 129757137682572)) (node (lf 7852679251) (lf 108861046964236) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 138551552344088) (lf 972886383780216892) (lf 88520417976457)) (node (lf 7583703085) (lf 102261024309292) (lf 7583703085) (lf 7583703085)) (node (lf 134704470204565) (lf 105015977771068) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812229816) (lf 8117414150532183326740) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537361547) (lf 963872585778118714) (lf 10537361547) (lf 10537361547)) (node (lf 3825655833) (lf 105012487553032) (lf 3825655833) (lf 3825655833)) (node (lf 16980353181) (lf 7305541231908302716936) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 1098976173398310948) (lf 2023647) (lf 2023647))) (node (node (lf 270365) (lf 1080943082923098128) (lf 270365) (lf 270365)) (node (lf 4094107697) (lf 14966489108) (lf 4094107697) (lf 4094107697)) (node (lf 108807751488355205487820840) (lf 990910674404868104) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195179) (lf 846770192460939306) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 107763548586026) (lf 1204357)) (node (lf 30239724216359) (lf 102258474057752) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 101161445556260) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 882782497342259212) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624254603) (lf 3539313) (lf 7231970451485188653106) (lf 13624254603)) (node (lf 59926672416811) (lf 1116985074618040360) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438020456222074355730) (lf 1564720) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 882786895388770324) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 1080956280485314600) (lf 129755526299716) (lf 7748434236364146507923)) (node (lf 4094107699) (lf 1080983764853276716) (lf 4094107699) (lf 4094107699)) (node (lf 136354006221012) (lf 14966898758) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926889492541) (lf 8117513229723985657876) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914386186389) (lf 1117012567442522202) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064487979) (lf 1004418174752014344) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1098953083654012936) (lf 1892581) (lf 1892581)) (node (lf 141304157634800) (lf 107759119400996) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 118759201587248) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 1080963973643681816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7046995977) (lf 14967046180) (lf 7046995977) (lf 7046995977)) (node (lf 16175194347) (lf 8707628891700623392780) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940485) (lf 3506559) (lf 103366441533496) (lf 9731940485)) (node (lf 59927477723149) (lf 9150539916047970631720) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 12819251250) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 801722100888240148) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 13087014956) (lf 1062968272603676742) (lf 1677910035)) (node (lf 4093943829) (lf 981880382721572910) (lf 4093943829) (lf 4093943829)) (node (lf 138003407855771) (lf 1769663) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664527069) (lf 1062940778772611108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615890572) (lf 1080943082922508304) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029082) (lf 882810539720867852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 945830694041813000) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 14496366628) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 103361072824368) (lf 4765048839)) (node (lf 57728185999397) (lf 8855193845887406506012) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906463941) (lf 1004410480183771174) (lf 15906463941) (lf 15906463941)) (node (lf 13577312605488510992432) (lf 828739304229896204) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892968591) (lf 95668450738200) (lf 118759604682808) (lf 13892968591)) (node (lf 1071961176664227982) (lf 837769590141796396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 1004418177973239864) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872496543863466164280) (lf 8707664924895688933396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330320810210796666888) (lf 837769597188259894) (lf 16375513192) (lf 10330320810210796666888)) (node (lf 135802102669491) (lf 8855419056655101018196) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861204) (lf 990907379560972370) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 909407) (lf 120952453464100) (lf 909407) (lf 909407))) (node (node (lf 1269903) (lf 981863889644126224) (lf 1269903) (lf 1269903)) (node (lf 8389107741) (lf 860285395295158292) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 846751503716155400) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 103365233573926) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454791) (lf 3228003) (lf 14093533232) (lf 92918464454791)) (node (lf 25841543503883) (lf 9150404801462079504412) (lf 25841543503883) (lf 25841543503883)) (node (lf 12322920488879339946054) (lf 891817740988891178) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846332147) (lf 14496661516) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170764) (lf 927831143905607708) (lf 120958896275516) (lf 87970662170764)) (node (lf 62125695639569) (lf 981897974504865836) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002017000365523092) (lf 909834889686761540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 7748515297854340235284) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 14698111123) (lf 14698111123)) (node (lf 8120639543) (lf 860280996443275272) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 666607514057605128) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 12348489764) (lf 1827007) (lf 1827007))) (node (node (lf 6509830169) (lf 85764859985944) (lf 6509830169) (lf 6509830169)) (node (lf 1441222253529661472) (lf 122610043224084) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7181262891) (lf 666609713080860684) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 93465468076074) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 891806191687614506) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 119852807585816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834057990151) (lf 107764957872164) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091627) (lf 76972793561100) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 9002857882564526833714) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 8855220874082240544808) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361361107) (lf 14967046192) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 118757188206612) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704458261) (lf 100066497314860) (lf 118760409989188) (lf 5704458261)) (node (lf 4094058533) (lf 138546787385388) (lf 4094058533) (lf 4094058533)) (node (lf 16644776150) (lf 122610043633734) (lf 16644776150) (lf 16644776150)) (node (lf 68726792364093) (lf 1062968269248233492) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638229) (lf 136350381572192) (lf 103914654638229) (lf 103914654638229)) (node (lf 11585104750433446281242) (lf 1099000913752653832) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1876131) (lf 747672311913824264) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 108858631045156) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 891813885987192880) (lf 2483200005)) (node (lf 31338833174565) (lf 1080977167783411736) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519692063694914) (lf 129755190755364) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 846753699786522636) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 89619861700624) (lf 7748515317645549535288) (lf 1171471)) (node (lf 61026049810471) (lf 1116985074618466344) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 990896933328093234) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 9932505108) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 131954482479148) (lf 134153975529546) (lf 3691175955)) (node (lf 11363716799950966112292) (lf 1135002771931267118) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 9224371956933029609626) (lf 14764728412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 882798990016725028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778273) (lf 6420223621556246741008) (lf 778273) (lf 778273)) (node (lf 499771) (lf 14966423564) (lf 499771) (lf 499771)) (node (lf 7852630117) (lf 1098953083654111240) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 129749620686884) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 13153894448) (lf 13355786375)) (node (lf 57727649128457) (lf 927827290380140572) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906463885) (lf 11140849702) (lf 15906463885) (lf 15906463885)) (node (lf 140753663541484) (lf 103363488743436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 26939175837705) (lf 117658683621400) (lf 1062950674377801784) (lf 26939175837705)) (node (lf 26941189365777) (lf 981884780365135916) (lf 26941189365777) (lf 26941189365777)) (node (lf 134705007239381) (lf 1062972119954849848) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905775554745) (lf 7453313349478921994260) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345582600) (lf 100066497658934) (lf 1098999269853921372) (lf 10330428900450345582600)) (node (lf 100617327796375) (lf 981902372954128470) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766869) (lf 134155385634932) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105583) (lf 828760191729549348) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 1134986279256424464) (lf 1564823) (lf 1564823)) (node (lf 16912982202) (lf 860290892853379092) (lf 16912982202) (lf 16912982202)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 108862791794726) (lf 3227941) (lf 3227941)))) (node (node (node (lf 756683911430455428) (lf 3228009) (lf 15838576688) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 9297996768450533867548) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813078204559) (lf 1004423674591936554) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 134149814779916) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 107212853477404) (lf 990910677894529084) (lf 5570207763)) (node (lf 3959873587) (lf 1135020364117164076) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672278) (lf 14966882372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 9002893894868871446548) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 113260637192270) (lf 1286173) (lf 1286173)) (node (lf 991289) (lf 1004400582565707784) (lf 991289) (lf 991289)) (node (lf 1827031) (lf 81372987424776) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1098979471933243428) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813393) (lf 1080949679992307736) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 1062954525352886292) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 81373255860236) (lf 15906726059) (lf 15906726059)) (node (lf 3424565) (lf 101166478721066) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 129753781469226) (lf 1335435)) (node (lf 100616656707719) (lf 138546786959384) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575865442498) (lf 111063492804644) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177957) (lf 8707610877302113878028) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 14496972850) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 9297978760649094119464) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410953375891) (lf 860288695843356722) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863588) (lf 1098959680723779604) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 117108525670533) (lf 113262784528428) (lf 1098986069003403332) (lf 117108525670533)) (node (lf 7852154917) (lf 9150404811357684154414) (lf 7852154917) (lf 7852154917)) (node (lf 51133398278171) (lf 13557555274) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245805) (lf 1098959680724336660) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572181645) (lf 1117024662070427760) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001394393267) (lf 860278797688422412) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 93467615510536) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 14093533220) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 118759604289584) (lf 10000343173)) (node (lf 26940786663433) (lf 1117009263874179096) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 860280998456541222) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 76972793659404) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 9002902921859335503928) (lf 9731956875)) (node (lf 11142328842320922066958) (lf 837765192095219756) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327672045589) (lf 1099000916571226162) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 1098959680723877908) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 138551552344108) (lf 134154512400466) (lf 12282159251)) (node (lf 31339772796967) (lf 8855274924974350483510) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 1826920) (lf 68725987057755) (lf 68725987057755)) (node (lf 9335178535360133824700) (lf 93465468026916) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778255) (lf 8855193839290336739344) (lf 778255) (lf 778255)) (node (lf 68723570860061) (lf 1099000914021089292) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 972878683709046792) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 828753594659766310) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 107759119401008) (lf 13355901063)) (node (lf 101166412513416) (lf 85768349777948) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906611341) (lf 1098983323579875366) (lf 15906611341) (lf 15906611341)) (node (lf 17181843694) (lf 107761535320076) (lf 17181843694) (lf 17181843694))) (node (node (lf 10035244966473436872716) (lf 131952334995480) (lf 972885284268572732) (lf 10035244966473436872716)) (node (lf 7583703087) (lf 1135007169977434156) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771093) (lf 891817742196850748) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641107641) (lf 828743702276407316) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959660571) (lf 1135007172595253302) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651826838) (lf 1135039055815114848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 1099008064269221996) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 11945787428) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 9297942718657935556624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16912982172) (lf 1004411578487455764) (lf 16912982172) (lf 16912982172)) (node (lf 8121032807) (lf 14496628744) (lf 8121032807) (lf 8121032807)) (node (lf 3162407) (lf 134151559610406) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3244397) (lf 14496366640) (lf 1138699)) (node (lf 837765199679471754) (lf 819747494782402600) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 105015306240048) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 1098997065730392076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 92361929850915) (lf 990895279094595644) (lf 10403094675)) (node (lf 133603213631667) (lf 1117009263874179116) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 107764958167108) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 111060607123476) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 981901277938794580) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639513) (lf 882810539452432392) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 74770012209160) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 990895278289027108) (lf 8658034785) (lf 8658034785))) (node (node (lf 352291) (lf 954855485616750616) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 105014500835364) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 8707529812508821061644) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 7231970447087142141994) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p34811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15dc28445078aee141a1aec3e306b90c36103830c860f081c183430b840e0c2a143c205050d109e1ff842688470ffc211441f87fe107a210c3ff084112a620184a88a0715dc28145058aee14128c3c633230d14e62ba85388a6b15d429a45338aea14ca29bc5750a6d494e1ff9252a45b100c9165221840a48828dac5772369477610391dca37b0f8c8de52658c6a197a931c15124c321843dec8990f79497e0818128a4bb166c34f47e391321f8a3fdc8990ff5496e02c81dea4b3176437252578c2e18742d552558ee20b1c0ef525380c2176c21352518196031c013524d8ada1e1c2be4e3d9d7a41340bc8e3ca2271e1c2a48115248247d49264f0d9e1a12e425a8ef09e1b3c342609112a49f0f940618d6ca49b079c1dd815f0309445626084b92229492e0b980bf03bd49263bf8549248207a4923c869030a1f1e40b87c6a47707d491d4f8d9f1a26d417389be9f1b0b941788a8c9f171bf41d64e959d2a3e2c74784b31f1916062b68580881b01042065117a22e3c5425e9154a48b18c431785aaa487218444bc899112d49062b681e90a9215f291fc03f00e548f63aa875d0e6d478e3c591e31f5616aa91dc56d0f0e15f48f583eea473100430085aa875f0f841d7523780aa01ca3f5c8090fd548d608184a8a4673eac91752318aee144a917c055045d48b62ba857709453eae2ec85d50ee10abe15282af1c0d129e2018103094d3a6637e83ae9d2b3eac74a84af1d313eae25e84b71f55478e3c591e2a457100c25347a190b61e82443c03f00f11fb632988870fd948a605c82bca44f07dc1e9856724450ec61f083b0a44b0f8437e83b0a44705a40d552218c020254142521f8eea1a1c38d42cf87ca0b3a139c1ff010609ca90ec2cb243718f431c85aa84ef07fc0418276a20f486c88b842d220d1f9614d87e4a43710bc215912ca4331d743a986eaa42f0f8433786730765485601a9210a42707fc0438276a42316e420347e58b7217b41fa81ff010600d413b87e5080d207e42d881e8f6f216c3db520f8b861cc434f520d8e66135c35047b990121ee28c4c5db2311482e31582e101720aea904c0c301dd481e3bc81f5240b0f241f752038ef60fb2890d1f30f121dc23cfc3ff0af215dc21340f3810e09d2076c0f3038e03b2075c0c501d51e763ce85bf0b7644823cecf910b6e3e4a2bfc56d108e21243cf879d10ba20d42bf81b508e5480608684aaa3ff0d2c8c44301804e04fc180835ca3fb15dc8c7802702ca077a8fdc8ad0fd947e60e481db01d547de2b6857f030647d642f87c3914e1f0a8f9c6f90dee16aa8f8c5f90c8108b6101822ca313080c8c451ef8df6157c39e452582c2149223fc579019e11fa8f6c6ff092e14d28f5c81310cb219c43251e983ea0fc28f3c0432342009a1cbc6f502c60e5a8f2c3e10e06478e3178770a3c315d41f087050ee1477e34b873aa3bb19f40868308835f19b42d586b70d4506b60d681c3035d472e2c691cb0c25476e31a865ca3b3010c0ce81208ddb1bf43b846e98dda1d5437451d78f161cda8eac87f0fad474e42388ad0f7547463888612a39f092c144820aa39b16348e5c87b114221aa8e4c6470c1d471e2f5860ea38b02d40c6819503bd470e0298051001646ec8e0c3a103bd46fe40d887f912621fa8ddc19b01ce02d23f2d1bb0fc946f6362814706b920a641491bb914220628dcc015001a01d28dbc82911421f4a8dac6c5028e141a8d9c82911421e8a8d8c17b014946be09a86af235b055436891ab8f7e219c44e51a989be04928d3c6330cb946960e381c5059e1d941af4d6d8c6a0b3a30ac1330d620d2436887f9115a2252095c6fb0a690496095800f024901f603e82a1053e35b203ecd61054e363203dc07d001601ea308c6150b0a1842330d1a10241196e32d87570cc1468e2f58612a34303fc07e81de88ff18fc23f42cd87ca0b328cfca1114161d062bc863f09051cfe39f87530e8145e61039178a33b15e423f4887915a221a8cdc8a1105121d645087e4908302d400e81208f2f1e5c42047938f2621d23fac7970fe9228e3cc87e8905f184c3f3c829114221ea164c3e505911e663cc882e8fc31f8445187e6a33313748cb47df91421f7a8cbc3fd0819465608184c90251464e43187b191161ec28c8c1f7015a069a8c7c141028a009a09fc143027e009a8c6c6fb02d614d28c5c0b905ba03828c4c061045d461e2ba844108fd461608083088d4f01bc03880268d431a9c2c986a0953b0ddc1b28373153928c61bb836506ea28c28c1ce2f1c420ab47f84e2f85420a7c1448e2ea303381c7a9829b1e6145fe7d88f4d054e38528becfbb1eaa0a9c70d517b855a0a847214ae587820edc5728ae70a7a2b8a8bcc1010ce60c228bbc1c5039a06aa8bac203003616741185173838e073c0d54ddb885210bc6ed517186960e12105c1fb041545b6101859b05fe08c28b3d08d22da459a8b1d16322e20c3c1918f5ea2e342441888f7aa2db45b47c28311212d42368468327061e0c8c7b35169a2d245be19383231ea945b618a832b1eb145ae7a3831f2055459e8b3908da11a0c6c1988f56a11b3ddc18b908ca2d33d141989046a2cf3da4844831f216545961ba837711c5458e8458f6f062e42ba8b0c05900ba077a8afc2df05e227728aec04302510a6614c82a505563cc28adc1f507d9) (ReplayFast.packedGroup 6 0x48ce2a381ef24654d360808304a697051c2845233a4d248cc38d5349895613ba9a3d251059d4d1620184010a654d0e06782cea6831acc1a3444788fe488492a4173888e05cc29b533f807e01d499ec01702414cee0658074a5931a2c08c8f1c90774b2441a47cb8f9620ea99cc16f03bd4cde3aa8757266120163e288048f931ef43e4486b8f2621aa99ac113266704cc0a8532f84320b2c1648765265d4cc610c82cf265f07541af532d8bb601842125255819e4952995c7a910414ca61b392c6a64f018c106826681d702c40755325807e47dc0135323839e03c2990c3c726294c7e300919ca5cf07a408a92e724814c762739196a637040409353198b22168435148a9850609fc30088a8a62f2124430531587de061c989c7c510254c4605d80dea3c718a405d91e2a61f41dc1558f4aa61b412471c82a91e954c2e2b186a0a613211c983c85d0b014c1611282fd004d4c0e0b281670d4d4c0605392ff815a47f296bc15f25ad4bf60b28167004d4bee0b681dea5af0efc96b52f9826605523e6c7b10f991ed62f180690f694bde0b49224a5eb059408e81a8a5e71604973d26102ad482e31580b910ba218c8fd87b11112482c97380dea5e31d543ae873c91071ea444152ef8c421cf2976c26d1fcd4bae35e8770a5d318b423846778cee1dc215dc62d05754b9e14d8650a5cb015c03a52e38e060ec2970c15f0776061a96fc3cb0ef60fba96ec77924d14b6e3af83b0a5b3057c96bc6f307314b562fb8280a5a7171c8cb4e29853e38a2968c77b0e3b0fbc38e92cf910a2032966c82510c54b2e10c835f03aa35b293dc78b24f54b2642484f8a4db49b432852c783e6019c962c58124c20552961c0b3023e069a960c43508e14afe16482cf0c720a1294ec06301e1038e033929d01c54af695c9282a5770fb493a8154a573204c4328580a56f02f423952b58e0a14e2959c4110d6604f427c52b1817611cc2168652a55f384c71482891c714ab616e80b925570fbc94380dea5531c040b68303076522a60ba85368f8f1f1c45452a7818a03c2952c2ad1c514a8e0b186f507314a8602a822ca53f038494ec7b110c6160294dc16b0a6d4a66302846aa52f47543095295816207dc9445293888211fa948c0c5251f02c4077528d888219560ba87050a6d193e32a87470c9d4a2e3c283eea513031407752878f66204a942c0c305994a0e3c383eea503188c93fc69b0e6d49f68fa8186a4f718848d35279818649aa93bc629082211ca447c815111d49b69368580a4eb1efc4095273882210c2938c03d23ee01da937d26924db2194446526b8c6a0b3292ac63f05991ed607087b50ca5492e3cb881ca467221442f521d848a3d423e7c7eb0f9d484626c8124a3ef014402981de90e3070443851e381be19443dac7b5111d477e3198480a3a3005403951cf9e9216f47aa51c58ef2152c93451c38c6a0b2a403c80710d146ee086867d061546c63de8154a34b0264076518b8406478a458c3e524a922be02191c486030f8c18048ad802a470a455c3e52439229e1019232914b07a48fb457d8efe15f2450c031236122662db91d08c2b0dc430a48938aea492a157c2ab055d22461fa921081e717bc07945258ade1492445c1c92349219e01e91ba90b71e248ef48518b6a473a13ac1ff04e910fe1fc843e902f07c48c5421783fa085a109c1fd042508560fe8214842307f4108443b87f210ea17dc20105f5101e1fa840689170fec245448787f6121a247c3fb091d12261fd848888e315cc23847cb902e1f2a40ac8171029201e40b88068fff205c3ff47c1902e1f023dac8170f69070643381c08f8b219c3e2483990ce20e2413c86710a11ece43387b29013219c41347bf90ce1efa004c80900111f7640487dc8f5320243d447a790b61e9a421c85b108522264458888906f222c41b4825911620923fbc8990fed212644c8848904722644114885914e2292401c8a7100521be456886e8f3722b43cd484f915a213a423c8ad108d20ce4568832900322b440047f9915a1fe2439c8851121215e442885690ab224c42a482b912620aa3d2c8930f491f4645087d08f2322843c8483d914220f23a8c8b10ea121c6457875090df22ac3a8458d90e21632436c86f0b1921ae436858c8fa321ac2c647cf90e616320e0c7cf03811f363e681c08f971f440e047c98f9607023cdc7c9038100263cd80088f2b1e5400447918f220022291c56f0a4513de2b884f689eb15c427a44f98ae213e2237c57308dd11ce2b9847288730fe421c443d87f210f221bc3f9086d12361fd848ca4d315b42be457b8ada15ea933c1f524993e2e1f08f8a881b0ff4206412b8aea04aa917c203245d48e610292389d330f8474c52278162489a91ac403246947fe2ed91fea3d31e1c8f452138bde484a900c67d240147b62ba91ec9adb0f946b6518d8abe4632165c3e505950b461f282d0890715e4241427f840a09fa141c20505050a0610282808a6315d4298444b8802112a8c2c207230911f62bc847c88f715e423d44818af212021adc3e306b50d7e1f1835e86c30f8c1b044a38806128a1d9c3e107650eb61f083ac87570f841d5422f840608ba115c203045508c61018230850b08141424305840e0c12184c207061112ae20184aa894b100c2524229840608a2212c3ff0849142e2bb850a8a13)) (q (ReplayFast.packedGroup 6 0x2dfc2028c23173e2e8c0168b6097472e7ca068c23053e0a4c6314b7f96fe33ca5cad3d316e52dfe69d8b9f282210a46854b61973e50346118ba3052a31e2016c45d08a2507c63c4029984600bc01d802906220c7c5b0802d16fe4f8c5ca4b6198462e7c3ad83e30ed20f9402a94330462330c5b08cd90b1e166c9f284e70dd61a8aa1dc4c70dd51fb604187d30fb61f5c43a87a710fe09d404f860f0c2618ac06b87770fda48a2a1cc5af173e191c307828f054e50345d14c9f80aa4d6a63ccb9f281a31e46458c9918c611741498ba498f32e7ca06829f051250ec5d1845d18f12d86a168b6117a60c7464f4b61865250e2016c037005a2d82a1fc671245550f61b68abca8770a24a068c6aa8730c44a168bcea86f17dc14347cf8bde1f3c9094d599abe12ec6ac540d87c20f8c1f28281281a09faa18c2dd14f950968d581509a37149c2514ce789be1baa655c5a10d3d306e1f0942d1836305c6539431062e34149ed8cdc983750446558c350852306a66fc6710206134c9154cab87c232aca1283171a36339c1eb8cdea86b002c00b812699bf504466f4ce7a8221cc466fcce70852337aa19c25d27a5346ea088d1b08523572a12d42d282250cca124caba85a504418f8cab286710a465c5431982e50be18f8ca6a85b0f841f183e528570c1c182859b2853005c118542787c20f8c6828c4b194d50961f083e31956312c68d5423811a0a1aa10c083013d507e3b183e10eda0f8c1f2941f0b32180c118801504fd507e1f083e505420a541408c62a83b0f841f2941b8c02025414354198bde10ea016c02f005a2f02a0bcd350a3a34aaa0acd3502f62f8aa09c0d7191d26ae1b789aa9087210c3ed541187c60f94a07c5db00c208c2a06c599002a08c2a01c0852805502e27d940980ae1092a03c0850145501640f84068ffb1ff43df8150a8071f6c3d380a2a7c319c434e53d987c20f8c9eac10d0cfa0c3262fc3e107ca4fca62ec36d15b92ffe1f083e525a92e7e5cf8bfe98b706741ea4c538b5e4722625c673060d311e44180a29887020c0514c3f833e04925e2c01d024d2e7e9ea823327c2310c18e8317063e2f146258c5f18ba311c62d85b518a606745cf8033041630fc3d2c7a50fad314e1f093d9024930fe1f083e502ee06745cf80a300fe020c0428c3f18a618041434c47a7c2310c18893fb188d31769f08c43063e317c18b8c4b063a2f141f083d507ae06743988c5ca803011c9f153ff87c64ff636f8384a7f70f8c1c253f9807e4fa29fbc19f22b94fd639786a0a7e7023413f42f985f21f429f7c7d50f261f5c43f85b50542191c9f753f18d8e0e129f7c60f27db161c2f344a789f6129a9f5c03f09a64fa60818126a7cf171c26d840ca7cb00fc26f92d2a7c7171c98e53e187c20f8c183934d0ce62f1419a8c5e98bb31741568b9ea7bf011c8cb53dd8b8e10329edc73107ad48d63389234a7af0f8c1c153d597fe4f5462183e306224f5a9ecc69707b14f5e1c18c46a7ab0f841f18307269a19cc5e28c5f066a2ffa9e9c3e307ca08a602a8228a7a30f1490153cf8de621ba9e6c7f910154f2e3c281f105e24aaa79bcf3708523ce2250c59b084612829e4c20504060b2a250c4a10a154f1e3c686588cef19ec33b53c59db2432c19a8f6ea7871a4c34d921aa78349a492186d2a5d302f497453bf8eca19629dec0b103ee06aa3a3c0bb1096211c41b885d08e61d1c9d853bb82ea1c1429a53b983de019c97953b7817e03040135287a50e0fc29dac6c306c14ece3c393b0a62307cc98853b183e6160296cc6b3027a0d221e8c3d104da4b629d7c3d1077e2ba29d6c54b030d41a609a86af09ed417e834842b20bd4eae1268f509b8337049d58f730492410a9d5c25704a23d126e0cda71b82092c6c1527d8b024e9c3ff8868a3cf023410291e6a33f07a40b0854124fa49a2402c1e91009042e1b8810a8aff467c50a89ef141a286c50f862908224acc2a5857ea7532b6c9d3c37102661ac41a44e3f9c7e0ab41538f509c7f38fc1508e16a74b4e9471a82a11c154e9615682a71e893946728829f1ee94e8e7db9085053e3a029d0c8610b0137e60be817f1bf14e7e9ce8b110a8229929cec53f0a9629728bfd17f273a0ab41508e3aa73b420414f8e7ca737051c285539983de05529cbc6af0d994e46099813515a9042e0999390820f042c08381dea72b010403c5393801a005403c53918efe4b160f792c4a71f07b41e2877b06ea0fb29c6c3e102d2077a9c5c16907614e263a9865ea5f3019c97c44f5839e103c23b84f5090a14ca9c3c56325864d44013531f850618dc98f5385816203b29c1c63f019e12029c0c293180d4dfe7a38e3705263f9a9a0c13d26814a8e1dc826d25454df60cb91a0a6f7200c4065379811a4dde2fb8282a6eb188432d53738506024404680eea5ef0f4c97b528383ea4a0a9b8c1691d314dbe33986a2915305cc0ba88a9076120160af86f50a820e644028186a3c71e0c0f991e2a6db032c11282ce8f9b1f3406f529f83e64a7a9b5c03d01694da62488506a6bb4d740b78304a6cf170c34f53438c7e4d0a9b2c2c903aa0d829b1c06702a94d768ee935d060d4d862ff8284a6bf0c7c6db535d8cf614d29adc03f00e94d661648279027d4d5e8fb8074a6ab0bf49285353906e218a9a8c165023a069a9a7c2f7072d) (q (ReplayFast.packedGroup 6 0x2642314a5d885e2e1a3f5c5c727bd0f76a068bee84ef026469f81cb03a612b413b8bf317c2069c04287eb17f22dbc52e84cf17ba16cc01a8407103220843d480a302fe0f745ec4a5d97e602640e581d3034e2fac28e857514ba2c340bf939d17b21cc45884b6f84ee2f0c14f8bcc90a314745e043dd8e6220f48cd84ad07ba21445f5851d07ee2f042f78bd107362f22428c4c717dd1fae04284ad1a7e16bc2f587eb17d6133c5ee8035080e2064410881b23361ea443f843d10a22dba3f5c5eb1a7e0fdc8cd887b0fd621461568bc28fd717ac2d791c9179909de26f8d531a7e12b427384d309be325c63a8d250bde214467d851d07ee20c441687eb0f2e2f046549449071a09dc1498c1890a317bc2d98035080e2064410919b0fba0fdc615885119295126339944782020c2a5b7c08516dd325e26984e7095a34fc64b8c19186630ac61085b3006a101c28e80851032208440e883d0f52215c5e08c0b0ce60404185839b182a05fc05183cd0aa5325e26f84e7095a34fc2da8033288e33f420388210fba082c1258c96a88f0a7c64b4c098ce63022a22c29b18864cac44847958f2e1e52921d2430da1510e2648d40a88313649185439a4c649a2a1bc1ef286705443de93a08f3f015c3cf542d8dbe48c2a13c5770af234aaa11c59b0611507e262840c91330a6c44c541d8aea15e4a0bc0950c02112aa0ac7330ad1504e339830aa823005405a540d8aee1442a02d2cf0e314fb61cd83d6a7cb15dc2ba8d3aa7c715dc2ba8579083e10842cc801508952e5601d8b94a7b70d841c253d9808e4efe26e8126a62b1b9428b42bb817a0aea916c6210cb148363b587590cbd1c6e967871aa403015403c517586960e0a6a0c5770aea35026b9c6712459350608184a49a77100c9004d358aee2ec6363851697432ec49298ba09a57015c2104d1f8e0a05d41d8471d8ef61bc438e4c7b8bd616e463d4d0b84060982679c56d0a8e1a142be8cd9a4861b32661c4cf081932f63c686ea8ddb1e2c3764cbb809e085265bccb7063e0c846b74cb79ae60cd46c04caf8b121232632c78d277e1b8a62dc6fb0a6130ee042809e98631b843b84c2d8a3230a43c687708c1f1844307868527d930a628c86b90a2130261cd830a887702142f5843a98070d2c1174bfb86960c225f8c6c5273520be04285eb105e10ea5f6c23307052f4e9258406979f08d41054ba7807617042034b9b8f020fb4592cb250d992e661f093da87b322043b783d9194e0c745ed43d9973622043b783d9174e0c745cc4bc78dbe48321eccbc717a62f3c25e84c1196e0f6465e4bd3978e0c745e98bf1063e0f645fd4bd389762fec5f693ff06222f4a5ebc1e726292f1e62f8bd7178e317c18e8c6497af300c5eb8bcf066a32f2601cbd7063e0c745fd4bd78b8200ec1f08bd7080e20843ee8c03052a0f5c3988bf697af2f5c18e83e127b632ea5e0c0fb1781300e2e0803b0052082c11d8bf497af0a5418e85c1007600a420388210fba082c11d8cb887b30f840d1873307b12f06335848c973722043b78b9b19460c745eb4bbd8e5e2e8e2e186a4973722043b78317065e2f3a5c4c5ed0c252d2e3c086cd07e22c9640a889e91031dbc5928881181a3024609831b171122063b78c09182e2c946068b9b07c2220462d8bc091032e6c5a58ba311020c8461d488191020f8462f83d718061c1c3988c370b7217b4309828f180d2e8e01c83e1103e0c8461d83d70e62224461b4b4b974630a425683e1169630c40d183d90e6630ec2608bc1020645725d1c4b5171330b49ff8c3a969712f45e08c2d008606748ca4b2598122e6c5928bc107c20c3c62d8c12964b0c4c604476f97122e6c9ec83e107c60f94182934d060e00742d08673050e300c5d183d71852305c5e084b70ec60f843b7875b07ca0f540d1918d186213bc39b8457183e14745a58b2504da2be25d1cc3b17820ccc6094b9f8fbe08525c4c2f5171217042df942697132e7c5d98b8917462ef45c48bb3173e2e8c19a8b9897472e8c19a8c6f1ab931ee2038be9a37e183a5d1c3e107c60c1c9ec8be918de2fec25a8bcb0b422e8c5e3803b005208d41448b9498f312d42034c7187c20f5a5decc6f17792e565ca820a98df0f841f18c4a97670f841f1934c94430dbc1bf8a2097470f841f29422973f0f841f1934d17c62e2401d93d907c20f8c1f28335060a0c1c00e85a10ce60a1c63d8d51096e2e544288c9c972b50143ed4b8985ea0f841f1934d284e2dfe19a8bda96c30ab410548998bda22621fbc0850a3a10f2016d1d50c1d00a65cf8029285a32ba014cc231a7616d40fd802916fe00b45b0804508a2116c5ca83f70b9a2e2410587d30fae21fc5d18d1f1a6a17ac8d187d10e2219ac6a38d2b0b8e133c8cb4ba396fe2d8422e8d40972b2e7ca088d0a96c32d845c4cd3b18462e7c119824b04a22e525b0cd3b16c200b40148c230b6a082c3eb887f191e50e42f685eb18e2507468f4b6f814615148d14b619a822ecc0ed8b7f089e11640168029184634ec2da8b9f07c60f948ba820303a22d849e98055008208cc10587d30fb6466c3d38b6f012e009c63880831886347ca0a85ef0206505c21e4b6fa81a2e7a5b0c02d0052308c69d85b507c20f945c482512826082c3ed87a72842027c5b0807f286d2d8669d8b9f282231bc2168b6e805b) (ReplayFast.packedGroup 6 0x2f343ca8b6d085e31643e784dd066a2f9a3cfcb83000a2f9c5d08c5909be2fe43cf8c4897070ca46248c590dbe2faa3e7c5770af21f3a3cfc04306460c443cf8b83189b0674622c101025130cea068c58970b108400591968f3f15dc2bc8c448f2b509c68745cb865e2f9a04ec5cb0b9e173404e8b6d0f3e31443ca8be718662e0c5c28c75189130ce2e585cf0b9a02745b6879f0f2a2f9c63b8c4918f230cc5e684df18b11e562e785cd013a2db42e58c510f2a0c741948b83189a31225c2c3110f292e0e2bb8579170902762e685cf18b202742178b82813b17342e78577013a312463c8bcd09b61442619c5cd0b9e00145f38ba10f2a0c441918cad1866338263cc32b0f29027604e85cb18da17342e78c79179a136c36f85c70d4619cc656831d0f2931e619a8794813b02745f34be180822f8263bd42718a2313612e805518053116670925318992e16656925318892db62bb8579170a494c5b64c6d8aee15e420f4c498aee15e4664925318912e862bb85791741318612e922e8f2b15dc2bc8794988302341414c33820206748ae4bf98dbe2fe2610cc2106220c8c6524c2199820c5c6504bf989be48c25f4c5750af2023c2254bc9885233f25dec1a102492e3e2f587d094bb0c241d9489986ea21ae0a88613a4ea0fb209cc86b0bcd001600281390c26113c69f8a5d1831184e309813917851f962658d728c272e3c09c8005185e34fca0e8c05177a30cc309809d1831184e2f6829b010616bc1fa8035113230f46179443185612bc90a87e51032208440d838d107a1ea443f94490146184c605854517812ef66108c2e8d1b1c44346489987ea12ec44c91bf24292e3e69f8b8f00092ec600e8128971f2fe49f18d190852355404e8d02827304e46494b8d8c420f7a09ccd3f000a04e422787cb94ba33da09ccd3f189e1f5c43f829f0b6a0014a0e813917921f2c5fc4139a83a1dac3ac86591a7e313c3eb887f053e16d409c8b8f17622e325c7cc4f0fae21fc3ed881f053e00cc2da84ad283a101c5c784dd1aaa2ec62ba8647239218445898b0f0bda14fc63b4b8f9a0631b43e5c5ed239104e62268be8800b34fc0028be7184e16d40198c611762313c09c87cb171b50346aa47cb9a7e07ec2da8033053e313c09c8b8f171904e63ed881f0f96138c27284d902712ec60028be7184e31840198d3f0b6a07ec6468c9b0bd60ab45c78c41191206845de8124971f17ac04287cb171e12b427184e51761310601985b516c208cc127823b062e321462091751901318622c8be997d233da62ac1010241313e01985b5053e092c1054c2189b25032600c4072656028a5f4ca5d1a7d2ef60028be709c612b469f85af0f962ef46918c8d19e20fec3238be924292ef60028be709b2138c2568d3f19fa31ec3238c9297630fe43e987db103e101c67d8d071706199c3e84b8f8aea1f6c3eb87a710fe028c30981770e0e15a25c6d40d1a4901362e7804d048a08525bec5b504152dde0d0857509ca50525b8c6b110dd2c462fb828494bb10bc2148d0f284e2e323e5c4cd1a811e562e785cd0e1b30049298c1c8ad719cc2728bbc84ef07d43c383f123d6499a09cccfd1aae31e46a6400597ce0014699809d89ba5032002cb1104ee34fc69994430f2a0fd42d98035000a02746918d29095e199c203881902721f440fd8c20827315dc2bc85cf0b9a31549298d08813b34fc2d98139085e027209cc035095e0fdc4148406813b34fca21809c800b2c4413b8d330f2a34fca218005085e02765c794270852344a002cb1104ee34cc3ca8d3f000a027452e40f98f9611c204ec277000a2c4469987951a7e509c2148d08800b2c4413b8d330f2a00d469f85b3095e101c40c883d0fbe16242c380990eb215dc0e581d30ece17bc28e8851091a001407a809d18fa32fc61e842f172e00fc28b86e518ea048463081ab0476085c1cd833d060902762c48277162234cc3ca84af006a34fc2d98407103220f428e848d01ea466c042843910a217bc40e885710e620843d485e901f204e469a868d0e2a10bc5bb8b7d16e202741cd800d050904e6042857700c600fc5d8809d8d1a1c340908177014602742a8829f01764a7a07cc58904ee2c446998795095e00d469f85b3080e206441e851d091a03e4243813901ea466c0428439103a215c43988210f5215ac627803f1a6a1a34386812102ee02742a880bb03e616043cd885c989f09dc5888d330f2a34fc2178b6a8f2b1e546784b838aee15e42e785cd0f9f313c9298cec8f2b341ca218cfb0962199c69f85b1010a1d643b38beb0dca3254676842d0b9a2e0c63a8c4f03fa013c3e78ca91aa61e523e7cc75189e07f401f80850132072c0e98101024205dc0d587cf060a325c6a9c03318311f3e1fc87ce992f0cf41c0807b01a6306404e823b0f461f7c10b47cf871a0e6c6368c1905261f3a64ad44319f6147404280990aee072c0e985750af2494c20f8421189e166c005804b002e015c0fe8b83005609143ca8ca906164614090838103560e6c5448c19052631b23cac3f910a203ec3ca4c598aee15e462c92531a2d31d601f8be184ba48025e6c5770af231849298d1c96232f345f08b1097e7015c4434beb8aee145a5f0c4dd1aa51fae02383dd8b8a465a13bc27707ba1fac5884bcda81a354a5c3c5f70c492dbe3c1926c9623)))) (q (q (ReplayFast.packedGroup 6 0x520e1768a90a8970bc417689b49f07030c1644db990c6222432642c7858e3e0ca258db8a8fb0ddc1ba8a46a8c30dfc5024db98c8e51f4a3f8f6928c209a40318db8a9031a543e85461a8fe3da454682411e4a4eb4a309470a8ff0dd450d547d8c8e1d5c3af87650e721b9458d8b1928fa0f9c3898f76a8fb1a1c1bb90b2a8f70b9c55c4f83858e3e0c1f38f74a8f30b0c3204aed878a0edc576547786ea2872a3ac0c31fff07dc0784e559ffe323472a54618ebe4e2ca3054738b2616442c7875f28b20d2c184801702da08c416183b0a8e30edc574546f85be2942a36c68b0d122c72a35c1c3039e03a2a34c1050611519e0fb81a4a8cb04d4962546395220ef454081690e1551861e18a60a8bf015c2114db98fa21d7c3ab8db90e79517634a8738a7df18fc77e4db9a5021a542b38db89f3310b47cc53d38e222c6a152d3d3054a0a8c70c53d39c1a0a9c7c153ad8b22163c9d64db995fa2c645308b130efe36e291bcf91085e3632800c007014521f60fb80e88e172a441e58a48858f0b1c7bd870b0e1f0a947d3470b86c61d7c3ab870b0e1e3e9c323887d0e721cf494086950ace2bf458c826314c22c4c3bf80631b734b9c50d487d9f4e191c7bd87d1878a2c6a387c25d01da36247d38e1301ae191c4e9470b9ef608cc1b185ad0c4e02646dc90011f4e191c49a893116361c2c38987170e1e30947948fa30b9e11547ce85eb18a621ec43e87d10f26179c355886f112a1b32800c25d1f4e36243238b1b0e263ea42e3842f1f110b1e1639001246e0a941518e74a46f395c15390f2a0034fbc2c8858f246e40049d6c2c3045a005414152378b221d7c3ab93d304ae3deca2e9459246e1ce42e384651f4e3d7c9108647275a3ceaa2ec75f0ed61d5c1a588a71b1151663af83ad075e0b0ca2bc093050548de2c8923728ae3deca2c945b85860a02a2cd4590c8e2c6c1de8ae8a8b3429480f838f05da2ba2a2bca8d15222a0432383bd21e50b1e04c8db9058e4fbca2acfa728970a947bd53efa75e4f4e9e98a8ca75f09047944db98ebe1d5c39c873d25021a5429d85670ab63e9c7bd8647054a29845878afd16322c4c0b0877f02322292163c5910b1e0b1c116864125420164030847d077f11446aa42c78b1e1d7c3b5875705860b1c1df83ad07624e2c1a58c030386022c453800b01e202d21dfc2c320020efc12b8db9007a36226dcc2c320020efc12b8db91ef64ebc9e9c6471f4d4ebe53093af163536e691b82c3200202c46dc8f7aa46f164c2c7834b1806005c1864db9a46e367c6f18db90c8e4eb61c78ae8877f3e341df5001a0020a94145901ea00343cc1479000877f29245468a911502191c1df90f29f1b02c47c652f383de4bca982c75f2711482e103930485d30ba490540e383d6038a955c1f125550c062d383008d1b16dc3464cf38eea33ca9d1c24b27dd38fe71f93a2a5f307a49d652338ef248ca964c1eb25f122a638288a8a55b07c49564d138a9a4b22453d3d3114d0b4ea2582d29a1f344c68748d983d2236263dc54118f52d860198b608ddb0f843765453806a101a961c56325854a062b092808afb15b42be534b85364d2a6ecc1431bb132be3628cae9987171c66144a78992129a96fc1e725bd47160f491c4a42b0fd490a40f383fe03ca8adc78722b548d62699234a3bf03148ef518d8aea4632803c29d0512401aa28c1c3039e03baa27c5cd0b9e3f5aa26c29d05124002a25c2db05ae2402a21c2d505b22402169c8b505a622daa0ec207040a50561eb93ab87be4e760b483b2a737370412382551b154d2e04185ed04e922b6046805100aa22b499cd2bf04fd04a68d08128a65700fc09353218d8a4d2a94fc559253d4c263588346a5c3023404482cca56349a49a98472a53f1244918526d8cb61174076523182d614d28e4c1d703b207140e691f7237f010403a517586520cb46c751058eca1d7c33f9244a157017c210509b839a07140d344a1802e05042504f958bf2112a78dc5630aba12a277ec5d308453b1e02d81de9bb3087c1af425984a609649d54dd39ba63b2c18b8e969ba70cbc18c8f609ba307dc06081de9ae712ec2608f1a9aab35546b98d13085a44326b9cd0f1ba535566aa8d0f1ba1355668991048fdb17b43f64d5388523e526a0d1290852453a69ac5cf042934a6694831d066a429a694cf0b063e3b22691cd23063e0c7477e4d239d8e0cd484d4d199a3242ac19a8ecc9a330c7c18e8f1e9a2710bc21591249a1f37842148dd89a1300a411c823516e5340e33b830a99ef15e406281de99db07b40a84ce184060ffc2ed91f2995f4e6c0a384c70a1123662a0926891af235c46c85aa8aa7154c656c855107d32a60fa81ed1489326e2a48f1281c318a405d881310221ecc41c88892562038264bc6370b5532560f4878726413236046828499131d5c3af8736990b1e243714c818aea4ce2075c1f701d531ee0b08c7a98fb07a40c24c7b83d2061a63cc1e725c131de17382f113a131661b7836d148931463bf9396989315940d34c338efe07bc984906897d70cd41908c0a8e1b1c346994be98ce212aa5e6c05500e92e86339869e8e1b1c3467b84db28192e0e1cd835c96db1f442f48be88f9f1dfc8cf479f8f3e302c1978ca48f3f0c7418c8c148f2b147465783f68e1b10a43ca85770af21c323cacc330f3e) (ReplayFast.packedGroup 6 0x4afc0b28225004d06ce1508e2f053e4eb470f4157822e1b4c44e87bf02a7055c0d981529cdb10a47364dfd9bfa191c6ff53ef83720612856c3971511409e9408a849e433c8419a831d204e537c8564f219e423ab418f8c8d07363b3a8fac54b238a47d40c54c0f981e512c54682eb13a5344e55d8a4f1a262ab2904c42301960b227abd4eb00c24fba5c1c5910b1e1d9402a82c328b62e0c1184ef58b22163c90494a4866f146428b84c30a1508f611e83371dea1644a5082609c070a3c79942c782da1a9a11ecef5066e0b1c70293ad2a16380c11e8c0f2236030c07782e711162a6a456cf5706423a2a163c2c7066e3bd4a3d803d0b2a1644607911b01ce534445694d91f064d6464693551536543e12a823d1e5922b601e876d0ed63dd41478f33115a01e2a86c7812575542e9d28f74aa1354241bc8369145d54265a48367148d541e7d4832d1d2551ee77a826928f53c261738f08aa0b0b9c16a83771671540e8648647218d53ce02e822e95370d9454d547b858e0cdc77a8f6f181e51ec54e8c0f2236030c07894d9111548de91b8fb6a8f71d5c3b286e50d2a177c1ef4e1985c651ea702ce051c315296a5280eea6af29042088a36a57707b495d4ef5866e3bd4a784fb18a76528a7aec04f1a693bd61638fb126ae03940738ef500e2097419b85911eba31046f54f5d8b2a1db43b593591f06077c046918f1eba3e827cdc69529193d7628b85110dbe10242e44e919f363a441908f5ca9bb022ca6e53579f623bd41639357066d11e623c8460a6af09749ab4f99a37200f4a6e8f98a6af534478494f126b23e668dc876d0ed600f443393569e5f014c2854e0f854e383a701cf2f054e380a607c2e7181d3bd6a7982c71f620cdc88d80c306c60ed47cc911b0186534407781e105c63bd27ccc0e7007a48047cc54f380f63ec2a78cfa7054e384aa6bc55b0e6d446e17394f09f633ec419b82c72236535a8acc42d1c21446e2c880ed29e6446c8ac54f38b22098c076858f0ebe446c3208c41018a03c40e181f72a061724a77806104620d2ca7955038dbe0f548b883b2aa0305d41d954d7a9a23ec419b82c729ae53c617182d5152d53ae030822c9af735ec1208d8aa9af53647c180c30b221d9407680f1191a0714a6b54d98b225282a66c05d29b145666208f409f63456419b4f419f620a3c79e4e199e820a3470c54c5818e5312702c2a7051e3812a57ccb71b1d52867d38deb054e0b0c6208e12a79b1e040f693cc9bd737ac7d35159a9a23c24607911b8c7e098c10d82c31dfa36366c68deb851e3cea5a1c13502662d0a6f4cdeb22b210bc88d4cd98d0e33642c04ddb8d6233ca6eacde91bb637529acc1cf299a0b2227fc05f09fe10921cec39d06154d569aa81d526b14d563b6876b0eca077c9aa8360a90b29ec5a88d1316bd4ea639b81a307a9473616a8b32a33f29a45988787233d24d60f789349e130b9416a89da926b1ac4099877f12693bd6a4f8ab49ae7108c6aa4c0f85ca0b8c4df49358b022184498c7bd0ff6225c984815106421b32384c647221d1b268a186472289199677a8d731e3d183678486471e0d177e0fb80b129090cde16394d129d60ed4a8094a129e22c64031826100aa286c1068781126224d41da85ad0b1e189c3b281ed06fe0fb47ba8c0f1ee6203c40585df0f7a1fdc3fd91fb02aa4ea40de8ac904620afca5785ed066e3ddc364886f0e1219948e6860ca9e31d5c3b286e528fe53c2a50d4a115190cde17a83b50d020cdaa50c3b514360deca5054f1a9e2286aa80c269151a286c1bd806b1b0553fe3ba86870d9953f60f681550f7a203c8ad8b129e573ebc1208f2aa9f71b7c2e454f980aa014c1b054f78efe53d60f78580a823002ca0854f387660f52a78c6810d2a1a6458d8afd271e045c40787f7067553be076845108f953b60578026a9d7534416383b506c653a650d94a183da5282a73cfa9062a3d7aa72c37706ca2b72a71ca310432533c1bc92cca9c30dd4a5d54df87363232a6ec1930169536e09992c48fc31f8410a4f9980f21db43b5801523ee3e647c154d986a208baa6bc39b06c20e0a93fd27f150953562568124a9a353447d354d38dbe0e2a7ccc3a1257d36367db8f991b1953463238fa4a99f0b7c50553cda74e4f341f652cd85be2b2a44dd2cd0b012096412889aa99b0e8404992bea99707b4a4f54c985da27eaa61c2ed14fd46c60f683ed293e203ca6191b0a98f07d492154c5811a0b22a61c13315b153060fb8a5ea97f044ca1954bd882213e2a5dc2f1134d52e603381ed293e2742a5bc11702a152d62c0811724c552ce16f82ed14f94ea61068219275152c62f28a8ca95f0d740968154a95b07d4a4f54ab86f2286aa54c2f113955216a4294a783aa03a2a52c0c50c814426216842f2211528e93391eb22b55286589949f8f0e4ae48ad549d85da2a3aa4dc2f113a9524686486cb22a129763af8757291e086416194910e6e068c05a83d5003a022c52e549185861d7c3b587570eca0f5c1ef81690336524445854999cea035c6f1549796021a1c57f5495803a02d2a49c5610e6d5246a3483b2a91f0b7c17889c2a91b02c41ef548b85e2275a163c2c71f49490e9218580a91308641af5487822e2962a42c5910b1e1db4a3580e919ee030c32040a58dbe1462050c6b10da1000605280010141)) (q (ReplayFast.packedGroup 6 0x5264627945f0fa61f5489387df0f2617342148f5d0bce443c7ee85c717c252420abc4d9177904de2c8858f0c82517c15891252696407416188af1fb503ce3be861480970b9c025858f067a523c31f945f046616b407980f902ae2d843e987df0c8e523c31f89c9056208cc89281371fb5055e3238e7281f301045e640f38096191c2c7833d291e18fca2f89c9056208cc2d680f90fa61f6c3ef881f01e609cc019826106c6172434086470c92523c15880630466104c09b8fd511223f84a7d94bb02ae526a209c3630b921a0432386490826526c21888250da5104ea7d912c84e7387409b8e6a81e716b4119864701f21f4c12e80f281f3082c5b0803b1cc503ce32380f9291e0ac443a934b01e503e6a4782c329c23fea079c64729c2393a025c58f067a523c31f945f00c616b407984050b8e010407c8409009508565cf87d28097523c31f89c90466012c3ef87d3041600dc0198dfd02bf4cac09dc01700e9012e12e948f056208cc09d94a904ba523c1588233297601d408b804b002e34d40938ea281f31d5c31387650dca526c3be85e10c9a10cc404888c81e7163c19e948f0c7e517c4e482b1046616b473a803304161f4c07987df04c203e409dd1311fc604de20a8413042903e62f0949b29f64464214912e81e7523c31f89c9056208cc313805504320b0c77e88050fda00cc10580f901e61f4a07cd025202610a480c40f390ea00cc10587db0f4e15cc0fd80f3010609cc621818b04ea057c0f280bb0b1603e409b813b0f211fb67408e6d1cc90cf63f68e2f067a3c223f6c5ad291e409c3238263041a0b0c1198de11ce6407401787ed16c1272617889c8a04f08cc73a839d2932062a1dfc63f056208cc1318de10586086c017901d1dfa082c3e9887501e60efc89a4f998586407a6f6cded223a10ac8984e1f9bc6453421691269b2b1d7c3ab8cb787a61cf2108c15b047a084414e82a1196e0a24150839d1e1132de7cc90f2873b407c19ec2c304c508461ce821113a60b74564863f15e6274c05d81f100c6026465b4211873a056c11e948f04220cf265dc1f30b02464c06e48af8ba232ea19ec03d0b261d7c3b28f9900ea46e400b8051043637649b592bf02d20c241d7421184ba523c158803d0466164c2d6876d0ebe1dac7cc80752372012c00b805100a64dac95f88af02d20ebc306803704161f4c3ef8309067a0e04108949b0bc23f6a1cec39d13a60b7456489d3013235e631f8af3143602ec0f88067196f03743d8886327662c4a63dc11715f90e760ad8269073a056a63cc1a31911297610c8384900b0bc44e2439d86c6523c31f85930ebe1d5c13194bb04363bf46aa85c7008a297439c947315da52e46e441b38ff20d220d8c1090739056e0ad823d036208d40d9823d0362092412382ed1626286c3c38471a9960cbc97941b1847a0d140d882a1100a11c2551c1070951201654583b5100911c6607815b068a030c11e81b105422a34238806315161e0c55183e718f231ec1e18a4898f70f9c0318a8b0f0653243b6876b258a4bcc096811103be06b42b3946298f31d7c3ab81f713f6292438592e7204d2a8e1a2823d03620a84545880593f61e961ba94ca88e32a2c0fa878301d207dc4fd858110d2205452481f50f060dd420bc3c307d90d1688d94b3151906c60ad823d0362089614f8e74836306c4607815b047a2a3411283b5018603bc4fd8a8b203e532c9d6836306da222ca614225951a089452483c31c3e440a112ca8d01a616b40bb80011cb60f141db9483244e2a020d8cc0f02b6034c11e85ad051239d40c5c03303165082000c0330002062e3d2820a82b7056c11e8209047a303c0ad911b08e2062c1738289053a293c0d88ab50f0e030c2ca876d0ed602a4057822526b24afc9aa81df025a281454d929d2575089605780a9013216543b6875f0ed61d5c07888a700aa04fc01381df190205b45598805154506c650281c5156a446c0c580c305120a8414e8765015206c47c192bf07360d8454d94ca83634eb480f418b85420a74879415d996e35e418e8dba82b708f40ad824b048e303c1768b1305b207d43c38ac902ba0d141da818b22b62984409841710ca499a0aec249046a091c58d815d076a456c4098865016206c20c5c0c30b2a163c3b6876b03ee029c056819307a6077c112818a88e302c460744178ebe1d5c29d85490e6e1a6c57e43458ebe1d5c39c873d0d021a5429d93c1163106c68e28a6082bb0b64564878703ea2c6c04c85950ebe02c453083cb0a960fb440788130ff61f1463c92f915d206e40ac83af076202bc17a93ad068a365456d80e726a9056e607823d151a1e1404c8a8b03ea056c0ae8a4924fe512c42f88690f8620540d883b503120ca48ad41b18ebe1d5c39c869b07862a1408c818882bb52cc06185950b1e1db43b581f7014e02b4112815d03260f4c0ef818ba9e64afa0aed4c30ebe1d5c39c869506ca527449a94c882b752cc31f8a83151607d43c28903013207ec2ca85ad0ebe189c54880b114921c2c2a591c523ea217442f803710661f0c1058c7b25f21f4c54481bb02b2056c0ae92b108e21e4421a804b082e14e4543849f015253b20c4c1890362062a93fc75f0eae14ec2a4927ea89749a4a2585490d362a12a25d269238a14ec6448a909c3f191c87942258eda1dac09f938d03be) (q (ReplayFast.packedGroup 6 0x3bc2b28db90a2111c62c7863f28be0d8c2e285c30c0a189c0fa949f08e21fb419888359a8244423f6cd531f111c2e3c28063299e162c41a91b125e60ccc7d4464d809618141ce80630f0a17142c786270eca193431f945f0e1628746548b1515ea11c472d885d10661fb496281bd026604d42398add161210a410c90b51a6b34d47c147ed86c61fb2385c39d0c4e012c30280630f0a1c2c77a8a1906fe184a385c6270c0a1934061806f0eda1c2ca608a5f0bc203bc8a18db90a2d1c2e3138ef48c9b162c77a92cc8bbf04d473e439d8e160e743268c0f0096375417185de95371d5c3b2836328c21b9470c45df956a030c2e2858f0bbe293c1e3876501e2355450281c51eae532c1b1835f15353756385864d181e012c2e187570eca3c8437283631ba93c86385864d151a303c7908b18914b06e44524f2186fa37565898dd5009536267908257049636227c3c1cd06c13d7609993088e170b9c32682ed151607d4607804b0b8618143ab86270eca177c77a949d0dca0d8c385949e9e433e941248de08e17188c3854ef58bc207d42384ea3968a3a461e094ac9d031dfc7364e7d88221abc27c4a6d945e2d1453683c7299539b60f7927c9cb71e0c2c04e559a323a6a691cd231d2106ce0d987ba9c5b098c10c8e27870a09a26eac5df295a29841e58623163536e62cb859526012b3e1db8ace9b330f0c5294b83a95a2b62326c04b0c9a0e72513d1071ba903ce2f080f28c9b1714131821b0c7e3bf46aa439d868a0e7429ccf09291e11d620989d2868b0d1488d94b305b22b2220ac42f085a3e1a1cec58f0b221904131839d0c9a03143af80ed1f4210540788099265a11d40e181f709f614e417391cd05aa0f048cf47af9b123e242178fa48c9b03b41ce85910b1e1904025875f18820a7c144829d04c609a406285c50b22163c20a80f100c2070c0fb823106960ecc1ea8e55200e10bc6cc439d873a03b21dfca0b05be286a1cec5911882098c134858f0c820e743268b12873b0d8c062875f01e2070c0fb82df077d08f617382d5144d08969ac81de842352b4521415b8076101a025c2250b2e08f40ad804b04220a84144829f0f5e0e7473a825d1f0601c403780c30b2e16542c8876d0ebe1dac073808d191a479c353816d03be4d5408283af070a3e6c79042258422165c11e82a1051208942c88db88f5f165c11e821105120a840ad87af1f3209823d7c7570b2e012c11e8211053e0a24150829d02b6163c3b2826900de098411887af1cb638bc73e8b83028e145c28886990dc91ebe2c880e70f5e31048114e1fa34205226dccc41203d2e7e057813e874b0e940ef48098bc211c63c18db90b0108462cb815b0ebe1d5c10880631012286c5cf836303da11c41c08adb0266387c0aa87bd101e4f4458d8739076a53f270fc69529022c6c70ec77b257537f63c392c488e320242384d7983ee02c477a461383da044c1e1861302a52e7e4048b9f08e311c458c47af81ca01c403785970b2a16442c7876d0ed61d943d78640973f20243ab82111436018c3b286e50d321a5457e8b1b28fe045c9c7927502a511c640485970422286c031823d08e22c4a3d7c2310f5e1a9c09f835d111b04240ef47af818a1eba238c78106fe11c2404c2110b2e056c404804b047a0d8c031888d07022e7c50c94ad0ebe1d5c1da83c528ba287a5cfc785173e2b6409992bb0ebe1d5c1da83c528ba2c5a5cfc78508e120d63c282df106922362c78765111a18fca2f825d111a3e0c3c28363173e287450c85e103ea490c35886af141a34d450a4b9f8f0a0d8c03181ed173e2c542f091af160a34d456c86b1026646b26b1d1ab02a934d612e85970b2a2fc40a38361021a46ec13c86a6973f1e141b18470911b1e1416f8363106b018ca678471158d20963c192c49013540c2cb815b04c2202410c837506ca2832404c375299d1fb6a7182608f5f022c0478cf709fe11f22e6c787257508462e682110b2e056c58982630c9b0d8ca5683b528e651c2324c3c32959185652e82628c1f146424885168b9b165c134815a8423165c025815b047a03b410882688b5b0dfc505458b85be2b1a279c4f30a2d10ce285817502da12a21dfc3bf158d08461b182df0421105606294ef1aa908462c8858f0ebe08443208c41158e031407881c303ee0efe52881f5293e0ed41dd83b1157d084613185ad0c7e086c77e8e1f0c8e0efa09bc15523561b32025c23d02b6084409b863f1e12012c4e9863f08270b745644137847a084409b833d85420892139c14706bd084e6b18e27085a38b209bc23d02b60844139804b13a62bcc05d85910b1e190415882330b5a104ca2f833d04c20d8c20a8b610fa61f5c3ea88750fbe21fc3c981370b5a274ca2786270eca286c109842908223d747e98b071fb2171c8e48fdf0a1613143078afc842702ec7eb821308e51056130836300c6399c739842903e2397c06e85c70f5e286c73b83350f7a054a19ec58f28be164432082b1046616b4161821904ba2b6c20a8b610fa61f5443a87df0f264d2c09b8ff7067a405220ac7570eca399c7398e4b0852397c2e386e51cee1b2c58c44138562056c119823d0b5a098c1618d7916c2035c3e98d9f10ea4d2a139c04b13a616442c78641056208cc1394213842620d43de92c8867b0dbc2e685e684e716b42c7914d1cea) (ReplayFast.packedGroup 6 0x2a340f68785181e030c1b68133258a50cc0318115149207dc7c680e898670dd4a5a4a89826a30cc9cb84b92865148e1618360893b1d940a38bf1090a19f424e83611512516429e8a810dea058c2914f979f2e10ac7c7534b97e2100c249921aa6031784a584f2b840a080c7c146d38da63caa97ccd79142604644f746d384961b4a7f0c4f72682121417a867e8da708d47f046cf8da61d1436748b9917222dc2d552b19202241490d4253a736094c6e04a9385aa2a4a94dc2d915854a3e8938a8aa047275416e8aca9fc73f8c4e84deba04637aa93fc61f0cb549d606881dea4671a24a4b51f590c2217c44b88850d9a474e3a5921ea39b0f4c39c51c9a71a46c60488282a35b0b64a518a8a95eb2bd43f6828920392a668d682d505c62a628d6cacd05b22a428d5d143221610a4891519f8226298c49a8a52a0470a848cf4f41a0463d0241dc0bd027a20ea549c2e31525467e80f82891f4d2a5616a82e3152945361e4837f240544c644b8885146d289616a8a24a25f0dfca654a378d0e28da41dc4110d6620ea809c51720261462811c2890542408a896c3c52945449e16c8ac69b2f092c11a8d96a24b1de49625119a18e42f421490b4a20f2864881c3c52959409e262850a9fb70f2c52f4f2d9e5a3f6a80ac11118820692790c9fb05b2282a025cf210cb6012a809c49117e13f6e7d282351fb53cb612593ae9c5f095c11f82491e5938167178e04a01f0ed440783ec99e707bc67986850e9648ca4ecc2d513b126a616a89a8831304540c450078abe4a6a7fdc2dd15993fde16e8a0a9fc70b745634fdda84a1b327ebc39b05013f563bf85809fa7498c92649c39fa63f5417182d913853f567e989b505aa26da7e9c2eb05ca50c27cdd01d085e403a79bc14706c13cce08983cf238a152c430885f0f7a1f0c0a781b918f93c8630f804a9de3453c1258fa89d472cfc691842d02b93956a6292be9c47044c7114e018d12045c7004e23822e29e2700ce9f053e38026bcc113290d346656d810b163132a609987bd112e055412b80a098f7018c1314b5b843209825a4c77f1571084612b824904212cfe68c82119caa08447dc4a9b9a523ea474983211ebd290658a8b090f0651920aec15d295d28de38c874b0d9928ce5198e0b0512388a519c29f051a3cca238c05708f9084619083351ec5012e108804b08e228cc1718a049467012c2388a1a90972c4c57e878725ce29841cec1f7251d012e10883450c7e11c41ce804b0b86163ca2f884b05c62a6c7788ab49097018c546871586f607b45898787299637f4979812d037204cc09a8adb160e2fc499087150a1a31ea38ac4851626160442e884f10c2225c1da875f0eae1d9458c8519066e179436984910e76490c5878b1b0e961c5429142119af211c402585c30eae1d944258a330dca0d8c1e08210907720ec2394a3380960e742388d79109628cc4d7c2e5135d28ce2c7823d0c7e517c3138a37148e290c3c081f50b02218442e8849106628cc9ab8a4108e61abc0de94bc946707d43c0858110c2225c061807100de17142cb85950eda1d946548a2f06de0284a5683b9078e0a741458a3313ee3cdc13c81f723f9212e6bc8471073a012c42585c30eca1d5c372838100c60d8c751813306c607b40aa87bd101e0f041b181ed22b6480c3118b5e909735e4238839d009617142c7884b1e1218fca3e945f05ca279ca65829d0fd929b61bf836d1691212e425863f1af211c41ce806300961d945368b3f1e422d745ad8787026a51f49624f218eca012c1ce84711af2212c31f8a6d167e018c7904f99853a0a8c70a4f2186fe07b477d8f15969a39f45ac4efb86fe3bc61e094ca967f163ca2f807100c6165c2ca8ca90a1204b48c78b3f16ba2d241b68dfc967f018c3c0837f2576430c14e82a304ba531470a4a6d8b1e18fca2f80c300c6170c3b285190a2e32a45368b5d16920db40998dfc94db29b41bf875f0eae2d14099950d076a0f241e38b5f1aa629ea536c76b06fe532c6fe810b077204b45368b3f03ee4e32425c39d1af20b54238806316720dfc8e6884b165a04d46fe484b86fe1e042c8858f0c82031403782d500c61db4425861314d11fb63f68fa49b7307dc67b4d7988e20e7402585c30b1e35e44e982dd159218fca2f8a1b0c7e2bcc0318db89cfb04d42ef91d302a936e605d87570c4e1d9458993b310c221743de883308e610445838db90dca0e041b192c915b536e65898b19021636e456d8519264135e62e187570eca39f458c86e506c635e45894e7d94362c4c1bf8d798c4635e458d8a611bab152c1e594a29b730dfc3c081ed0ebe1d5c2c094cb10d20ed440a938f0c262c6c5308d538aca1cea238c2e708e20bb43c2839d00c6012c2e187570eca354c37286e329920d8c54592c525e604d454381170a1a2a126a9c2e708e20bb402586050c4e527477a8a8a909707dc6dc80ee906f3c24a4741b58266104435984f91096213441b87c124ee06d40aa4d359de23bec2148f1488e30b9c2384ca9843234d41304af58fda0a24385d0150852403a238c39d00c6012c2e1860508e21d5c31387650f0a31dc77a949b0dca0e041b1880529b652ea326c81527a111c602585c3073a018c3c2806f0eda1d7c3ab87650c9a1b941c086e306c61c2c0618471143246c41e28613076a2c5ca608a5f0e76))))) (q (q (q (ReplayFast.packedGroup 6 0x18d450d863516261e1c57e8747160e030c499893724361d5c3b2813512462b6c1b6926314c207dc425492384320e041ad86730a221b9a3a3c63515fa030c3b2886b14362b6c099836d14362c4c3c3926314c24b140318ffe89ef18d405084f7143618d458c8afd160e2c4c09a86af03de0ddc49744f78c6a028450d86350142127411982b108e6034c17987f30fbe012c31c863d0c7e1d945898b19056207bc3bf804d872a2b6c93e810b06e21ac4026924288e718d4050804b09ee286c31a8b130c6a274c0f58933126e486c31f8af30c7a189c4918c77160e04d405d84110e8e11cc27c88330e8a4c1a63bc76515d5248e31a89d303d62c644918b0718a304d47ea8861112e1ef41bb912f02a20ccc62849238c7e18d457989d30176189c0f58b191faa21744198473081e24cc9a58922925f1e0438944f78c6a028450d892f014218d431f8af30c7a13dc5838411083e448a497c0a10c6a286c28884f78096127405084f70c6a274c589876510d624bc56d4af18a920454926814fa4c2053a497c1330f0e4ca227bc63516262bf449989372436146450d863513a62c640f9877f0b02218444b876509ee2c1ca558a8889ef274c27b892380ce34620ddc14703762fc2423caeb233e16aa411c3750f8307b44234713822e1a247ee44f78432051c8da81bb8cfa0d82050c49d009606ec63b8a1901421e1431e8639124218fc578876509ee2c1420f813508221c4c03187c115b20db40da47c184320e041ad867306ea3db495d8331217d1c4e09a81ed0c7e2bc4a2c8ad906da1acca5e884d0ffe20543e0934107da0c6467644f78f0a24bc496863d0c7e1d944358aeb09422b64099836d09ee018c03886a725760ed4093861314be530477a44f795f607b40618fff14be045427b40a194322c542f0863d0f0a18fc31c876503da0dfc050839528ba2c1403191ae81430dfc0f6878515b204cc050889d112a227c3df87f9102a33b4984831907d906ee0dd8f2b093a18e431e863f00961d94389882303ea396c43088491246354c03888cd14224ac49598a1515d61284353812706ca2e0ca5689ef076a07dc77ac0a702ce06926a9c92301863ffc4f78b8386ca1922491c6390c7a1d5c3b292b1141a08641c0871506b5208e38981bb1e56030c3c1849d0c7218f431f804b0eca07bc72d88610f7a2124411813312460db49628ced00c63ffc5c18d7927361a447f04b838c7e030c7ff863d0eca35e4575c50d2781272609981ef06ce52fa491c133123e16ac959840307fe249c281836d0a1a4b14676892300c604547ff88ea904707bc72d8869102a3cac06187831046486c4458a4113923ffa520c3751b3252b24e4c06306ea52b4a1892f29117030c31c876504320e047c1835f11160d6c09682ff191a03a403183752589208e20183ff12322fc410c8381124e04d41ba825f00c62092389c783093a18e431e863f00961d940fa8e5b10c2208c44b87131392028450e49c9941a51741ca8a11143a018c50a85e124e51c4e0fa8e5b10c2225c0dd87830e2631744e494ad026650cc57580a18bc20282389c04b0c7e18f431c849d0eca51741ca80630e260dd4520471383ea396c43088970f061d7c3ab86270bc23bd41bf912f235e1b3c30283b50d021c4c39c8b0a939307d472d8861112e1d7c3ab862718ba2b745c185e11dea0ed436786050d021c4ca25480588060ffc4938bf112310e5610c945d028e517c1b0935717e106eea5d863f05e207d472d87650c7a12740258639284a21744008833264e06ec4028869102a1e0c1b68133299650cc1da82f10ebe1d5c9e881170786522ca548d53136506ee4e48219070221ac1ad932f083e273417a867305fe09ac20892772252271c85e81bb064e0e52993c1f51cb6218444b8783093a18e431e804b0eca526c2f091430142201410c94bb0a2e0dfc0a3932706c121ae10c838104e5211e08984f7878621aa1a3c6b302661d7c3b287bb0f7a1fe4423880f068e13dc9c782f5090a2c5c347867ea8bb0864131545984320e04133544b8e722b7aa18c3b5022236645678117271e07dc0b481a915a6159456f542585e222e29e0c493275f141c28181450845354e3478d52a33f100c1ff850298bb0dfc62e4aeb82220ed41e283b7233e045c58e8aeb03ee05a40d4856515fd4e6e3248a5aa6af081c201867d0b554c9e17888b9295a0bfc1db89c69cdb39b4993810aa563232c46685aa9f1b24e449d85aa923f247448f85aa924324b449785aa8423248449185aa82bb08440ae47158ce61b92050c36f0141127631a804b181e3cac24e893714361c5490d484f807a01e238ac635151a0dec035876516261e1c962812d026604d456d8b072736142c3388714893b0bb4a64863500961d7c3ab876515164ac49ab8a8f093a1a44372836329960ed41e183c51492354c548449d8c6a532454581ed1cb62174427878500964ac46078a851f1a530c24e8a87026a30ca24ec639028e4e6c5f8849d0cfa0ed48de93ad86c6527a9cdc6390c7a18fc3b28f5708463e0c1b0801505fe0a129abc1ed1cb6218444b875f0eae189c980837f101244bc36786050e264d5a7f0c6b3027a1d7c3b288490ff63f829abc3b50d021ce45484ca983de3f546548860a53b0c847b0526383de0454931924090974a744255355a19e092c7b84f8d8c6a) (ReplayFast.packedGroup 6 0x284c2be9375143d15f60fa85470afa21a440a837727a1125e1bb8dd482cf0f3c025875f0eae059c58c893912762c54922849714c628dc58185650d261cec1da87a496072c7452ac3c50f4928de58a8aff26ea1e1c0f78b1d0c93151c6289268892f24e449d9245092e2c749598b1515fe12763c383750939125e58a83751ba9059e1e78649092e4dd458941658162159c9de816702ca1a9ca3548eb8aca07dc0588621217e11aca2884e7034d125e2098649092e0ddc9ba83cf11d524fe3398e9891d7489c57483b729951f062b386211911125e3bf81ef0c920f3c025875f0eae0ddc24b8689127e28dc1da8d9902661f04349873b0a7649a443087bd0ff6054418c93088f8323ac3e04a378efe012c8ad880f112e42fc34086930d9a1ac448c47c19232491409987c111d124fe3bf81ef0ebe1d5c6bc94cb076a366409986b102a23f743de868110c21cec29d92688d1329849d68ada892f0ddc3bf8649079e013402588370d12125c49583b50c5e1d7c993893f11d70f0c47544978ebe1d5ca51853b092e0f549774497a2b6203c42494a30a76125c49f840107fa1884230493f8eda1d7c3b58765248a462c10282071cd9125e3af87650d260bfc33f8485092e124c8348b030a82296a344c04d079e1dfc1bb804b106e18c4317875f024a35e4a6583b512564c9c10886a30d124b9a495c3c3076e295241bca6107861f04a5181350a7615042a48b07161e28dc57e4649879e19245898b17271e2034442880f112e0f141bf8781106d19261bb84130c9207dc8d790d3070a24fc025875f26a20f5c57694a30a7614fc4959261040e16a434f9166a6a30f3c9a8862f03ee01343af83c5294614ec29f9373271650744959260a75b04cc3e0526183ee49ca8d7c4130c9207dc86991af127f24f449f9272a35f0f3c20990d30c924d440fb804d00961d7c3b291af15da528c29d853f125649cc0fb820324c146be31781f70ebe05a48d783b5283a528c29d853f26e624ac1d982ff24894e6e1ae835b028608b29a8c1f7126624dc9394649a6961924532534b878a44ba993c2ff25770eb4a2b83aea467375452950d3a57631741c286a12466434a983c17105054aee1e792bb009a012c98350d38a32434a983d30724661a841bb932726530ed4a565327a35e2bb428c90fca60f48cc35081251af24b9e28c8f18a5772c6c57e837f078a33ca959c693217f1d7c3ab90bea2531de4894527d83aa03c293bd4eb17e1246648c8917248949ce058856301da03bca289351034e00fc9db5261840e0d84058924383aa03ba85fc62129253f563af876505fe39b685f83609257100c2008531125528de3af849117e214c42e9844123e1222e49e893f0b5520de51b86050cb5104e1e7804d0096270c7f190231fee20dc20989d3111639b44e24b2586fe4e3c3438b2491170dfc4454413809a408c7fb8fe30826317416e8fd488270ddc02684131fef3fdc4d34837809a3f8c1e7804b106e274c9218384a49b37544eb524386c6222e44589b3248644ba445c77f03de222c9ba89d6a4870ed41db91af138d12761e1849c906f20dc1c24fd583de3f5443087bd25922af241bc363082701347f18837248601341e78413009644bc92683b5235d4936026912f05ba491e1db8abea35f18bc3af816927160ebc102828305fe46ba41bc77f106d490e16e8a50829b018c0a64e6d8efe39b28fac4930a0d46be0109244906f044c9dc44738eea11ca1e7c04d079e533a3a3c1cd025511ce0f4888a879f01342c583cf03de1d1c3af87570eca11cc41b85650d2e216c1da93ad0dc93146434884b902a4e3a239c375106e013427b81170b1607bc3218345079e1e0c2c088610f7a1d1c239876d0ebe1dac3ab876525e60544031812d026604d4628884b070237641ae835f1f56489c07591bb08462fc241bc04d0b1607bc3c1858110d220549c78836879f01342c591af009a51bc3c18643068a1d1c3ab8765079e1a5c4e48c51125f0e0437243cf809a51bc0898783106e152c1e78375125d46be026946f0b1613dc1ba87832482217c3e18549022a07bc23992e724c6018c0dc91a5030544a60f781170a8e50e285fc1cd07653bd624b84410a6134662f086d098a30b7c55e4ac180860482404c5f10c49028609980a08fe70b7c5604747809a162c0f7804d259a31443f983770e8e15940f788091a3232223a3c04d259a20dc343874698a3013496687f318a2162a404c6271011354e2fd8c4098a30134a3781e306ee314468cc6810e8f1df43a34c51809a1df4a3781e306ee222c41b81130c4e325c1da8c50992f1d7c3ab85610e75222e1e7888a98a324bc29d8809191124be0f1926910c2217c3de87c312474fbc0a8488b8a961a1c8fa926890131814404484b85be2b1241bc2df15991fce026858b009a4b3427b81ef0f061604430889706ee1a2438947478b02218444b87138bc21b3a27bc2df158512760f7811324c6152492081b9248d11ce321804d106d0bce31d8c9681431ac4389404d80960ac431f863d0c6a127411980a1126624dc90d847301a60bcc3f987df09ee013463b8b0714362c4c31a81ed0c7e2bcc3c3858110c2212444592b315b5013631a8b130c6a286c31a8b19009a2c1c0f78c50809b07bc31a8b190efe18fc31c863d05621d9402644f7893a0284239804b09ee)) (q (ReplayFast.packedGroup 6 0xa243f492d71641125e1bf8496920b01341bf83c7295923ae050804d11d60b944d448eb809a0b9402680a111d63bec4ec48eb85aa0b944ee48938a923f4a426c7bb2591211e0968360830b1bc42a2816103091fa60ba88928bbf15549dd44759d0a0a3c74e418396662ca43bf8182872b17ec140418383de152423a81152482498c151885f03721f0c0c140a18c6a1fa4050888b1485028648a8f2b0186241444587e90c6a18f431f804d00961d945ae899524360b8c0f6878106fe2ad41ca88470142325c475900e872b0dfc3c081ed169a2d6478a85df00c621347ff881514f60f1c1f640a18c6a2d745a8837f0f0207b431c863d0c7e1d941ca80a11689245644587e90c6a24540264919802a032c95f491585ca279a482c88b0fd218d4026804b16ba2d7c3ba83c905c60dfc0f68ab507da203c475c8490c6a18fc5a68b5d0c7218f43b285df16b20e5415f8b4491730a8414f8dfe912715548f647e98c6a01343f4889305ce291a449c7e90c6a013444582e3140a224c517836f1d211fa631a804d0fd2222c70c889314da3a42449cb5b06c63a42445c2e70099211e33886930a324eba3f4cefb00991c569d28e508d131d7c3ab873908be1cea324c2a105123ab223ad26303720454924434786e207bc3bf82bf0782203c8ad42bf82661ac449842118a7613ba0b3c2050406081c9b2404d82ce0afc23a86310c6618bc02587570eca0844449804d143224840f6869118ee1b9420f8b0506ea0e0409a8ad9068e05540318e6c809b012c0b382bf042218c4319862f009a1d5c31387650c921bac372850d0d221a5c3f492b1123e1a2444581ef0ef21c52324c627009a0afc318863308ea059c108804b06c60e044238c770d221e1c0fa88b9217e1e1c0fa864922062c2a45ccad1157a1c5456a48478c6218cc31787570c4e1d9448f8689123220ec3f4850d108e4ebc371820709a6374ca564893842201340b382bf08ea18c431987570eca3fdc449869118ee1b944e6836307023f8c0f68787146e19267f093a08423012c0b382bf08ea1d5c3b2821111d61bac50c85110c6218cc31788b906ea1922475ca1906c60e04324cafb15b207b408b813302a21ef4407938f26ea2c5a108c04b009a059c15f84750c6218cc31787570eca192448286eb0dca144445c8211256228343478a1f06ca441a108c62f0c6618c448287650eae1bac28888b904220dd447548b98eca37648de81471dfa4d5c28542118eca1d5c37585110dca284c1088673237a0dd445c490586c60e0431788b9120a2834a568b8312720edc4f78a1f141e07dc9b992f6920b0d8c1c0862f117223ae3c381ef0c5e527c2c088610f7a23ac08b8cec91d70ed43af876b025a04cc5678a4103ee47249c548b994262b4c0f78787293e2e0c09983b5076e0f1452c943315c62c040fb92f702d24052324c04d02ce1d5c3b28ff70f8e07bc44988b90dca1a3c2be87790c9122e623a8167009a0e0445c8133146d22e60268363057e44a49ba857c912722e415f447588ea01349474475809a11d479082bf0c6218bc0b3804d00961d5c3b28893120a1a4437248938eca012c0b382bf0c5e18cc31881ef009a189c1b1890515d635e409a889300d637f2449ca7d15061e1c38a4475809a3c8415f86310c5e059c026804b0eae1d9423a8905122a224c1b68b0291270134475889305b207bc53f8787026630ca48ad39b26ae19cc373851124ee09ca23ac475009a23ac1b181ef057e18c4317804d122a3cb49508d88922b24ec49c949f03ee2a641db937325ee2a02449ca7d00d6045c3c392f2906f1cc435247e9924e24949224689922a244c9224475809a270a1e7c5610a210afe02683cf1592059c50d82bf08ea1fa4589883715b60db43c392950d1120de3c3889306ea4a4441b48938f0e07dc1ba88368fd32c4c57980bd0ae607b431387650f0e1c542c08b0710ba143441992b7081e14249908503025a075456d84910f360db45878dfd02c2018c7ff8a608f3301d40208464857f0f3c50d82bf16262b6c1b6813315fa07b43c394b4857f0f3c23a804d068a059c0258b130702286c3ab8765057e1444375471588223f742c042bf870224dc499876d0ebe1dac3ab876504e646f47d582bf0c6e1c542d542bf8eae1db43b5875f0eca0e041398fab041a46f40a387871bb22bf40f6893712662b243138af31dfa190405e8bf10bd216842c0810d10ba12a48fd8833057e4ba43cc88930d4e0e041344799810e146c0fb8a612226484c3f48799087911d61e7804d08e93f769a992b6958b006421149cd939a0b745624e6da4da35526bcca8705b22b125b8c10127ed105e0f3841696072af416c8a7e920b24142d594431225241648a82d9120928de55e82dd138924ee5248a7d0a920f0c8d649398a8e44b2491c59b0b421902209c1130786078c20983ec917318c4317804d009622e449182dd1225248e318862f009a012c45c924505ba2452475d29b15091f1e56182dd139515f67fd89d6892f04540f683cb0a9a480c209c80f10261ef43e28922830b06143e3921e82cf0f3c026804b0ebe189c20981671436282c46588cd143a2864319924503ea28442be849713de23ac3bf856d143e160442e8833256e103c2088a1509264a7c5f88a17141a1bc45b844979196233492284972566287a2beca19143a) (q (ReplayFast.packedGroup 6 0x417a2dcc5c10b7113360cf84cc8f3b18143ce50bf8d7a47d2435c6bb10d53d761b88f5c83771b140dd50bb8c5a4ada803c5fb28b5128635e84a096c316ec5b04fc78df6401a139c6c504e5393e2ed94ea9c930f4c9b84e479c9e39242148e469e5f015c7974f519f8e08dc7a84f578baa3d5a85cc50b0a2d42de11d8fbea0ab174c2d5414f83de053a80fc00f002e01e273ad055203e39d41498fa6a123004400c8078a10b015c77e50819f423f64737901b228616d411d818a9f8b3d3483f823b1f892d3e53c8b510a822d3a834d22108c5419e02a9018a0cb153c40dc85510353c7e8a984b71e3d418e8278f4704763f0280fd055203d08ae2ea822a9b6b1e0c93786509af735ec6da505f8baa51e282ad055052a4a9282ace1305363cea728c9fb06fe2a3a449d181052a460a085ca7f151627ec0858a8e83d307a408a8892911f223c9454e2fa08640d42178da69ad752b45454d679ace10a46b5488f911e39426cbc0872831293629e8a4c9af738bc6cb8d7a9dab16f47dc4d919daa3b8425a8eda849b09346c8502788b61cda2dcc5b90b663eda812c5b50b76170488e50198baa08b280ad1cf0b7e1704831500fa01e130425b90cca01f42ec25c90b69ff33fb414a9080899b010c266925e9b6b403c6da8ff91afd403e807921d1e45403e12882391f8d3fee6da824f1afd3fe6128823b1b213fc683b82951fd53fbe8338db1085a41fa7f4cbf10a2d3f866d690751fbb10bc82b4fd39292222c0788cf700b536ae7e98db51b5610a46d44fd3a0be10b421790549f3742d46de842f218d367e7cd8d9e9e933724878842f21b93c861618920911b081c4464f15855a4a5a59ec67d16793c3e2e0818a8f3b16e43ce433d867a53c262ccf4b055a38e25a3cc59168d3bee7a88fef052a4212779ce0500993b3e7f482951e913ab682b9065085241d262cc2991fe20a447a94b479fce414414a8f46954714644fcd0270a2d27c64f889f8894b041c25249f186fe27c2516cc59168e0dfc516476b8eda1dac5514e859e1e12d47794e7da0ce41fc214905a98fb05842a08c7c9cdb38ec83f8f4d1fda16d40c54e6b8f0a0fc2728c7850ca1386695c91e89bff10ac7354c9b822a326a6f3c1f515cf1e1c95e4a7395ce29cc1dc8a5e95cf0f1c1dd8ae69bc7433c7fc8e4d21723dc42d9818a973f02a45cf418b8526062a6f0cf8b260e3a62537c4d90a3127d60fa81ed03ce27d224ac519092a145a4fcca6f06da27e2403d1c5100e4b5a5a3cc59168d377e2e18ba099b31dfc66c4b3b85e22cea6e9c5570e6d372e1e294ca9b4701d41314d8da372098a6bcce4b01ae36f26b4d1bb17e1358e027821699e704d46b19396997709a41a88262992f474ca7f4c7793c6098a619c32f1e152cee16e8b3a8d97430c8a386cb22852f360fa8580911b22340134a678eda1dac533925b04612d7e134826116b300f45e64b4d82022b025a2c19b03f12cf608684a893630dd41bb89b093db0de44f64b3780b6142a4f1c03d00e926ae4f1837f1355278e4d8836d13c52cd63c094c6965f0b7c46249ed8efe019c96381bd1975277e4ef82df13d92cb6596915f05ba2ce2596d15f13d52cae9968a2496530ddc52249f186de27c2425c38504c11b3e34386cf1096227a446c76d0ed6041444642c782e20b1a591c78507d92c861ae825d06c1226e28c90c28863226c2184b038f020fb2575d0a7062e3ea256acf7b21220c7c87a4ad18ba6109a567d0f30c8e43c2564ce9d06423d9253dcde10c8e378a53bc673061129d6062847c94db0c7c7674a6ba1a2191c8674a6780ba0592521c4950a0d290651890c2946f43e486f842f1b950a1e2fd8286944b377c8a1842d2245279e6ef910b085e450a4eed17104c527662e9841e939b0714a5349478b1e251a4d4d12b22aa10b46f3494da1f2439c2168dca92970edc1e183c514ed25260e2927c928f1644320493b8d3632220c0c1e70786105c9898180926f1d7c3b285a70cfe126c013493187860edc53a41658eda1d7c3b5875702c9022e045808903bd08963b6876b05860b1411249258eda1dac1ca91b12381016e02d8422924317ec141491f9b1a0a241509025203210b46d1491581d2030c1a249058126077a475d1971aa905967d58230814301340b280a1144a23ac1bb8e9091d70b54514488b83864c8a3f4c10302411e960128023255249120c2c42f1ad1060ea268f7b05163cea0b2c04d05aa05920b7c1cf0765059647581850142222c0b78a691292251c59c804d16660d141bf818316764ca40b2418386fe07dc4a48947079233cc9398b2882df060c0c2888b01421e9459d81e31292251c59c88eb009a1d7c2b08b33068a1dfc1bf83c707da528c407854110922cc40b987e90256070c0e7816f0d4e03c23f4c485092241a45964183911602840c28b39009a0dfc0c147a5911602840c28b3916660dfc6ea4185a6ea02840268185167a0f243d28b34892f0714921418591d6061431780a1009a1fa424b894d129629ac1bf81f726e649cc28c94ad0516406a3f4c8eb0c6218cc050876514ce250c591894503da0dfc0fb80b124e603bc076851928be07540318e7d0a122caa24bc04d06fe0f24a564185814224140f1804d166e0dfc1e3914d101e202c3fb8497164e20040258943128a49140f1804d02261a1c0c2833b165e) (ReplayFast.packedGroup 6 0xb3a7d7c255048e3eba989c63315a14c1e06182cea5d7031495b52e99c8232127a9c5f7191939067e2869522410abe97291ce854b0ed4157829d05490abe1578f5305523902960c04d0cb101a603489b500d6269a034c06900ce27ea79bc6c51e6d40c6818831d1d7d305e60b8f92a48f149c59e5097899619c429384a89d870c7c19883351d853b46768831d065e425a768ceeb062e3b4291ac219059d106e319841b090135a66b491bca45b16442d086a4a38312eca2951838a4e48d2328c31319a1037e40988390c5202ec96080bb102620443d9888901be194404c860508cd44c617b9088a0ab1c3490f500f8aee4baa67fc78b19fd3eb6061839c8bbf12442ef430d8cee0c3276ac1470d8a46f41b0821907151b468d081268ca71df44078811112e222432986d096cf00a45b3823f180d387e7d684bf1f6537ce3bd81610a8a2f5a6c8c0bb2795341635f8d0187160d7a67fc635245933e616b80b901bd33be1908f5499bb08ac32f49058b1e166c352452984fe02444824239846e08e46d3424d849a3efa174c78305d24702251c5290945329e8078d9099172cf45f84c6b9c3e077a62fc463235a11aa60bcd9b21320c7477b4bdb8b663b525d7c20523052dfe1bb83c50d0e0ce255fc78d07021baa55ec6bb06b917a69228658813f035c04f402d8b7600b45b042f995b60db450d428f957a322c16f83e107ca0a3c14085a107c609fc00e830d194e2dfc6808c5f175e0a9c9108cef07f217a401481fd0eda1d6c67f86590b9e314c2d78adb15d20be443d4abd87ca322c5bf8d01051e317c5d782a707c62af41f082810b4209fc00e830d194e0bdc55f428f96fe340464583e107c60f946358df3051e2afc55e8bdb269a34125edcc1719ba0f8c1f28abd07c22afc5ed8cf91a0b0bdc6534cf98ec60f843ad83e307ca4f546378cf91a0a0f5c1ea84b90e6e15945614c1787ca0f8455f87630eb60ed41de838f159a329c637873896ff322c1f083e516fe2ffc6358df30516491a5ccc01d001a04825bfccdd182e2e646828b7f07c20f8c9a6942e9be700a41598c6a935b4684995487583da07c44d6483b8c5a20ea3c8d0551be605f471b41ff83fe020c3c847e189de14422c3c42f1a7d16163bd83772406203c898880c8b071a5c64242758cce123210ac083042a16142c187e104e9085610582150fa6161c43a8274842b085410552e7940a044c52751eb9c9e033c6c351c9a38247ac8e452239c9205a491181a900864c6a972c6990d2216aa96bc3e50c7a1dc295fd2450cbd023e01e808e9037206c2a8469d8f1a1e2c34e464d8c9a227a918c66f0ce248c295ec5c7232e00442d552b98c761064240443f8802170c21f52b588f611f43b281d50a15156e0ba92b48a63156c29852b78c664672959c0c509014a96008802302452ec60068bb08cbb1e2c32e529b80824b9294bd19d018a01d2948c03f25c94a3e42b85508fcf01148cb443f8bea16aa043c5730ade021c2f7843e8c1717ac21b87e70c15214e21b885324ed20be345882e969b06745a652698ae615bc93452778ade15b493b4cad8ade15c433384868a9f15bc2b886670962153c65684868a9f15bc2b687110962153a047c08f004d49f604580e713c5492e2b78571096a199c9258890a4ef1c442a7524ba496121a937c089011e467221bc5730ade17ac21b5269810a10e2931c17b202232b42a8516182f61542808c56f0ae203dc244500d8872214e8cd8852887b17ac21e4bcf8b822f3a27cce5b262e13e27e2c68f0d2a0bca7cbc3e30d761dc2762c6352205361e0308d869d1f1ae43724e69a2c208c26cdce8f066a0c7c7624d8ba01a40442168d9a9b0b398473484291cf510566c284151f2d361e2ed84229b0b362c6c284291b0d1b4e3698fc4a4c30e8c9b04e8f9d1e0c847ad525b8c6a35b4920d2410595492633b8306a4870054063822f1ad919d633c86750ee149060638284a43f19bc33687709deb097403d46ff8dfe3bd290ec6fd0765334e08e811f24a133466698cd103bd1d16316820f24510d263a28348a3eb1e1470c51ed8d6e1ad42d551d38f1a495c35a868f0dc919463148650a39f1ae428686e2a3930bc473551c583d64d8a8e0c78327611d363c487368ca71d3432951af86fe47a2704cdef0642382282dc1f728ce1cd40d350438d1e32127a8c1a701320f62284c6b90a11184e1ba8612952f36c483f842f20b526de4db8a9705ba26fa791d0431ea2093c1218f22a35b17d4225518b8bae1dc288ac591089526de17882df136d276699682cf0c7e276278fd3c9004e494402a82ce8ccb3c7c88a86649f9b08d41238fcca307080c168518183e2223a5f4c4f117d213aa1f7c1f107dd03860f8878501c20fba77ccef91e0d457e2cd86a2a2ab19c425149e593ca0bc41728afc93d727ac1728b18a2a70f041db8ae293cb279417389ca9e3f3c7c88f4ac58b3e2b1285bcaed20c541ee2cd805aa0b312f482c505d8b1e16643125043a08642dc7a24ebda0ba41ec25b8ebca29b0f143bd871b271d44ae2f98624a2530bb43148652a247158439f4e1983ea386288ec75f0ea61972889c2bb25d220e43f8470d8e1a34fa881c78d0cbd434e2f582a118a541560bd817f1d653be677684291df12aa61ff9054949b2934558853f155129362a48a4c8c9f178c327505f8bf6)))) (q (q (ReplayFast.packedGroup 6 0x224a3a1cfcd1e45008601085a305064bda298c53100420ff42b380b118bd1496292874311b1305e31083fd0802390259fcc171a4610a459f4e418ac2118270fcec31da1378e1a9822e9b370ffc2018133026a344e4ac8bf1130d341600d83fd00260ffc03a8d54933f34144cc8783133d34163be877f132930c62868c3098b710042018c5a993718a45b74c318d72467a298c40108061bec29844838c7e0ffc20080cf09052fa60e681c5035125f60b5934492a70ffc2018133026a254a3a0c0cf0e81254e4a98bf112f92d561988f6096a74dec1cb4a958b1e166c2f44a479ca24dca4dec2e5137914b63098a6489572c746ea8a62855f0abc32d84ab055e366c1f294270a5a4d443c693050ee114b625582af148e176c2964a4d80ae213a523c4ab28be4d0c8c4912724aa17dc1d29393050a051c523839b07160d72523c4ab28be49549a19189074a0abc6cd93c927262934a2f92550bee4e4c5238284949b17dc14283ff237a0bfc78c4a47a8be4d0c8ff80571dea213ca289305075d1e3e8658fa9064643d2296d24f00f50e9699693431a550abe2558057149a01ec996918909560e948ff8ed5074a0abc36f91ff00ae01e401f8a9a855f0e946c384ab055e111a1d4c3a906623b421d4c3a91d3e0c6c74443a986320ccc7b342afa65a46240a391270a0e47fc6c3805707fe509c10191eb1eae213c80f85db24aa09ec1f2945101de46740fb838b25d20f7c1d787530a5a0abc25443a59b0e015c255820323d64cb47ab918924aa449c4278079007e407c0a385db074a0f948de8a4719ee07dc8ce86010752141c8dd935707361e3c8618e511f3243b23c7c6e90d32425c99386c919350ea67ab91eb1b0e4cb48c4814709560f945238cf7233a07dc0f091bd00ae0ffca139255224e01e4020803f203e176c1d2806309f60ea422383e505fe0e9c91c87710f1e143436d85c908a6344c17389fb151629247998a90875346f410183a90a322a5417f83a724722fa43b84a95a8262a4e2b084ee948f015c42794508ccb4d0c77e82ce874b12ac1f2942707fe2a4c1018d870bb6462489383a50cca4ba41c58a948ccb1994549932d2312051c89383a50a0e361c03d8057109e01e4020901f095649547ab85db23d603bc0fb919d252611ac84b85690b9242fc91c46659526361c7ab91eb14f20bb41ff84ab1526080c8f585db265a46240a39127074a141c332805700f2010401f8063081e13c45aa8e1f147a2d445a9877f148d2d562558a932312449c02b8079007e0e941ff820323d6176c99681470a0e199437491ff15351c8e39587230ee129e6229919c8ccb19c42f2c5c327590e9617683a487531e247208e8e874b12ac5498d871eae47ac03d83ff284e176c8c49127265a051c02b884f00f200fc02084fb0bca1434223925507ca09ec33281df074a0ea46188abc8ccb07dc8ce8a79157a0d8c36f86e10ee2478437e8569290a2d5474a824b0cc929e6101834b07360bfc1d385ab0ee21e2436d85c908a652146828255048e199470b8f811f6a05fc53c4d05994e2d565aa8dd514f11796549932d09f6361c02b8079008200fc8c49127095649547ab85db04060f94a1383ff0a32179413d8ed505fe0e9c2d587710f1e2fa634d84ef0e5617222f2ca93265a462425585e51da9291e0f7944a8bcb2a4c8c4834b00ae01e401f901f0bca291c9b28be904963dba2f2ca9323120d2c02b8079007e407c1be85e517d33b7c7b983352826436254acfaf21852a4e2558057149b4d0c77e82cf018601ea255c4ab00f512a633a84a88d3b449c1af44aba84a393c9e0865b1bc64e4c9bb8e4f284a4f04a2d80a1152a015c03c8041007e424480f884f07fe031497592890bea125c32f81f70f1612ac34e8d0527a11a7654e8389146650e2255c78b0b1e166c95c8517230e114c2558be90d3a29345498f0d22ad378e9c993771c9e5094a2d805700f2010401f884f1a564f0405080d328a2197c3c5838b04e62a745198de326e614642b19190a7a349fc2d551278bae1b14a044a95a7a22a54893545ba84a393c1c58fcca8b339d448054578f061784218544da216451c2608f02a8971794218543995322a749b982d9286729446ea8ac6a8631e2437286eb0d2e14429a8c5d70d7250227e6cfcd2a1e4d42a17c05727292a4e5498a84a84b0d143c6865f1b3718cc8424c179b36305aa0cc5c30dc54fbe2f885f30ee14f069e08344a7ab04cc1b89398920f22d416e8906a4eb022c93a53d1952a2a2a9e0cc0f01424c1a78cc61f0b553b2e78c8e97063e3b2a97dc2c125f62c429d6d21b0b5617dc16649c1a75a4c9c22984ea85c7270417189d4874b0d5c1d241199c4604644fb4c9b956a2ab45028c9b149d445e97e81f703be03bc053813e9c3f445c1258e1f1d2d4eb622984f0a74317c42fb9284a72f0b8c1738ab4a6e72a2c5248dd5152132ae2c88caaa04b04348da4a2f86ca28ba521c6b914853e463b287570dd516e681285b91f2216bc7c753718d1e1a542d547098e1244329b2c37b157127ae4f582e7293528be1ba8a2ea6c7158427853618d72141a9a9c78d257d4c5e1678d6d009620227b1c5f7262d3a6e74d83191ec5276e17682d905d6276a9a8cfcd1e4a09047b953298f16197a7e6c24b1f994c9e338843ea6471d54990c7650cbd4c5e58882810122) (ReplayFast.packedGroup 6 0xee47f58f4b052a223a06fc62903e615b430386f5040608143c3816f05320bc41c7923b2506037c9e482c90eca189c05b8167109a25421c7c6070c5205bc14c82f1040e0814816838f1fd50a661c688270ea24f243b2816712b652b41b688de82df181c3148299040e080c10293c923860b243af816f12dd0a663c381f30dea081c178829924764a0c06f8963004a25d42a0853f11de39244bd40df8a760bc406f42998dea0ed43a5896312360814438829923c521c6102829705523cea314c6070dea25dc41389930c5215cc1038203040a3cac9e482c911821d943af80b7039e059c1d9895712d621361038203040a0bc43c281f1205a3fac7e1839106870e4c1a0834310e1209e10182052385201690e83d48fff1aa41b047f59ebe3dbc1898e928f3b02c41ea4543840e08149ce453d8a7a262c47a8543130114f63ce88f30a7a23c23cec5410a9225fa1dec3bd12351e463c888e90776246a3c8c3b9078e23b23a8c933077225ba342c68521e91d2e103820507560eb40e7875f175d1bd6067863f175d181e46789430c0e1bd4a65471b840a1c6c3a58e0d051a3cd23a5c289053e389238dc20526fd1bd61e089128d5b204c43293b08c0f0dd446745a384063f02012c1750049120e24193b28b3b0bf41d94595875e0eac2ff8c408ab31b5436d877088071d943ab86e280ef010403b44018ef61c6c1f543ffa2d6414a1fec7911c7908463199102836b395c877817b1dc5009610382050e0a0eca010c9db136d006e00d8dc5085a438200dc42b0852373a009c0130ab21ab4009859d0ab200841fe84030f0a0b9c74883c103da31f46cd8899111e208c08881170c12260c4ce88270d2e13ba009c8cd0b46006c4c18013004a39042d1801b024e084200dc0211862261c2ce85590036004c1ff84010b2a181c03c807514ea25e420881b50dea42f22d1c59d0ab200843c181ef0b0221843de85950b464e646188135124d16561fe83ff0b29084608b855900420ff42018f011db21b7c10846f5870225622d1c59d0f06156496292f3022e254a2cec0210b3a15641fe83ff1d8a440c756804d05aa0f04a5689448b3b0ff41ff85950dea16744ae81330b451bd62ac88cd0d5b0f04a5688dc8c0f0ff41ff8d548b3b00842ce83ff0702004c00d807907fa35522d3c7871c31168e4ca85591bf916762ac83fd07fe44622acc55912f916560318d548af707d41e08ae68ab300841ba88cd05ce0b544708ec511a114c63c686e4849b08e412645218ebe1cea279c42f202d120e8c9881688271aec1af436f8d620dbc36643998eba1cea19cc1f50efe0dfc54442e982660dc43e492c88043008428c8e4084233c2c25a8eec804300844cc821122ca52b2108c0210b4e16542d1859d07823e3205dc23104c5008605d83ff08060ba45f880210422100495a8d050efe156419c94f70af6236c2a0853111910ce63bf856d0ab20ff41ff84010806218442e87bd1aaa018c1cc88db0672238446a85e10c5244f489a852110dd0e662ac840108064f544aa8f23227a44d428e856122910ba627980bb131200842d1859d0b2a169c46b81ef04220ff4200856108c2181449382e912e618a41738b6e85d30ffc200848314ea250417488bc8177305c108402189e608441ff840311fa261c5f8895911ba0dc405d8021133e265463e839911ee104c3df889d1a31104e46e81e307fe100c5f8933512b10e664ac8559131a15bc47e85a7004a0c24724896d0dea0bdc3a887ff1eb900860f6840125d625e41b881330ab226342b783990ff24e9c106924f128a02f43cd816102c623dc010896c873323f43dd8151082625b408983b70731104e209811311ed104e2b283d3082502ee46e83ff08062fc44ac8371026615644c688c303d6213446180bb0ade1fe43cd86072612058c17a8e4912d91aae2b284ee8c0f23dc461816101761e6a2acc55718b513ce2798e4088271e2c37e92ee87e70de43de889702a20ccc366439983da1e041bc83fd08060fb444c880f1026044444b88650d9a1a04277853b0aca499c47b42118422268c72088e70a2e0de41ff840317e2258449a899c867728cc79942fb9fca3d1414a904485d307cc1744211900a1dec8b283c50b2a169c34f82fb11c64e3c4098865042223e42ac8999131e14fc9334211804a0ff4009840302ee104c090821085f70bec19c94ff113e20548ad88dc8673169c2ca85a30b3a0ffc20186af0d62235c5f888d285f71a1c3bd83f307fa100c9c781ed164a203c40585850e961aac35686b10f7a1fdc40086070f3a453429d84ef022233b419d8339037204bc0fd82950b1a0e643fa82fa900b1dec2d385950b4616744668f8d100a2c92799cfe51e8a0a4c71a4d13818648d24bec3fd07fe3ab23dac37d1ba90bbe17787b48ab315644be48fd87fe100c35786b11a2502ee05d80b911f9201635786b110093c8e2f0895c9e33104485d4c7d8c5218ac47ec979090625123e2c7c518f9209e2b1856111f9149643288270a493c367158f4c9deb3d047fc8f4c9c573bd4715829f1fd93bd614482931c752f4e0e9877090a300ec2e08bd310a13b7e35d835a9da305a41d54ec3a1ce10a487c4e4187fe0ff48d5448f8ae215bc2474b958b822e5210ac03304292afe35d8abe9ac717041054d238ba2358a46cc75d0e71224e15380990c0a)) (q (ReplayFast.packedGroup 6 0x38a23ffcf3b051a384a3a5c74b22f91f366f883351c611eae7048e1a8f371c44308479185863bca3a8c29f054239923a5c29f05423a0a3a2ccef1e851c761198203212235ea38dd3850466424237fc389153a0cea37ac1d117a50a2e3bf828a853307c414c40e185e20382292c5410a4919e625788508c5b031453c43a9876a0ea21e5c3cb1be508e60149054846b08d411c46298df6374a303c1f52391168e01d8bce8b3b0b6c3a24225844a05ba2a5d41d003d058e2d4816289eb05b42ce44a38076358a20dc50d148510063c38bcc87d719e425143d19a122d9a1e4c0cd08350ef631a9234875716f48e043938b822f6a1c8c1f510e90da635a90428683155437f42d385a6037a19fc08d24c10c0600982b101be494217bc5a9126d0afe0f18af0852b0da415f428b86e232a20b7c5fb1249059e1bf950c82c71afc18041598baa299a0a6c36d279904b67f88f4a803f037c102828b05ee0ef40b382f7051605640a680df040e080c2b38621067e24b4978856f02c6007c45b80b903e605bc14a80990722247431693110f9a1eac09691fb10020d8491483970682245a1c8c16724f6053214ac14d02b2159c0b386210e7e165c00881ad263a11aa00fc14d02ce1e2c0ac862123de159c00f85a5252a02c4225846682cf0bdc1458159052a0e441c981671266245c1d5892d2506202c40093bd02d64d3c494416785160a540b38158872705642b3814c87230a540ac80b10722081c1018233052a034c1458159029a008c10280110ace45dc0d683610eaa1d7439d812709ce137c8018e5921be3c3c7be439187220a2c06f82032886418c480439185ee0a2c06f82b1040a446c976434381be0b7459780de852b0a2c14a83c905ee037c1038203040a22dc49980b90c560b840f8878525163f9c7e08c8710160e441c9879b068621bc09687ff122d0f2617b828b01be08141dec2b725d90bde1458207040a05347c580df077a22ec48d82f712de1c6c3c2809925590bde06f8207040a05347c583bd1176246c16b82f6877b081c102814d1f16246c0ac80b105161c6a1d5c2df01bd0e3e062919c867f05343c581590c4247bc49442f78c422d1a15ace210522381a14cc2dd07e10a2e1038205029a3e2c1db83c11235070600c82030022368a0acc159040e08140a68f8b0f2241220acc15903820a2c14486288383037c0a6804d05be4ca4499416f85ba037a0acc207040a05347c587911fe63cd40118011063a0484303414d856a0a640ac816f029a037c0e088ed0a9625aa15ac0df029a0ad40e0c26d040a07047f382b785aa037a15ac14d01be056416a816f053214ec0e085970b4a0ad4312896b240e151c200880f102625940b588490f664ef445d871b0a76081c101809908ae4c44299853712c612443ae875f230e11ec4b381d509ea0d8409e894e856b053406f82d5040a2d1a14cc14d01be081416a833f01be05340ac829905aa0ad40e0816f209a15744b5896903ea1c7214cc1c1029a037c102826d200a0adc14c9008856f08140a681c101be09b479a82a1067d0ad60ac81c1029a037c10282b511da0b5497642b582b207040b7814d01be0b5496f880b10020f4491d896a8533117c38d4159840e08141d58169004a05bc0ac8299056d05661038205075605a40a682b50132037c16a816f0ef605641d686ef03822f5c17b833f8c0a2d1a17bd2d103da231a15bc38f11e50ad60e0871b029907060b783c9029905be0a68207040a05bc1dc83c712e23b4447d416f829a037c16a82050382244415a820f12be05bc9768970856b053406f82d50b4507060a680df0b52081c2cb8205038225c41368ff31e6a0bdc18f895f20160fac34f41c1829a037c16a82051fce0adc1b1814d01be0b541038205075605a447d81e707d2204c01289910ade05bc4af815911f6079c06f80230406004447281210266044c0e082b51d410ade0a680df05aa081c102833f04da25c401283ab02de05a44c8815912be23ec2b781e706ca0adc40983e8867f081c10182051f7a3fcc7fa833f12be0fac4d0837f11c908de1db8236856f037c1038203040a0d948448fcb1fea0d0415a81c0846f0d94898414d840e081449e814d077a0f2c1d5816911d1053611b893d0e9605342d485970d3e1bd415b414d86c6080c1c08917119604cc1e2938f03da0a54314880f063a1ef40a682628e97342c11b462981be080c10286291e8d0ade06f8203040a0ada37ac29501be081c101820522d60c7c314cf3505663c9a303c0df040608147598ea705663a821f5c20704060e0476f42b7a0a63f44159900a852b037c1038203040a3fcc81582b31f9108de06f890105b20a542d485970b4a080c2cf893d12360ef43bd8fc1190e3d1c11b83eb1026202c15b81ed25610ade06f8207040608147e08fe72056083c15b82b50722245c9e781c10d52211a200c9710a7e25a214ac295122205bc4af8207040a0eac0b488fb01be083c16c820307863f0214ac3c501be100414a820f120110060b78916852b080c79382071f9208141d58169075a1bbc0128294871f14fc47a42998a9615144c5429581be510c480892911d20dac2a2831f080105be1038203040a0eb41d5875d1f0d059e058871a81bf18a430380df040e080c1028f2b2792470c16486270ebe23140e783b3117608140fa88b705ce) (q (ReplayFast.packedGroup 6 0x16d42ba85771a76333c07b88b70ece0764106835f0ce60c1c1cd8c6907f600dc1228b7903f633140ad94271032208466487df0fba013c457820b04de002233cc65109d61d9c0ec83210e1a08341af8d3f184e16d40fd809d0f5a12b42bb8be7000a139c66f9179175633146678ca107ea056c33c866b10322db4665465189d61d9c0ec83210e1a08341af8c270f5a23d45f384df11250c86613832106520c846138be7000a0cac1918311177e32fc5a68cea8643309c2758cdb0ca22eac1908be70f720c7c65047b989d6336c1988b4d19810c863d684eb118214ec088832109de4f9465046519a7e309c2da87ad095a13ac4608cc502b620843dc86510009230661384eb11822f9c484833519b524264608be711eb0ca461348c1984e1eb426e888f116b0cac6a5477389b64c52328c4eb0f5a12b42bb857502f600c408d832101ee1dcc650432189d60c4c1908cda890b509c6644245848a2f9c24285770a2e09145f3865109d607740ec81cb03a63344378cc2f0656355a328c4eb0f5a07643b385878e1a137c106835f1169121627587ad0eb21d9c67386e4848b13ac3d687590ece044412284850b0e50ec37245878222091424293e50396076427581dd0aee074c28b8651196912163d688bf0b0e33ec26d8d4c848b018c27581111a7e1eb43ac8767090a22fc38682451182147437888f50dd610bc26d8cc5120f0ca460c48f59a7e15dc28b93e3085a345a378c7ad0b0e33c426d86f0918313ac386820d0aea099c50048bf89d61eb429d87590aee1d9c372851709d922ee1958bfc8f2b466c41e8794916f22dc45d8bd506462f6245dc329065e330245bcc1117860c9460a48b589d607740ec81cb03a633444498c2e916702c429c4893a2f20c4465a488f89d6074c0ee81d90396334241cc32917dd1fbe01f812084eb09d46758317197d13ae69f87610f5a13ac26d8d3289d71fbc3b0857709d61b7c28b44eb82221eb429d84eb27ca1a7a3f7c7610f5a2f9c26f84e7179233f421787ef172510f62fb87310c4909d618f83311949001e21e800704e9205e2f691ca8f974f9430447619a7e352c3e58d3f0a761d843ac920d102e117439b8c93184e3514150864727a5205e5db8c27066a001201cc5b30072101a401cbc90fdf509c68b47ada81a34ca3b9cd3b199d1bce16f888e8de3349428e8d4c8d9f04d4a1b469f996a0c7461746098c122ff45e1831f17a118265f58cbf063a30f22d4c5610d2e48f22cec3790d9d059e0a68133041a31ec0b3455b8ef24b1a29ecac9066a29b21f7c6190c3e16aa169c61b0c4623420e0c03d13c6009c073808a82eb05d43828d1f075e18048ee855a8033070400c82d305b50d0e19a8ec085c31beca6b42dd9e6e0e1216dc20705af40b483c831f1e9509b67038e33063e390a012d0471e8a0c7c8144019804a24dc00c402585b600660e0871d003209b445a8681003e0ed42d4859705ae1a7c488878d0ef60fbc4068885234e181438c86f10de6242c012890885af007c3988729234d09b600f83b501be08140e0826d0e621c7448788b50f0a4ab404c945884db070438e801f076a037c48788b5122218ac4808609230103866bf935f1b49006600c80e101be007c1da82df1bcd07963158b6e81c3037c46080b900320b84315801f076a081407091812796224c48e40e19182006400f83b501c1061e75f8eaf063e3a1a00cc0df0b3a09b400c8343003e0ed40c381e511d20b5c6f341e583e6007c1da80df03ca1fbc16b809b19f21ec4408928283cb007c1da80df0a820b7491d418781be02e400f83b5125a25ac47a809b004a079449a8cf913161dcc3bd87810f5a05844cd89970f861bf40c386210a7614f434b87368fdf246c01289288b3b09b400c88b3118222ec01288bf0a8222dc00f83b5056e48ea16dc1c105b509b600c801f071a0f5200cc019003e0ed41368de7118109b600f80df0b3a241c4cd897707a625ac496826d22260aec21a87ef1f8e200c951898a8b3b1674483801f076a037c103820312ee255c3bd8f3707de261440988391e31167600f83b501be241c4bb877b07de204c40587b323f6205c2ce8063121a080c13140198032080c00889371b460b6a49bc2b7116d241e00f83b51bcd0d0e4c9801f076a0d0c6f342db81be0ac416d890683a307440e48f50906f170c41b405f80be3b1a49ac09b05ca4aaa493c1f70162158c492c8d5034d180604a86010505245e7c283211eb1244e066802691fb02c4a33474789224da42ab874691f7393c23f8d86891b03dc24648f98eca1d5c37248f7808e040c268812691e7174c8c5401380264d4a478c013275923be00991168bcb004c2f248ed80264dc2473c01315292396009934691c7004c97248e180264af2047c013011d17a600985e891bf004c95f48dd80263c7a46dc01319a5235e00992fe91ab004c97e48d38026474a468c01323d9233e0098fc4911b004c44648cd80262e7a163c013058d232e009930285e7004c17948c9802649ca463c0132209231600993c29187004c9db48bd80264e1a455c01323cd227e009921a913b004c905487580264c92438c01324ad21be009924490a3004c455484d80264482424c01323f906be00981ae908f004c8f9413f802604fa413c013231d1a9e00986a6804f004c01345ab802616aa3ffc7ff0512) (ReplayFast.packedGroup 6 0x25c64b682a1053a060c9bc90f292df4de40c1496d853a0a7c72b496b8696503a4b4d1b926ed259e1968f8492cb10f41184963997a1ba42e188d092c346e4134495f8202009a4aec3e306be07540a18949092e00f43b0492d8c3e004a3a2c92d0e8911c6028847092b707dc0b481a692b3211c39b495786520cb47aa483b941a282c508883b142925567aa917b210d254e19e8c5920ed2546413850a929f07240ed80ee928b0ca47a54943820a05224a0c329065a3ea249ec041098a145c2858f2f092e01d249bd0831e9a0c7c8174935a0960ccc841492d866a40c2494c715274a411248ecb610f3747543cd491b86563c2a48bc0331875244608081cb02412436841903f06563d322e8ce8706563afa28ed0371f7e41140fe85d1208e1474820490b9f42451c18f909e83ff50840ff87a2825b37ac0964909a55e02643ff8f4b05263faa483c3351dc523d62c383088deb17f4225452f8a5e1bd2479c5a904e921b65858af7159a20ec56f458d9e9a3aec18e902e8a3b40e481e80078b6e17ac1fc851d0cce21b42c6882b0f2e001a477c32f06623afa464cecb066a0c7485448c19baa2c5245fc8bf06520c4476448bf9db20c7484548bb86460c44815409f82da009a015c02b013d22de75690851fc122d69d583ac916307dc2bb48af9c3e245c74648aba47217dc232417184f205c496d82cc914f0e6c8dd42d186020b42449c05d00b20762086c10d0cfa2fea447c18d03b121d6674831f1945213601f8258907320e44268f1109763bba426c4af09623bda41cce851e39200e727940f070246f23f2c633233a11fc8d847cb812607620adc2c3050d017e07380e502b60762002c00500bd1ee60029270838300140e047ad800a23ca2acc0050ab11e7e00292488ee7001497d4771800a49d23b3c00527dd12a600284a88e4700143914761800a23ba3acc00518d51b4600286d08a530014294430d800a0c32386c00525ad1bc6002927c8ddb00144d644a5800a129234fc0051a05022e002808a8ceb001433a4679800a487a33bc0051cd119860028f96825300140944651800a3742304c0050dd9172e0028c2c8b0f001433b4579800a4df22bbc005271915d600288aa820f001408344eb800a21d226bc00523ed121600288b0887b00147d54321800a229a13ac005109909be00291e484b300143304243800a46820efc0050ee1076600281de83a70d8c12c82531ff5072e0fb88c882b700140c68660806f0014101871f0e4e186c7d585aa801300f49004005800a002469c8d3302ae309c69980091a7215dc01b84d50a2100de0ad8d3f085234cc0ec8037284e34fc0e581d3085e056a0e9c0091a7215dc2bc81d283b334cc0048d390aee15e460e94271a7e2dac2178c1903a731b426a858f170900de01b8bdf066a34720e5c037172e0cd45b2415b806e341c19a8bdc8073138c5de4037800a00dc0048d39178e34fc0ad8243000a002469c8733006e2f1c01c84e10b8e1a943398cb482b7001401b80091a722f1c0ad80091a7233f427093dc82b734fc0028037001234e45e38405100502762e1843c800b02740048d39000a135c2728ce50b9630ba002c09d006e00e40048d3902b6072c0028be717f232d45b88bb88397027401b832f285a33920adc09d006e50b4617409d813a30f4675832f1aae00e465f8bfd0202002469c84d927ee00145df409d82b600e46528c15066a2f6408080091a72001404e8bac82b700e40048d3906620ccc6058bc3020200145ce809d833e2b0201bc037182200dc0e58cdb1a7e16c404e85750aee00e46508d3b199e199c1fd80091a7207ec19a800504de2eac66281d3096a115466b815b03b2332a137c0091a72001422d8baa848b007414241d9971e20620e5c037007232840048d3903b215dc3b385790ce634fc386820d06be45e41848017116e1ccc0e5858f0b8e109c66284291991072e33980091a721d643b38ba10d4a135c375403980720c6c18c8317187a002469c8be7000a139461f8b9c80730bd401c879f00720c7401b8c11039600e2121cb93085e33f20e5c11105ea002469c8609178e1a7a01cc2f5006e002469c803903962f543048bc717dd0776005933c8397002469c81a116ee072c18f92111aad074e004845f1a71072e0048d390342002469c9211185d00e601c8275182900e65ec803719822fe46724037801234e401b8039039630f41938c150342484401b86f0839722d401bc70d06c607643b3820d06be00dc0e5883906c61d9c0ec820d06be00dc61781cb86c622dc0048d3900721ccc3f2857509ae15a45f3817703460ca41898b9d1856302c01886730d4a2e8c18385c718720e6c60c8c05096e511201cc039187a0cb45e14039865222ea01bc3630ece0764106835f0eb200dc37280091a7251041b1876703b208341af80370eb21b9c1b1876703b208341af8a30806f0d8c0048d3922f22ddc6108c0b061e3052004c1d90ece1eb427580090b0e1d82004c0090f9622fa004c009006e0d9c3d68d3309b600dc69f870d048600245f3814b095a241c01c88190fbe348c1948c1d284e2daa01bc4eb006e331469f842f16f210a4242403789d61eb43ac85770ece1dcc447400989d61eb40ee81d90396074c19086510012136c668400989d619443d684ad184e34fc190870d047619e418e8ca10222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bde0588999867e26641ef49afa4aa361c48f49998f120f9416187cd204d1d46131821b04d2030c0c282b101be0f940048b25165e25fc996807d25c20cfc71689b70f9a1ae464283df03ee235a03ece3f00fa10bc3a88e0f246d25fe20a82a1133122e645c8def054e3a724bec27b0f9a25ce2e4897a8f9b1b5c36e81de8bcb09ec4bd4185830a1f34130821b16ca46fc5b2897d0f9a098410d8219043a06142f289e315ed179615880df12e617dc1608b590bca1ba403a897f007e2c7c1d284fb0a1a26ba5b2c2b101be1f344b9897704c208741f2897d2742188c4c34b1f963e0a7c7234b1f9ed63dcc2148f6c94f3392c14f8f6e92fb1f341308219041a29e40c1c9eb030625f253cc7cd04c2087415880df12e600249d08b1f0b8a117431287250e5a29e47d0829f1cdd2c7e00482b101be1f344b98261043a061410c89770e4a1cb451883e501860ac406f9119074a403c31188f0952b4a1406180e725c2446450083a4930b399c72f84291ce525de56480088fff2d946c247cd830a0ac406f800904ba1f3402085c508ba10344bb87650ebe028444f8809118a321454a8075098a1ffc48c839b0cfd25de020825d260e4cec16747cd830a09740048985152a0e0458f87250e5a1cd439887cd00a2015c48c82c907a60e6c0ee8b3e8f9b4d0c004807513c6003c01f8b67210a2cfc8ee830512ee0e6c3e64b6787ca26dc0ef935123552c7e4be800926b24d0c82e931707be517c0e380cb00ea00fc96189e5022e3be24c2c18504ba0284165800915e20e6c1d182cf01964c1c1f28075007e2614396873103be0e148938b3e930b061412e80a1059e032c9838075007e25f416589e30bee031c0e389eb00124d6415880df0c4a170c1ef8e01117a27920c2c263043608741348e2d030a171422e8a0b0ffd06161f28009165e261458f8b25001206141eb4b25a4aa361c5924185965e0f9400483a3136e06145b2c29f1f412c7e392872d163d2cbe161863f1dfa2c9620a828909e52c7e4db81df0d724cb45134b0b8c46282a57bc97f06752bc67b182ca95cf17dc2d54ac99f5a0f7a54ac06f00e2030c15880df07ca002412e838126864d6498393171f061d943ab804b113e1cd43988c85152a2b041ea81f7034e15e409391cf0eb12b0603780710562037c13c839b0d4e0bdc2508510952b4c1c3af876500de01c406182b101be0f94a6280e70d4e2234083867e95133dc414f8e4c94f3030c15880df07ca188c478900f0a2d29d600e814894db3cfc1468e1694cf38ac70a828d1e79290e18f8e4494671cd41ef47cd85120a7c3e64a0b8562037c1f285f70586261a0c1c009076a0b94173818294030ac406f83e5050a209c50040938742024c5884a01874207624f0c7250e5a077a4edc385136f1b6437081de935f329c4f249ad84e6145a4d1c1cd058e14a24d0c4d508cd025e35388c3012d267e58f836d145126763ad876d0cb1266e86e90f108524392385c70b203926666f691091bae10a46ee44f39b1626642798d9c933310a42158da09307117422b838f1305125624a90b8932f37244cb90f080e72344372401b803601cc86d4997885a43920c2ce7b030a39824cad19d1305264e2ee8846931f263c72b427f811a165413f49738c7a25ca4c8c97f278e28c24c7c0d71b9126362ec8de293171e2c32c804b014221bc34788f8930f25ec312497f85ce28ba4bec2e7135d25c6106802903b204fc33b470f8f121ce2151c22f11aa04fc0ec416d802e2372004c16d001251520b6c2a30e1e05b44bf897d0546117400487ae8353073c0e381a88ee73b54713822e82db0a8c38789870ee601544f1927901ce05b23b9c98700aa0a8c004870f12e2278c3b98f7a93131d743a986e48ee74b8401e88dd00aa0f9400f80c301ce4e849428773020a213c10e825d0bca42324c3c2a308ba1c3c4c2c45708fe260e6c38d5492ff030c4bf498181860f9405681691c9215dc44e8893104e250a4bbce9512ed25c600f804b014217c44b8416d8c6a4b8401e88dd07ca3d4c3b9816d020a4e241d749738eca1d5c02580a10be2202447686e492db015c6c386648bcb0f942f242a380120a8a2f2c5c30bca25d4312429d8ebe007c01e80e700de0b1c44683ae80130a7400482a121e5060e0a689e080e743a42178dc680131c3c00486350cbe1d4c0c1896d1ea601cc6b681cf075e071c046924f08ba0a7422f8f49003e00f49b5897311c925e685983351da501ce004870f0c6a197c3a9818312da0a7430f845d1e9202347a985f707ca007c01e8055004e05b41d78303020a16ac3b9821d01ce01ca004c70f12f2030c4b6800912ff007c4bf400992da060c0468f530e1e25e42fb829d003e002410e821b130626144458980930b02347a983e5003e039c16386a70ee6041474c49838e1e0a740c1897912da002422e8f49011a007c10d80af004e2e1c2e180c307ca039c2ba8773020a387a004c45d00123d224c0ce99015e188c01383030b55241e48390f492f30a74387896d08ba25e47a4897d803e25f44bfd317059e188c050889f0d1e1a224bec0cb13c525ee468827492f325b45ac845d053a3d224bbc4ef13c925d6393867892e704040d4497190121754476868892df19e42d5470f92e225bc387897292df25bc4b882a39ef60a8c709497392e23dea05dd05d0175) (ReplayFast.packedGroup 6 0xb8c15880df07ca23340ec80e703061d94291418380fa303c06182b101be0b3c9b682270e2a0e2c3b9835d04a61d5423a9281024a144c36492e703051c563c4866086b701f4004815b0746303c06182e307061294167835b01da0c8438a878915390d6e03e8c0f015e056c0618383094a0b3c900835a894b18f43c8435b80fa056c004838304a64e5c04c83a305c60f941da91891aaa116c228865506b61e2421e8ac086b70e0c518835a82b701f460780c305c60024252922107b602c443e82af2726407c142933902b623742cc85a1008248bc3ff84690ac63c6c5f885109173011c8cc44a580120e8413c839b00fa303c06182e30562037c1f284a5016207dc43e81d909ae0abc03c88bd272a38fc01f87ff167e22e428894d3028e24a451783290626191c7b244a587be00221add5031566293c3e78ab885c70b8c310800900fa303c061835b07a602c4588939310f90d6e00483d504f20e6c171862100fa303c31187310e4a1cb42fb82b101be0f941ad88d10dc6077c37282c30c7e227c1c183611e6e19fc0a188cd027e2734568941f007e2cfa1adc6210c46002439887250e5a0ac406f83e501424f040ef843d08ea16ac117900f03ba145c46442e58a2e1ffa171c00907ae0e8c1ef85f700fa264430f8fad068e0b9400483d70746024c13c839b05c50d1e31a82b101be0f943c688d103bd0b961c5807b04a50b8e03e800907be26447d68635137a0ac406f83e50cbe1d543c6838b05c63b541ae835b038a075409f822701664b0c1f786a10a2619fc25291870aba494c29b844f0ffd0b8e17289a505c60d1c4dc49919f5a303a35ac36d153d08be21e822e8b0f3974731842d1ac90cee708828d1e7101f603e80090676161c8ed878b07ad161e19d807d001218841eb421384260a2453691591ac10cee03e865b00fa1ad48e18219043a161c630926b00b249e44f1833b1d8a28c22c3c9910d6a01f48e18219043a49ac0e786350562037c1f28269070a1e3453c83b30b0e0fba53cc75d283217ca4c8c07d0d6a470c10e926b039e18d415880df07ca09a44c885f3076626dc8b845f38be61c042d549918c3e01f241cc11710711ad603e8cff0d6905b6005816c92ef403c36085aa91933b2c464929d1f651ad600483d707361ad403e863512ee35b413081d512e6197a4bbc00907ae0e8c13d89770d6a01f431a821d0432086c63089e313222a2403e863513220ac406f861f07de29e434888d10a6129e65188a789323264438a4a8993c618d415880df07ca172c4b18a311511276e1ce83de933314648bf497d8a323a3c28849738eaa1e3459083848f570e8c1eb46b580fa33fc35a40498166012235ac3e500120f5c131821900fa18d413483a313b6087415880df070a4f1c3c687cd0dc61ad41f746758cea13ba3c8c2b101be028431c875191da23e2381c7030b55149e29394168c93041c91545fd9bf60a34755453d8f5a108a23ac6c30d7e16aa0c2c64908e901f60c2807d06790e963c482b101be1b5c38688ec80fb01f41d2853d04c2086c4f145e58bfa077a29ec009074a01f401e94dd07ca0974a6282a790ce135c4f141839e2e0a8474b407d830a0f94004826304d208642f28e050f22060c03e917f0dc21b7c4db874b074649843cf800d003a4efc45c853d066a0a9c3d5418384c6086410683a503051796131821b0432087413483a5030a0ac406f83e5001217947168751032626bc16082c3011a0cfc0ec89db12e601144138b2a92e725fc15880df07ca02ac059842510920b047a047518562037c1f2800907be0f5437e8751135e2cbc4be475187aa0f7c37e8789008a116c4cc94dd016a1cdc90e801d0d1e0c222f2c3a5168a00221d2c185074a0cf20a7c14f29e90e961d28751030a00242f28a9512e6098410e80b115830cfc15880df07be0f543c4827b08b623b439b497381622b022f2c75100e206140509307043a086463080b101424b8494280e7018600241ea827b1402145c364950921a20a847b843a58ea2061400483a5152a25cc2f28af704f20254234856707ad2bde4b985e503ee1d4415880df11960614037807101860f94424917f117a14422f2c18512e61d441d28a9515ee0984161821d001245fc2f2827907a9179615880df07ca49842ac85c907be17941ea4af7830a25cc3a883a5152a01bc06182b101be0f94004825d07024d6498387650ebe012c31e8639113e2b040fb81d915ee007413c814907ae0c144768c85163f13f433f4af78562037c12e93070096227c3af8765018601bc03883e50d4e2234083867f0dbe45fa560c2b101be0974983804b113e18e431e876526862a5400483df07aa23b45608c8492e71d441d28973152b0ac406f80091f064a1410e821918c21d7c025889f11f219cc347941492e71d441d281851f5a0f940738009067e023415880df152a098410e82c307be0f5413d88ed12e52a561f280c30562037c353810700de01c4004825d260e0f7c3b2804b0c7a18e444f888d11da19fa1d2c751030a0284983821d043231841d28a310e290e96050930704321d4410e8c61250a01bc06182b101be0f94073808d152a235c1d28a3122312a563a880a1260e086410e8c61250a01c40048a3107aa09ec54a475184c606144d782c304d2030c1f280090ea238b457b887d07be0f548bf86fd136d)) (q (ReplayFast.packedGroup 6 0x262a0c2c05f1a1601f40ad806f0f1a098414686d500120f5c1ef82c704de07dc0588185041a00a410991b1067610f42bb814711c614420c2ce05242e24b202fc07d0a72017c0c2833c80bf017c11e815b00e201bc0c2826100fa0024144905d0462083401482b7092e2af41ef83d70ec20d6c1cd84f511850a263968731051908f603e805f02b600240388185047a3814300821322fe253c1448465136e012c8cb423d80be0e040c2823d06c600244a7849705aa1b7436b87310b861d9c31242d585ce056c00482d50d721424642905d07be0c8694a945e847b017c1c0815b00e206141b182e70dc21b6436f894f0ece08f428682d4847b514403e83dd047a07dc07791b1121108f603e823d05ce002409283df06422a6c39a872523ba3f5c29a8839169e17f2146d2590dca1aec11841c18e6252320c2c18500fa017c3dc815b0012070414642d580fa08f45a1815b00c601f400483b505aa1734599428d830a342c03e87b902b609842c38dea838301bca46872d0e621c9447c86e50cc21da43ff4185838201f402f87b902b60394073806f030a00246978f41067e354c2ba93f307361f34464418580be1ee41c0815b00121b7c15b81850f3a039407384a4830b017c36f81c10f72056c07280e700de00f4004850d0c060a34368818503a20f520c2c0090f72056c03780e701ca180c0e0803d00fa1dcc1e9808d06420612301c3df18e2074605388d6838300243dc805f291a1cc40e08c850c46186c16a80df11a1070622e805f0f720e040ad800901ca039c037803d0dbe1b6437082b7038212941eb83d50e6a1c94053819d03a2077c4468a9a894b01bc1f082c703b21d644a18a9a83830394073806f007a07041eb83d50e6a029c0ce81d11091070607280e7007a0f84054877280bf017c0e082891331084e2ff8212851301f4702860108ca119c26a917e838307043dc805f05110a86301847483834fec15b805f02b61ee4037807d115a12940ad87b901ca039c01e809900fa0e143b08147054232040e048ad81ca039c01e89a3011a076409f83848f7301f4784428980fa056c68582610b0e54141444587841a00a407280e7007a268c620808d0b0d1dce163882703b10b96382950080bf01f429c80a102b601f4004806f00be1ee468587730e5a1c9417285c5129e186c0ef84750fff259413042e58f7200243b9872d0e4a017c0ad806f04c2083401480a103be056c03e8261087a08c41ac91bd224e0b923dcc0090ee61c94396805f01420e141f181df0d8a13f428b820514cd1dce0b2905d02b6017c038800907be1dcc2e281cb232d1dce0ad929528be1ffc0e58518854300241da82e705aa1dca02fc45d00fa056c03780a1001208f402f948d0e5a1c941308c1b06ea077c21e9119224e08c202fc45d02b601c4050800905421cb43988725070a0f8c0ef912706aa0d3c02f8b3e85435234004428985423ff41448f7485430a8470147a58c3e4de405587a5004d1af601e94dd0f7116962e18cab0c4913f6311861b08e913ce33c936682cb16942cb862482b7056c32d807d115a05944e143a3829213f44634281802a29d2129c7ad084a1af4438421387460a020b2c15b0c42094c2e2800907be0f5c0b4807d04d2098c0ad8619089e4c140b28cbb07020d2c1a983b326ee1f940068d87232e27e4512416580fa09a413184f302b6503c1099377002a0594881838484a7098c2798253044200241eb807d115a00640ad861f0c320fbc2f98d5505c6361c479c6010fc92336222919c89e7056c310826304d201f49bc815b00120f7c1eb819308ba13cc4b59305076522b607680b102b6196c0048b8d02b51e465c6865a8233388c08c8a3c8ee72ccc5348b310f9e2ce231ec0050849129628b8ef482b701f4784815b01d91056a118422853f07dc0d3425380fa098ca078415053e094a146c75b07c21d8c9d4415b82b601f4784911b0ee6222c13182690c7a12941a58221041a00a4004828d123e48747e981f707a90a36022826907020284131834b00fa0024300833f18820e3c14685911b0e1ca48cb8ea309ba28923b9c07d2236056c13182691e1218f41c080a109e6361c062807d0f5e49bc98f82891b3d129625280088c7b0834014820300fa503c279804508ba247c6208d530b3216448cb88f3070913ce03e841512fe0a249bc84f28b0f16644b8415b80fa056c00444a58e4a1cb4146433b887a19da190c23d05ce388a146c20d00520d4c1c080a103bd056e45983de80fb01f40ad828d064249e403d432180fa0a34157815b0562037c0048c0f250a3e0c3ab875f0096028431e863900aa0c8444f82e3094a23b463a8c0317c22cfa146c33b02b601f460792851f063d5c14685868677056c8e1858724aa361c146cb2508ba084e109829f051a29b419d842d1af9161e0ad89ae8a47185c3c5861d0e4a0e8623a81de86b71d741cf835c85c70f5c17f88b4845f0f9416582cd00b208ba0b6c01502d90a8e4568f7684a7161c6b3842f1bfd060e05682a282b7056c171865a82b7056c03e8c0f01860b8c004818307a602c42b3922110fa11a49ca80551231060e00483d500120e6c13d83a306b6060c03e8c0f02b60b8c24b82530d76148c38a42538562037c1c58ed506ba45fc3aa84752502144a0c1c35b0012056c1d183a104f60e6c03e8c0f0186) (q (ReplayFast.packedGroup 6 0xcd4758411784660e0c3a140c18466045c1c480c100be083c0a6871b05b24d5428c85170466493c8c491df24f2196c9918dc12726480458880af0082177c24b833718bd0b6616c823315322b2c3da8a50829b045c060805f113a053245ec05f0cb6197c0268459116d045e1198225249e030402f820f022e1c6e5f6805f041e030442483df206508963c6926519b9045e16c94331531030608b83b503ee08cc1ce80b1039e030411280ec86d74a248ef8a4d254d045e38d805f041e045ca51853b06d60e7405883d722e5045e50c8ad9162e2bec0f681330ef6045c44c436b8466528c29d839d016203044ad888701d9083e1bd836b1419053602f8a19162a2b640a6820d041e493c563471b8e36072a456c5a716291cf63af873c913b3f6c58b48678f021dec58e4849878a0f0c5324839a95a2c52402c80507bd1ffe28b86c515451ff67b890cf04a236fa1bec37d06f6287221ec02908791ee679b8e4f17e10f2e52f83cb161918f63d6863c8e331dec38c92cf271d017e1e0805e8f5f0ebc13c889c80bf017c00490488dff3eb48d8839c8c1f473c28684cf26c1173600f81ab035a00fc46a42919e921ebc1488d9e87470f8c09f802703b204241b04225910e069202fc05f044906163288184844b196c310860e80bf196c30f86190c420e8c3c6822500be1734848939300e60f7c1eb80b103ee05a41f084d7242e22f45d145cd8f1a499432d86190c4246c44ed405f8cb61884a4683a30f1a499432d8621044a4c1432f849720ce0f7c1eb854b0706017c7ea892c80271e3499180130b861b921d1c5cd074603b20e9c1d31b81183ea4680ec888b111497544918922317a27ac6c10bb90e8e2e6865b0c420e8c94a83de8747089437f838b044a125c9918d0100aa4e4ca2893050cb61ee411383a309ea46b422985fd0c1e14d23dcc65b0c42089456492a08dff089424b865b0c421bfc1ef805f8cb607dc7d6805e8f4b010c094479d8dca4f9c3754761a4021d823c8c9a1232d1dce0048ff08ec34e4c3acc13f1a010aa600482a88e03011c8cb84e308cd19a63348fa8855740cc7a282ab2089161e0048ba519320ab4603454386ee281a154c54320c1089632d82a90b0e0892373c45d1fc10aa600482a9044a196c10891030ceb117445b4225844a0ad2154c22500120aa432d867504ba493c9bc84a5894a412233ac2a90cb61174004826108ae4bac6c38eac894b00247a582911fd50aa6038806f044a007c00482a5129e514414b85f705524c14252825d249e4ddc96a91b1003a0ebc3b0812105fe19d49b383c10e05129611282a5052e0aa424b801f094a098410c822125aa0bfc1f742b580124c32154c3850e010a5e00486e7056a0aa414b8f30856b002415a47039e8e414c19a8eb28e03089451886bc8c072ffc30146e780124dfa35ec009206638d41548f448a13185c30e884707410a9600482a51e8e38dc1569050844b173407682250cb614240389305220618c42f8927f0c420f5c1ef854b05420e72112c65b0a12125c881822503ee2e32284c5090b9b02c43c8454380123b3a17dc00905f5142628486bd260a173431083df0396150c1eb46bd8a3217f233ac78b0c3a237a301c00918c64e045d245fd80123c322e6c5091ce915d60048fe5208a0a6c71a45098cb614249bc924f0aea161e22e80091fc115d69bc821d018602342fb800900e2039c22e8a0128123ab2284c0ed0cb614242fb825d249e3f5c24b838512e64c841b0450981da14240618cff01de07dc1ef450980de196c13084f58bee18049758fd7092e12941d18230894b4c8c1ae43a39b0e00242ec816f20e10a36073828c86b7541c19fc94112350cf62fa919c867704cc3fe93a685cf00f48e888670d790b561cd83070b42323213dc27b073611d41b042b78cf219d2153c6c507090a862d592a911850a3607282430d4d0a261d987010e05061605f88bc82b74c1c3b287570dcd024e81291bc80fb322413a404b8eba0a82004c00900fa012c32d911a809700240ad804b08ba01f49bc82af15e9012e004807d2236012c32d405fa6ee024c5ff80bf03b1012e004815b00fa4e4c9bb89088013056c004805f00960614144899d05190a2602f86210096056c0c2800900be01f414480a10cbe1d6c146c03d29ba46e41534289807a537400c878d0cbe1db401e83d707be066c26b87a484df234437142538f16094c0ef418580be196c025815b00fa25a4484404b8012017c0c2804b014209ba0c2c05f00960284994805f0cb600241ef807d03ee03bc05f937714ce012c050805f00120614137c65f0f1652320c2c04b0142017c994805f0cb600241ef804b030a07060fb92890eaa1d4c24b85190a2e03bc94f80bf235a072c562816e830b017c02580a10cbd05be28c89f9066e118a025c05f00121e340c2804b0cb6197c0e084028097061402f816f06d2188470293c7040a012c437416f80fa017c0ad806f030a002455f83df03ee4a241378e05278e08143b2804b0c62100c0b7892110de007433893af029109be004807d07be07dc484823da6ee02fc077418580be196c02f8621030a1b6436f838100be1e340ad806f00fa00241eb83df03ee08f40588908847b09bc1f0820504260a0c1cd91b103be00742bb804b0745061602f878d02b601bc03e80091a16098414681850e62) (ReplayFast.packedGroup 6 0x19443f7493d9e8a3ac41979032925b0ca475b492b9a56502431d838e92371c34a6684848a870dcc1ba854290e341c448d8079808221c403c491f8d2a09d2125c24b1edd246e8388919855e46aa483cf4b12073adc480c33520f123fe2ff85fb0f9923c639785a483830f8c35d8766830f07040c348e78f1201ca472c7890e750e861f183a091bf43bc73881791e09226673c81791e251d0692a92210e811bfe01d8898889716642c8844a83ff00d40ff4079809a01e22c4c5890dfd01e61a2816d00f1235e3ae87530dc5234e3b2875f0cfe0bca293c4650a4e11aa464c5c50819231e81a8eb1096e40f216cc78905b122f630189e1052d22ae2c98624887f10fc231489d913e0b3a44cc0351c0d21c602f807a90db21b419783171d9921b684a831d1dd1219e0e281a48e971d2c4aa40378c4600da428c1ef296d0a4e35a88f0842b0a4c10a484980123bea41dc009192920e61e0892a8f3b0f04424436f8f020dba3acd3c911c91d1600492c08a971e142a5471d806a511238dc009168d1bfe0048c528de31ad44284171818e05c21f7c6f107dd168e00485a28837050420d46f180be006235acf2b003110f6106843c8c1f0054378458583da22622aac3d3244500b6156802c8a97178c894404d80120132175c2eb0b4d14b619783311dc112ae18183ae895303440ec437d86fa3942225c5a111550d6e1ad93c4888b1194225855508d50ff61138d6c8497092c86343ed9b9a413412b90fe870f21bc330436b86ee0dd451f42bb86da2d02150c10903b109c600f88c2849b1ad4504423f8ef650149014229904e141a108c78b11ce196431788ed0805083e08384a882c70f14548413986ee51da060c61d0f1621c4423900e812f1e2c32f80970cb5017e9ba805e812f18c447c88d30e62007a02fc0c100be025c9278fad0272058c10c8a4682c7025c92786350cb608fc02f80971f5a04e4a7280c126e6059c32d860513ea018c138824c82733b1404b40bd94320dfc58a4097817a08a4134865b0272080c107822904420fbc30c927f043e4c8c10880bd00e2058c00e84450152108c24b945116424d5c8b6850b25aa145c04b844f235508a6108865b264604e405e80c100be27ec7278a8f06fe446422e844f092e05bc861420f827202f4114826902720844a07805f017a5394991865b2186083c88c42298cb608a4115823f930603b209cc0bd04c24c8c10880bd0182017c48089fb15222a3c0f6837f15164dcc4ae8a7f1bb604e2108c78d017a017c991865f009a18cc45b878d0f3a49b20f0c97703bd02f632d862103c202f476280c3077a0e1205ec0bd03c2196c12e80ed08ba4c14445805f26f208448b883b3282a2bb47a44211817a196c12e80ed08ba017c881821105410786060805f151607849ba8a9083c3017c06089fb06c6372a0e0c1110e89059e15d8a18817b4dd405e8263047e4e1405ed24f038207840e281f70cb618140b380bd0c42018c1b1805f06d609c415d436b962a0ff458b427190ce12ac1fe852c82cf196c310806300be08fc038827106d62c540b38a1886d7017c1b18063070e0aee50f8dd513dd09c632d836300be1e341089103009a22dc1ee860f06d508fe1b180c100be4dca0e0c65b0c4208fc05e83630cb6181402f82710576070458b81ed07f9070602f82bb0f0209c40f7865b0c321814031805f01a6184c1f683fd14ca02c437f81c121010ff61e2858487db197c02685a685772c741e2883884e3441c50f413983962a1205ec65b07021884060805f249e29f43c6865f0c662a0c05e804d0c4e27ec481890111fe1b1c32d93050c862a449c783c5101647ec15e82bb04d624b433182e31faa3d1c8278a810b6a173c1388138870f0e1c0998ad924662b7a1c3c1550f7a203c4338dfd113a0fb21b5c83b272221b441d9125113a387211fc23f0709093658a816795b222740b3423f8cb6493c11f807100de017c1089103009a19d4318862f260a514407780bf236249fc12693050cb618842a58027125a12841eb805f009a1e341b180c101a639b436f851105ee072c9a688bd07fa169c52f423f870e1e3402f865b047e197c1b5845d0543013445b423fa60a017c4a794512512135c1c3878d0cbe01e429e804d00823ab211ac2351e8a360c11f8f24849b0a8410383b2846b093411a8249048e364a16cc8d104de1c7c0ef4225912608b2060d3750182017c16c871a8183089438d863504664e4c84880c10eca419c3ac871c9163029c05680268f6b241c7bd4759807a1d6238dc71b0cb603b422e8d5504661c6c3da80ed0cb6115c47d47b58e3635ea3b0c39f0d3d1c6e11993230e361c7401e884f2402015c2ee471d8466030411293230e364e4c2cc84970ec248042ed804123be46ac0b7901308951c6e02f822506fa08cc32d930501824e4c38e87612542480493c93a1008200fc01e828528a20ebc1a58ddf0e360abc88c4761846608941c587428e3b08cc112871d264603043b0803d092e340495080c307111c6e8b4903312ae3aca112c65b0c4208921c4c3df11620f5a112c2250f1a197c02f82d9809a196c37380ec844b1e3432f805f009a030432d9265260a08cc9c9909120ce4ddc4968fd505c642da107c45d0b8a24f42064117828a0742060c0c10466045c1c4878b046633fc66e8742822f08cc1128116829b)))) (q (q (ReplayFast.packedGroup 6 0x2d0e0268af10a71264e2fb8de125a925e62d38a1892cf09140ef46bf93a20bc4589410986120c1c0849224858b0b148d8452d843209ca199c59b0d7e4e6a193c33316860c9c4b38e8c864f0c9c1928e9e866725e42968f7706663a2a3ffc7550ffd1e3e4c9878f064e0cac7bd49938f1e264c7b74b4386520c8c1958eea96830a841824b3f92ca098a59dcf03065e3e8259cc1db0eda4672599cee71efe0cd48804b31a33a11f431d842496572cac25f84b11e012cbe75d9083097e41f20dad171075105f60be81b489732cac89d84b91e092cae785913f0966452a594cdb71b6612c46d74b259d86437a57bc4c91fd129a60cb818f09ad04ee007813a872729a41c98f930b623e3a2f9c3e10be626da1cfc34f073e077a09bc6b1026604da57ad057172a3d2a575c3e106092b5686e8b951ef5233601389131199174e2e9940893bf244c047847c80db098c1c5402f805e01b2378c6f1281d276659d89de8de34954378442193b2032c06784208c2b18541c54ad19dda3c1c2178d768de31bc46c3858f241100160ca8004931f263c824417d82fa05fc6fb4ac9a09241e41988f4a82bb35ec1a5815d030d2b1e18082c88d9b1dfc3664ac19d7a12cc82c4abf840a0874161897a9573098c1c0940e953f0d2ca154a9d863219447a14a99a65a46d4a07435386a60e12254c89306a212a254ac4fb24a51bc692a8d870de241ec1644a91885e36b2547c2dd0a252a260e781c703492a0e10680288cef098c1c0867694ff36247a5907504a236b24a1ca7d024e04fc08083608c8319040ef49138192244a27ac2f309e914863ab852087331d541cc44f5883213d243ac875182506664a18ad4832306640c881d894fb00345e24641887a190253cd141228e12ec8854a759ef2423c18f90e28cf719ec9c54a6d827e0d824dcc653137129a61c985bf0b6a447a533c7550eba1d940f04a4d967a347c8dd431b9b1e0c6c6c0494392862baa523ca47149a0c6c5aa4a4da1520c5c7d94a47a1fa424c18f8f7c8fff1d743b2876903c10e9e3d685aa861b1ed43ff8fa906663a4a122c5ff074e09141864a3f834248f2517c567034d27f64238738936b27f44da47cb81221f2a50bc00f29291a7e080869e8dd7002409c46e58a2214f4285410b8dca042c3c6804d0cbd1b960858a171dbe1e3435d86e50ce609cc02f801900261e3435d86e50ce61bac02f80190bd21a642884a1784ce255471749ad8e4215622adc1330ab5058e1e081628f9f27bc1b68a52856f0dd450c425f8a1a0adc9a4410b84be042a11aca19143a27bc3e78a168217042c1e6851704e62a72085c267046a28bc02f83cd135a042a517c0091c5d28269a1941693e3026c4f8410b80d2042a503c3751651001608e818d000a009a501cde715152806349869b0b5525ce6e183351ae91e6e2dd879b041525561b98972844b10f4112441f9b0e107a3fec7fd211508de53f8237150122be8b488af12aa414a4fecd792075107e139841f2156175c1af47018e0211924fcd36d004d276e0049204937307b47354993866242ba4b9c37512e51ff6865831f1edd0f361e6899306fa36fc3fe89b893270f342a18992879b0f3486149bd8d7232f21e6c1d31f22486412a837514060f34504871512e50f3600483cd1bcd26e60348a8f00be4c0486749af818646c24c9c009207d25e64bc8f6892ab0cac7a3425586e60952155c009055522be8b49032875b0bcc23d409f875a0ebc13c809e915739ac1f8878116b921c62d088aa90cf158423547ff866230ca3a1cc89132519a63348f5e8a3b14741988317213114767c9831b1eb50ea61d488ae886721b47c0424d8e4e1c7c1d0420f839a219a03cc07b00be083c3ff8078841f323c43880790a3a26bc427845d00a600f4900820f08261d0c83893e7131240ec22d907720f21d3483987110499083e28e807900f6039c42784d7135e41c436c86e127ce116c02b8f4b03f6117402980e500be00f4900845108fa083c28884ad098a41bc83a907920ee41ac839944f000d083e286850b081a083c2c9894708663952438c07b00f2017c3ffc955109d10ce28684328a3b01ec02f8079109e255443889af08a24f9c03c845b08ba213c0298057007a480428c87ff071612b42628a9d0a3926be03d8079109e015c02f89551d59269600f819d2549268e35d83a29343017c1a2804d260d26760cd819303b126665c389e11d31012e3b2804a9323163c92e497f8616248c34f495d92ba3a1a150c105054125de1f786318c6217724b9c36513f9256e47f88e28a5f3ad42578eb8841f14bc1074651865e194238ec71d1fc9251673a839b0549194618e902a80f325cc03c8650906b0ca47814651906a25cc03d894f28a2125c32849198f121b92328c2af0fda19444ad483592e60abc88c838b0706246436f807b28a2125c3f683e3055e20d43288944923324644b9c97300f6125ca288c8f0ca2221a4b9c07b092e40ec1c5945120e23d2c64786df20f219442e8c3351d6d05362e8814c8d4b19cc35245f99e8a3ac418e90288bcb17e42f24969809a4a141a2495789fa25022e8c9570ba125761998f5492b70ca477c425586ea27ea123c255048e3e924aac04d02da0d124a2c3351df1194680f865100f5250e18d83311ebd25060268722910f251475b414d9e8a05348234651910e) (ReplayFast.packedGroup 6 0x1e1c4d98ad511d20304531833914a20dd414c433987ca4f1c04b86170c3a0b641b189b7295a1bf441c40c18f9e297c52c840110d2205443088970f0e26cc56a88e906fe46bc19c829914b629441f288510c2e18740608a67043a2de2428c78b0e891f3e52c8a5f00be29843c194f510d2205443087bd03de0fc452487cf06ea47d23e7ca5f00be2b545cb93070432294c3e7813310a10fc6176837b07e12e8609a91c4970b01e41e64b798c12496a4dcc37f13712b5656a89ee96ab049475d4ad594be01341ba85a691e31dfc3bc8b1c852b0a54529442788be125c22c825d00de01c41c28ad511e2049453e895f177a3eb494a856726ee3b442138603133523c602f88f108b21464a2684f720e12b5622f84590ac61584519879d056a12b41198ad4969b1e043094b4980f203b259fc07901e12ade55b878316912ade55a877d156d132626493e880470044011812696672e84a744b2b9fae061a576c72308c52a4617c82df287929ce193916718aa4c6c2b193bc85ef0bdc2884a57809a261a17cc05f05f1254628886b912a1289637a83bf022a2e5a4eec28f172a22024e6d035172a3d1239ec7570e79260e03d83cc879712bc5d343bb83be0d3c3cf420b8066082a172ca9120ad06d62b381ac82cb073c5bc410da4862c4205dd385021a06d41c083bb02ca0b9402f81250176188c2b08b4701da115c1c783cb04c502ee0ee805f01750b967d680ed04c6077422b845d043a11fc6b94165a70a04340da83bb0702059430d862305ca1cb439281dd167d0b967d680ed1116098c1ea8b4d157e48720b2c05f10e20f7c1eb9185016203ac0d0818f1f5a3ffc0b28463017e46b430082e4929b159c39f43bb877603b22e4c0fd0a210eee0da810d008602c4090812508362e14891879d04c64cb44cb42f781864c1c17b877a85ab1dfc2e4427f926229cc64d83ba836b06d40764185939a51ac0fb818510f906d613f80b105aa098c445845d070a51741a593790b2a0f2c0628a5703690f2e22f805f16aa260a16ac3cb07bd09fe076810d070a098ca2e80b1024a010c62a888b129a0b54891827f0b2a06d216ac3df100a158416a494d808602c40908103024a137454c8a249133017c5cb8113077d1c3e3878df911311c3e7728e5902f643da2e4c7831631162e004858b16250da616f893285ab18042304291803e321446b82d30e1d0a26783914f066a3e92086c10d01d906d67a4829115d90436058810d036a0e0414482630d120b541b4940f1aa90da63c4805f043a4a1458585c8836b0a240da42d588ba116c39f4289821a0a241ea86fd0f120e04131843d129a0b544ee836908060c24942942893bb0a241c0894d05aa098c08683d50dfa1e244db804d13ba1bc46d549dd88ba409a4a6c289021a0f5437e878904c6080c445921d011a3c844db81df05a61cdc22d89e68a67023498f43cb9116098c1ea838522e2487410c93788513098c1c2834b153504361ef8b2b05121e741318949021a45c49b0840313ce11441c7925312990a264ee86d90dc20e043ce83df1656098c7a4888b23ba1e7404c845d08a2116c299828912d6265a144c79d05120b0c026871b16664e7c1e549dd93ba2cae1ef83a88513259c9424165a0ba17140b28b87051112e659584b897431e142c24a71959a0b7c58d41b5836a098a1ddc3bb078e0ee45384b9780122e5a27bc05f09ed0ebe1d7875d11ae4f6a1dfc00900be0efa3a1c737247a1d0a570c5cf042d28de3ce8a368deb002457044f78012013457e930709ed0b8617086f50e6d09c60d0827103211ce63ab875f0e712b3e2dd8f1516c127f6567904892df171c36e88ff12dd10963d68424884f3cdc9da84268b93007c2e489fc973f01340c3496980be25a25cecc8b23792e5ea378a6095c313dc57e4a5788ae1a248ce43bb94ae0eec5704b938b1e457a5c7c01f108e23925c6cde715f522fe58985e11629142e3ff850a86370c6c18b83311b750f2e1e58b169077150441d486d93262e1a3fac8bf0fe910ce4368e9b086516be2d78fb70b6e3ee22d7c5b50b6216bc7dd46538bc2194a48ac05f12292e161ef83d50ac21bf43a64545a73e15125bcc1d5021e244a0dec1bd01b52dde13b8ad896e300248114b6f93260a5a127c78d049d2db605588de96d70c5c7574b67809a48d429c4a7584324d0a28ec51d14e92bae026853907ca077a328ceb30ca23d1a44ec019004e227405a48f595d623d23e3c0090f8d0e9e3b383a68e1b063c090424fa626197a125c6c30e19091e12782470495093e83a8f4b049e40ea5b2cde51cee035c83c4b5d91da23443864b598086049a59dc43d04610cbe7a59049065e3ada573c1f1250e036a07ec12727d203f24edcb3b21d9227646a810e8a130f8c284477b8d6a22723b0c7530ec1180e1e08aec8bf71dec4ed45878c06161a162c5fb0589257e103895e9303081457349338032017c499490f8032017c487418383ee060a3d7c0a713010ec63d783b08a131e2c28440138026196a13dc20504f525c61018970800f12c4003429d81ca0a72586c3e304b11d863af87608e330f1438c4545962e2c342a28a5e82e7195437d817316212d564a38b46969f522c58d4b478a4220225a2c2cf15e2073c74c41ab91aa06aa46fc11f023a009a0bec17d11bd03f607e850a8c0f297c53086071365)) (q (ReplayFast.packedGroup 6 0xa0c0068b870b8a180496a937902de03b45a48239084e0e04519879d02ea15a4495899a847305bc04e921114660c9a0b9c5f717fe0a0c96a80150dfa08e40b98517047a0c343968fd7237a11ea186c23d0472188c2fb828327264b5400e8015040a264c43482b5a2da16ac1108308847b05cc11c85170bee0a0c9c9809d02de097411e82dc82fb05f415a829485bb17dc141801d0fde0c3211ecfd705b905ce31185f705064b540b9809d0dfa239400e816f04721fbc7eb8bff040a239c5cf89b6847302740b985f7050605bc5cc8239047a2ffc52c423d868a053211cc09d25aa1bf45ff85f701760d141c58b2b11c907863ff88d10a2d05ce1e7856117fe17dc141873502de02745d881730e46013438141738e5617dc10287650d8207820b7cfad26f207dc11e409d8b862e1c04e85c30bee0814393816f0b5619cc0b9820d04720b0c43641738b32170c10285f702de280420685ab0ce623b403c806f013a2ffc4c989750186199402685191cf905be2e1859b0e4e1c7c21e850526f2166404e85f7040a2ffc0b987ad10da0a0c96a8601003a489c4348a7709fa0d345cc816f13b516662e18b87013a08142cc80ed26f23d4c445893f113d16662e18b8717fe25d401b82050bee093404e930710da141e141801d06111416061877a82e71cbc34b82050b861e242fb871f16ba23b49bc88d117fe21b414186010f5a05cc59e801d14ee2fc4a188381169111ee4b2886883c3188c42381e088db361c434441d9b0e098220cc5070a0a175c21142538ace45ca127c63b08f610741c791bf049e11b42c785990c762ce41c7847b0bae467406485fd26d62bb4312424f84a618ec23d8419083a093a2fec63b08f610741c7846d04a6467420c85d71672093c2fe45b58b6a3e942d98f888b6b16d42e0910c8bfb071c0e785990b1e278c5bc89e10c4911b631d847b083a0e3c4f1879884a7094c31d847b083210742ed838f08fe11b456a85170bfa31dc03c45fd8da617f471d907f20da3d347f680331b2e46dc5be4b79a6b60692239cf6f172a42d2129c63b071e11fc29c847f0c760e3c23d919d038e073c20c841d1672167c127865b260a094c2394a898352117c544447380123f8c5b889c30bb6098c13080632522120c5bc83630012278c0d2847305292de62ed89c304c609840048fe306c60ed494d89e31f62118a56ac63b0b3218048d8919c959b4d0c2ed938294cf08cc03c4a658622429a2e5c6330b95120e566848313ad298609d826293bb197c31988b684bf1a5c12f488197c60cd46a3484182fa0a523d2c1cf038e069a3b7ce4b02f63b62275c4df01490016021884109ba136418b8195031a00640558043000a067497a84eb1aa91b8e18b80ab09d5165ea818b1a87a3067c39f43cba9aa2e5218bcd2f0796055c1e584cd0dc6165c147809911020f44004876f0f4a277453090a7062e33a2530c4b5172927762cb809911021dbc3d28d51063e32ca371c0990b2e22043d28c9d0132165c53343cb8132165c3b787a511020f2c5328c9c87971e941e58d5b0132165c00483d1051e010c4ee84ad096a29821e5c597051e0f4404c88810f4a00a42d187db103e002402189dd079612b425d93e91aa10f46119807907a1165e2cb86e303b6072459f46e395060f942cb8021191d165e2cb8d2f0d5f137428c45978f4a1d6c3b486e3008613740929435033a1abc2cb807490eb0f84301887495071db43ad865e94cf1dbc532c31f18fd1e963d293d707c62554014820d07ca257464147a58052083469793ff04c1048e02181230f4a04ea530d3e91a9d1e9607380e50f4a2a0c43445cd89ba04922cbc4dd016207dc20685970b1e2984a17805728be13fc46585cd19ee113459c4a6189ba00fc61485c88643298426e840d0b1e30a4190851094c7191ca744321807e0c8407e4a6182764f6252fc0351801296e4f1805510d1205604888148e1b021462342c588f60b1423e40ff81fe1c32132c2650799296605d826894a70a043e5450394ce140a528c5c709b61f9a10bc131042d292602384dd263528de2e1912b10121f342d24a29807e46524f7c25d00f124ae02b850d125601d24aec9a1138523be3c58c0e8e071c0c477895c9367303c4cac04d00f203b422b845d12d24de40618995260d26260ef8559263206ba4acc37706ea28a2143c89f050d24be39c865c91b31d5446c491f8dfa32da474c539030d16462cc859126322562320c20d00521c8498c8640910701e4717471da08a38d438e903490d3098403c485193121cda08bc01f022e45da105c0332806082a40ad261058a077a3e7c6df26dd1c3e621888317111b3e29c8a968d5f2a0c131460987be28da303c1ad0e1e0a521f9d1dd27764d7219cc73f24c21d3209fc0ab027d0c6602693c70a710bae10680290406247a14ac29513dd0a6635d9330852b297c0608a5514c9030652f80c114920a5402f829913650a560608a4914be07bc53087831cb621a440a83f081830304531837514be1e1c0f784010b4e52b443082eb14b60a5456a86c5107218243038d13172d0bae2008861295a1e1c0f781350d5e0fca060c37501821e2434b91cf14b60bac52986bb125d0bae52f8787080252b436788610ff60c649a040c194be1f3c4d98299149203041ba860685330dec17540c18f9e297c2008869102a) (q (ReplayFast.packedGroup 6 0x28742f08a1a87c7136c96943e183aa2cda1ecd2410ef500de01480368713227c94240d1805250d406886d0862f0a3403c41e383c64cca174c05f0c7e417c13041b98a1a2e720c0c1131046184c0dc8063234a0602162c1eb05d10ace09a878710450a3e29d8db7165212fc25d8db11ae236a402384c884cf170c10186731bbe16ac38f87270879043e087853722a9090611980791af508ee9c186010589085e0238c54837b019c3df87b3037a471210ac1350f922e820edce7520ee38e47a58feb03af00cc2dd870e8137293c04d8a8c839300a451b404fa7be164c25340299a5e076c0e4823b01de0c5c014804f09b622046114029842a076c0e483e5150600a459f8020805308ec0278029041a098c206859300820f749ee81d70ec60f840ed875b07c6085c39b8307071221d211dc3e5042a2a0c29c4217842a013c3b6875b07ca116c4a7865f0a7108562af8c07176631fc0279401063e3272027c029009e08344348214809f0d8c02780290a1e0a3c1f18c07007608ec1ec8ba50b0e2df410b87db0c86207c1c28d2f0dbe32741d58b7712f20cd419881331665085e02780290a1e173c14785b307c6301c11d84a30faa1e4c9f885e6842b013c287828f085e2dca027c3d90ad20f941f0804f2836143c014824100120a3c2d983e3042a02741c286c71a5e1b7c10b8bbb186e349c1058b95095605dc9088d58842f143c01482410012173c14785b30c8e179c43c88770fba21fc2d18564842b013c014820d07c21db47b183e50eda1d6c32c8538809f00a410683e5009e098c4ae404f9846013c1f183850052143c2e7828f0b461f543c987d30fbe018c10a82410b661d8c3ad876907ca1b1c2f386430c962bac1df858b104a536c10b404f842a143c0148241041a09841338c671752303415782b3009d08561b18568809f08540278cc68ad300a4106886904cf00a410683e504ce042c8fc802087b302641ec4565a38e307a2afcbcb0abe31bc64e8335180d157e63f831d180d143e2878bb31972157c61a8d2f09d60c4466a455f986a35742878bb3063e32e2287cc3517ea143c6ae8c6f063a32e2287cc35066a2fd2283c4fb0a1d14162f68ace87b30c5c1ec44ab9abe0cd45fb44a989f650fa250ca092835127e3ff822887ef17bc90988a307ed1266800811a892b017c502447b80be2892220c4c70a31109e81988af1e8e22ec19494491d65100e2b2855f16790a3618b828c853b07dc14e428783b62052102c205050d0fc60f683f0848b1d4c12243cf862e183a078c54701e10ec61c08078875f1d8c3b0409d80be027205ac043016a065418b888e86e330a4372433b8cee09a20c1c20303050c0e1f184a885ef47a445542dd807a277a011c02312850b1e55c826883a307dc0e842c3917a39d214ec2030f5d06ae00f81aa85270dc419d4291876a2a72122c75f048909fe1f18956849b170c126423d838e4b0c48940eb816203ac959942f08d5070e220838e82e71bf42b283d310b5050634b874c81e307bc96e40afa23a017c00c878b0e6e1a4c2f4409f808e134492f409d81e22e1c0a0809f013a02bc3748173009a24320b9c72d0e4a17dc10283a11481050604e878f015f03c45c380af013e02740a0829100f209742138b47260e3d8c91382dc828301e42fb82050e5a09bc0b993791fae125c1c28475164103c62fb89af01e20e7431183de81e3027c2e28593015e02740a0807904ba070c21380f1061a4de4046829d260d070e2fb83810806235c9838f630a0e4aea078d45100f2125c12e85c5040a109c1c2830d08c60ebc04a82fd0d4d02be0e180af0bee26bc07881c50712188c0fb83d504fe08f4161827a815f070c2fb89af015e09fe5ff809f013a08e414983cc847302ec1c141c3a6f203b2057c23901e2070c05780ec847b027c16782270432282c1c583cc815f081427e862317fe02749bc8f53011a02bc344899905fa27e211cc09f170e17144f3417380f20974983816f809a41c20a0c6e9218604e40049070813f027c11e817307ca027452c89b2813f08f40268173013e05bc04e8b870b8a050413f938282830f94061814100f225b411c4141840a3d4c0468140847308e4102830d08c609e48d686a72776127c24c851084ff027c0b9807901860b3c4f7807102de0274102896d088e0b1c1ef8a72813f08f40b980c3013a17dc102804d059e27bc04f85c5089e117447381e108fe125c4b68aa2813f08f40b9809d0bee081413f80790186013416789ef04320874037807100120f94102872313c2246428c94e5223225b4a05847f088e13bc04a86fd12be027a13fc62303c108f611e862302e608f404e827f040a0f940618f53011a11740a089491116117c22b80af08fe0bdc45b930685ef08142fb81e11ea61bf40b983e5013a0b0c6c389e1133223941d8851723ba142a149c3e5013a29620a0c07901ce0b1c353828d08be07640a081070fc109fe0b9816f0c0a27d41498279088e09fc1ea9048852705cc11e809d0c462d2410280ed0d4e2c440378071092e514406183e50bee0784149896d092a2afc282830309420bda149c6fd07ca18fc56689e109560a4a186cf5320d108f65c385c502e602740618fe11d5a01e4037866513de05d683c8f4b065640ea0b9d37902e62e1c30085c502ea118a11cca330f3a266a0bac1730bee) (ReplayFast.packedGroup 6 0x113c3ee8b611a8503ee01d856f0ada12b427084cf1a6e498c69640879a4230942b9843b233621ec41887dd0f521d3c0db81bf0e9216ec1568b61122e0bbc8e3404f8cd603ec247403b809e35245da82770076021c69682bb19ea13042668be48577013c5da845b04ed021e25a8086807709dc0278bb50076021e22d8cf4807709dc6a480871a8616dc0278bb5184a00ec2038819233610dc22a8d2084ef35240438d431a6e09dc15d8cf524ee082642b881d04110aee0278bb51a6e09dc0438d431a9211444298d2084ef021c6a18d490e2216dc0278bb5097633d469e84511a42182c3238c90809f021c6a48d4304ee34dc612804f066a2f92027cd310e220b6467a836d1a5a134415d804f1a190aee1b68d2d0e220b6467a84d127f234f42168b8a84ef35240438d4306da34b469884c3184a0ba467a82771a42491c18f8cb084ef16dc2b982bb04ed0ba62268d210ae610ec41887a906da34b401982ad066a501c1748be486db0db467a838f1a42153c2268d36871f15cc21d882d0f2e32b415d8c2486db00d492542e982ee027a15dc5b7055a20ba042c0850ae615bc80683b8810f0db467a838f17ca15cc2b782e9010e021421c88310f5235242de8277096a00d46988d2d1922002415d9407171605dc5144087810e2ed2174c2e91a410e3e1b682e9010e0e3c6a443b98ade15b48b043a3903a05ec947438f976a348467a85bd098209da1b6c2e9010e35242e28bb51a420db422c8d3686db15bc2b69269105a1e5c42b836d17ca12fc8b0436da7be13442568cad1a590ba60438d49176a0ba42278cf485d334f417483ab10421f746128c4f19210ba62298d3685b315bc2b683ab0976419215dc08524d246cc0154277a4d220a4a2941d197ca055c69840879a92074422b845f08ba31cc6908cf51a6e021c25d919b103208265d38c2483a3324400493790ae615bc22b847f15de3d4c22f86548387158c2ae8b9d0a21056e4c6891a825304a40048ac28253288c1ba85a7164d03ae30e861705b101ae09481d100d603ac558815b078e0ee452592271541056e02f8aad13fe2aac0f6815b0f924a2a075caab13fe07b43e485fa80d7017c094815b00d628f45a8837b0b4d01ae075837300d503ae0fa81ed147501ae02f812902b639ac4098811111201ac51d8a23057618fc13b864f0a7618140e1838f01d628e421a852513e501ae02f812902b639ac40787e303a201ac2f182088577152c51a41d182522a1402f8afd0f0a284c1f8881310ca100457d415b80122bf41768a848253017c37a812902b6002427b804d15fa087410c928506da2b4c04e81d1041a0024509804d01e62bfc17586d50dae29aa0e8c15b07820aea0b8c1d110f9056e0ad8269014a2a5c2e387e701d9056e0ad80c313de01bc33293dd014a39f20add03b06c61ce410c82e882531bd406f817102520aec1d1836302b61ce21d1c0c307460b2404e895317190e8e07689ef20750aee00484f715f608641b694ac8253037c37a8fad13ea05c402f81290746086415d800915fa2bec1b687ca857705c41d1821901760aec81d43a381760ba2094c0df0dea3eb4061806f00e2039c09483a3260e13dca62888d030d0e8e07383a301863eb4038812913de02a435382a10e720a8a1d1c0c304324c1ca62876507451ce61ba83651455056e296821906d614440ad42bb8576379c004836d95a60db4509429d8ace32220b8c3b502e21ce41e04171a2a61d441da8171053a0f061e083c516010a760fb80c3053a392443e82a10d4d1d461e183c105291ce606193070592027439c45fd8ea217f2174c0c3260e0ba416443a380de01c41d142bb857628ea3e5cb230f93204c43284008deb017c5118375164e1bd42d3425b8a3240fa074c565007e010c07442098412096a303c2a50c0d1efe02682cd0a711ebe1d088f48f5b53944f889aa87b308741ec47438032098c94d8742868709a407cc0f904c10a8e15183431e160c748534343863e0d0a1afc06d06bd1e7e06b88a08f334a6c13143f79d4a3b7476d8df507ee3b5a3c9c1e705291d8e3b192608ee32a945568d9113750a3e1478db28473044c7714029805208e23b6c0291b71172e01485ca84bf00a412f47698052294a3b3c02914d11d8e01487ca8ec300a44c445038052140a173c02905cd045e01481168eb700a452b40bb805202ea1ddc029077510960148424830b00a40c24271805209c203ec02900f91d4e014896e8e4700a44ad46ed80522d021cfc029073d0e9e01483a68a4700a429146e58052259a0c8c02903210cee014833a8d3f00a434f46d3805226b21b8c02906e109160148244844b00a411242a180520a820e8c02903a11b4601488fe8c9300a432446c180522502344c02912fd19e6014899c8bcb00a42f246778052278216cc02905b118f6014863c89e700a427941838052060a29ec0290a79192e01487cc8c8700a44db460f805225d22fec02912f517be01489868bd300a444945e7805221322ebc0290f59156601485588b3300a43cf458780521dc22bcc0290ecd15a601487228acb00a43684529805214a22afc0290dd9022e014808a8a1f00a433c4129805204a226bc0290af1041e0148106895700a426b4275805209d212cc02904b1090e014824283bf00a40ef41d9805207620b0c1611075128e46a88fc87cb))))) (q (q (q (ReplayFast.packedGroup 6 0x3d148238e35010600cc31080a30f5220841d59035004a011c080869f288e0c04489892283af064412980848323019408680bf033a09dc4574085821a02fc0c8819500f2090c0eb80850799075e0868191031a06540ec807900ca02fc0a18383053e0b7a0c8c065017e09dc147814300ca043405f838307161aec0c881d70cee0aea0c8c38300f2064416fc34d01c10aee1c5807911ca1bdc37e944701c301a407041d783ae1482147c14304aa02fc14782bb028601e416cc0691b4d0aee607926b13850a3e032810d017e00642fb828f0dfa39241e98101115e303c02688ef0c3a1eba147c0650286043405f8177162201e403f801d079a4f6412a8a7d095a09dc80a8e3514be40d2048c09116210a1e00488ae82bb010c72492f702020c049bc4143828600240ba4143801204340a187650eae1d7c0ae8197031e075c0ea822f03aa1d9403c838307160d840808765001232149ec8fe0845f121411241d7821a063c0cb875f0eae1d9403c824303b20e0c1c58147190a4f6431e8daa82bb050c2b385208287019408680bf00320e0c1c586bb0f121c5433b85690dfa1a7c0a1850901f645cc1fe8b6e82870e2c3c4810d07061c5437e869f00ca1aec33b8143038a06541b0829716de089c585414380ca188c1c58789021a0e0c38a86fd0d3e019435d85690cee02fc00c8b8f02ba2d141b08b6f03aa050c02180ab1345057635d8ce1044e32145b7800500861722032c10d03d2075c4a68197034232240328e7507060e2c38a87890ec60d440ae4065821a25340d08c8903ae01e405f8065023a0e0c1c587150f120b641d78069181e0382032c10d129a068464480bf00ca303c477865880cb25341da8079017e08bc5428afb13964a0c405880105be03840328a12845f043403c894d03420a3c05f806883af253408681e9017e1c1c0bb83d3045e0a1c3c488ef06fa3d1482390451c6a00cc2df81d71fca488481c870d23450a1e1178255017e04340f483d3034248f439b8287032e05dc6448079079a0aec17484dd12f90ba644189c308d2495406382e0857701e41e68243059a4f644e1871d208e410425d9034850f06840cb9221050e49841218015247e0f349ec8468845f04340d0923d03d224a448c8542821b043400489068427061c1a5814c82bb1d741098287059d043615d83d3017e00640ae8c0f1386013447787450e4a148c33b8af1045e176408642d9a23a19820aec187017e0aec1da83d305ea46ec8c682e903e20bbc405880105b205341c18a6702b90bbe1f4928306e62a2a174c9d1138e273c5a9928285bf0f4c57183b505ea46ec1cb918d15f10b668568a8085772534381829f817e09de3108c0e845700243814209958214bc75e40ef8b521a5c48c40df81be00241b440bf83ee02c4a288a2f0ace07dc05880ef017e2d24076807128a212ac4af8e490412030c06284970a5208ac9f4918d18bd08ae46f80df158a242449982df1d5908260fb80b101de02fc06180c5169203b403894510956125c104856722e60a7c1e988f70a524634484822b11be037c49982df05b508ae3f59197222a119a104d40118924f720f4c19d07a1074631a83330456042a0dfc44f0cad05fe004817f151506de004805f143601341df82ed1a2627ea0bfc2ed1625048e3c188a503d103ee22e8044810f0e0447a4085800a2d62022c78d220601344ee403b93ae019c50f4035807634c469e8035085e33d201ac045006900ee07d8123171600ec04280871a6234b436f84c70a0d021e04280870076345468886df088102160438d0d006a00ec02b8d31184a213c275825d17ca324462b80851086168a091cccd02462da45c8803500760ca4188832316c62dd45bd804309be3132091cd31010e3434612805702460ca45f24123806a01e401d84df26b6269409180a7051903ee01d8d3101f64f9c67a40fb9a6200d401d8a51170103d6081804324be26940c681951162230c0a281d8810f34c401a8087008b01141f1803a810f33d42148d3c810b12dc808404fa6b609a201ac085007600d45f2808709ca03ec04280f5080a119407a8d43007600d45f28087010a2ed48c18d2d009e21143ee8d3d037e10bc6868b8b17e608cc5b08c2481f732c40808d3d085e03ea07ac035010e0744671803b17ca15ac65884e51a624fd401d86df061e3332043c03517ca021401d856f0ae215b40438d43041205fc671873104a230946968ba7103220f424384891782198c07a8cb1174645e4a0984df236a4eec5ab417f841234dc0428bb50ade15b40bf81b684a3134c3388836841334dc04284af1a5a34c401a8be5007619c42538d0d095a040c21580fba6562e2a043c085080a4a6201acbb5010a00d42b7856d01f6350c0438d37097a0e8c44840879a6203ec69e81bf1a1a00ec0438d2d09960214338840509f6346c23241bf8852021207dc0fb1a7906de104855081f7021c6968085176a15bc2b685b301f634dc25e817b1036514a07dc0850076170c39784cb27c210a42178d311a1a2e2c36d805709f60fac2124087976a021425b9011107e1e5c4158855103a48546a1856f0ada49a4690845322c234da042cbb5007633d4a0085c717ca34f407d93dd232e2e2c612800f085a34c41288d0d095234b40428d3708b211340438d42810b12cc0bd856f0ada02142a88d2110b2) (ReplayFast.packedGroup 6 0x1942b3940108d5019604b802500ca013404280e1020a1ccc03f4105804a02fc00c867105e6171c23540e1880636548dd4085817e00640128065119e0214082917104d203848dc8f20820b019404280970c6e18fc13180e11fae06d2070c0250ce602fc97b813b061502160128097017e0064032863b0c6e2804467863f02ee39241ca80e1010902961078733213502160268e750272029404240e18686029602680a4812f0194012811d0b26171c0828097020e06740704107820a025c0cd81a3017e0064012863b0c6e280446784790cf21dac08386491f8e051c0a2808f1c4d041631f8d5325ee0c2c08285670e7a11e433c40e1817e0064012863b0c6e2804467804d012e068c10480e0823b02fc00c80250c7618dc50088cf009a0bcc3388673012e068c0ce811d0fce08220a1c86904c90476339804d01c30dac05285f8812f013439e819f00fd019605f809700ca2d7a04bc065009a1d7c3ab8025017e0064383817704c209a421e80550ace36548038e75237e16e407081390d1e025c34a889f23e211a2070ce75206a41147f28e350dfe1c3a042c8c70e3901962b38d95010a013403240a5814a1632042c5670ebe009405f873d0326066c0428639074a022c71640858e7a066c0c980bf01c2098c042815881c31cf40cd80bf0326022e25589e2810b098c65d808b060501fe328829116d63a1a03ed2f714fa4dda032c70702ee119c91081da804b009405f811d0a7201940ba402580ca00945ad807d00ca013447c8a31207501f62b3807f00fa021488e91d6810b021403fc56700ca00949988219247a0e641e98af080fb019403e807f146202141da90c9218e40ec323800929d1021603f8a3100fa019405f80190cee188c30d81e1218501fe03e80650ace02fc00c807f05a619da03fc78910a101f63c78065828601fc070808500fa01940128567191205240aec1c714ba0b3a0a4c1a714ba4d620a1c0e100fa0e1405f811d0a7201fc1e983b5010a01940c3821323760d3c1a681430ace2cbc276917f1719050e03e8065004a02fc28c86ab0f322a8a03fc0e107a60194396872500fe1d941dd818701c204741e9807d004a02fc5a18a5d0a7101fe070811d0e4a02fc3968aeb00fd047631087c10cb9038604280650369021603e8065017e021407083b500fe00244f5836329d2178414440e1929a021403e8065004a02fc2b380e10e5a06a43818b670709038605f808500ca03840d4873b0dfa3d4c3df870281c301f405f80190e4a03840ef810989fa0e12070c04d00fd0216310878b125e31e432c407d80fa188405f807d004a01fc1c080190a7201343c4861b0c460b4c3ad867703be166c10e8b45048a042203fc065120d01f601280bf00fe1b64070811d010a159c3c4801900fa1d0a042c02507021e240428593060e019454d411d853a02fc0128789010a0e0403293c70b3223a2070c07f0db21e240428025017e0064a7d80e10632013432182750dee1be41ec40e180fe53ec36c8025017e006408e856701c201f610e807c823b1e240428025070202fc08e8305153e298208ec065030d038664482cb059e031c19c40858dfa473203fcc850ace48f2032c06500fe03846428084821b17a4131408580ca159c070894d1912009405f8085070a19741318e2d0a720d2c49b40e181c21abc032856703d211aa070c065129a02fc042802500ca159c4a68789031e065c0f4846b27b2137400e84d701c20b8423340e1819e0cec2c793de810b1d9c9ad407f947e2362034c05326b5019603480bf004a00640bb85670c42186c3118085095a0384290839900ca0e4c086878902e62e3c137869f04460874002899311be14e4161807f0a3a297c136410d80ca03848b8819880cb159c0708521010a188c31080bf00ca00941678539021a0e14131929115ee41c2086c3990a422e3c13192910bb90386042811d0c46186c05f8065004a0f4c0cb818f0e5a1c940ec80e10956017413140e180324d6c07040858c46186c05f8065004a006404283d3032e063c396872509ae157c0ec943501c3098c1a8843d269a0e140a485ab11a22c7c137408580ca0214048c043032a1592042c56700d2118c31080bf00ca50d49ad80850f7e3f82042c5670a420c3430086fd1c920b3c472917080d31fac26e8069010743b47d08331228d01a6268806509ba188422e844f00d2186c2e28025017e00641e98197031e1cb43928b1125aa076400a84470a7a140c3b48219069a13f433f877a80d3009411980bf02ee1efc041406580ca116405f862108ba45cc1e9872d00d1020e48490791e9638e483585bf041501a602381cf00320f7408e88db047a14e40c84065817e071c01280190ace188430d862300ca14e402688db13ca155453c8b4303c2146410e8677171d01960328069033a05747a984a480d301942b3917307a6024448440658ace0094119905720f241cc25d8af4804b019403c829f0dce01940428025053e01e40a180bf0ace45cc1e9808307060384034834b237635fc6d48b291af62e52041c065010a159c8b987250e5a0f4c310810d004a0a7c0ea81c7039e02fc00c804703ae047404141d780320c0448981918d120b5a041c383263613f41178360804b050c12a8065017e09dc032808503ae0f4c048872d021a06840c88143017e00640bb90411fca)) (q (ReplayFast.packedGroup 6 0x285c18494110e661ca439082070d461aec5758461011e3f8203fc04b00fd022697c8eb6809719cc0068097142e0c241cd87290e42081c34d808908a2136c0258aeb20e1022634d8673001a025c50b830928221ccc3948721040e118404780b3181e02241d08aa91d59022622180888167081c047869b0ce60c24394826306b208642f282b4814b09841a68090812f00343398a17061502460fc8586811314f46aa407d8ce6081c2358f950b8e0bca012c05f003221ba006c00d017e01e401283cd071601f400c8211181e41c2012c07d001a009405f808907a6534c048807903a6025c2a1903a812f0ed400c86950d1e1b4c44f8395025a280a048c01901210226012800d29a601f405f8019011202464c58c0e8113009400694d300f201f405f80890a860aac16c408980fa1e240448567123d0226006802529a601f43c491ef0d2e109c57285671e9e0c8c820407f8b8e1f9a03ec0250e621c7c393872f001a02fc00c807f035a45dc044838307161c540e08697074a23b4a1a807d203251249da4089804a1cc4397807f22ee06b400680790b861c7c39380bf00320f3426f876114fa17c4044868f16ba00dc123937700fa104c14b9449046d0226012872f0e6201fc0d6800d00f20f3426f85c30a86144c9b782470d7a46f4724823680ff003403c807f0112150c22e8f9a8113003403c807f079a00942e1871f0e4e02fc00c86970d1e1b541d380b311d501fe0068079004a0e2c14f845d0dbe2a5a027c15b04490036012800d017e00640878109012e4bdc044807f032a0634021944903b2159434b804f070a0d441aa8d8d14d901fe0448109012e043c012800d0e6202fc03f8091027218843df893c81231a3c01b826080ff0224084809725ee00940068731017e0244339860f009a01fa048c6210b861cc438f872700321efc03f83bb05e619d2044c0910212025c97b810f004a0034398872f046602fc0e381a90112117402186210c36115c4598fc7014a12b457a40a58b861cc438f87270e5e006406881af03be233c08340918212025c97b8025001a170c398871f0e4e1cbc05f801908ae3f1c04880c7019606a446f80a50c42186c0d78aeb020d0246084809725ee009400687310e5e02fc00c82cd01c223140484109804a0034398872f22e604740a28765059a02fc012800d0e5e1cc40d69173028a047408781088293098413480551675042633687650b861c7c3938109009e1a8ca1a82610cc22cea027c233095a188434b84e70f7e013a084c0190dae04220a2c025001a1cc4397811d25ee1c7c39381df009a051434786932462041e28c8106828b0094006871f0e4e077c02685790e621cbc0d6811d25ee51248bb85c3017e00642d585d504c2098c9da83850dbe4fac34b918d020d0476012800d0e621cbc0d685c30e3e1c9c05f80190239043e012800d0b861cc438f87270e5e02fc00c810f035a0a5c08ec5f7023a19cc8bc8981049a17541258d8d1241047600685f7004a1cc438f8727017e00647248993050a04740ef88c514f904762fb85c30eca19b41ec8980821f00940068731012e002425240e18b8600645f481a9059a395444f821b015602cc3388673113902962e1871f0e4e006430d8b5c812f009400685c30e3e1c9c05f801926f23d4c2fb8b5d1c9219cc4c0821d0496212a042c5170d8a041201ac0350589019601a8214801b003407080a50af50036012800d0d2e021405280bf0722281c17b881301c20194340811d0132043c5a580970d520414824411da2fe0a944948517054e0412087c9e9037a2912082c7290e42077a070c0a5010a00940068697017e0e4409c82f71026219420088ad0ca62c4a052c085017e0024012800d0d2e27ac3c081390a72159c0328681011652b420083b5076e218497888970e260dbc4e98ae914362b6c9dc89ed02d24cc4088809902ba069a045c0090d7d0216032865c809f04e44e6400d80ca19742b38065004a1a0405f804f0116003408280a5076a0f4c39481df010a1aa408780e107760974547858c821f04e41c88b9b13d50296045800d0272013c2b380bf035202945b3838511350296006808b009e159c03280e100fe06a40d68025263245c49b782cf0b8e310497b8a4d014904160129319172602fc00c87210dfa211c0d681a90b8e32343df807f23760296104915317190036027856700ca009405f80190f121a54347891f001a1c8437c8847035a0f6429c80a50702166403f40a580321a54423826104d2088c4f1400d8ace1e2448f80250d2a019405f801903be192c33081af0d6e1ae413082690b32015411889e3009e159c0328025017e0064052800d11aa24940e382cd244209f408788dc801b159c012800d001e0104a1f9409231a1d0462f408b809e159c0328025017e022c082808d035a1ca439081df23720212082c0ab1ce9022e0328025017e041473a871b0326066c394872103be022c0424105820a019401280bf050a1be498c86d10ab209a452d917e820b159c03280251c924bdc1e9891f0aaa2514046878926320a0c0ae933714620aaa027c04f286a009403280bf00325004275935b023a1a5436b864b04c609d4670821d0209047671686ce820f41f4572904a820b14e47f7404f817e50d402740e18272096a04bc009261d021613482630c960d4a032c025012e) (q (ReplayFast.packedGroup 6 0x1dc02f817f023a04ac075834505620024176812300d61434543812905660a52094c07700be0d144d08969058201e47ff4123824601dc02f817f025626841a28969058201e4004887d093a0a52091c12b00ee017c0bf840110be1f0c004809901620a54091854907ce062208ec07700be00241be812b0252050458c8781023a00240964141825604a403b805f02fe00241be8783023a04b60fb8181052904ae03b805f001227ec1768a1a825301dc02f817f13420834004812902563a04a61412b80125272094c009151a2b6c1458b18823b0e2c03b805f068a013403c891525c226844b482c126da06dc11381830239048e08a854902450476004829500ee017c1be8247156e0602075c079079a0e2c03b807901da01dc4b48079079a047464686d10bfe488402f8345132a0024a3a888b01d6116c3a6853707b6252c2a283ed13fa2a3208ec07700f20f344d0805f068a01344ca8009023a192ca3a888b01d6114422d874d0a6e151447d89a8823b235c37e870500ee01e41e689a100be0d144b480df009a0024a3a854501d6116c3a985db135103ae03c89e681b7158428c40b991c609ba03bcc0f0cb6270c00480b904aa013406d82af02da01dc88c40dba18e00246de8f9b04ae11744da40b9932a0d8c4e18c0f19fe002405c8f2d13de362205cc1631ad502ce075821080e701cc19f897280e7360c8ba8d6e80270034009807301660d8c09c83d7050d02ce059811d06c6196c98282610442083400981390012017c4d893232596256405c81690c32281c1f782ff25760ecc1da826b057247ec40592828167004c518407386c6004c5188073023a00341308b5b0252196c279875513221a84655826706ba158c0e681c503aa426c96180ab12e101ce009811d06c6017c00c800d0eca28c43508dd900e6258446f40738c6a0d8c00989591462017c4d880730c5e047405086270eca02e41308269041a018c15e87f10f66017c32d826707220d7406d8099213501ce009800d2615004e08e836300be00643c6865b01f604a4009859b0b42164c4b180730ce619bc09580b3157904ae762878d06c60522009c05f00320d8c009412986c6047402f8261193e09a208ec65b06c6150c3c689550d76070429885c30d7614c402f8019260a004c1a386730665043e0fb92f5003e22c40d6811f03550426510899e815f188432e893b015d041e311861b0bf9041604e928481d317ac1fc85b10b9e07f434591ca81c304143d5864a81a300243cf40cb925a40ea063c0b1030902fe09281f701d102d66f38b128167426c27f81c2814b07c45cd409f8076120a048d1b900d24d6c02880b4810b017c00c88cc80ff1e543d1940680fb00fc9ad806d8ece0482025cf2f13c5007639087310e521ccc025806d02821a5403e8661003a3bd4006807e803b19cc1cd8c09003a081203fc04d25f22d5203ec06d0d2a003439987210e62050402586730e5245e4a348c4b061247749b0839b001e005c21291971dea4be469a406d809601b41c28a4080db012c0368105069e0d640a1406d82de012e3908729009601f4394873300fe017c02587310e4219cc103809105e6227c03681410dbe144420f8d6904e606e421e91f10ca901b628b8519195e175ca2f841f1b0e01b203ec6610109012e02587330e6201f426d846a80fb146462593fd0ce60c2402587310736027c2ba801d07a60e3439983f323ba45e439081410ab24be403e83f6813f1ca439986730612005c8ee94690e621c841038a3102821a542ac82f306e1012e3398c4b07360f4c39983f322f21ca43988721076a081c04c804b27fa027c51889550d2a0e240a4409fa7fa0bec04f81410ab24be40268eb0813f0bec14a8235012f044c76c407f8e6201fa048c69b0d2a146203fc07f00961ccc235407f80fe022600683d480ff01fc33985c7040e21bc32e407f80fe003c2e38089232d023e3b790c4811301fc17e839b00960ed434b84db1cea539483886c929d101fe33985c700961ccc394820708ce01fc43781be80ff1ccc02586730612119c03f839b03620034047804d00fa04ac73a809f099e0222047c7330ce60c241cd85c70e521c841038661020a0e842c8835909b6102c168853920e101fe2e3804b0ce61ccc3948721040e023c21e807e811f0e6c02587290e42023c2eb86c30bba013412087071c7241dc7a585051fd5023e33985c700961ccc103807f8b561124233404b8ce6003450b83090e521c84103804b00fe1a541c3407f801a285c025808f0e52469c3398309282206c403f91db06ae0242047c7330d3602ba03fc04b012e0e6c8e18729001a469c3398a17061250440d887210d461d142e380a50a7a0b9c6d5404b801a025c50b941107360264399804b22ba01fc0598695017e49549468539167a0824094808f18ee0904557837704822a145578aad13760aa4424877d017210bc573408f80fe1ccc0068097142e0e6c05f92550166163c33983092822081c1a5822d04d2023c23040bf81661a5403f800d012e285c025915d0ce60c241cd80990e661ca439083b5017e0d2c1ac8641265e2bac03c83cd03a61dc41048a951b5502fe34a8a1722ba19cc184839b01321ccc39483b5048202fc08282cb073e1b1429c8261245608243b840bf942e1d944a38ac7059200f40ea835e816701fc0258673001a) (ReplayFast.packedGroup 6 0x1dc689800901820dd450640c1809a01dc6899307020a03044f78009141a046456c40c18012013403b8d1300be2b6c0968add0f0a28349429307043a030c08286b501c2043c00680c10f12048c089841707861a5c314881315b21f1456b410f8012013403b8d1315be28340f6810f0256480a070c00900ee017c56d8a0d009a02ec39186810dba1b5c32580e1017e1b9417586ef08662b7c3238718825b013403b8d13001228340f6837f021e2c0c095c81310ca100456c410f80ee013468980091b32002400683c515bd03e69d387f9112a0dba074c2f115b503560048b4e81974d6c1934075a8da525a025c20701a9010602093e721d901063da804101221ed406584e309ba04b403c82330289010606587b509c6134426e804b008201e4037810f00ea10640e281d504b101d606587b509c601e4037810f0082007c03a812b01ca039c1468b0d050101d606587b509ba01d402f8363025a0a9487c90fb14c6412a03dc0f900f501d6065807509ba4f9c77190f5065a42ba03ac0cb01d2139c03a40e99dc63df419490c280eb3df487e832b2185012e065801f028203a40a1807508120104228845b05e611c402584ed0936124c4898b3080971144238876500821344469804b0202174c16e4075828603a40a080cb0082007c262840908a2234c238807900ea035607380a901a9050e0a0804108a211c494b40e9828204b40658041003e4f9ca008cc30b8e1384228847101d2093ca04804b0eca050a025c2290152012a0a1c01f24de2334114849f08364bc4655414181961024065814127ce13743da414180f205040a49401089a050a0a4c141089a08cc0968145854a27f487d8e5921ee43f448e8f7c828704b43034141808204b406587910e02119c2388ee309c24a5c0268934825b116422e80cb21da1374084412980ee0072084c1ad02f903a61d6847d0ce219cc0b240cb81964f7411580e9019601041ee805f1dc6007c03c89fd00de2bf450d811509460a52074c04127ba042403a805501d20f744fe865b2092002439f8b1b16321a1457e40e987ba113422d89fd0cb60a9458c8afd21e643d487590f11f9e1a0c074410981964f7408483b10082465c2c9813b06120ea2084c0cb27ba0c9a065c125019602c404840cb80f2042424b80410212032c9ee827102020662084c04102bd032e00f88cb277901b6119807914fd0076838806d0252042483c84df09b612b47a580cb0dbe29fc00e410982523d2c08484dd0ba104a60948f4b120641d40368dad1fba04a452482d6825304a475b9401021104a6036907505ca171c0888f4b110e0c7481d87cf205904267f0806d80da04245338129025a241c36f801da0ae3d2c75b832f063a40b4339801d241e32ac5ca895329be1dca096c12920ae04240368eb7095a130483c86df0a2a01b475b812920ae12dc83784fb1d5904a60368eb71e964f9c480410982124f9c83c806d1d6e0cb481d406d825a00fc036812905b6244416b412d807e04a498d82d6825313ac1f181098212415a036c03f00ea50d426f8017007e01b456441099e9617042028247021204a403c88691a160154756935b0bb6361c27f80d3025638e4a28818b0eda3fac04e8953079504ae1e7828c825310147f04109910e40ea01bc50f006d036e397873501b6042400f827f22de4122084c56708be1584311861b0212036c39a801f0e5e239c28c87ad1cdd0426395872f021215844be41098e5e1ba430d862301b6003439a801f02521d9423a8105021104a63609070821327d402f853b0c0a5424a728a2d021200243158db481b7430c06d8735003e1cbc169891882474be40928ed8823b226c03c8d0b00be072c14a879d07be40cc858864702372c4c6ea8b1a8233018c02f83750f0e184c2d394ad052a0f14006859681d7017c45f8a190b162c544dc8b1281b304941ef805f0f3a3b8c4fe811881ab1a9c07282a081a3238c37440a387be0c9a040c7890c5101962d68aca806b0c1433d8308805f4c6c0cc402b83ee2492001c32b14c900067788e7700661d2c8a78b7d22a24e8c363800108d6451c53780d880033bc473b80330e96453c5be91510fae21fc869913727461f6c3d387d30fbe11348a5802b000201040178f0b02f6228405180d301aa000c0408075006a01545708fde805f451c017802d86420492000d151229e3bc473b80330e962df43eb887f21a644dc226914722961f6c3d38de5000203440bb85cd1e1500068a885bb0e9639dc6f28b6504920002015d1511cee452c3a58033229e3bc45be86470fb61f5c016887f0bda1844810871721ea00ac78580eb0972229c694402b8e96454473b914b1de200cc8a78b7d0fb61e843d3802b0c8e1f5c43f86112746196c23580650a9a451c19089f680cb3bc40179151229e191c08d402fa29e137403286ca805739dc6f28b650056000c017411b8cb628f2032d07922a239dc5b08363006601948a340eb8f4e1edc0bd849880cb1f5c43f87db0f4e1edc3e9883d09ba1354262858900c9036673b915116c241e40048f0b22222e5425684b7228e44fc8a793a31a821b1c28340659e1644fc07b8009229612e40bd88a1091a122c08d80d501b2147c032407f80123fda018c03102f601fa03bc00900ee017c1a28079025605fc0758a8d06f6002408e9475052904763c3818081d7)))) (q (q (ReplayFast.packedGroup 6 0x2ac41381d9019e132407e83e11b0e045c9da8382822f0e0413182c705821bc208ac5770dd9008618080210039009e013821b0eb102fe08780be806f1c9c01b407f821e01fa042c633010903ce0e280f281b3167c06c40818d2e0202087c08d077d041614d870e81f3023454840f383aa045a077c08d113103a60048fe281b3163c27a403f803200fc9ad805300ae13240ee876701b2186430f850b0a2e038606b910281b300ec00e40d7809a0072059c4dd119102be18a832d1d1102b678590a706260a8a044c87120ba10fa043c6b90e8d01d604483d6807703a403b853900ea086401d4075809a00443ac8101168900ee30d8623001a14e403b804d0022007c01d8c55168a08742f78a01070a459a01dc61b0c46002400682950a7201dc0268011003e31144f28b45043a0f0c2f794e5015a022a00dc00914e1004603a8077007e011c13482630022023405d84eb09a62a645134011807e01dc1318269001201d408f8295009a004400d83850c2a088429c808700ee09a430a8b7100fe0024033803b1699021e284865c803701dc01f82690702098c1068363001201d408f8295008e004408880870036182402680b30b06030435481e3026606ca00dc03f00ee09a41318075023e011c26c850d265a006c05780b781a214e200dc79d07be006a043c04d001202fc9e3862102cd01d60268009007e003c08880b706c6038403a84eb024a003406c86430dde021c05f89a71426287c9e381f10d160f14302823e810f013403b86e1010e0e04131820d06c600240f680d715be04cc0a8803b0f760c6c3fc83490b0903661b186150f8e0034004857d001224e47f1407581e603bc01f80d9009a002402380f9001a01d43508de881f34ca41ef40f3807e01dc13180d9016e049400686a122e2291a077c03f00ee03640708e2d0a7103a606a8067017d036605b80e101b23b1406840d9809a0362070c0b700ee00fc021946b011a02ec09281f7001a241419d86a0816f02dc03b400380061ff206ec78905a6077a05cc125001a48b2052c79d07be010204cc0b9232d01ae3c4825e80cf019c9a5806a80cf029403583790d0e1dd406b800913a207ac033813719e62b6458286c5028e3f8c03b80992911029602f806b001202949a58b12814b01ac2f0859c80d7035c38380a500122c644f5806b2599035e52a80d681b3440c29c40d78e0e01dc0048375271e203c3de80d713a23f8c5d092c9160a21ac56c40d780be01ac2c540b7807e09a2052c00900be27543838b1511e231449d840998132002458a8363295a03641e28b1c813303441b1808d00ee0134004838504320ef416581d501b2035c58b89d114321a1c1e2938f101e1fdc05282f527da2dfc04c8113052902961b086a90149026600480d7143201dc1c280d9162e4e3c406888510261ecc4078897078a02344e880d1077a02dc10c839106c602648b9853b192d035e046839106c6035c326800906c6035c6ea8295009a01dc1c2821905960364046839101a20ef40ea80e127da03740d4853b225903861b086a919b1037603b83bd04321ad400488db00ea1b343548023007e098a06bc77f00ee0e1406c80d1077a02dc10c808d07220d8c0048a1f13ae44bca7b83b50f3a218c3d880d70133026463d80dc81af002404689d7143e071c0e786b5034a044446d92f30d4201d406b85191cfd036667f80d1811a002406883c3078a0a5400680d481a3023404583632959030600480e9138902fe00494bb143502b62a494a2811b01ac03b804d260e087494286b5011a02b405d8e2d0da223b2056c0e1011b01ac006804d260e27bc4fa806300120a54060820d00ee344c082808d01de048c5c182b6811b017c00494e5011a04cc0aa81130f7a0a4c4308401162902360048a1d07ca28643588b3480d701dc05680bf01761a040358009011a01346898c5d01824c1c10d820d01861ad407c8b1d162a10046ea8861052a1fec0b892d9161102fe056806b0012023402680771a26317406093070436083406186b500be0024861851702e20a5408d80f311822c72056c04d260e27bc03b806b001202346898c5d0182041405680630012317402f88bf05aa536a056c009023a435a046c06b0182013403b8d1300be002450e86b107ca539459a8a1880d701dc0269307043a4a140618d1300be1ad4158800900d6287c50d8777143202fc056808d04f209f404a8a0f11c603644f786e901a214340fb94090afd0366061887d009a4a141358009100e0a52056c0c100d6002450f80bf021e2854359813d00ee28640fa805f14360134983821d015a502427c841125662842056c6b500ee013498380bf001201ac50f821b0186036446f887d015a045206cc0c10012036450c410f8012286403b80c1009a4c1c10d80c30d6a106c353817101b30a541b28dd4817f01340618105073a0362035c06b00ee0134983821d250a1ad405f810f0e4602ea08ac6b5124d043e05f80e184d201da05fc077018201349838d13020a27bc0998009017e0d9ca8140d18ed209f428680d0817f018c02f8b1305f237f2035c0c3017e0ac4035807701820134983821d250a030c35a800901c23ffc14a811515a2043c3a980ba821f0d9c76c40e1856201ac0608133009a4c1c061800900c627bc070839d0529038600481151db20afc15b40c1809a) (ReplayFast.packedGroup 6 0x222052c08d252a361c0504089802a42d4044809f9dda0ca47c44089802a42d40ce81a11f12022419591108133007403b8073221e024600a826080e7181400e910d00bb196c043401b80be023400d405980121fca029c0910b15014600a88688063005402880b300e601640288073066a02cc029805d00e602cc78585c5283e00540188329219900c60598f0b08b20054018832921a900c60598f0b0b8a103425680150062002419f904680e73ea40598e93002a0cb47b7405d88ba005402e8e0b1bde0cb470d405d88ba005402e833f1ca5017600a833500b30cfc76c40538166113c00a8f9d00a60cd477f4053867e4302028c01500e6171445c4045802a09a2018c0f70061010606687a50192237a00ac0a7014a0054006805f003a03a4004807f14aa027a00ac0a702523b1400a8a5d2385005605381291d8a18d400a8a5d1ec5005605380a5002a04a4762861f00be0e1471683bd04324d6c0ea827b151100d622792550bee1f9200bc5f711e5005600a81290082002c131821b26ee088c10f806100ba016400b8027014e04a41f78263014a187c02f8019232e11640228673006a045418291dd032e13b48b880d70be501160539305014a0034a0a88b50c06265a020c04100a2029c022838480a3029c094825d0c32029430f804100ae017c00c800d070211d4a7c897705fe06ec03a86030a2e2c92020c051014e04a412e8d6d00ae014c00a800b014a0034982932312ee4ddc31880b5013253e417182ff0c06010205ac0a7264603845514099814e171430c805f00320e143c68098814b029c31080a7014a0f7c3ce90490f3a0f7c02f83630012009c14a8f49252208e40b340a588ba02940588295014e017c1b1879d07be263c92689d08163002400e40a7814e02aa057c1fb04023d7a056ce771486384a055c0b70039029e09480ab0176029c22e809d0162222c0e48731244a20e47a440ab813a04a412e8f83014e02c40318363003a0024021858b021e02463c18090814f027409480ed04ba3e0c031945106c6242400e80210b16043c3c192f30222019c077905b0035026e2cd822101b102560d68840804b02540128aad140a2ad462880f0812b2aec012800d140a2ab4527849d1569009655a802515761de404a89bf03e60f1404d86ad2405026e1ba8a04804b2ad404a89bf121e029c3c4807700420034527809b078e05849418ab310261bec04087b3250203749888025154d029e5028ab5156e02544df807701c6003404d4095814e025455640a7956a12541ba8495093a24e4527800d1575025624a8ab50f0e0dd448780790302031c52740279d5a01f40269103004e4464009807d009a197c3c58d552356025432d803f1df20024055829502f20f7c4cd407d80fa028604a85391d5901f60538d550fda028412e807d223102ae01e89848143029c75680d104c101f604a8d5506460ca44cd807d1df1009e0138eac807b028404a8d55237200f4756804d0276237429c40a19aaa025475680ab004e296a04acead0012355404a80e501ce02c414a85e7021e044c77c40959aaa01e411980d3012a02740564095815e08ec23280951d5a112c23584971aaa01e403791ab282e149c05084450a560dc401387570c8502be6aa80790466034c05640a19aaa01e4685846500e246ac22580950a4e11144a880a0815b1fb42da870b03162612053c0791aa9028688c86eb1d59009e05380d1014e4e0c35a8d55235601e44f7805f01424c8c3188d6d027646e401385190a2e07541f0803d066e1242053cd55235627bc053865b2646145c1c281bb12ed029e29c8d5500fe029c033801a814f01fc1b180630012003407582d5012303bc979407d827601f2000cfa900020072043c647009f00240214029801201941f3862b0de500961a082f280430094010800d0fa1009602180b480432c4c3c38021160e286c09a88230529008650d80211626295401440219626008452a8b1a80430a545898021093a2bf2010cb13052a0dd43a880250a822c3c010912f1631010e5898a1b06ea00940218afd010e0a542a08b0f0122034402785df126252b2048c025010e0a542a08b0f0a7614e408794cb076a22a4a3840878a76003458d853f161e05ac0438539277a0ed4a744087801a2c6c03b80d1011a274c027852d15b6156c50d404f960e108494990bd08222bca021c5490a8e00a414a4025a94600943e84029801a2c6a012d4a3001a1d42001c7fd0006539a011c2a3015a0cac05740218a1a021a00fc0b10052008c027838b004a0e0c0ce8195033e4bd400f818d0086008409f81d8809f06740ca819f00464bd400f818d0dc606540c6819d0046007c0868b6c804b1e3407d8c650cae1a4434c80248047008c021931b033a0662011c195031a029c03c80910052010c05c800d120a1b5c36e94350706008c027866f11c2279a053c091032a010c2b28a7d024e029c0068905018604ec05380292802279a061c19d003e06340ca831701860cea053c0290086067498d8a46812300a4021931b033a00343508a46805302442888029012302c4002402989d6067400f819f031a0654021931b012203cc07a80a7062e076405d80c30f7200a2048c19d00864c6c0c680910b2a00342758519015622cc30183fe815703ec32d40918122010c98d819d003e06340ca8c290a32)) (q (ReplayFast.packedGroup 6 0x2fa003c3810531000e274821709d90006000800b002a000c003801d00ee09846c38013004a033c00d4013802a01dc130932d000209a401f80310dd24d84128803a800f000c00b80010016417402d80cf0026007400080090086007c2f08007229d005e001800b0002005409482611b0e005c00c85c3004241c200bc0170006005409482611b0e002c01f801b802a00642e1835a8033000431288090679004e00085a48007004c0058001003a009c202845d0b8a11640018b870f4a00ba009c0b10026117401e40138016009c202845900060f7c04a400b802a04a41348001003a005409482610026002c006801900fa006c010c6cb0045006603180090042103c01180390f26515a009c0d7006d002e09480150f120984311861b0032002c016401180221fa2003c00700250116003807a8083001c05b403f800e00fa01dc007007500e6003808a806b001c0604033800e035200cc019020d00c60038068805f001c3df4005800e0012016c01911cd00ae0038a168053001c99f4025800e14e2011c00713d5007e0038b2c8033001c00c4013965a1a1c4ec4007800e0072007c65b0003005c000800f0036009a007c01500be00048d5807b002d002e38f843c8003008c01280790026007c00a8d87083e042c1ee800b001e10540004013802601e400f8015005213741ad4025803e004c00a802300f2009426d80299b0e042a012c013004601e42e1801f0c4200545d189050d421a94211910300160f8c0e84023803e005420e401f80260054319801700f2008c2ed932d0036440c98283ef0b9612b400f8673237a28c4012800920750096518823308e5007e00a8013002e017c01186210c664c1452d813b2372172c996801b00ae4d6c00f80a28037018c00d402380a2005e02281288027017c00a898300264cb40484013802a008c20f8a75002e004c02f8019013646d48de80930cfa00942d585f5256e073c971830a804b00549918dd900be170c06582688047005402f80910bb601849968d87281e26f40678035256e279c00c801526b62704518889a8027004c00a8b8480270054048932d002626f48da8a408027361c31985010cee005400983de803f158c02f80190792010404288df09024ae402484f1281613ba000c405002a007c00087f4803f00548b140138026430a003c08d000d006e9f38030800f007c076800706c601fc004805f0042018c033801b001a014a003c01f01be01fc004805f004201345a480ed00de01c4031858b0f0607bc01680a1081e10c4043802f005200cc01582950046001c04740238052007c0768b49009a017c01680a1005e00cc084806f01be01c401580730b16009403f800926a2008c23d86770a1a4174a04403380be036c82e862d28bd008e04e83f500be00843c180ed00c6034c6fb814f00463aa2014c05f001200842c58783003e03b4031807f03de00b4050840f0862021c2c088610f7a125c08881530052015434e80f8805f002402f80210b161e0c00f80ed00c601fc0f78025005a028420784310c8a160442e883328a2125c2358465086a11bc02c876d2422002402f802101de1832016c01f004a03b420293e700060d6a012c025218620d47d0402580fe002402f8021009a007c076806301a6044400183f5080a028423680c5233a162c3008783029e406c7378023825e04c40ff401f803e013403b802504c6361c062919d08ae007c011802500ee098c6c380c5009a467422889e70a66002402f802114f61c24217826900ee098c44580bb12d613ac4028432804b007c03f800900be008403b803d1a1e117453d80030c1a052ca8186c914a202ea011c05f1165007e03f80e501be002402f8021009a01dc033804b01520e7400d831701de183400a8261006e008a003c0bd00ca00a40f24003800201cc0239401000613740174003a802020a000c07300da001ca008001228e007c04c4001808e137400f94010002067462280028003007c26e9401008e0f74000802d003a196c13480252a060caca68401f802a31d400f84dd024a067432d80ed0155007e00a91452286017400e400780e6001c00f801d04c201da00fc01f2802451a00fc4dd024a007c00a84eb0001001e039806d011223dc00a8681008e00e4057809f09ba055c092812702ee007c26b80331ebe19a47d28f291f3e3e9c2d78fa30b9e0fec2588711000e3e74053851b014a39d440b8f3a814b0294a0b40a78aa62f02052c477047500ce26e8125003e0054019831f214900ce47b8033063e4272019c033063e4282019c681015a12c4333803316c20ab43ec879b063e21cc85185e10d19027e01c8681121500e647b8015008e040452483af22863f647d09139228a16c40fe85cf01fe00e409091d90a6a45040bb8e6f0e22001c0199133020a406c1cd84a0811301cc0448a490133430c1958fa081131a040014073803a0024044829500e6443c00a90b50132029c010809f011a079c014409f813e007403b8073221e00540528268814f007404f807700e6443c00a826900be029601f910a8133027c00e807700e6443c00a82690132009c02ac01100aa080c02685db265a517c4668101100602349ad409f80e6443c00a809f21690226039910f002a42d40098073221e005485a8099003a029404490dd00760c947764089813201cc887800d0406) (q (ReplayFast.packedGroup 3 0x2a002c0050039000600691a900020492007c00f009d005e00780388027003c05f4011801e00d2002c00f0049000e00780228003000400a801c8003000c000814d00ee011413440038002003426e8003170a00a41344003801e000426e84d10ac200340208003126d0006000801115261584274800508d5004600b80110206476400c40118ac200046448013001a4d8c00d80190056053403580108037003c02089068033000443340178002448a00ac00f0081004e2ab801300021cfa009c001001e004c020801c80270204009800d003a00460078009017e0a5409c8011012d004e2ab93bb00e9002e007803300ce) (ReplayFast.packedGroup 1 0x129003a005400e800f009a004c004800b001a005c14a8783000227240018011000e0012000c11306f2430c76c801d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34811 : (runProg 6 (evenMask 217) (s34811,get4 s34811 0) p34811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h40 h44 h76 h82 h86 h88 h90 h96 h100 h102 h104 h112 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34811 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R (R Z7437 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4932 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6172 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z6900,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3816,(R (R Z7559 u44 44) u88 88),(R u1 Z199 1)⟩,⟨(R Z1071 u86 86),(R Z5196 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),(R Z6352 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,(R Z7034 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R Z4190 u86 86),Z7729,(R u65 Z440 65)⟩,⟨Z1277,(R Z5402 u86 86),Z1277,Z1277⟩,⟨Z2229,Z6562,Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,(R Z4658 u112 112),Z692,Z692⟩,⟨Z1429,Z5991,Z1429,Z1429⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6751 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7245 u82 82) u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R (R Z7473 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z952,(R Z4953 u76 76),Z952,Z952⟩,⟨(R Z1813 u100 100),(R Z6204 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2793 102),(R Z6932 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3866,(R (R Z7614 u40 40) u104 104),(R Z271 u38 38)⟩,⟨Z1089,Z5251,Z1089,Z1089⟩,⟨Z2125,Z6404,Z2125,Z2125⟩,⟨(R Z3014 u90 90),Z7057,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4286 u86 86),Z7768,(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1298 26),(R Z5450 u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2312,(R (R Z6603 u40 40) u104 104),Z2312,Z2312⟩,⟨Z3210,Z7172,Z3210,Z3210⟩⟩,⟨⟨Z716,Z4730,Z716,Z716⟩,⟨Z1481,Z6040,Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z6790 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R (R (R (R Z7273 u40 40) u44 44) u82 82) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R Z7508 u88 88),(R u65 Z65 65)⟩,⟨Z977,(R Z5044 u76 76),Z977,Z977⟩,⟨(R u102 Z1899 102),(R Z6240 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,(R Z6957 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),(R Z4034 u112 112),Z7666,(R u79 Z331 79)⟩,⟨Z1167,(R Z5319 u86 86),Z1167,Z1167⟩,⟨Z2156,Z6452,Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z7095,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4348,(R (R (R Z7823 u40 40) u44 44) u104 104),(R u79 Z551 79)⟩,⟨Z1355,(R Z5634 u112 112),Z1355,Z1355⟩,⟨Z2352,(R (R Z6646 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3229,(R Z7200 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4782,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6102 u82 82),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u49 Z2551 49),(R Z6826 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3439,(R Z7309 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7529 u88 88),(R u65 Z130 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5085 u86 86),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6292,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6996 u44 44),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4112 u76 76),(R Z7694 u116 116),(R Z378 u40 40)⟩,⟨Z1192,(R Z5355 u86 86),Z1192,Z1192⟩,⟨Z2179,Z6500,Z2179,Z2179⟩,⟨Z3116,Z7117,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z622 15),Z4468,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1393,Z5958,Z1393,Z1393⟩,⟨(R u102 Z2391 102),(R Z6714 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3255 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,Z4835,Z758,Z758⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6140,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2664 36),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3500,(R (R Z7389 u44 44) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7442,(R u1 Z18 1)⟩,⟨(R u26 Z875 26),(R Z4936 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1755 102),(R Z6182 u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2768,(R Z6904 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3829,Z7567,(R u65 Z221 65)⟩,⟨Z1077,(R Z5203 u86 86),Z1077,Z1077⟩,⟨Z2105,(R Z6360 u88 88),Z2105,Z2105⟩,⟨(R u26 Z2981 26),(R Z7040 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4206,Z7739,(R u65 Z449 65)⟩,⟨(R Z1285 u90 90),(R Z5406 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2240,Z6572,Z2240,Z2240⟩,⟨Z3182,(R (R Z7156 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z696,Z4684,Z696,Z696⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6002 u40 40) u104 104),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2518 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R Z7489 u88 88),Z35⟩,⟨Z964,(R Z4964 u76 76),Z964,Z964⟩,⟨(R u36 Z1821 36),(R Z6210 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2814 63),(R (R Z6939 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3879,(R Z7626 u44 44),(R u102 Z277 102)⟩,⟨Z1093,Z5293,Z1093,Z1093⟩,⟨Z2134,Z6412,Z2134,Z2134⟩,⟨Z3018,(R (R Z7075 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z510 u90 90),(R Z4294 u86 86),(R (R Z7781 u40 40) u104 104),(R Z510 u90 90)⟩,⟨(R u26 Z1302 26),Z5491,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2327,Z6628,Z2327,Z2327⟩,⟨Z3216,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z720,(R Z4736 u76 76),Z720,Z720⟩,⟨Z1493,Z6054,Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R Z6796 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3719,(R (R (R Z7515 u40 40) u88 88) u104 104),(R Z87 u82 82)⟩,⟨Z982,(R Z5057 u86 86),Z982,Z982⟩,⟨(R u102 Z1907 102),Z6248,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2874,Z6973,Z2874,Z2874⟩⟩,⟨⟨(R u79 Z341 79),(R Z4052 u76 76),(R (R Z7671 u40 40) u104 104),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z5324 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2166,Z6460,Z2166,Z2166⟩,⟨Z3073,(R (R Z7100 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R Z562 u76 76),Z4360,(R (R (R Z7827 u40 40) u104 104) u116 116),(R Z562 u76 76)⟩,⟨(R Z1366 u31 31),Z5650,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2361,(R (R Z6651 u40 40) u104 104),Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4791 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1515 32),Z6112,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6832 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3460,Z7321,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3764,(R (R Z7536 u88 88) u116 116),(R u36 Z160 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5099,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u102 Z1975 102),Z6304,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2921 49),(R Z7004 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4126 u86 86),(R Z7702 u116 116),(R Z400 u88 88)⟩,⟨Z1198,(R Z5360 u86 86),Z1198,Z1198⟩,⟨Z2183,Z6530,Z2183,Z2183⟩,⟨(R Z3121 u116 116),(R Z7125 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z647 79),Z4494,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1398 26),(R Z5963 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2397 u112 112),(R Z6726 u44 44),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3259 127),(R Z7227 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4899 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6146,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2700,(R (R Z6875 u44 44) u116 116),Z2700,Z2700⟩,⟨Z3524,(R Z7401 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R Z7450 u116 116),(R u65 Z22 65)⟩,⟨Z938,(R (R Z4944 u76 76) u86 86),Z938,Z938⟩,⟨(R u36 Z1770 36),(R Z6188 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2777 u38 38),(R Z6908 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R (R Z7581 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1081,(R Z5207 u86 86),Z1081,Z1081⟩,⟨Z2110,(R (R (R Z6375 u40 40) u88 88) u104 104),Z2110,Z2110⟩,⟨Z2994,(R Z7044 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z459,Z4250,(R (R Z7753 u40 40) u104 104),Z459⟩,⟨(R u26 Z1290 26),(R Z5411 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6579,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3194,Z7162,Z3194,Z3194⟩⟩,⟨⟨Z704,Z4706,Z704,Z704⟩,⟨Z1464,(R Z6011 u44 44),Z1464,Z1464⟩,⟨(R u113 Z2526 113),(R Z6765 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7255 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R Z7500 u88 88),(R u1 Z40 1)⟩,⟨Z969,(R Z4989 u76 76),Z969,Z969⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6218 u82 82),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u127 Z2837 127),Z6945,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3886,(R Z7640 u116 116),(R u102 Z288 102)⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨Z2142,(R (R Z6423 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z7083 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4301 u86 86),(R Z7794 u116 116),(R u15 Z517 15)⟩,⟨(R u26 Z1306 26),Z5500,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2342,(R (R (R Z6635 u40 40) u44 44) u104 104),Z2342,Z2342⟩,⟨Z3221,(R (R Z7188 u82 82) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),(R Z4749 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1497,Z6068,Z1497,Z1497⟩,⟨(R u49 Z2543 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R (R Z7285 u44 44) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R Z7520 u88 88),(R u65 Z115 65)⟩,⟨Z986,(R Z5073 u86 86),Z986,Z986⟩,⟨(R u102 Z1957 102),Z6260,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2883 u40 40),Z6980,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z349,(R Z4064 u76 76),(R Z7680 u44 44),Z349⟩,⟨Z1181,(R Z5344 u86 86),Z1181,Z1181⟩,⟨Z2171,(R Z6474 u44 44),Z2171,Z2171⟩,⟨(R Z3096 u44 44),Z7106,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4438,(R (R Z7832 u40 40) u104 104),(R Z588 u44 44)⟩,⟨Z1375,(R Z5847 u112 112),Z1375,Z1375⟩,⟨(R Z2370 u38 38),Z6670,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4795 u86 86) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1520,Z6120,Z1520,Z1520⟩,⟨(R u49 Z2610 49),Z6839,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7352,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z179,Z3771,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u104 104),Z179⟩,⟨Z1038,Z5130,Z1038,Z1038⟩,⟨(R Z2001 u40 40),(R (R Z6322 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2946 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4162,(R (R (R Z7715 u40 40) u104 104) u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 Z1202 32),(R (R Z5393 u86 86) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2188,Z6540,Z2188,Z2188⟩,⟨(R u63 Z3127 63),(R Z7132 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1404,Z5972,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6734 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7233 u44 44) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4908 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6154,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2727 113),Z6886,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R Z7409 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7459,(R u65 Z26 65)⟩,⟨Z948,(R (R (R Z4948 u76 76) u86 86) u112 112),Z948,Z948⟩,⟨Z1808,(R Z6196 u82 82),Z1808,Z1808⟩,⟨(R u102 Z2782 102),(R Z6915 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z247,Z3861,Z7596,Z247⟩,⟨Z1085,Z5221,Z1085,Z1085⟩,⟨Z2116,(R Z6394 u88 88),Z2116,Z2116⟩,⟨Z3005,(R Z7049 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u26 Z478 26),(R Z4264 u86 86),(R Z7761 u44 44),(R u26 Z478 26)⟩,⟨(R u26 Z1294 26),(R Z5415 u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6596,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3199,(R Z7166 u44 44),Z3199,Z3199⟩⟩,⟨⟨Z710,(R Z4716 u112 112),Z710,Z710⟩,⟨(R Z1471 u31 31),Z6030,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2530 113),Z6782,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z7263 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R Z7504 u88 88),(R u1 Z44 1)⟩,⟨Z973,(R Z5037 u76 76),Z973,Z973⟩,⟨(R Z1893 u38 38),(R Z6228 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3988 u86 86),(R Z7647 u44 44),(R u15 Z308 15)⟩,⟨(R Z1150 u31 31),Z5310,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2146,(R Z6438 u116 116),Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R Z7089 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4306 u86 86),(R (R (R Z7818 u40 40) u44 44) u104 104),(R u15 Z525 15)⟩,⟨(R u26 Z1311 26),Z5506,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2347,(R (R Z6640 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3225,(R Z7193 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z731 15),Z4771,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1502 32),(R Z6084 u44 44),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2547 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R Z7291 u82 82) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,(R Z7525 u88 88),(R u65 Z126 65)⟩,⟨Z990,(R Z5081 u86 86),Z990,Z990⟩,⟨(R u102 Z1967 102),(R Z6276 u44 44),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6987 u44 44),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z367,(R Z4100 u76 76),(R Z7686 u116 116),Z367⟩,⟨(R u32 Z1187 32),(R (R Z5348 u86 86) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2175,Z6490,Z2175,Z2175⟩,⟨Z3107,(R (R Z7111 u40 40) u104 104),Z3107,Z3107⟩⟩,⟨⟨Z618,(R Z4456 u112 112),(R (R Z7847 u44 44) u116 116),Z618⟩,⟨Z1382,(R Z5857 u112 112),Z1382,Z1382⟩,⟨Z2381,Z6694,Z2381,Z2381⟩,⟨(R u127 Z3251 127),(R Z7216 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4809 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6128,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2635 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R (R (R Z7378 u40 40) u44 44) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3800,(R (R (R Z7551 u40 40) u88 88) u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨Z1063,Z5175,Z1063,Z1063⟩,⟨Z2019,Z6342,Z2019,Z2019⟩,⟨(R u113 Z2955 113),(R Z7027 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4184,(R (R Z7724 u44 44) u116 116),(R u1 Z424 1)⟩,⟨Z1248,(R Z5398 u86 86),Z1248,Z1248⟩,⟨(R Z2214 u44 44),Z6546,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R Z4636 u112 112),Z688,Z688⟩,⟨(R u26 Z1410 26),Z5984,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6747,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7238 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4919 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6896 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R Z7429 u44 44),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z7439 u44 44),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4933 u76 76) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6174 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z6901 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3817,(R (R Z7560 u44 44) u88 88),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),(R Z5200 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,(R Z6354 u88 88),Z2029,Z2029⟩,⟨Z2968,Z7036,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z441 65),(R Z4191 u86 86),(R Z7730 u116 116),(R u65 Z441 65)⟩,⟨Z1280,(R Z5403 u86 86),Z1280,Z1280⟩,⟨Z2236,Z6564,Z2236,Z2236⟩,⟨(R u127 Z3165 127),(R (R (R Z7153 u40 40) u44 44) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R Z4660 u112 112),Z693,Z693⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5992,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6752 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z7246 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R Z7481 u44 44),(R u65 Z31 65)⟩,⟨Z953,(R Z4959 u76 76),Z953,Z953⟩,⟨(R Z1814 u100 100),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2796 102),Z6934,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3868,(R (R (R Z7615 u40 40) u104 104) u116 116),(R Z272 u38 38)⟩,⟨Z1090,Z5255,Z1090,Z1090⟩,⟨Z2130,Z6406,Z2130,Z2130⟩,⟨(R Z3015 u90 90),Z7066,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4288 u86 86),(R (R (R Z7777 u40 40) u44 44) u104 104),(R Z507 u76 76)⟩,⟨(R u26 Z1299 26),(R Z5484 u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2318,Z6608,Z2318,Z2318⟩,⟨Z3211,(R (R Z7174 u82 82) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z717,Z4732,Z717,Z717⟩,⟨Z1482,Z6042,Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6791,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,(R (R Z7509 u88 88) u116 116),(R u65 Z66 65)⟩,⟨Z979,(R (R Z5051 u76 76) u112 112),Z979,Z979⟩,⟨(R u102 Z1900 102),Z6242,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,(R Z6958 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),(R Z4036 u112 112),(R (R (R Z7668 u40 40) u44 44) u104 104),(R u79 Z334 79)⟩,⟨Z1168,(R Z5320 u86 86),Z1168,Z1168⟩,⟨Z2163,Z6454,Z2163,Z2163⟩,⟨(R u127 Z3062 127),Z7096,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4354 u112 112),(R (R (R (R Z7824 u40 40) u44 44) u104 104) u116 116),(R u79 Z555 79)⟩,⟨Z1356,Z5640,Z1356,Z1356⟩,⟨Z2355,(R (R Z6647 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4784 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z6104 u82 82),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2572 113),Z6828,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R (R (R Z7313 u40 40) u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R Z7530 u88 88),Z141⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5086 u86 86),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6294 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2912,(R Z6998 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z379 u40 40),(R Z4116 u76 76),Z7696,(R Z379 u40 40)⟩,⟨(R u32 Z1193 32),(R Z5356 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2180,(R (R Z6507 u40 40) u104 104),Z2180,Z2180⟩,⟨(R Z3118 u116 116),(R (R Z7121 u40 40) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1394,Z5959,Z1394,Z1394⟩,⟨(R u102 Z2392 102),Z6716,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3256 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4836,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6142 u40 40) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2666 36),(R (R Z6867 u40 40) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3510,(R Z7395 u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7443,(R u65 Z19 65)⟩,⟨Z887,(R (R Z4937 u76 76) u86 86),Z887,Z887⟩,⟨(R u102 Z1756 102),(R Z6184 u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2774 u38 38),(R Z6905 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R (R Z7571 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1078,(R (R Z5204 u86 86) u112 112),Z1078,Z1078⟩,⟨Z2107,(R Z6362 u88 88),Z2107,Z2107⟩,⟨(R u26 Z2984 26),(R Z7041 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4234,(R (R (R Z7749 u40 40) u44 44) u104 104),(R u65 Z450 65)⟩,⟨(R Z1286 u90 90),(R Z5407 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,(R (R Z6574 u40 40) u104 104),Z2241,Z2241⟩,⟨Z3186,(R (R Z7157 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z697,(R Z4694 u112 112),Z697,Z697⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6003 u40 40) u104 104),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2519 49),(R (R Z6761 u82 82) u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3292 127),(R Z7251 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7490 u88 88),(R u1 Z36 1)⟩,⟨Z965,(R Z4984 u76 76),Z965,Z965⟩,⟨(R u36 Z1822 36),(R Z6212 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2815 63),(R Z6941 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3880,(R Z7631 u116 116),(R u102 Z282 102)⟩,⟨Z1094,(R Z5294 u112 112),Z1094,Z1094⟩,⟨Z2135,Z6414,Z2135,Z2135⟩,⟨(R u63 Z3019 63),Z7078,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4296 u86 86),(R Z7787 u44 44),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1303 26),(R Z5495 u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2329,(R (R Z6630 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3217,(R (R Z7183 u44 44) u82 82),Z3217,Z3217⟩⟩,⟨⟨Z721,(R Z4738 u76 76),Z721,Z721⟩,⟨Z1494,Z6056,Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R Z6797 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,(R Z7279 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R (R Z7517 u44 44) u88 88),Z88⟩,⟨Z983,Z5066,Z983,Z983⟩,⟨Z1923,Z6250,Z1923,Z1923⟩,⟨Z2877,(R (R Z6975 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4058 u76 76) u86 86),(R (R Z7672 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R Z5325 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2168,Z6464,Z2168,Z2168⟩,⟨Z3086,(R Z7102 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z579,Z4366,(R (R Z7829 u40 40) u104 104),Z579⟩,⟨Z1369,Z5688,Z1369,Z1369⟩,⟨Z2364,(R (R Z6652 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4792 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1516 32),(R Z6114 u88 88),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2594,(R Z6834 u44 44),Z2594,Z2594⟩,⟨Z3463,Z7332,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3765,(R (R (R Z7539 u40 40) u88 88) u104 104),(R u36 Z161 36)⟩,⟨Z1023,Z5101,Z1023,Z1023⟩,⟨(R (R u102 Z1976 102) u104 104),Z6310,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2932 49),(R Z7006 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4128 u86 86),(R (R Z7705 u40 40) u104 104),(R Z401 u104 104)⟩,⟨(R u32 Z1199 32),(R Z5361 u86 86),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2184,Z6532,Z2184,Z2184⟩,⟨(R Z3122 u116 116),Z7127,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4498 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1399 32),(R Z5964 u82 82),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2401,(R Z6728 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R Z7228 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4901,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6148,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2706 49),(R Z6877 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R (R (R Z7404 u40 40) u88 88) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7451,(R u65 Z23 65)⟩,⟨Z939,(R (R Z4945 u76 76) u86 86),Z939,Z939⟩,⟨(R u36 Z1771 36),(R Z6190 u82 82),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2778 u38 38),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R Z7583 u44 44),(R u65 Z237 65)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨Z2112,(R (R (R Z6376 u40 40) u88 88) u104 104),Z2112,Z2112⟩,⟨Z2997,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u26 Z471 26),(R Z4254 u86 86),(R Z7754 u44 44),(R u26 Z471 26)⟩,⟨(R u26 Z1291 26),(R (R Z5412 u86 86) u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6580,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3195,(R Z7163 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z705,(R Z4710 u112 112),Z705,Z705⟩,⟨Z1465,(R Z6012 u44 44),Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z6767,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7256 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R Z7501 u88 88),(R u1 Z41 1)⟩,⟨Z970,(R Z4999 u76 76),Z970,Z970⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6220 u82 82),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u127 Z2840 127),(R Z6946 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3978,Z7642,(R u102 Z291 102)⟩,⟨Z1130,Z5304,Z1130,Z1130⟩,⟨Z2143,Z6426,Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R Z7084 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4302 u86 86),(R (R (R Z7798 u40 40) u44 44) u104 104),(R u15 Z518 15)⟩,⟨(R u26 Z1307 26),(R Z5503 u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2343,(R (R (R Z6636 u40 40) u44 44) u104 104),Z2343,Z2343⟩,⟨Z3222,(R Z7190 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z727 15),(R Z4752 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1499,(R (R Z6074 u40 40) u104 104),Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R Z6802 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R (R Z7286 u44 44) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R Z7521 u88 88),(R u65 Z116 65)⟩,⟨Z987,(R Z5075 u86 86),Z987,Z987⟩,⟨(R u102 Z1958 102),Z6262,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2884 u40 40),Z6981,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z353,(R Z4072 u76 76),(R Z7681 u44 44),Z353⟩,⟨Z1183,(R Z5345 u86 86),Z1183,Z1183⟩,⟨Z2172,(R Z6476 u44 44),Z2172,Z2172⟩,⟨(R Z3097 u44 44),Z7107,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),Z4444,(R Z7841 u116 116),(R Z589 u44 44)⟩,⟨Z1376,Z5850,Z1376,Z1376⟩,⟨(R Z2373 u38 38),(R Z6676 u44 44),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3248 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4796 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1536,Z6122,Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R (R Z7355 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3774,(R (R (R Z7548 u40 40) u88 88) u104 104),(R Z188 u76 76)⟩,⟨Z1044,(R Z5134 u112 112),Z1044,Z1044⟩,⟨(R Z2002 u40 40),(R (R Z6323 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2947 113),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4170,(R (R Z7716 u40 40) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1205,(R Z5394 u86 86),Z1205,Z1205⟩,⟨Z2189,(R (R Z6542 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7133,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5974 u88 88),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6735,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R Z7235 u82 82) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),(R Z4914 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1659,Z6156,Z1659,Z1659⟩,⟨(R u113 Z2731 113),(R Z6887 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3545,Z7412,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R (R (R Z7469 u40 40) u44 44) u104 104),(R u65 Z27 65)⟩,⟨Z949,(R (R Z4949 u76 76) u86 86),Z949,Z949⟩,⟨Z1809,(R Z6198 u82 82),Z1809,Z1809⟩,⟨(R u102 Z2787 102),(R Z6916 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z261,Z3862,Z7604,Z261⟩,⟨Z1086,Z5244,Z1086,Z1086⟩,⟨Z2119,(R Z6396 u88 88),Z2119,Z2119⟩,⟨Z3008,(R (R Z7050 u82 82) u116 116),Z3008,Z3008⟩⟩,⟨⟨Z481,(R Z4266 u86 86),(R Z7762 u44 44),Z481⟩,⟨(R u26 Z1295 26),(R Z5416 u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2295,Z6598,Z2295,Z2295⟩,⟨Z3200,(R Z7167 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z711,(R Z4718 u112 112),Z711,Z711⟩,⟨Z1478,(R Z6034 u82 82),Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6783,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z7264 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R (R (R Z7505 u40 40) u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z974,(R (R Z5038 u76 76) u112 112),Z974,Z974⟩,⟨(R Z1894 u38 38),(R Z6230 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R (R Z6954 u44 44) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4002,Z7651,(R u15 Z309 15)⟩,⟨(R Z1153 u31 31),Z5311,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2153,Z6442,Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R (R Z7090 u44 44) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4308 u86 86),(R (R Z7819 u40 40) u104 104),(R u15 Z529 15)⟩,⟨(R u26 Z1314 26),Z5507,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2348,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2348,Z2348⟩,⟨Z3226,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z732 15),Z4777,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 Z1503 32),Z6094,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2548 49),Z6817,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R Z7292 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R (R Z7526 u44 44) u88 88),(R u65 Z127 65)⟩,⟨Z996,(R Z5082 u86 86),Z996,Z996⟩,⟨(R u102 Z1968 102),(R Z6282 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6990,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z374,(R Z4104 u76 76),Z7688,Z374⟩,⟨Z1188,(R Z5349 u86 86),Z1188,Z1188⟩,⟨Z2176,Z6492,Z2176,Z2176⟩,⟨Z3109,Z7112,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z619 15),Z4458,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1389,Z5860,Z1389,Z1389⟩,⟨(R u102 Z2382 102),Z6698,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),(R Z7217 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4810,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6130,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),(R Z6851 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3810,(R Z7553 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1064,(R Z5187 u112 112),Z1064,Z1064⟩,⟨(R Z2024 u104 104),Z6346,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z7028 u44 44) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4186,(R Z7725 u44 44),(R u1 Z426 1)⟩,⟨Z1261,(R (R Z5399 u86 86) u112 112),Z1261,Z1261⟩,⟨Z2217,Z6548,Z2217,Z2217⟩,⟨(R u127 Z3153 127),(R Z7140 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,Z4646,Z689,Z689⟩,⟨(R u32 Z1411 32),Z5987,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6748 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4921 u76 76) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),Z6897,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7431 u116 116),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z7440,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4934 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1712,(R Z6176 u82 82),Z1712,Z1712⟩,⟨Z2753,(R Z6902 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R (R Z7564 u88 88) u116 116),(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),(R Z5201 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,(R Z6356 u88 88),Z2083,Z2083⟩,⟨Z2977,(R Z7038 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),(R Z4192 u86 86),(R (R Z7734 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R Z1282 u90 90),(R (R Z5404 u86 86) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2237,Z6566,Z2237,Z2237⟩,⟨(R u127 Z3166 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R Z4678 u112 112),Z694,Z694⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5996,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2510 49),(R Z6754 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7247 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7486 u116 116),(R u65 Z32 65)⟩,⟨Z960,(R (R Z4962 u76 76) u112 112),Z960,Z960⟩,⟨(R Z1815 u100 100),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2801 u86 86),Z6935,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z273 u38 38),Z3874,(R (R Z7616 u40 40) u104 104),(R Z273 u38 38)⟩,⟨Z1091,Z5285,Z1091,Z1091⟩,⟨Z2131,Z6408,Z2131,Z2131⟩,⟨(R Z3016 u90 90),Z7070,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4290 u86 86),(R (R (R Z7779 u40 40) u104 104) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1300 26),Z5489,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2319,(R Z6612 u44 44),Z2319,Z2319⟩,⟨Z3212,(R Z7176 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z718,(R Z4734 u76 76),Z718,Z718⟩,⟨Z1490,(R Z6046 u88 88),Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R Z6793 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R Z7510 u88 88),(R u65 Z68 65)⟩,⟨Z980,(R (R Z5052 u76 76) u112 112),Z980,Z980⟩,⟨(R u102 Z1901 102),Z6244,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2866,(R (R Z6964 u40 40) u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z335 79),Z4038,(R (R Z7669 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1171,(R Z5321 u86 86),Z1171,Z1171⟩,⟨Z2164,Z6456,Z2164,Z2164⟩,⟨(R u127 Z3063 127),Z7097,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4356 u112 112),(R (R (R Z7825 u40 40) u44 44) u104 104),(R u79 Z556 79)⟩,⟨(R Z1362 u31 31),(R Z5647 u112 112),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2358,(R (R Z6648 u40 40) u104 104),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4786 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6106,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2573 113),Z6829,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R (R Z7315 u44 44) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3762,(R (R (R Z7532 u40 40) u88 88) u104 104),Z158⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5087 u86 86),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6298,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2917 49),Z6999,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z380,(R Z4118 u76 76),(R (R Z7698 u40 40) u104 104),Z380⟩,⟨(R u32 Z1196 32),(R Z5358 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2181,(R Z6516 u44 44),Z2181,Z2181⟩,⟨(R Z3119 u116 116),(R Z7123 u44 44),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4486,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5960,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2393,Z6721,Z2393,Z2393⟩,⟨(R u127 Z3257 127),(R Z7225 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4886,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6143 u40 40) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2667 36),(R (R Z6868 u40 40) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3517,(R Z7399 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7444,(R u65 Z20 65)⟩,⟨Z917,(R (R Z4939 u76 76) u86 86),Z917,Z917⟩,⟨(R Z1762 u100 100),(R Z6186 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2775,(R Z6906 u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z3831,Z7577,(R u65 Z226 65)⟩,⟨Z1079,(R Z5205 u86 86),Z1079,Z1079⟩,⟨Z2108,(R Z6372 u88 88),Z2108,Z2108⟩,⟨Z2986,(R Z7042 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),(R Z4238 u112 112),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z452 65)⟩,⟨Z1287,(R (R Z5408 u86 86) u112 112),Z1287,Z1287⟩,⟨Z2271,(R (R Z6575 u40 40) u104 104),Z2271,Z2271⟩,⟨Z3189,(R Z7158 u44 44),Z3189,Z3189⟩⟩,⟨⟨Z702,(R Z4696 u112 112),Z702,Z702⟩,⟨Z1447,(R (R Z6004 u40 40) u104 104),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z6762 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z7253 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R (R (R Z7494 u40 40) u88 88) u104 104),(R u1 Z37 1)⟩,⟨Z966,(R (R Z4987 u76 76) u112 112),Z966,Z966⟩,⟨(R u36 Z1828 36),(R (R Z6214 u44 44) u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2826 63),(R Z6943 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z284,Z3881,Z7632,Z284⟩,⟨Z1095,Z5295,Z1095,Z1095⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨(R u63 Z3023 63),Z7080,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,(R (R Z4298 u86 86) u112 112),(R (R Z7788 u44 44) u116 116),Z512⟩,⟨(R u26 Z1304 26),Z5496,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2338,(R (R Z6631 u40 40) u104 104),Z2338,Z2338⟩,⟨Z3218,(R (R Z7185 u82 82) u116 116),Z3218,Z3218⟩⟩,⟨⟨Z722,(R (R Z4747 u76 76) u112 112),Z722,Z722⟩,⟨Z1495,Z6060,Z1495,Z1495⟩,⟨Z2541,(R (R (R Z6799 u40 40) u88 88) u104 104),Z2541,Z2541⟩,⟨Z3393,(R (R Z7283 u44 44) u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R Z7518 u88 88),(R u1 Z91 1)⟩,⟨Z984,Z5068,Z984,Z984⟩,⟨(R u102 Z1955 102),Z6252,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2880 u40 40),(R Z6977 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4060 u76 76) u86 86),Z7677,(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R Z5326 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,(R (R Z6467 u40 40) u104 104),Z2169,Z2169⟩,⟨(R Z3094 u44 44),(R Z7104 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z586,Z4368,(R (R (R Z7830 u40 40) u104 104) u116 116),Z586⟩,⟨Z1370,(R Z5832 u112 112),Z1370,Z1370⟩,⟨Z2367,(R Z6656 u44 44),Z2367,Z2367⟩,⟨(R u63 Z3241 63),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4793 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u26 Z1518 26),(R Z6116 u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2597 49),Z6835,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z7340 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z162,Z3767,(R (R Z7541 u44 44) u88 88),Z162⟩,⟨Z1025,Z5124,Z1025,Z1025⟩,⟨Z1977,Z6312,Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z7007,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4142,(R (R (R Z7713 u40 40) u44 44) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u32 Z1200 32),(R Z5362 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2185,Z6536,Z2185,Z2185⟩,⟨(R Z3123 u116 116),(R (R Z7130 u40 40) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4500 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1400 32),Z5968,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6729,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7229 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4902,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6150 u44 44),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2707 49),(R Z6881 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R (R Z7406 u44 44) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R Z7454 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z940,(R (R Z4946 u76 76) u86 86),Z940,Z940⟩,⟨(R u36 Z1772 36),(R Z6192 u82 82),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2779 u38 38),(R (R Z6912 u44 44) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z7585 u116 116),(R u65 Z239 65)⟩,⟨Z1083,(R Z5218 u112 112),Z1083,Z1083⟩,⟨Z2113,(R Z6380 u88 88),Z2113,Z2113⟩,⟨Z3002,(R Z7047 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z472,(R Z4256 u86 86),(R Z7756 u116 116),Z472⟩,⟨(R u26 Z1292 26),(R (R Z5413 u86 86) u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6583 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3196,(R (R Z7164 u44 44) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z708,(R Z4712 u112 112),Z708,Z708⟩,⟨(R Z1468 u31 31),Z6026,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2528 113),Z6768,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R Z7502 u88 88),(R u1 Z42 1)⟩,⟨Z971,(R Z5029 u76 76),Z971,Z971⟩,⟨Z1871,(R (R Z6222 u82 82) u116 116),Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R Z6947 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3982,(R (R Z7645 u40 40) u104 104),(R Z294 u86 86)⟩,⟨Z1141,(R Z5307 u112 112),Z1141,Z1141⟩,⟨Z2144,(R Z6432 u44 44),Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R Z7085 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4303 u86 86),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u15 Z519 15)⟩,⟨(R u26 Z1308 26),(R Z5504 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2344,(R (R Z6638 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3223,(R Z7191 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z728 15),(R Z4768 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1500,(R (R Z6075 u40 40) u104 104),Z1500,Z1500⟩,⟨(R u49 Z2545 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R (R Z7287 u82 82) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,(R Z7522 u88 88),(R u65 Z117 65)⟩,⟨Z988,(R Z5076 u86 86),Z988,Z988⟩,⟨(R u102 Z1959 102),Z6264,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2885 u40 40),Z6982,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z356,(R Z4092 u76 76),Z7684,Z356⟩,⟨(R u32 Z1184 32),(R Z5346 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2173,(R Z6482 u116 116),Z2173,Z2173⟩,⟨Z3100,Z7108,Z3100,Z3100⟩⟩,⟨⟨(R Z590 u44 44),Z4452,(R (R Z7843 u44 44) u116 116),(R Z590 u44 44)⟩,⟨Z1377,Z5851,Z1377,Z1377⟩,⟨(R u102 Z2379 102),(R Z6684 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3249 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4797 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6124,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6843 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R Z7359 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3794,(R (R (R (R Z7549 u40 40) u88 88) u104 104) u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,Z5135,Z1046,Z1046⟩,⟨Z2015,(R Z6332 u44 44),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,(R Z4174 u112 112),(R (R Z7717 u40 40) u104 104),Z406⟩,⟨Z1235,(R Z5395 u86 86),Z1235,Z1235⟩,⟨(R Z2211 u44 44),(R (R Z6543 u40 40) u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7134 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4630,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5979,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6736,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7236 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4917 u76 76) u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6158 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),Z6889,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,Z7423,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z28 65)⟩,⟨Z950,(R (R Z4950 u76 76) u86 86),Z950,Z950⟩,⟨Z1810,(R Z6200 u82 82),Z1810,Z1810⟩,⟨Z2790,(R Z6929 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R Z269 u38 38),Z3863,(R (R Z7612 u40 40) u104 104),(R Z269 u38 38)⟩,⟨Z1087,Z5245,Z1087,Z1087⟩,⟨Z2121,(R Z6398 u88 88),Z2121,Z2121⟩,⟨Z3012,(R Z7051 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z492,(R Z4282 u86 86),(R Z7766 u116 116),Z492⟩,⟨(R u26 Z1296 26),(R Z5417 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2300,Z6600,Z2300,Z2300⟩,⟨Z3201,Z7169,Z3201,Z3201⟩⟩,⟨⟨Z714,(R Z4720 u112 112),Z714,Z714⟩,⟨Z1479,(R Z6036 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z6784,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3333,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R Z7506 u88 88),(R u65 Z62 65)⟩,⟨Z975,(R Z5039 u76 76),Z975,Z975⟩,⟨(R Z1896 u38 38),(R Z6232 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6955 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R (R Z7653 u40 40) u104 104),(R u15 Z320 15)⟩,⟨(R Z1154 u31 31),(R Z5314 u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2154,Z6446,Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R Z7091 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4310 u86 86),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u15 Z531 15)⟩,⟨Z1341,Z5508,Z1341,Z1341⟩,⟨Z2349,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2349,Z2349⟩,⟨Z3227,(R (R Z7197 u44 44) u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z735 15),(R Z4780 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 Z1504 32),Z6098,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2549 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,Z7296,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7527 u88 88),(R u65 Z128 65)⟩,⟨Z1004,(R Z5083 u86 86),Z1004,Z1004⟩,⟨(R u102 Z1969 102),Z6286,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6992,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4108 u76 76) u112 112),(R (R Z7690 u40 40) u104 104),(R Z375 u40 40)⟩,⟨(R u32 Z1190 32),(R Z5350 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2177,Z6494,Z2177,Z2177⟩,⟨Z3110,Z7114,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z620 15),Z4460,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1390,(R Z5869 u112 112),Z1390,Z1390⟩,⟨(R u102 Z2383 102),(R Z6706 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),(R Z7218 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4811,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6132,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2645 u116 116),Z6854,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3496,(R (R Z7381 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3811,(R (R Z7557 u44 44) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1065,(R Z5193 u86 86),Z1065,Z1065⟩,⟨(R Z2025 u104 104),Z6348,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7029 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4188,(R Z7726 u44 44),(R u65 Z434 65)⟩,⟨Z1273,(R Z5400 u86 86),Z1273,Z1273⟩,⟨Z2219,(R Z6552 u44 44),Z2219,Z2219⟩,⟨(R u127 Z3154 127),Z7144,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,Z4652,Z690,Z690⟩,⟨(R u32 Z1412 32),Z5988,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2477 u44 44),(R Z6749 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),(R (R Z7243 u44 44) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4924 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6168,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6898 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,Z7432,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7441 u116 116),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4935 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1737 u38 38),(R (R Z6178 u82 82) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2762,(R (R Z6903 u82 82) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R Z7566 u88 88),(R u1 Z213 1)⟩,⟨Z1075,(R Z5202 u86 86),Z1075,Z1075⟩,⟨Z2104,(R Z6359 u88 88),Z2104,Z2104⟩,⟨(R u26 Z2978 26),(R (R Z7039 u82 82) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R Z7736 u44 44),(R u65 Z447 65)⟩,⟨(R Z1283 u90 90),(R Z5405 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2238,Z6568,Z2238,Z2238⟩,⟨Z3177,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z695,(R Z4680 u112 112),Z695,Z695⟩,⟨(R (R Z1444 u76 76) u90 90),Z6000,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6755 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7248 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,Z7488,(R u65 Z34 65)⟩,⟨Z961,(R Z4963 u76 76),Z961,Z961⟩,⟨Z1817,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1817,Z1817⟩,⟨Z2806,Z6937,Z2806,Z2806⟩⟩,⟨⟨Z275,Z3875,(R (R Z7617 u40 40) u104 104),Z275⟩,⟨Z1092,Z5289,Z1092,Z1092⟩,⟨Z2133,Z6410,Z2133,Z2133⟩,⟨(R Z3017 u90 90),Z7071,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4292 u86 86),(R (R Z7780 u40 40) u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1301 26),(R Z5490 u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2326,Z6622,Z2326,Z2326⟩,⟨Z3214,(R Z7177 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z719,(R (R Z4735 u76 76) u86 86),Z719,Z719⟩,⟨Z1491,Z6050,Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R Z6794 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R Z7511 u88 88),(R u65 Z70 65)⟩,⟨Z981,(R Z5054 u76 76),Z981,Z981⟩,⟨(R u102 Z1906 102),Z6246,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2872,Z6972,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z340 79),(R Z4050 u76 76),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u79 Z340 79)⟩,⟨Z1174,(R (R Z5323 u86 86) u112 112),Z1174,Z1174⟩,⟨Z2165,Z6458,Z2165,Z2165⟩,⟨Z3071,Z7098,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4358,(R (R (R Z7826 u40 40) u44 44) u104 104),(R u79 Z557 79)⟩,⟨(R Z1364 u31 31),(R Z5648 u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2360,(R (R Z6650 u40 40) u104 104),Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4787 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1514 32),Z6110,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2575 113),Z6830,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R (R Z7317 u88 88) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3763,(R (R Z7534 u44 44) u88 88),(R u36 Z159 36)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5098 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6302,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,(R Z4120 u76 76),(R Z7700 u44 44),Z390⟩,⟨(R u32 Z1197 32),(R (R Z5359 u86 86) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2182,(R Z6522 u116 116),Z2182,Z2182⟩,⟨Z3120,Z7124,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z646 79),Z4490,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1397 26),(R Z5962 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2394 102),Z6722,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3258 127),(R Z7226 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4898 u112 112),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 Z1617 32),(R (R Z6144 u40 40) u104 104),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2669,(R Z6874 u44 44),Z2669,Z2669⟩,⟨Z3519,(R Z7400 u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R Z7446 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z922,(R (R Z4940 u76 76) u86 86),Z922,Z922⟩,⟨Z1765,(R Z6187 u82 82),Z1765,Z1765⟩,⟨(R Z2776 u38 38),(R Z6907 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,Z7578,(R u65 Z227 65)⟩,⟨Z1080,(R Z5206 u86 86),Z1080,Z1080⟩,⟨Z2109,(R (R (R Z6374 u40 40) u88 88) u104 104),Z2109,Z2109⟩,⟨Z2992,(R Z7043 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z455,Z4242,(R (R Z7752 u40 40) u104 104),Z455⟩,⟨(R u26 Z1289 26),(R Z5409 u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z6576 u40 40) u104 104),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3192,Z7159,Z3192,Z3192⟩⟩,⟨⟨Z703,Z4704,Z703,Z703⟩,⟨Z1452,Z6008,Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R Z6763 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7254 u82 82) u116 116),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R (R Z7496 u44 44) u88 88),(R u1 Z38 1)⟩,⟨Z967,(R Z4988 u76 76),Z967,Z967⟩,⟨(R u36 Z1834 36),(R (R Z6216 u44 44) u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2834 127),Z6944,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3885,(R (R Z7636 u40 40) u104 104),(R u102 Z286 102)⟩,⟨Z1096,Z5296,Z1096,Z1096⟩,⟨Z2141,(R (R Z6422 u40 40) u104 104),Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R Z7082 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4300 u86 86) u112 112),(R Z7789 u44 44),(R u15 Z513 15)⟩,⟨(R u26 Z1305 26),(R Z5499 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2340,(R (R (R Z6634 u40 40) u44 44) u104 104),Z2340,Z2340⟩,⟨Z3220,(R Z7186 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z723,(R Z4748 u76 76),Z723,Z723⟩,⟨Z1496,Z6062,Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R Z6800 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R (R Z7519 u88 88) u116 116),(R u1 Z104 1)⟩,⟨Z985,Z5070,Z985,Z985⟩,⟨(R u102 Z1956 102),Z6256,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2882 u40 40),(R Z6979 u116 116),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4062 u76 76),(R (R Z7679 u44 44) u116 116),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),(R Z5340 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,Z6472,Z2170,Z2170⟩,⟨(R Z3095 u44 44),Z7105,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4422,(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z587 u44 44)⟩,⟨Z1371,Z5844,Z1371,Z1371⟩,⟨(R Z2369 u38 38),Z6658,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3244 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4794 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u26 Z1519 26),Z6118,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2598 49),(R Z6836 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R (R Z7346 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z173,Z3769,(R (R (R Z7546 u40 40) u88 88) u104 104),Z173⟩,⟨Z1026,Z5125,Z1026,Z1026⟩,⟨(R Z1998 u40 40),Z6314,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2943 113),(R (R (R Z7017 u40 40) u44 44) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4158,(R (R Z7714 u40 40) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1201,(R Z5392 u86 86),Z1201,Z1201⟩,⟨Z2187,Z6538,Z2187,Z2187⟩,⟨Z3124,Z7131,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1401 32),Z5970,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4905 u76 76) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6152 u44 44),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2719 49),(R Z6884 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,(R (R Z7408 u88 88) u116 116),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7458 u116 116),(R u65 Z25 65)⟩,⟨Z941,(R (R Z4947 u76 76) u86 86),Z941,Z941⟩,⟨Z1783,(R Z6194 u82 82),Z1783,Z1783⟩,⟨Z2781,(R (R Z6914 u82 82) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z244,Z3860,Z7587,Z244⟩,⟨Z1084,Z5219,Z1084,Z1084⟩,⟨Z2115,(R (R Z6384 u44 44) u88 88),Z2115,Z2115⟩,⟨Z3003,(R (R Z7048 u44 44) u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u26 Z475 26),(R Z4262 u86 86),(R (R Z7760 u44 44) u116 116),(R u26 Z475 26)⟩,⟨(R u26 Z1293 26),(R (R Z5414 u86 86) u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6584 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3197,(R Z7165 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z709,(R Z4714 u112 112),Z709,Z709⟩,⟨(R Z1470 u31 31),Z6028,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2529 113),(R Z6776 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z7262 u82 82) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R Z7503 u88 88),(R u1 Z43 1)⟩,⟨Z972,(R Z5033 u76 76),Z972,Z972⟩,⟨(R Z1892 u38 38),(R Z6226 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6948 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,(R Z3986 u86 86),Z7646,Z300⟩,⟨Z1142,(R Z5308 u112 112),Z1142,Z1142⟩,⟨Z2145,Z6434,Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R (R (R Z7088 u40 40) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4304 u86 86),(R (R Z7802 u40 40) u104 104),(R u15 Z524 15)⟩,⟨(R u26 Z1310 26),(R Z5505 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2345,(R (R Z6639 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3224,(R Z7192 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z730 15),Z4769,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z6076 u40 40) u104 104),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2546 49),(R Z6805 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7290 u82 82) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R (R (R Z7524 u40 40) u88 88) u104 104),(R u65 Z118 65)⟩,⟨Z989,(R Z5080 u86 86),Z989,Z989⟩,⟨(R u102 Z1960 102),(R (R Z6267 u40 40) u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6985 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z365,(R Z4098 u76 76),(R Z7685 u116 116),Z365⟩,⟨Z1185,(R Z5347 u86 86),Z1185,Z1185⟩,⟨Z2174,Z6488,Z2174,Z2174⟩,⟨Z3101,Z7110,Z3101,Z3101⟩⟩,⟨⟨(R Z591 u44 44),(R Z4454 u112 112),(R Z7845 u44 44),(R Z591 u44 44)⟩,⟨Z1381,(R Z5853 u112 112),Z1381,Z1381⟩,⟨Z2380,(R Z6688 u44 44),Z2380,Z2380⟩,⟨(R u127 Z3250 127),(R Z7215 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4798 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6126,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2634 113),Z6846,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R (R Z7363 u40 40) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3795,(R (R (R Z7550 u40 40) u88 88) u104 104),(R Z190 u100 100)⟩,⟨Z1048,Z5137,Z1048,Z1048⟩,⟨Z2016,Z6336,Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4176 u112 112),(R Z7723 u44 44),(R u1 Z415 1)⟩,⟨(R u26 Z1236 26),(R Z5396 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2212 u44 44),(R (R Z6544 u40 40) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z7136,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,(R Z4634 u112 112),Z671,Z671⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5980,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6741 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7237 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4918 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6162,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3566,(R (R Z7427 u40 40) u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R (R Z7472 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z951,(R (R Z4951 u76 76) u86 86),Z951,Z951⟩,⟨(R Z1812 u100 100),(R Z6202 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2791 102),Z6930,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3864,(R (R (R Z7613 u40 40) u44 44) u104 104),(R Z270 u38 38)⟩,⟨Z1088,Z5246,Z1088,Z1088⟩,⟨Z2122,Z6402,Z2122,Z2122⟩,⟨(R Z3013 u90 90),(R Z7052 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z503,(R Z4284 u86 86),(R Z7767 u116 116),Z503⟩,⟨(R u26 Z1297 26),Z5441,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2302,(R (R Z6602 u40 40) u104 104),Z2302,Z2302⟩,⟨Z3208,(R Z7171 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z715,Z4724,Z715,Z715⟩,⟨Z1480,Z6038,Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3341,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R (R Z7507 u44 44) u88 88),(R u65 Z63 65)⟩,⟨Z976,(R Z5040 u76 76),Z976,Z976⟩,⟨Z1897,Z6234,Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R (R Z6956 u88 88) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,Z7659,(R u79 Z328 79)⟩,⟨(R Z1155 u31 31),(R Z5315 u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2155,Z6448,Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R Z7094 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4312 u86 86),(R (R Z7822 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1343,Z5595,Z1343,Z1343⟩,⟨Z2351,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2351,Z2351⟩,⟨Z3228,(R (R Z7199 u82 82) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z739 15),Z4781,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1510,Z6100,Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z6824 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R Z7308 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R (R Z7528 u88 88) u116 116),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5084 u86 86) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1970 102),Z6290,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z6994 u40 40) u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4110 u76 76),(R Z7692 u44 44),(R Z377 u40 40)⟩,⟨(R u32 Z1191 32),(R Z5351 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2178,Z6498,Z2178,Z2178⟩,⟨Z3113,(R Z7115 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z621 15),Z4466,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1392,(R Z5870 u112 112),Z1392,Z1392⟩,⟨Z2384,Z6710,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4812,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6136,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u36 Z2655 36),(R (R (R Z6864 u40 40) u44 44) u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3498,(R (R Z7382 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3813,(R (R (R Z7558 u44 44) u88 88) u116 116),Z194⟩,⟨(R Z1070 u86 86),(R Z5195 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6350 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z7030 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),(R Z4189 u86 86),(R Z7727 u116 116),(R u65 Z437 65)⟩,⟨Z1274,(R Z5401 u86 86),Z1274,Z1274⟩,⟨Z2224,(R Z6558 u116 116),Z2224,Z2224⟩,⟨(R u127 Z3162 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,Z4654,Z691,Z691⟩,⟨(R u32 Z1413 32),Z5990,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2478 u40 40),(R (R Z6750 u82 82) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R Z7244 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4930 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6170 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),Z6899,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,Z7434,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34811 ok34811)

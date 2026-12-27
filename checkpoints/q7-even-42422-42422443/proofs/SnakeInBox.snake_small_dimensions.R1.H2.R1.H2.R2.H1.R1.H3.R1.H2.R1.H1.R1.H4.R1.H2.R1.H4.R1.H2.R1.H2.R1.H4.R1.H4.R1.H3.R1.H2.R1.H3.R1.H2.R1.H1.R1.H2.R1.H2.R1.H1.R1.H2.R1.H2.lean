import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s16478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927836086473392172) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 9002812823478508863496) (lf 1417261) (lf 1417261)) (lf 138003542139091) (lf 3211625)) (node (node (lf 9597722763) (lf 138546787188800) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 7231925398996240449556) (lf 101717107957927) (lf 101717107957927)) (lf 16376438980) (lf 1135001675037114412)) (node (node (lf 14161240211) (lf 860278797688422412) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 990889781536456754) (lf 68723839311901) (lf 68723839311901)) (lf 136905775554745) (lf 9150359758868735950864)) (node (node (lf 990878240020267148) (lf 14966161468) (lf 990878240020267148) (lf 990878240020267148)) (lf 1053962173398212802) (lf 3359007) (lf 136347495497752))) (node (node (node (lf 7158066364012550996100) (lf 11677466670) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 882780301003620360) (lf 11745452199) (lf 11745452199)) (lf 68725987057693) (lf 102265520676922)) (node (node (lf 95118293049483) (lf 1135020364117164104) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655833) (lf 81371109064724) (lf 3825655833) (lf 3825655833)) (lf 7315742763) (lf 981886984287633466)) (node (node (lf 810733704834072708) (lf 1004411578487455764) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11806492703664705601568) (lf 909834881834975292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16846250203) (lf 9150548910053085855760)) (node (node (lf 1564823) (lf 122609103372362) (lf 1564823) (lf 1564823)) (lf 12322920488879339945998) (lf 3457325) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 9297996781644673400884) (lf 13221601413) (lf 13221601413)) (node (lf 11289920815357093109778) (lf 6789167508031340363788) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 1827023) (lf 100066497314840)) (node (node (lf 13892706443) (lf 16643981388) (lf 13892706443) (lf 13892706443)) (node (lf 16644513972) (lf 990883183661121574) (lf 16644513972) (lf 16644513972)) (lf 16577896691) (lf 1117005968225271886)) (node (node (lf 1269787) (lf 1004411579695415334) (lf 1269787) (lf 1269787)) (node (lf 13222035588) (lf 8117477227315245695044) (lf 13222035588) (lf 13222035588)) (lf 1056879) (lf 94563100622872)) (node (node (lf 1400995) (lf 630578718649188360) (lf 1400995) (lf 1400995)) (lf 102158438020456222074355730) (lf 3522881) (lf 927827290380369948))) (node (node (node (lf 1677860873) (lf 1116992771199598646) (lf 1677860873) (lf 1677860873)) (node (lf 3825639445) (lf 7453367388276404027404) (lf 3825639445) (lf 3825639445)) (lf 1892515) (lf 1008895937198424092)) (node (node (lf 1187981) (lf 1004393985495842824) (lf 1187981) (lf 1187981)) (node (lf 9224227823600260169882) (lf 93465468174378) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136905641205941) (lf 79169132363792)) (node (node (lf 85837127537679366701088780) (lf 1099000916034355242) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575395639430) (lf 134148204101736) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3219847) (lf 102258876825624)) (node (node (lf 860199) (lf 6789149491433807593480) (lf 860199) (lf 860199)) (lf 6510272585) (lf 3277139) (lf 6862999537914772619308)))) (node (node (node (node (lf 155659) (lf 11543347244) (lf 155659) (lf 155659)) (node (lf 59927477723179) (lf 828737105475076104) (lf 59927477723179) (lf 59927477723179)) (lf 8191345281055680184474) (lf 3285391)) (node (node (lf 11476787339) (lf 15033172032) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 9002839851673342902292) (lf 135802102669479) (lf 135802102669479)) (lf 7047274567) (lf 837769597188259894)) (node (node (lf 83417800140907063963435012) (lf 76972793782284) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570745373) (lf 101162049568824) (lf 68723570745373) (lf 68723570745373)) (lf 16712106168) (lf 9664200720)) (node (node (lf 221199) (lf 122608700686404) (lf 221199) (lf 221199)) (lf 8634058124478159274122) (lf 3178789) (lf 136347495530520))) (node (node (node (lf 73733) (lf 113261375242286) (lf 73733) (lf 73733)) (node (lf 1433773) (lf 8117477194329896861704) (lf 1433773) (lf 1433773)) (lf 139103322218653) (lf 819744752043212816)) (node (node (lf 702640716170477700) (lf 16643981384) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524816023605) (lf 7231889380094826070054) (lf 66524816023605) (lf 66524816023605)) (lf 15772246187) (lf 10939367488)) (node (node (lf 5838675991) (lf 105013293416468) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 108858631045180) (lf 614467) (lf 614467)) (lf 2072701) (lf 85766739034136)) (node (node (lf 2214830097) (lf 1099000918718709842) (lf 2214830097) (lf 2214830097)) (lf 999912930287337614) (lf 3162419) (lf 98966515908636))) (node (node (node (lf 4764803079) (lf 12080185396) (lf 4764803079) (lf 4764803079)) (node (lf 6863008549520194945170) (lf 765688909446594572) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 123709958095008) (lf 117658683621400)) (node (node (lf 7600842263877932630150) (lf 1117015860944044108) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67624059232307) (lf 882796793678037030) (lf 67624059232307) (lf 67624059232307)) (lf 16577880275) (lf 15033720928)) (node (node (lf 6107144219) (lf 1004418176765280294) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 990899677141106756) (lf 47834058006599) (lf 47834058006599)) (lf 2056415) (lf 11677319192)) (node (node (lf 1368103) (lf 8117197971152999383048) (lf 1368103) (lf 1368103)) (lf 1089990970752647314) (lf 3293509) (lf 1116978477548503068))) (node (node (node (lf 79791760533807327459983364) (lf 1116994970222854202) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64325524299797) (lf 891789699013197836) (lf 64325524299797) (lf 64325524299797)) (lf 8929278100447367282850) (lf 837764099630121004)) (node (node (lf 1543675923) (lf 1004410478170505224) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311931) (lf 891806191956049962) (lf 68723839311931) (lf 68723839311931)) (lf 1135041812513980596) (lf 963849490866044944)) (node (node (lf 85837127663781805736230924) (lf 105015306682418) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 40136939708425) (lf 3178765) (lf 4832362520)) (node (node (lf 860169) (lf 8117315064743311228936) (lf 860169) (lf 860169)) (lf 5839069209) (lf 3391835) (lf 98967589650476)))) (node (node (node (node (lf 1204357) (lf 117659287601196) (lf 1204357) (lf 1204357)) (node (lf 7315234829) (lf 990866690986704904) (lf 7315234829) (lf 7315234829)) (lf 53332555817037) (lf 3309941)) (node (node (lf 13624500363) (lf 113254932774984) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 8117450179329202356244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781927) (lf 981884785264377910)) (node (node (lf 10182836931262867980292) (lf 105012756578316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516155) (lf 8117450199120411656248) (lf 516155) (lf 516155)) (lf 8389615675) (lf 963849490866438160)) (node (node (lf 1319055) (lf 108864469794886) (lf 1319055) (lf 1319055)) (lf 59929625469003) (lf 3309861) (lf 16643981336))) (node (node (node (lf 4630618117) (lf 8265105211006091182126) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 990866691792273416) (lf 1466419) (lf 1466419)) (lf 138553499295900) (lf 89619861962768)) (node (node (lf 774704907479523460) (lf 1117012562409111624) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362543129) (lf 765703203366191142) (lf 4362543129) (lf 4362543129)) (lf 13429788191944845590572) (lf 123156241842240)) (node (node (lf 14429642887) (lf 860280998456541222) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 115455700910140) (lf 1663171) (lf 1663171)) (lf 68726792364093) (lf 981870486713761816)) (node (node (lf 4362346521) (lf 12818677864) (lf 4362346521) (lf 4362346521)) (lf 1843345) (lf 3391803) (lf 837755297430192156))) (node (node (node (lf 11208302727) (lf 12080218164) (lf 11208302727) (lf 11208302727)) (node (lf 8929061901273685835922) (lf 7231952416195958210572) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 942187) (lf 138549404860440)) (node (node (lf 1224996691971784712) (lf 123159932829786) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 102816351084699) (lf 990883184466690086) (lf 102816351084699) (lf 102816351084699)) (lf 16309182643) (lf 1008923975214694486)) (node (node (lf 12550643867) (lf 1098983323579875366) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 945864780378947654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 137455464071358) (lf 98960341893144)) (node (node (lf 127005875298439) (lf 6567707497755597504520) (lf 127005875298439) (lf 127005875298439)) (lf 5839052823) (lf 3293511) (lf 119857237147676))) (node (node (node (lf 9195012228) (lf 1135009369000837178) (lf 9195012228) (lf 9195012228)) (node (lf 134702322573461) (lf 909804097791148044) (lf 134702322573461) (lf 134702322573461)) (lf 7047258181) (lf 94568939356204)) (node (node (lf 5570453523) (lf 1004413776705437704) (lf 5570453523) (lf 5570453523)) (node (lf 33539064438813) (lf 97863514685490) (lf 33539064438813) (lf 33539064438813)) (lf 16712130775) (lf 702640711539064848)) (node (node (lf 88521223348365) (lf 1004413779926663224) (lf 88521223348365) (lf 88521223348365)) (lf 7047028805) (lf 3490065) (lf 136347495432216)) (node (node (lf 129205167038635) (lf 8117333079141820743688) (lf 129205167038635) (lf 129205167038635)) (lf 8120967193) (lf 3473761) (lf 837764092986343468)))) (node (node (node (node (lf 1335431) (lf 138550008840236) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 7305793433487435923464) (lf 1433647) (lf 1433647)) (lf 51133398229021) (lf 3391869)) (node (node (lf 42334217707533) (lf 138546787221576) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655861) (lf 8117477200926966628372) (lf 3825655861) (lf 3825655861)) (lf 8121032777) (lf 102265520652346)) (node (node (lf 810733704834072708) (lf 1004400583371014164) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564855) (lf 909828287046959160) (lf 1564855) (lf 1564855)) (lf 16980599003) (lf 1134986279256653840)) (node (node (lf 1269903) (lf 1004423676739420234) (lf 1269903) (lf 1269903)) (lf 51132458639373) (lf 3260715) (lf 1135026961187029016))) (node (node (node (lf 9463472261) (lf 100067638165556) (lf 9463472261) (lf 9463472261)) (node (lf 63225878470707) (lf 6789068428839538032652) (lf 63225878470707) (lf 63225878470707)) (lf 778319) (lf 1116982327450206224)) (node (node (lf 3154239499) (lf 13825065036) (lf 3154239499) (lf 3154239499)) (node (lf 136901614297269) (lf 801732000385220646) (lf 136901614297269) (lf 136901614297269)) (lf 1990771) (lf 138549404860488)) (node (node (lf 31337759285257) (lf 1004403883113906214) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681079912863791333380) (lf 134148204068924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16980590836) (lf 810742494416699416)) (node (node (lf 6510092321) (lf 5460866824533992112136) (lf 6510092321) (lf 6510092321)) (lf 50033618214931) (lf 3375425) (lf 10469507100))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (node (lf 3557187605) (lf 828739304498331660) (lf 3557187605) (lf 3557187605)) (lf 1990885) (lf 89620667170844)) (node (node (lf 9731940489) (lf 9150593984532266614870) (lf 9731940489) (lf 9731940489)) (node (lf 855786745484361882) (lf 7748434245155675324458) (lf 855786745484361882) (lf 855786745484361882)) (lf 139104933028083) (lf 1117015863829921888)) (node (node (lf 1286173) (lf 1004411579963850794) (lf 1286173) (lf 1286173)) (node (lf 127007486173319) (lf 990902975675990090) (lf 127007486173319) (lf 127007486173319)) (lf 8658034753) (lf 100059853537304)) (node (node (lf 1035927981061849222) (lf 666607518621007880) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1108007568553951430) (lf 3408207) (lf 9150548916650155622428))) (node (node (node (lf 2885787659) (lf 5100863552) (lf 2885787659) (lf 2885787659)) (node (lf 134152768102548) (lf 76973062553612) (lf 134152768102548) (lf 134152768102548)) (lf 893029) (lf 981879287706239020)) (node (node (lf 14161191059) (lf 122604674154504) (lf 14161191059) (lf 14161191059)) (node (lf 35738221977629) (lf 8117450195821876772914) (lf 35738221977629) (lf 35738221977629)) (lf 16577650871) (lf 774698305040252944)) (node (node (lf 720662262378037388) (lf 122608834625596) (lf 720662262378037388) (lf 720662262378037388)) (lf 1663051) (lf 3326229) (lf 589848)) (node (node (lf 8633913991695816810658) (lf 7231925392399170682888) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 51133398278219) (lf 3195235) (lf 11543248940))))) (node (node (node (node (node (lf 90117) (lf 11543314476) (lf 90117) (lf 90117)) (node (lf 4094009387) (lf 828737102253850632) (lf 4094009387) (lf 4094009387)) (lf 121510733439131) (lf 3178861)) (node (node (lf 10403029131) (lf 622656) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957911) (lf 801722104512135188) (lf 101717107957911) (lf 101717107957911)) (lf 1892455) (lf 11678277678)) (node (node (lf 14161436819) (lf 1004393985764278284) (lf 14161436819) (lf 14161436819)) (node (lf 33538661785629) (lf 1098976173398753330) (lf 33538661785629) (lf 33538661785629)) (lf 16712122612) (lf 783705504831881232)) (node (node (lf 990879889489035404) (lf 1004413780731969604) (lf 990879889489035404) (lf 990879889489035404)) (lf 981897982089117834) (lf 3473695) (lf 138546787188760))) (node (node (node (lf 1089541) (lf 927837185985019950) (lf 1089541) (lf 1089541)) (node (lf 11745452175) (lf 891787499989942280) (lf 11745452175) (lf 11745452175)) (lf 139103322218715) (lf 734172510832263184)) (node (node (lf 95118293082253) (lf 14362001480) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 1098959680724336660) (lf 8120639543) (lf 8120639543)) (lf 7181262891) (lf 1008908582051905594)) (node (node (lf 98966516703364) (lf 1004413777510744084) (lf 98966516703364) (lf 98966516703364)) (node (lf 11806492703664705568800) (lf 990899676335603772) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16846250171) (lf 9150593946049359642640)) (node (node (lf 1826967) (lf 1099000918181838922) (lf 1826967) (lf 1826967)) (lf 13893198023) (lf 3359023) (lf 783712101364776988))) (node (node (node (lf 13221666949) (lf 98960878862388) (lf 13221666949) (lf 13221666949)) (node (lf 102816619602099) (lf 765688906493804556) (lf 102816619602099) (lf 102816619602099)) (lf 1843297) (lf 102265520603160)) (node (node (lf 11745222791) (lf 16912449612) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 91266444918822) (lf 1531963) (lf 1531963)) (lf 16846332147) (lf 1135020366734786638)) (node (node (lf 1946378259) (lf 909832139229970470) (lf 1946378259) (lf 1946378259)) (node (lf 125357547602052) (lf 909834883848290372) (lf 125357547602052) (lf 125357547602052)) (lf 1007727) (lf 11543085080)) (node (node (lf 1466531) (lf 7231754255613330292744) (lf 1466531) (lf 1466531)) (lf 1089990970954113218) (lf 3547567) (lf 10469572636))) (node (node (node (lf 40133852274697) (lf 12214435894) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852204085) (lf 8117450174931155845132) (lf 7852204085) (lf 7852204085)) (lf 1990891) (lf 1134996726765027356)) (node (node (lf 1187977) (lf 860280996443275272) (lf 1187977) (lf 1187977)) (node (lf 35738222026805) (lf 93465736609834) (lf 35738222026805) (lf 35738222026805)) (lf 139104664461493) (lf 79169669234704)) (node (node (lf 85837127663781805736280084) (lf 1004410480989077554) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8486466157489704943750) (lf 3285391) (lf 12482723864)) (node (node (lf 7046750217) (lf 747672308961034248) (lf 7046750217) (lf 7046750217)) (lf 8120967255) (lf 3293523) (lf 810742495222071340)))) (node (node (node (node (lf 9518817189505810874372) (lf 1008900880974053420) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 59926403964941) (lf 882780298319200264) (lf 59926403964941) (lf 59926403964941)) (lf 9224371956933029675162) (lf 3482023)) (node (node (lf 13624270987) (lf 16643981376) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 81370840268820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274535) (lf 100066497396790)) (node (node (lf 10182728842672787832836) (lf 105012756545548) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 95509714830349899516968988) (lf 101162318004280) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056315) (lf 79169938063376)) (node (node (lf 86441664369572614215221262) (lf 1004413780866187334) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 51132458688581) (lf 3195173) (lf 14362001432))) (node (node (node (lf 4630585349) (lf 123156980039726) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 909801898499457032) (lf 1433745) (lf 1433745)) (lf 138553499295962) (lf 837759150552727568)) (node (node (lf 774698310208405636) (lf 16912449608) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825639449) (lf 7453250308979743342630) (lf 3825639449) (lf 3825639449)) (lf 137454725709994) (lf 113260637044800)) (node (node (lf 12282159251) (lf 122605479460884) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 990902974870536252) (lf 680003) (lf 680003)) (lf 70926889492541) (lf 85767007469592)) (node (node (lf 4362346525) (lf 122610311299164) (lf 4362346525) (lf 4362346525)) (lf 1843407) (lf 3227955) (lf 819740898383806492))) (node (node (node (lf 4765048839) (lf 981883680853655604) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273753084066) (lf 765688909715030028) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 942181) (lf 117660831105048)) (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (node (lf 33539064422427) (lf 891803992664358950) (lf 33539064422427) (lf 33539064422427)) (lf 16577880243) (lf 16644595832)) (node (node (lf 3959644179) (lf 105014501376038) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 990899677409542212) (lf 47834057990151) (lf 47834057990151)) (lf 2056383) (lf 963865983540641816)) (node (node (lf 3691372583) (lf 630578721601978376) (lf 3691372583) (lf 3691372583)) (lf 8929206034056095482002) (lf 3342661) (lf 1134992876326420508))) (node (node (node (lf 79174032212100) (lf 1135009369000771642) (lf 79174032212100) (lf 79174032212100)) (node (lf 7852171285) (lf 891789699281633292) (lf 7852171285) (lf 7852171285)) (lf 1876069) (lf 94568939257900)) (node (node (lf 1812111379) (lf 891817738707189768) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504365) (lf 909820590197129258) (lf 33539064504365) (lf 33539064504365)) (lf 1135043461982748852) (lf 1008885487810838544)) (node (node (lf 86322065875085) (lf 122607492726834) (lf 86322065875085) (lf 86322065875085)) (lf 7047028807) (lf 3293453) (lf 524312)) (node (node (lf 32438747504683) (lf 747672311913824264) (lf 32438747504683) (lf 32438747504683)) (lf 8120885273) (lf 3539291) (lf 9297969755648862617644)))) (node (node (node (node (lf 1335429) (lf 119858310889516) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059404) (lf 74773770502152) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 68725987057755) (lf 3252619)) (node (node (lf 1155085) (lf 622664) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 882786897804951572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15503777959) (lf 1008906383028650038)) (node (node (lf 10182836931263069331460) (lf 860278798225293332) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 516151) (lf 882806689014251576) (lf 516151) (lf 516151)) (lf 8255135803) (lf 981863889644355600)) (node (node (lf 1564833) (lf 122608834904134) (lf 1564833) (lf 1564833)) (lf 51132458688525) (lf 3326245) (lf 16912449560))) (node (node (node (lf 172037) (lf 9150548926545760272430) (lf 172037) (lf 172037)) (node (lf 32439284441139) (lf 74774039298056) (lf 32439284441139) (lf 32439284441139)) (lf 794719) (lf 927831143100301328)) (node (node (lf 1171471) (lf 1117015860944044104) (lf 1171471) (lf 1171471)) (node (lf 8120705081) (lf 9002776811174164250662) (lf 8120705081) (lf 8120705081)) (lf 13429720636300764741676) (lf 138549404860480)) (node (node (lf 14429905047) (lf 860285396503117862) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 120953259130940) (lf 1728707) (lf 1728707)) (lf 114852675792889672658288700) (lf 1008892084880637976)) (node (node (lf 6509830169) (lf 14966161512) (lf 6509830169) (lf 6509830169)) (lf 15034073232) (lf 3506491) (lf 102265050841116))) (node (node (node (lf 13355786375) (lf 119858847760436) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 7453313345080875483148) (lf 1482805) (lf 1482805)) (lf 13060808272824844976194) (lf 774708756574732316)) (node (node (lf 1224996691971768328) (lf 136354072559706) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001260109995) (lf 91266713714726) (lf 138001260109995) (lf 138001260109995)) (lf 2007157) (lf 1117010366271782998)) (node (node (lf 14698127515) (lf 1004400584847409194) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 990900776652734534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8658067553) (lf 98960878764056)) (node (node (lf 819750800901554310) (lf 6789068426640514777096) (lf 819750800901554310) (lf 819750800901554310)) (lf 135804116164807) (lf 3342663) (lf 123155772080156))) (node (node (node (lf 9664798854) (lf 12482871354) (lf 9664798854) (lf 9664798854)) (node (lf 134702591025301) (lf 945832894541742092) (lf 134702591025301) (lf 134702591025301)) (lf 860261) (lf 927836092177694764)) (node (node (lf 10134659219) (lf 945860934235734024) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 7305793456577180106802) (lf 68723570860077) (lf 68723570860077)) (lf 16712130743) (lf 85771570872336)) (node (node (lf 121506840682645) (lf 105015709335608) (lf 121506840682645) (lf 121506840682645)) (lf 4899512329) (lf 3178773) (lf 138546787123224)) (node (node (lf 129205167055019) (lf 765686710423339016) (lf 129205167055019) (lf 129205167055019)) (lf 8120770585) (lf 3490145) (lf 102266124582956)))) (node (node (node (node (lf 1204363) (lf 810743595270570030) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852390) (lf 7453367386077380771848) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 68725718605853) (lf 3416479)) (node (node (lf 42334217805837) (lf 13825065032) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772813337) (lf 909808495569223700) (lf 31339772813337) (lf 31339772813337)) (lf 13282196222757368004680) (lf 102265520717882)) (node (node (lf 85771907383428) (lf 1004403881905946644) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564847) (lf 990893080339775544) (lf 1564847) (lf 1564847)) (lf 16980598971) (lf 9664299024)) (node (node (lf 1564827) (lf 111063493050442) (lf 1564827) (lf 1564827)) (lf 59928551661581) (lf 3309867) (lf 1117015860944044056))) (node (node (node (lf 10000343173) (lf 837768491032854580) (lf 10000343173) (lf 10000343173)) (node (lf 63225610002451) (lf 666609717644263436) (lf 63225610002451) (lf 63225610002451)) (lf 1843423) (lf 1134996725959720976)) (node (node (lf 5301985295) (lf 14362001484) (lf 5301985295) (lf 5301985295)) (node (lf 12416630964) (lf 9002812839971183280166) (lf 12416630964) (lf 12416630964)) (lf 7852679251) (lf 1335372)) (node (node (lf 1677893641) (lf 105014501015590) (lf 1677893641) (lf 1677893641)) (node (lf 11953940559313576148996) (lf 7453376426261984362564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139105000128732) (lf 819749693805658136)) (node (node (lf 10805813393) (lf 6124949611188743929864) (lf 10805813393) (lf 10805813393)) (lf 63227757748243) (lf 3408193) (lf 1008892084880932892))) (node (node (node (lf 13355901063) (lf 837769591349788726) (lf 13355901063) (lf 13355901063)) (node (lf 7852171315) (lf 76972793757708) (lf 7852171315) (lf 7852171315)) (lf 1876131) (lf 85766403784732)) (node (node (lf 9731940489) (lf 105014501302310) (lf 9731940489) (lf 9731940489)) (node (lf 1126004372998078634) (lf 8117369126630537445418) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 139104664576181) (lf 1135030262339436640)) (node (node (lf 33537050976269) (lf 1004423674591936554) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 990902975944425546) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8657838145) (lf 100060390408216)) (node (node (lf 8486322024707295297670) (lf 666607518889443336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 999917328870719638) (lf 3490127) (lf 9298275991627431346204))) (node (node (node (lf 5033271307) (lf 589888) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 1098955282677825548) (lf 1499191) (lf 1499191)) (lf 958565) (lf 1008900885470511148)) (node (node (lf 12013723795) (lf 105012488142856) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311925) (lf 882803390479368242) (lf 68723839311925) (lf 68723839311925)) (lf 2039929) (lf 774698305577123856)) (node (node (lf 8117288054694580748428) (lf 122609103093820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 50033081294923) (lf 3391773) (lf 117653516124184)) (node (node (lf 8633859947400709554314) (lf 7453286321284087955464) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 104576584825608357357961242) (lf 3228003) (lf 1116987273641459756))))) (node (node (node (node (node (lf 155653) (lf 1008900880974020652) (lf 155653) (lf 155653)) (node (lf 3020251149) (lf 7231952413996934955016) (lf 3020251149) (lf 3020251149)) (lf 138003542139083) (lf 3244397)) (node (node (lf 11476770955) (lf 14362001472) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 828743699323617300) (lf 135802102669491) (lf 135802102669491)) (lf 7449944167) (lf 819754099167117364)) (node (node (lf 1220629) (lf 1004411577950584844) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 882806686598266936) (lf 68723570810925) (lf 68723570810925)) (lf 136905708437688) (lf 95667175669776)) (node (node (lf 270363) (lf 1004423676336767044) (lf 270363) (lf 270363)) (lf 1053955576127045770) (lf 3490079) (lf 622616))) (node (node (node (lf 872488965) (lf 11677532206) (lf 872488965) (lf 872488965)) (node (lf 11745419407) (lf 891787500258377736) (lf 11745419407) (lf 11745419407)) (lf 123709890977949) (lf 774708755769425936)) (node (node (lf 95118293049477) (lf 14630469704) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543157) (lf 6567806593440074252326) (lf 4362543157) (lf 4362543157)) (lf 16846250187) (lf 1116994973108994106)) (node (node (lf 1237015) (lf 1004418175557320724) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 107759119401020) (lf 565315) (lf 565315)) (lf 16846119099) (lf 837755296490422296)) (node (node (lf 8191210140627507527822) (lf 1004423677276291154) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 13893197967) (lf 3506479) (lf 95667980976156))) (node (node (node (lf 1105927) (lf 12080119860) (lf 1105927) (lf 1105927)) (node (lf 102816485367955) (lf 7231889365801174908940) (lf 102816485367955) (lf 102816485367955)) (lf 12987084341976450695200) (lf 10939269144)) (node (node (lf 13892706439) (lf 1008923970718318668) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 91266713354278) (lf 33539064487979) (lf 33539064487979)) (lf 16443662547) (lf 14362894422)) (node (node (lf 1946378251) (lf 1004413778718703654) (lf 1946378251) (lf 1946378251)) (node (lf 125357547602052) (lf 909834884116725828) (lf 125357547602052) (lf 125357547602052)) (lf 115457138689183988937637950) (lf 1116987273641295896)) (node (node (lf 434181) (lf 7305541231908302716936) (lf 434181) (lf 434181)) (lf 981902380672499858) (lf 3178821) (lf 963856087936204828))) (node (node (node (lf 4899086345) (lf 102259413745722) (lf 4899086345) (lf 4899086345)) (node (lf 4094074901) (lf 882782499758440460) (lf 4094074901) (lf 4094074901)) (lf 1925283) (lf 810742501865848876)) (node (node (lf 1319057) (lf 860285394489851912) (lf 1319057) (lf 1319057)) (node (lf 35738222026797) (lf 882798992432857130) (lf 35738222026797) (lf 35738222026797)) (lf 1135043461982863540) (lf 79169937670160)) (node (node (lf 85837127663781805736280076) (lf 1004411580500721714) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4899528773) (lf 3293443) (lf 981886979388424216)) (node (node (lf 466953) (lf 7231871349203642138632) (lf 466953) (lf 466953)) (lf 6510272537) (lf 3342675) (lf 810742495758942252)))) (node (node (node (node (lf 1106053) (lf 1116987273641558060) (lf 1106053) (lf 1106053)) (node (lf 4094009357) (lf 891787497708158984) (lf 4094009357) (lf 4094009357)) (lf 9224371956933029609626) (lf 3178869)) (node (node (lf 11476885643) (lf 16912449600) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 1098959680723976212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6912794663) (lf 100066497462326)) (node (node (lf 10182836931263069331474) (lf 76972794044428) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1564735) (lf 1098979471933276216) (lf 1564735) (lf 1564735)) (lf 8389615723) (lf 927820693310603280)) (node (node (lf 1319067) (lf 1004418178912763974) (lf 1319067) (lf 1319067)) (lf 59928551710789) (lf 3227941) (lf 14630469656))) (node (node (node (lf 1409392645) (lf 136351119769646) (lf 1409392645) (lf 1409392645)) (node (lf 1417361) (lf 909801898767892488) (lf 1417361) (lf 1417361)) (lf 123160135155868) (lf 89619861864464)) (node (node (lf 774704907479523466) (lf 1008923970718318664) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639541) (lf 7748398214159633039398) (lf 8120639541) (lf 8120639541)) (lf 68726792478765) (lf 117658683621440)) (node (node (lf 14429642899) (lf 122605479493652) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 111057654333500) (lf 1614019) (lf 1614019)) (lf 68727329366109) (lf 10469212184)) (node (node (lf 6509830173) (lf 122610311331932) (lf 6509830173) (lf 6509830173)) (lf 15101190289) (lf 3277107) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 1008905279020531764) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 801717706465624076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 876647) (lf 123156241842200)) (node (node (lf 1224988445433233416) (lf 123159664394326) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94905178124558541550665754) (lf 7748542329347709157414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16846315731) (lf 16912769148)) (node (node (lf 6107389979) (lf 105014501408806) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 107759388131396) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2023647) (lf 1008901980485435416)) (node (node (lf 3154436103) (lf 630578721870413832) (lf 3154436103) (lf 3154436103)) (lf 1761367) (lf 3162439) (lf 10469605404))) (node (node (node (lf 79174032212100) (lf 12482838586) (lf 79174032212100) (lf 79174032212100)) (node (lf 101716973740181) (lf 8117477196528920117260) (lf 101716973740181) (lf 101716973740181)) (lf 7315726437) (lf 94568939323436)) (node (node (lf 3422724115) (lf 1004411577682149384) (lf 3422724115) (lf 3422724115)) (node (lf 33539064504349) (lf 93465736970282) (lf 33539064504349) (lf 33539064504349)) (lf 16712130803) (lf 1116971880478343184)) (node (node (lf 121506572230805) (lf 122607492759602) (lf 121506572230805) (lf 121506572230805)) (lf 4899528713) (lf 3375377) (lf 119852807749656)) (node (node (lf 10994736874783114616842) (lf 747672312182259720) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 8120967241) (lf 3318163) (lf 819749694476828716)))) (node (node (node (node (lf 1138823) (lf 123156845821996) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 74774038937608) (lf 11611234445) (lf 11611234445)) (lf 53332555816989) (lf 3187075)) (node (node (lf 24740957921293) (lf 123151745384520) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 882786898073387028) (lf 1515577) (lf 1515577)) (lf 135255433986214) (lf 1116992774085738550)) (node (node (lf 99516339626131) (lf 1004393986301149204) (lf 99516339626131) (lf 99516339626131)) (node (lf 516143) (lf 882806689282687032) (lf 516143) (lf 516143)) (lf 16980599027) (lf 1008885487811231760)) (node (node (lf 1826977) (lf 122608834936902) (lf 1826977) (lf 1826977)) (lf 59928551710733) (lf 3162411) (lf 1008923970718318616))) (node (node (node (lf 4630683653) (lf 9150593962542034059310) (lf 4630683653) (lf 4630683653)) (node (lf 63225610018867) (lf 1098953083654569992) (lf 63225610018867) (lf 63225610018867)) (lf 778331) (lf 981874338628845584)) (node (node (lf 3154255887) (lf 1135030259721961544) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023577) (lf 7231925408891845099558) (lf 66524816023577) (lf 66524816023577)) (lf 110016824868412175078228012) (lf 10939367496)) (node (node (lf 963870385950048390) (lf 1004400584578973734) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 120953527566396) (lf 1613893) (lf 1613893)) (lf 114852675792889672121417788) (lf 1116978477548142616)) (node (node (lf 4362346513) (lf 134153237332072) (lf 4362346513) (lf 4362346513)) (lf 1728595) (lf 3277117) (lf 9150422815860589019164))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (node (lf 4094074931) (lf 8117396131735627300876) (lf 4094074931) (lf 4094074931)) (lf 1892581) (lf 819744752848519196)) (node (node (lf 9731956877) (lf 136354475212896) (lf 9731956877) (lf 9731956877)) (node (lf 138001260109979) (lf 7231925411090868355114) (lf 138001260109979) (lf 138001260109979)) (lf 13724918087124272316468) (lf 1008926174237950042)) (node (node (lf 12550627475) (lf 122606955495466) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 108858899759174) (lf 127008023109831) (lf 127008023109831)) (lf 8658067521) (lf 12080021528)) (node (node (lf 1035927981531652258) (lf 666607515668217864) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 118211661586583) (lf 3162443) (lf 136349911810076))) (node (node (node (lf 9664798852) (lf 123157785346106) (lf 9664798852) (lf 9664798852)) (node (lf 134152768102578) (lf 990868890815528972) (lf 134152768102578) (lf 134152768102578)) (lf 7852630117) (lf 11544059948)) (node (node (lf 10403094675) (lf 990896930509520904) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 7453367409167124955186) (lf 68723570860061) (lf 68723570860061)) (lf 16577781975) (lf 6420241635954756255760)) (node (node (lf 121506840682637) (lf 122607895380024) (lf 121506840682637) (lf 121506840682637)) (lf 57729259970569) (lf 3277077) (lf 5100863512)) (node (node (lf 129204361715851) (lf 765686710691774472) (lf 129204361715851) (lf 129204361715851)) (lf 1549291054145536024) (lf 3514795) (lf 9297996777246626889772)))) (node (node (node (node (lf 1335435) (lf 98967723868206) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 8117450172732132589576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 68725987057741) (lf 3383707)) (node (node (lf 80999653353768227677749252) (lf 981897974504865864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362543159) (lf 909808495837659156) (lf 4362543159) (lf 4362543159)) (lf 1925227) (lf 102265520750650)) (node (node (lf 98966516703378) (lf 122605479100436) (lf 98966516703378) (lf 98966516703378)) (node (lf 11806208975238779568160) (lf 101162318364728) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16846315739) (lf 117657408552976)) (node (node (lf 1826971) (lf 122609103339594) (lf 1826971) (lf 1826971)) (lf 59929625468941) (lf 3326251) (lf 774704902646890524))) (node (node (node (lf 13221568645) (lf 837768491569725492) (lf 13221568645) (lf 13221568645)) (node (lf 63225878437907) (lf 6272640659568023879692) (lf 63225878437907) (lf 63225878437907)) (lf 1827035) (lf 94568939094040)) (node (node (lf 11745239183) (lf 14630469708) (lf 11745239183) (lf 11745239183)) (node (lf 136351858475188) (lf 828753594928267302) (lf 136351858475188) (lf 136351858475188)) (lf 7852679219) (lf 138549404860492)) (node (node (lf 3825410069) (lf 882810541465698342) (lf 3825410069) (lf 3825410069)) (node (lf 11953940561512599404548) (lf 891820485338775620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16980590812) (lf 94562295316504)) (node (node (lf 15100813469) (lf 6272523563778688778248) (lf 15100813469) (lf 15100813469)) (lf 12470512451469747699730) (lf 3473729) (lf 1116978477548437532))) (node (node (node (lf 13356032135) (lf 100060390490166) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 76973062193164) (lf 64324987412501) (lf 64324987412501)) (lf 1925351) (lf 927831143905607708)) (node (node (lf 10805715085) (lf 1004384089891045384) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998078618) (lf 828755796904312874) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 139104933028069) (lf 702640708586242064)) (node (node (lf 51131384569877) (lf 105014769811498) (lf 51131384569877) (lf 51131384569877)) (node (lf 963883583311200390) (lf 111057923014730) (lf 963883583311200390) (lf 963883583311200390)) (lf 3162371) (lf 12214255640)) (node (node (lf 466983) (lf 9002677715489687502856) (lf 466983) (lf 466983)) (lf 1108007568553951382) (lf 3539279) (lf 783720897994670124))) (node (node (node (lf 2885902347) (lf 123151745351744) (lf 2885902347) (lf 2885902347)) (node (lf 31339772796967) (lf 747678909252026388) (lf 31339772796967) (lf 31339772796967)) (lf 827461) (lf 1008913530458210348)) (node (node (lf 14161207443) (lf 122604674187272) (lf 14161207443) (lf 14161207443)) (node (lf 35738221912093) (lf 909824988243640370) (lf 35738221912093) (lf 35738221912093)) (lf 8121131113) (lf 7600833256674315042832)) (node (node (lf 990879889489084564) (lf 12818645052) (lf 990879889489084564) (lf 990879889489084564)) (lf 58829979639883) (lf 3490077) (lf 119852807815192)) (node (node (lf 8633913990596238000266) (lf 7748434226463977652232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 104576584825608357357895706) (lf 3260771) (lf 1135001672419377196))))) (node (node (node (node (node (lf 155655) (lf 1135001672419442732) (lf 155655) (lf 155655)) (node (lf 7315234859) (lf 828737105206640648) (lf 7315234859) (lf 7315234859)) (lf 138003407855819) (lf 3309933)) (node (node (lf 13624254603) (lf 14630469696) (lf 13624254603) (lf 13624254603)) (node (lf 101717107859607) (lf 828743702276407316) (lf 101717107859607) (lf 101717107859607)) (lf 7986815079) (lf 837768497676632116)) (node (node (lf 29139004497941) (lf 909832137485139980) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570810909) (lf 909828284765143096) (lf 68723570810909) (lf 68723570810909)) (lf 16712122552) (lf 98965710602256)) (node (node (lf 270351) (lf 107764958167108) (lf 270351) (lf 270351)) (lf 1053962173196812426) (lf 3522847) (lf 123151745384472))) (node (node (node (lf 1409359877) (lf 1008901980485648430) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 7748542312855034740744) (lf 855780147877691534) (lf 855780147877691534)) (lf 139103053766813) (lf 810737552788455440)) (node (node (lf 6346382602072256233604) (lf 15033172040) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737953542169) (lf 765703200144965670) (lf 35737953542169) (lf 35737953542169)) (lf 16846250155) (lf 1135009371618508858)) (node (node (lf 3691192343) (lf 1004423673115541524) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 107759387836476) (lf 581699) (lf 581699)) (lf 9298289549712696230074) (lf 85766202163224)) (node (node (lf 2214830105) (lf 122609640243282) (lf 2214830105) (lf 2214830105)) (lf 13893165199) (lf 3522863) (lf 810733699665920028))) (node (node (node (lf 2617319431) (lf 1135006070465888308) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 7305676342096147333132) (lf 102816619585683) (lf 102816619585683)) (lf 15101304993) (lf 1597464)) (node (node (lf 13892968591) (lf 1117010363385823308) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487963) (lf 882796793409601574) (lf 33539064487963) (lf 33539064487963)) (lf 16443662515) (lf 14631067738)) (node (node (lf 3959660571) (lf 945860936248999974) (lf 3959660571) (lf 3959660571)) (node (lf 125357547602052) (lf 945863680867319876) (lf 125357547602052) (lf 125357547602052)) (lf 2056439) (lf 95662343831576)) (node (node (lf 1315106070263595012) (lf 7453115184498247565320) (lf 1315106070263595012) (lf 1315106070263595012)) (lf 1089988771729391762) (lf 3227973) (lf 1008892084880998428))) (node (node (node (lf 4899151881) (lf 12482773050) (lf 4899151881) (lf 4899151881)) (node (lf 7852236853) (lf 882782500026875916) (lf 7852236853) (lf 7852236853)) (lf 1990819) (lf 819749701120606252)) (node (node (lf 1204243) (lf 882810539452432392) (lf 1204243) (lf 1204243)) (node (lf 35738222026781) (lf 882798992701292586) (lf 35738222026781) (lf 35738222026781)) (lf 1117027414004498612) (lf 9663873040)) (node (node (lf 85837127663780156267462668) (lf 1004413779524010034) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 57729259987013) (lf 3211529) (lf 1135009369000722456)) (node (node (lf 860217) (lf 7453232278088559411208) (lf 860217) (lf 860217)) (lf 8120885321) (lf 3293529) (lf 810742496027377708)))) (node (node (node (node (lf 1138821) (lf 113261241024556) (lf 1138821) (lf 1138821)) (node (lf 7315365933) (lf 909801896486076424) (lf 7315365933) (lf 7315365933)) (lf 1810525) (lf 3277173)) (node (node (lf 13624369291) (lf 1135043453861691456) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 7453367392674450538516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577781959) (lf 927841589735833654)) (node (node (lf 10182836929063844724740) (lf 122604942589964) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 532543) (lf 7453367412465659838520) (lf 532543) (lf 532543)) (lf 8389615707) (lf 9664266256)) (node (node (lf 1319063) (lf 1004423676470984774) (lf 1319063) (lf 1319063)) (lf 42336231399437) (lf 3260709) (lf 15033171992))) (node (node (node (lf 106501) (lf 138550143057966) (lf 106501) (lf 106501)) (node (lf 11678351504) (lf 8117513223126915891208) (lf 11678351504) (lf 11678351504)) (lf 138553297944732) (lf 89619861930000)) (node (node (lf 774704907278172292) (lf 1117010363385823304) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 66524279119897) (lf 765703203097755686) (lf 66524279119897) (lf 66524279119897)) (lf 68726792233005) (lf 119857706909760)) (node (node (lf 12282159239) (lf 1099000914557960212) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 111057922768956) (lf 1630403) (lf 1630403)) (lf 68727329366077) (lf 963856087935844376)) (node (node (lf 2214797329) (lf 1099000919389798492) (lf 2214797329) (lf 2214797329)) (lf 1695889) (lf 3359035) (lf 837755296893321244))) (node (node (node (lf 10134560903) (lf 1135006070465953844) (lf 10134560903) (lf 10134560903)) (node (lf 8929061900174174208146) (lf 828739301277106188) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 942183) (lf 136350381572120)) (node (node (lf 1224996691971784716) (lf 136353804124246) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550600218) (lf 909818391442309158) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16846315699) (lf 981902377450422358)) (node (node (lf 10537361547) (lf 122606687453222) (lf 10537361547) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 1098986069003403332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023615) (lf 1116988373152940056)) (node (node (lf 127005875364007) (lf 9002641686692668473352) (lf 127005875364007) (lf 127005875364007)) (lf 5839151175) (lf 3211591) (lf 117658213859356))) (node (node (node (lf 79174032212100) (lf 1116994970222919738) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702591025331) (lf 909804097522712588) (lf 134702591025331) (lf 134702591025331)) (lf 7852597349) (lf 107213927022636)) (node (node (lf 5570207763) (lf 909832137216704520) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860085) (lf 882803388063383602) (lf 68723570860085) (lf 68723570860085)) (lf 16712130791) (lf 702640711002193936)) (node (node (lf 121506572230797) (lf 1004411580903374904) (lf 121506572230797) (lf 121506572230797)) (lf 57729259986953) (lf 3457297) (lf 123151745286168)) (node (node (lf 10994736881380184383498) (lf 765686707470549000) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 6510157849) (lf 3408225) (lf 819749695013699628)))) (node (node (node (node (lf 1204359) (lf 136350985551916) (lf 1204359) (lf 1204359)) (node (lf 11611226252) (lf 1098953083654209544) (lf 11611226252) (lf 11611226252)) (lf 68725718605901) (lf 3219847)) (node (node (lf 42333143965709) (lf 136347495530568) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558581) (lf 891794097059708948) (lf 35737953558581) (lf 35737953558581)) (lf 8121032807) (lf 1135007172595253302)) (node (node (lf 99516339626117) (lf 1004396185324437524) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564859) (lf 891813888269008952) (lf 1564859) (lf 1564859)) (lf 16980599019) (lf 1116971880478736400)) (node (node (lf 1269911) (lf 1004418179181199434) (lf 1269911) (lf 1269911)) (lf 59929625468997) (lf 3244331) (lf 1117010363385823256))) (node (node (node (lf 565253) (lf 819754093060210740) (lf 565253) (lf 565253)) (node (lf 63225878454323) (lf 1098953083654602760) (lf 63225878454323) (lf 63225878454323)) (lf 778327) (lf 1008895936393117712)) (node (node (lf 5301739535) (lf 1135043453861691464) (lf 5301739535) (lf 5301739535)) (node (lf 8120639513) (lf 7453286337776762372134) (lf 8120639513) (lf 8120639513)) (lf 7449731119) (lf 1597512)) (node (node (lf 1677910037) (lf 860288695038050342) (lf 1677910037) (lf 1677910037)) (node (lf 11953940561512800755778) (lf 7248609340) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 139105067245789) (lf 1134992876326060056)) (node (node (lf 6509830161) (lf 134155384815724) (lf 6509830161) (lf 6509830161)) (lf 63228026216531) (lf 3350935) (lf 85766739329052))) (node (node (node (lf 13355835527) (lf 136351522422836) (lf 13355835527) (lf 13355835527)) (node (lf 33538661834773) (lf 828739304229896204) (lf 33538661834773) (lf 33538661834773)) (lf 1925349) (lf 837759151358033948)) (node (node (lf 1187983) (lf 138553498501216) (lf 1187983) (lf 1187983)) (node (lf 138001260044443) (lf 7453286339975785627690) (lf 138001260044443) (lf 138001260044443)) (lf 13724936101522781798452) (lf 1135026963804553306)) (node (node (lf 14698373275) (lf 1004410480452206634) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 1098987168515031110) (lf 118211393151111) (lf 118211393151111)) (lf 8658034785) (lf 1008905279020367896)) (node (node (lf 1035923583015338118) (lf 7231790284410349322248) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 135804116164759) (lf 3359055) (lf 138548935098396))) (node (node (node (lf 1138699) (lf 9298276008120105762874) (lf 1138699) (lf 1138699)) (node (lf 134152566751380) (lf 990868891083964428) (lf 134152566751380) (lf 134152566751380)) (lf 7315693637) (lf 963864889196724268)) (node (node (lf 12013707411) (lf 105012488110088) (lf 12013707411) (lf 12013707411)) (node (lf 35738221977645) (lf 7748515314347014651954) (lf 35738221977645) (lf 35738221977645)) (lf 16577781943) (lf 6715389541134645952528)) (node (node (lf 121506572181645) (lf 122607895412792) (lf 121506572181645) (lf 121506572181645)) (lf 7047028745) (lf 3293461) (lf 113254932742168)) (node (node (lf 6862972516324592599178) (lf 801715504489578504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1794139) (lf 3162467) (lf 94562832351276)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 882780300735184904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 53332555702301) (lf 3539327)) (node (node (lf 81000834017453136196747268) (lf 1117005965339246664) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737953558553) (lf 990873289130475540) (lf 35737953558553) (lf 35737953558553)) (lf 7315742795) (lf 927843788759089210)) (node (node (lf 98966046916740) (lf 1004410478975811604) (lf 98966046916740) (lf 98966046916740)) (node (lf 96718788228421268288241696) (lf 891820483057057852) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846315707) (lf 8265105194513416765456)) (node (node (lf 1237135) (lf 111063493083210) (lf 1237135) (lf 1237135)) (lf 1695823) (lf 3375405) (lf 774704902915325980))) (node (node (node (lf 10000375941) (lf 102266661453876) (lf 10000375941) (lf 10000375941)) (node (lf 11289920813158069854226) (lf 747674510937079820) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1827031) (lf 107213926793240)) (node (node (lf 11745222795) (lf 15033172044) (lf 11745222795) (lf 11745222795)) (node (lf 16644513974) (lf 828753597881057318) (lf 16644513974) (lf 16644513974)) (lf 7718199347) (lf 981897979403911246)) (node (node (lf 3825410057) (lf 1004410480183771174) (lf 3825410057) (lf 3825410057)) (node (lf 15302435010) (lf 891820485607211076) (lf 15302435010) (lf 15302435010)) (lf 16980541660) (lf 94562832187416)) (node (node (lf 1368227) (lf 6789032397843495747592) (lf 1368227) (lf 1368227)) (lf 12470512453668770955282) (lf 3506497) (lf 85767007830044))) (node (node (node (lf 1122313) (lf 12214337590) (lf 1122313) (lf 1122313)) (node (lf 4094107701) (lf 7305793435686459179020) (lf 4094107701) (lf 4094107701)) (lf 1990887) (lf 10940022812)) (node (node (lf 10805715085) (lf 860278797419986952) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998013082) (lf 828755797172748330) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 139104933028021) (lf 774698303697911824)) (node (node (lf 51131384569869) (lf 122606955888682) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035941177349128326) (lf 1098989367538286666) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3187075) (lf 1116992771199516696)) (node (node (lf 319497) (lf 6272640657369000624136) (lf 319497) (lf 319497)) (lf 1108007568553853078) (lf 3162451) (lf 95669054717996))) (node (node (node (lf 5033517067) (lf 136347495497792) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796951) (lf 801722101559345172) (lf 31339772796951) (lf 31339772796951)) (lf 16443547845) (lf 1116987276527599660)) (node (node (lf 12013756563) (lf 1004384090159480844) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311917) (lf 945853785262669874) (lf 68723839311917) (lf 68723839311917)) (lf 66528306077753) (lf 94567664025616)) (node (node (lf 990879889489084556) (lf 14966128700) (lf 990879889489084556) (lf 990879889489084556)) (lf 99740291233317385788735498) (lf 3522845) (lf 123151745351704)) (node (node (lf 8633913991695749628042) (lf 8117369107938839773192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 121510733439179) (lf 3342691) (lf 94563100852268))))))
set_option maxRecDepth 524288 in
private def p16478 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17cc2194b4b80c20254069475f809a013c0d2461f974a059230ec0b701a1186e08184d1049d0cc61988bb0804f009c5d9447b88f62e4230cc30f173918561ca8b4a8c1f0e6c5e2460b8a2e1542304c31517950a8e151875e8c030c3c5de45fd84222ee2015c325005517d62518bae8bdb0c9c30045db80662dfa2e1c1c116ed0c8e1878322843b0c5410e437f86520dfa222c1b516d910ce2198444869b0c9c1a64353864e0d4a10fc315043d086e18a821a88730c3c5b1431f861e0c7a18ec30f06390ce61928338866f0c9419b433d864a0cf21dec32b07790d3e193834e86a30c9c1a843c186560f021fec43507f90e8621c83a08b03170c2c045c18b8617022d3c5c30b4d062e2fa818a8afb17d42be45b78bea176a2b8c5f50ae1164e2db8592801717b400545e78bda179a2b5c5ed0ad5178e2f685e28b43182c2d045fb8c3618622f4c61b0bd116c630d85b08acb18742b245d78c3a175a2d7c61d0b5d17e6304860e8b6b18242da45858c2a16122aec6150ab9177e30a85de8a8b187c2a244538bfa114a2fbc5fb08a5161e2fc84528b0b17dc229418b8b0a062a2c1c583031516062c3818a8acb16040c5400b8aca002a2aec55d00150c4623a8b98859b0c4416642cf86220b3a1fdc43507f50efe19583be868b0c5c5ee432d865a0d125eac1bf17a92f3e18b8bce9737156c5cd4bc789462f1a5d4c33117512eb62688bac97430cc45d04b9588f22e525c1c1c31705185e1888616974f0cc45d3404b864e012a0c1c32d03052d9e1968b6696df109c5b742278636089a0fbc1c103ed07ee0e081fa83f307040fc433f865a0cfa1c4c33107110e0e198838287030cc41c0428d86320a32148c31905210a4e18c829287870ccc1e142e1862e0b8216dc31705b50b6618b82d883b306fc0ec41d5837e07520edc1bf03b507f60e081fc8493070c124424d838609321e5c33307950f1619983c483a706fc0e94361865e0d821efc43f07bd0f7621f83dc85170c64145428f86320a3a128c1c304a1092e0e1824a849f070c12741ff838207fa1b1c32f06c50d7e197835e86b70cbc1ad435d865e0d721c2c33107090e1e198838687930ccc1e443d9887e0f621edc43f07b5112621d8448881710f42054409887a1022206c43d0819053e198814e97c70cbc5f14bd386662f4a538c1c114e12df621f8b7c97170c645c54beb80860d1a5f4c11117cf2f0419d4be5892214125f1c05d09260d8a5f0c1c30a3614541284bdf818602fc010433b864a0cea1e3c333078d15fe2e1857e97bb146c16d4345807a0d12151c2b705460acc3ac4bdb80a22f6601d806a90c30c9401a810f17820cea1e3c4d1078d1d7e430875e878f040c1e345ff8f02018438b4075807e085403a42dd862e0b722cec4a100f2114c0f685ff0b6e1672430c2b1054221823afc75f053a1dc25ebc01700d52f5602881d897a710f421f83c297a312442a84bcf8a360b725e6c333078d01c601d8070979702d410f42df862e0b7a53bc3170a360b7a538c4a9012207f2536c07903dd22b61f988ac94c70fac1f283e9116528e609f813b147129865308a6d14c60e3453b4a6d94c229b41c58a6694db0e44530ca7114da0e5c5304bc98a8e141a5a5c393071e2d2a5e2c03117892f1e03f81ee978b11dc19e45c98bda17225e1c0ef006609ac5bf85758aea043a2bbc5ed0aed2f062e585798b6e15e2293c45d08be149a275c49309d52efe2a58547039e0a4c0cf8226977b155418f4bbb88ea00a45cc4bb988f2128403c8b9503da16542c44bb7816215425dac32f088210fc1b14bb38276043a5d8c2270116031c1c24baf80fe07b22d4c6150b512eb608183ca97570f943c24b9b861e2e6a015c02b06712ea604383828b4718742d1457b8c3615ea058c5170a2a11a2056c0ad001e02c20ebc1bf03ad2e9e043838489d706fc2754ba58312033a5d1c519084e14f25d0c087070d2e7e213853e973b10cc0dc8b9b088a16fc2f9c5f50be52e6e0dc83228c2f144c0a682cc8b170c5c2918550868710f418b85250aa1060e0218342830306040c681828097123402583528acf162c30b85669733099c10781c6972f146c2a8411982b204625cac02f0422071a5c9c03901b602aa309c5c70c0b184c3024b9184ce2e3e29784d6971b00e45c24b8b89f204cc1474b89802a003c0374b87802a003c5c2c0db00d92e0e2678525049d2e06077811096ff11ec13581c696fb13e409983dc96f704442bac58f024718242ba411d8246004408e4075810a029a039c075001a01ca5bcc331095202441c24b77810a08840fd48c981ea03cc0d243a988820ea22eac1c304e223222e8c5ed0ba1173630a85d48abf157c2e64b7581ee047a2cac6150b29048600d81208bc312840f645638ac61782300c48906a115862b0860096e7006c08d45ad8ac616b22e7c5610b9d0d06196834096e30cb41a14347865a11fc1a345ab81ee04822cbc5ab0c26165a2f8c5f10adf182c2b7412f825a04c4010412b825e04ac0104b6f8a32054c2054b6d816a0342275c05d03b10c86187832089cb13ac22c84e496d70b8c3f94b1985d6219a464c0f7098e0932463c18f032e05fa3c4c78911920f94463414f829e054c1c34b0f96d62c641cd8b0e96d70e541c78b1496d3015402c81a496cf01041a34b65807e04825b1c1b9063d) (ReplayFast.packedGroup 6 0xa11ec4c51799086e0fc84b903ed00ae295802b08e611f44c3402b8a5600ac10d423b801a08de00b811e846b0c6415e402b846a00ac1298325046e096c4b4423784a60c9418c831b04b617b2015c02b130e298c0f488e6805708d411b802b047607a411e423b805612f418b8319063607a40e981d514c6173c00a845d094207fc471402b8a0a26444d88a6311ee0da411d890b07362e545e5802a846f17dc11b89688bef17dc11bc31706320c6c3d181d2846b0c5c18c831b046a08dc2fb87890f47005c128845f03a91e2618c831b03a517de18c831b0bdb074c02881e911c90c9618b83190636092c124845f002e076a11bc3170632261c4da89b112d20c9401b84c704960944138825304de0044073801b125225cc4be820f038e16442bb85c90222043c30781590272242c05480db11ed08d6282831706320c6c11b8987132226c41928a6311ee0da411d890b073600ac2e285cb0b262e5411a81d303aa005422e848303fe1614250895c847714144c88369009200dc18c831b0bda266c0ea831706361174241823b12ba02140ff45ed8a0a26441b48049006e1e244ae82070a0a264418c831b03aa17b42e98593038e09544be45ed88ba120c5d3839f06a108de0f4823714c6239a11bc237047b298c47d4237846e17dc3c485ed094208f22f6c2370bee173c25f85ec8bef298c47745ed806e141418c831b03a6075453185ed002a117447588f30abe0e1c1b385c507fe0ce41cb88f48b9f08dc19287ab0b0e173c2f6c50506320c6c0e981d514c6011400a845d11d623bc1c28367073e17b211bc3250f560de41c6849f0f4608dc11a85f70f5f181425947ab8a0a0c6418d84830912076c02888ea8f47152c18b8319063608043d1845d0956076c00a81f6846f0e3401b8505038e16442e4833906ce298c4754235862e0c6411b823510b51e8e18b831b0402081c0fc823d94c6238a11dc4a1064a0c5c18c838d00fe0ce42e285850aba08f411d885a8f130c5c18d8723895202440ff452b84360c6418d852b08aa0752390c3cd0f120f8c1f587868e3f11741c2452b8a56086a32dc3eb07e21c7a2dac7210dda0f9439145458bc61642295c31906362dc400681d28a0b0c6418d849300ba076a25cc45d002a076a243c06d090b0054054421b9296086c48984730a8a2d04129830d127a00dc0e385910b9200dc239837106750c36021834086170ffc5d0421b9276251c1858b4104a600cc2c8857702220c344a689430b1a18142a2821b060212c2186c033128e2d04129830b0b2215dc087846b08fa24f4196813b11bd0c2e019830b08e6252a185cb4104a615140e3421b843624ea164c053170908e627e84d4843712e44998c23020a064c0cd850502f20c5c480815b0f5e0b1416483190f5608e44a584731682094c2a28033038e163c2da830b0cb60c6c3d1858911b60c344a689430a56161424284870435141625c89330a8a141449b82c5126124de18b88669263085449844b9897225444a58b4104de24da25cc94b08e62d041298545184600cc0e3858f0bf212e423d894c9847153c5a08913184609cc18c8503057d308e4a5893783ce24da2a2c545127512e625e84b91265251e07780ed128e308c4994c2587d60ef2611c3170632308608184d104a112e618b8319097212ec1288103128d250e25089431261169e30284b08007000c00281ef0b2e09022a2c20f1299086e10d85a70a89141618b87f10a0a306e18b831b1835307e263824a983b01e404f4943862e0c6c24e849f03fe02444a14c1b810a07da60cc36f091201241a94837906e1d4c14f8842982f13542fc858e96830c644a581e7168114161628930857b141415e4b9d853a0a843a84b5b86320aea282c3190a9e0aec2824b41857624da531c319063601440e948d985f61802267c4cf10860ba441e44cf85de0bec43244cb899e132a457c47f16cd0e8605d83a0915b2e74191479b828e144416644f789ee0a4a3cbc1bd0891059621081648f2b1e5c3cd877f07ce1e523cbca63115a23622d8c5b10f211dee3bd83ef0f2d1dee5a088af07e21dea5a0c3e307ca1e023cbc3ed07c21e5a080ca610c2a2d041cd8b5a81fb040407e81a497330fbc45445b187da1de22d0c15105bd0b3e0dc81eb05ca144c0a68b99059e16c42dd459f83722e62109c1eb05ca084c2cf85a10b4616f410e85410641187e0d485710afa187a2f8c5f1019d160e2c180ce97e700e40534535835a2fca287c50f0a6908ce1198616982b08cc1664c1382660f7a5fdc31717f5304601e8340981f054c212817e981b115c23184e6981710cc2f88bf498130c840b2857d0b7d301e05b80ce8bd32f2c19d45838ade160a2ecc5e90bb129de0a88a76980b151c29e45178a2e07fc10b4c038aaa0bfc5f74c018a3614f25dcc55505d22ee25ffc0f9023d2ff61bd83a1896e0e825fdc51f05ba132e265855097f312dc10e45238a460b7a5fbc519084614f25d8c30117612fd605a80ce97e710842a9843297e317ec2dd4bef836a02645dc4bed83722db25eec04106812f2e2c985ca87fb144c1bd83fc978b02d45dc4bbd807e02a25dcc321173a033a5d9c05103ad2ec62aa8320975f054c2064ba582ae14942064b9d8ae216fa5ccc55b06412db62ad8b6c97231d7c0374b7f81c601ca5bbc4b7043d2db61908b638b7e)) (q (ReplayFast.packedGroup 6 0x9b44b6802f121e03c42c4855d008a011c03888fc808f10fc2208049008e0ee64ca8be3129d09c612980f9134e05740d1854d12ee11bc1388981051e25b4239802f121e03c425f85990b12157416285a9008a257c11f827d0772253a237c97704a603e44d3815d136e11bc25d84ff182e243a465c211041a26022eac1e703c217523eac0e3076506560ca833c876f10fc220837506ba014c46e4195832a06740498179069710ec21e842c867b024c0ca819d067a0d2c493817b076d11c621f84410916122448a8be312410ede497815d0876153428184fd076e235420a87d486fb0ddc1b588dd122624821a5c33d069611c41be83930a9a140c460437d86960cf423880f9087610fc21e88cb06fa26a2465c4fd02b911c60ae89a3119613f423848cb8a9a140a238c15d11520ddc1b588f11226262a1fcc05105020ee611081d2876f10f4469437d87f223441f188ca86970cf44cc89ad072a26bc0ae854d0a0613f4460433d923a2fac4a1892b130a0e3c018815d08e224a44d2807b065210fc21e8441117622f445c833d076e0ee41be85c50aba1614022834b11f124ae4a18393012624aa4a1c0931332260c1cc892b887606540ce843d117a22fc20a817f0f9924764948093032a067421e8927124605ec49283f90fa2249c0af891c921f11cc01781c691f3120c5da898e8edb131c07b8271049d17564bd8255128a25c44b382810ba916b623e85ac8e4310f42208ba882bb1c843b6898908fe2fac5b88041121e25fc0ae843b087e06540ce892b02f2056c47c43c5915e10ec0ca819d087a2fac1e248f98f9e0f943e9476d91f2057421d843f0e57228c1f288a68e431c843b689890e5626ca3b6c721087a11043b6890f175226744d98391128626aa3b6c76d133a0e544d94721887e1c8445d494780a62ed24a1c549087610f429c842a922710fc220891291f323e41b28992927b10f4220809109520e2249bc4c7049d23e621f844106e60d7402988f88f3310ec21e842a82bb05743c2843b087a10ac4d985490e5626243b6899d072a243c45785388edb10f4220838307021d96007873188ae2dc2395c937071a2672390c43b0a9a140c390415d82ba26ac21e872b08761e3a395c4130f1905760ae87928a5b14b43c9415d8eca06540ce897f0eaa0574395817f007e09545ba896a8e5705743b2811c82bb25fc4d5843b032a067421e892b02fa0574399873108221caa3b2c765135615240ca819d0a7609cc0be876c8ecb15243b2853b135610ec4a1843d0f191d964d587650edb10ec21e878d0f1e10543964765927a1d544d58549032a06744bf817d04e20b7429e843d128e1db43b282e90f31251e21d89438f1e104c3c9493d92ea097c4bf493b81762fe2085cbc1021524de21e84411752243c1cd89b29267003422a8b709263014403840f9887e10f407c4929898a2f4a1e2c179085903e607c83c4920b0ccc5d64903920a2f8c481491380a60d723b0c4290f2d196e292815705bd184618082f50ec116d632d85b48bc715dc2f18c25021d17961d583848af308442ed4563840a27d2256c25b04d62742235c20d08d5125e021833e88f70fe445e446b84ca056c5bd81c688a71e141f888be878312a41c34043808200f4021847f04710efe24f839509650d362158153086108e61a6823903d2276c4ee89b909760efc5ca858f0bf211ec4ea43bf84ce275211cc45708d61154011800f001a0f040f484bb01de0cac1358239139a125c1de83bf079a0fdc1b08387138a271c244849f07f2114c4e485f90246135c5c0852902b210ba24bc26b0bca158c2ef85930c1a176c26b84d5092e12b4229423984d612ec11c85e50bbe15e42c9860d1702176c26a84990136224a11cc239097603bc1de83cd06c20f3c512423984d612ec5ca858f0bf208e2282c48906de01241a8426984d214140ad86110aee2e022a2c28103b10f061e081e9139d0f061e081e9146d0f0601181e9078203bc5ca85910aee04440ad8a168783099450b43b5850209321a6c45908ae11540118011001e00341a68aa11546276451d83b5079a0d841e78a96876b0ed41b088a306da2a5a1dac4bb076a2df41e08b950b1e17e423d8a8a8783094c12d824d15050d361da834d06c20f345be8913078228cc2a28b60922729ec4e58545827615121e0c0ef122604ec1e08a34922703bc2a289130aeb15d45ca491384a609641268b028a8b03bc25d83bd0bca15e4135810e869b0d345348b5516ae288c108813b17850d3607783cf069a0db45198a3513960f0625d8211077a15142ed434d879e0ed444988a30ef204ec5198a3513960e54108834d0b22176a1a6c3cf07b6067c1a683850ef22a6c09d8a2a869b178c2e8839f07520d3c1a68387000e113c1fb83c09223115c22a83a306be23ee00a83848b5b00dc0e3459981e2095412088fb038d112e01982c501da07bc2cc85950b5a1624120844b038d02be00d80ae9217156c2194901803602aa47dc5a90b1123d61c6891091e706ac60448ef81c202b2475c5290961239e17487e291cb06c419148e38ab20c8a46fc3010fe9236e05a885b836a2ee23d5c0db0bd91e8e0ee89728f13128425945f7802a02aa2f6c039090d173e008801b015114ae25c89868a0b12ec5c744b983c200aa164c03905910c96029806c857b03840544003858a) (ReplayFast.packedGroup 6 0x185417483010f6918563ed82e710ed040653081010c2a0e741cc8b449197105c15a4833960a2c2c1c68b06906300e405446ef8362069c377481782060f22036c03900d912d62c284b507e6229a3fac3e510651f8e1f883eb10611f56009801d0151121600684848cdf19bc41c47bb85da21920d9c2e90f6106b60dc81ad03661c9a3d7c7af06e20ddc50547af964a0dcc509479187d6228a2d8c5b107d20fcc46745b18b621e423d1c41511491e56216877b8ef61e5236cc32f0db11dbe3b781a70f751e7e041808103491e7602b835e811b02340d244b5896a23523cdc3f11111049609282928cdf041c3d6466d8cde19b4234479980320d7a3c9c2a710ad15362a682dc8bc3178440a472b902e1d0c1f988028e4300fc08d433387ba0f64098835e865f0ccc19783d88bc317843a1463f8c7a18fc234467d8cf619f423446dd87de205236cc12f07bd186606481a48bb30f7c30c83d887fb02240fd42b587fa176424e42a98db20ad415487388db31cf415787e2884f109c5d746d3812e1e72325c0170191192609982928c3304b41e4460f84862f3a300c197052510e62ad8b6308711036211840c8a1f18045f8850e8c0f232409a45e187e2205a2eacb0f14b229441c68a528b8f04cc14845c594662d341b48b548b4f169c2c644ad96ba29e41c78b4c830b03f41e44169895a277412c8a0082cf059c0c281688b8701640ec45b187ce1e2a2cec61b052516660ab82e08b0f01740eb4585896a16c22bac36f06ea2cfa177c2ef05f60b8c3fa42ef8fe20bbc3fe456b810a02aa2b4c039015506ee0dd81788ac300540fd454d811a07ea225c4bf0b3100be017857484af095c225454983522d2a105c20b0b3909a623a826882cb06b40b244ff836a2f12198c31b066113f618b8b96897b09cc5ad44b587e22e6224ec0bb17f90ff60a683fc893706d45fa448b836e2db219bc47d066d1146105845088f70bd43cd447183562ec2237c1bd181d10e62ad8438887b10f45b7446b88d611bc35382e70cc511be17483010cad11ae34c86b305ea1962228c0790bc110fe1ff8386885b13e460943f9898e09bc27340df8036004406f817501510f1602d835c8773015c0d243b791ae22ac1f7879287130e24581826b15050e2612d825915450df601581e10f450cf60df832f092602c2195c6490c9611a2138c1ab036a06c436e42378da60f9436c41a383460e5c1c68b2a83472c8c1c88b20832b1ee442281070ed5058e2548091084e0e1a090c55b0c3103e604281fc81cf06b40b14045808a0dac21d843f0e5601141b58778808f2e7441c4045832a244c4bc8913008a0df407c4045808e117c239804501ce00cc23540e7887e10f407380ef079608da023c04704e20cac0f38120808f251c4a08051034615341188047051e0762023c94712822f545d9804700660964239821912820df407c822112b2081403c81c70b1216542d481ed08a20cf21bec94100e301445c6404792820114023807101f10cae4a3832a86970a0412680170a8909c621f844104e10cf613d828112ca03b411f432b928201442a2419583d20652194c033021d0c460bb811c84e325945f18934846f10fc220894917c626320cac43f088223b45f188e0824310fc220896f17c624e207cc43f0882240a04fc1e103d2238204ec08503f501ee1c5847a80e303645ed4047925a011447f809d02ba0df407c8047125e01c40ae847108e60ca42c3856102ba11cc23884fd0935011e02288ff02ba011c04f807b08fe247a023c0f902ba11cc02288ff008e115422b847f123e00dc0908923071a0ce42e28595032a245c10a81e10b8624520cac2070bea07a410c81e111ba2ecc48a4121887a1104043838881f3127c2508923127a245a03dc09f01f1011e023804511fe057403d80f996ce247a03dc07b013b1c84491407b806e0cac2398471071a0ce42e285c70b0a181425f891900f6245c10384b280f7079c0f081e9123624541fc88dc80e310fc21e84bb097a24944828918808f24a44924045808a057403d8071125a027402380f9134d027621f8441091612241dc4047813a24f40238473087a11040ca849d0701027603c893d008e00bc21e84410ad2162448781e903c2094c47e894f00762f6c065809d02b204841c14195865616542c28a6d097e12ec161896d0eda26da038c15d00e2110421d81e90faa23720afc28103a504660498216813f0edc1b3892080e301ec2508045127a011c017815d08e610f422083830702003c00d845700e204645ca8253013e12ca08cc4a10f5e1632038c39b030607a40f08070813f181c2b58119183901ee022893d008e024c48b895f00f6085c4aa893d013e1e7c1a5815f12b5027e21d843d073a10b44ad407b82b200bc49e8549033a0b7c4aa807b0b222e54188825512c21db44a9407b8ad624f421e844107060e0403b8457013e060c1cd8956808f0844102895e808b0cf421e81950876232c0228047072a00bc03d849f02ba11b411b8529096a181c2b5809f02b210b211bc799067901c64748931127d011e017815d008a011c03885d5172901c607c89970b22172403883c5130501c6195860e808f05744d1897b01f2265c25d846d0a5e0c44133858f0bf2135a022c04511fa07a40ae4045934200ec022823700e1011603d832901f2269c0ae825304e2))) (q (q (ReplayFast.packedGroup 6 0x1ea21b4c36914160dbc592436986d20d9c50948dd8ade16f418e46c58132033a2b1c8dd0ac50e2e0d18b2f164e0e2c59a46b7816e2fba306c19f0751135e30684d68c8f156447240f1897e03c2197c6470d6e0cbc36246cb8aaa0342323c96f0c8d1ade35b86cb07e6191a4b7c3e90d6d258e14a81208b2f08ac037419d833a1542120c4f3051903c607882c50482165c5e3491182a20b62301c5f5071a165430148fd8a8e14e22f8c411056910ce05a81b70be210ca467c28903b1202e0f488fc8eaf243c47f853111d90cbe278832e82fb065c0c7817c8ea7031c1d443ed8ea60fcc1f687568ea721341f88752883f104420f87d08da70e6c1c7899e8c331e7c30c46498a060b022aec4e109011416467880a88db00ec081c10316f9114626283c88777129c16e4363891e13c41b1420b89e20f7209bc0a10ab903a609b80e90651023e2a3850280a32f9c00240438086019403386de80871bec030873e807713e432440258736010c4888051007603945c4802480f31b4c37d403b80860e6c488803b00a307a44fc403b80860e6c1ca8af5004a023c2958963001e038c5c840259222010c1cd8025156a2dfc0f189f8804b010c1cd839515ea0e7457c84050a56258c5e8891100860e6c1ca8af5074a2bcc0e484510b3616542c4802513f20144071806f00762e54540826515dd00962e88489064e11b41ce839b00862be41ca8af5004a01242828c19073e02ec5bc838315aa0ffc03c820b15ee0eec00544518736010c2288bb313f207a4488445180860e6c10c822108a22b52488c39b00862bea202c4a5080a0e1a1d2c3a312910d4626483c881170db41a8405f81160e941c14043861a017c5418395073a07a4021471f92220e8c5b8800d001e1c7c1af496d84d600ba02fc05f00220d0202fc96f00bd08e623f84e880bf25b402f810501260cfc49e8341047225c24b7c97512de25b41ca858112e525d64b6839d03d22c024b9c1e915f925c60f48afe92df116419f496d872a0e74021496b898a16061ff83c880870cfc608834108ae27fc4fd800f008610fc4fe418784b6099c1358a7e81a7132c12840cd819a061c06943138626049c2c049698aaa052420d88f28ac3115422f84e8830b07540e9845d0ac1023606384c9030902260fb80890119259e26f850892cb13cc283496185560adc42b46078c0e06924afc203149524a60e0892892bb10b42c385c6851f13cc147492392462b9c1028a6692b70c5c18c826d049125660d881b50dd510ee071843b08820eca4abc041015125560a981bd084a05f24a9c4f107b1052e01c814a92a32e2c2688b7c929f041c42a478982ae149416e46038c061e2249ec47f067d148649e84688a3b147429084688abb003c5b944b189e2140a0a5c087004101f62ca807d03de052c2ae410d8a5e11d425840bb8176043221cc1b90871253618c84f30aa10f0604883c0929301744a44901802224024a5c013003a02aa0edcb6903b51b4e04c86d29293124c1af44f589ea0f7a3bac0610e51133654f8a9507162a72264c4cd09921542261c77500c21c2a260c4c3098215424a3c51b05c125160da82e50641250e05d8b76928313bc276846881a306d4068493f89e604cc2e383dd05260ae430d48ad836a0184068c8ad01a124f600e8386927313c41ef492f88ba118c497493588aa116419985d9125f0f2400b835e925b0d6c495c48f0aa112de26784b6925306fc1134927836a0c8225bc88105c621c2086c4b70742043410f4925915a033a473c8e7124a2dac3f4492585ee0b9441f48e78ff22c64422479988c21e62445c88b10860bfc427488b85ee0c1444047e1833205f2377c7e111ce1faa2cec4a507010d36099842d16fa161c2ce426989be14fa089c93b074204362db85a4808b01140ae40058226001408641bb869a06ec218402d805a09a22f1c1af0ddd103628c840c884f146421345c789f2171a2c3c4930b0d0cae07785e2846f0cac11b864e86570cac32683eb0da10cae1f883e306552046490888a8dbb1d0c36e88028cfb1d0c40a83e5102118fe234863f0cfa0f9433b49238422081c5224921841e248240bc81714f1248610882071485221e44487b9082a221a468c419083e234248fc81f10420b9c3d2491d91060bf43e64903841a080c48181e11491246e2f4890e91ff23fc48cc1e903be2b4248bc74307d220422f4c5e911b924563fb81211009244e52c820515bd237610888dc921f243c56981df1465243e0f481e113d924164e283671395240e1068203147923fe4f481e1146123f60ef8a3e90c326ec0f089ca8bd323840ef81e9040a28fa23ec5ad08fa00dc2f4456781de218219bc5ad17960cda13cc279050209da034c02900d2159c0e348f991fa23e40f381dd13d523e647c8a0691fb07940f481df157d1dbe101876e91f307844f040af802202ba478c9f303c2277a26bc4bb09ad23b64768a1303c2278a476c1df03d22b0a474c4df0a0523860f481df155d237610389bc902f081457645638ac62732268c4d1102d235601989d68f2316c43c8476f80fe095a399c7330edd234e20a88bc919f20341f887408edf06b43b748a98422296a445ca5d040a2b8a3c8c7790f2222a243bc1b10c9912d62c284b50f1d1f6e1b48a688f37222c3cd876a8f6b04ec5424733835a06c40d587328c2b) (ReplayFast.packedGroup 6 0x2c0598219028a08bc0b080b90d661abc20b837b0d56055c0598219045e07041d586b10aa6050a05cc003028a02cc10c822f02c2039c0058165030e1b5c1bd86c3075602e20c3c0b30aaa0ba431580b5072505960a2816682c302cc35e86a9030e18c42aa84ff012605020a2c145045a19c20a2c0e7000602cc11683af0d0219a433c88cb0ce5039e0a2800b0166086422d81bf0382004c05c83b1045e25e45b8821701ce243c3ea86bd0d720e342128391143902e600180b3043206fc05c86810cd208bc174811981c623b205cc1c1045a085c04987d501721b6c08c818902c102e604980b30aaa02e40b08189083a13fc318416182ca2fb20a2c01d0382004c359866b01ce085c15e86b10aa6058405140e7803a06fc0e08013076225e410b825d0579002e00181bf0016039c0a281cd0d66196434c822d12f2087c12ec4250ead087e35480b30d5e105c1d582b50d5507360e6822d003a11942f28979043e1a6c17486b8843f06fc4f381e114550736116816792f2144a0a2c0e70166086418940e7800602cc10c80e70cd61a04334867b05d2167c2dc85a3045e05144a18166838b24ec0b3c3af0ce5051619781c3037e02cc0e586670076119c22d846508c218fa073c00301ce05140b386db05d21a8a0b3c14502ce06262ad80b3045a061c20e863b016a22b432841878d7a0ba434e4167828a0704116821702cb156c0dc80b3012605941748c0b0c5505960598c0b0c75051623581c10d661ac42a981610285039e00580e70d661964358814502c3107435441458d66154c0e08143842e028e0598093014610cc31640e781ce1b3208cc55b0166028c27f863a81cf002c00180e70282024c32f80a30172107435d40b9816602e435141058642167c43b40e78016000c05981c1042e024c5f686a30cc2028c05cc8db0c6d002e00180b302b211ac366816101ce02e40c48147028a050c34c86210d4611c421085bf0b7216ec2be85a30bf604142a1850d043e08740e581cd03de1a242cd82370016071434341058aaa070c0e0853309a6085c0498167020a061a05cc00302b211ac366816101ce02e42df84710d6204642bd85ef0a6904660e081190d6102e62f9800302b211ac3668161017214d435840b98afa039c0e080b90d46046608c8164830f09dc0c38686817302e421086c881cf070c33586690cf615542388511028e10842df85b90b7615f42d785fb01ce097423d4161816608640b08313876208ba12ec533020a097426982770cc905860ac83b102af1f540a0c1c1042d02e62aa81470382046447940038006070434082170386070416c8151003a004c15e40038006070c0e082d902a2197a001c0b30386070416c81510c0217a431181cb060e000c0ab82c30386116c0df81c115722ac405c8acf094601fc5e382570b2a29f42c481830b5a2b22001c15706021abc20d866b060e17a40e181c105b20544311852f042e0504001822d11c905060ab82c308ce070c00f81bf03822a945598479115e2aa401b844b07922ab205cc32f08ce116c23284610a41000e19784a10cd6070410b809302ae0b0c23381c308b611940df846108f2000c55d88af156a16b42c48595178e148455b400382ae1abc21a81c303820b640a082db0a160b0c059800307f617ac2bf816104ae02e41898644800712fc001844a8c471a2c18086548c0302cc31181cb0c01188e0e181c105b205442f481570d16199c3488655023225a2300c1c303820b640a8865f02ae180420d86c68c0306fc56081570386070416c8151085d03660df81c110222b1406c81df142917a60e181bf03820b6c16c85470c0102f6488866281671a0c05980bd125108de23381c308b611940df8461007617a415c82368bd3070c0df803b08ce116c2328461048208da2cbc29505620acc14e86410482193a059c683016625dc1d9436386c6141a289c1bf11d91266358864507ca1ab2206c0b701a10e4e4568642861f0c3c32982e70cd10c3e17282fd0cad0a2e05b82dc84ff19ac35982f30d3102ce3418977003a11940df81c1070a165c1158229044e02cc0cc819f04fe0a2c312830f081a026c31183930c72119400e8385038218bc24c820515d50e4e00c81bf07260dec31a842512de23fa206c94b0032004c206428b88ca00741c2827f12960064009828b0cd60264206c06f10c10a2e4a5828b061e119c00c845b08ca1184009806f10c2026433f866d0693019416e430f9296119400e83850032116c009879916e201bc233845b08ca06fc23081c1121e218449c85e907360e5433b866d06922cea145c1c3037e0a5414e82b10516190213fc1c3037e070431986730d5606d404c86c5061e300c2b6856f0d8616bc2de840d128e1afc34f8435029a144c4a282e50b060b342ac831d04fe1b0414a82410d1d21860df880b901621824bcc019002601aa35ac0b71805165e341822b0d06165c114894a8b2f1ad431880190382004c2cb82290ce201942b148ad856222b24bbc0c712510b8610b822d0fa9055e0ab82e085bb1564068409d85ba0b64253809c92eb05dc4b9c087177925c62778494821700d4077810b06751f860c887e092df01bc01e803902011a6e31580650d351ae631d80650d710b860e181c10a4a0b82472c1ab035218b242cc217045d1f5e42c82fb05f21f5a42cc8590602)) (q (ReplayFast.packedGroup 6 0xc4e1038211148d0b3e3f288431096206c41e82cf1099072e14e81cb014d0c3e1e984010365006600c82268257088409542f180b201540d242e18036047a165c16b03490b1e135847c828313c42834045808a05020a4c04502910b16022892a857b011430c427f808a0d4213ec0450c0d0226022808881a701140694269808a1e7a12bc0450991090602284c0846f011449641db808a076a10fc04517210876022894c8427011427e41eb808a132a07ec04501f907360228bfa838b01143af41c1808a182a05ec045017906fe022858a8373011446441b3808a15420d2c04503490576022814106bd027e0e580ba808b10ec0ae809f0089067645388a307ca1de20cdc5070ef5062e37586e907c61bb2028c03500a105360a687ca813f072404f4189975622ea0c3c8c3082622f20bfc8d30f99059e00685f682cb08542b541618792131428a853a82af0d0419f800d08aa0d7a0a7c41d02410236220831b011905360d987b68297184439282e90e4d052601c8b90828b161c21641438cb609420a0c05b077104be04b861e8257024425481fa82530e1c252853c824f07240228bd0824b155425782ff0a1d046605280a10165001e0008007021d044e53882290e450416197814a81b30cbc28e40cb865e250205ec32f176d02c619780b081730cbc09540b3865e04ba010c32f0041007e19784688027007c009811e8147238447840958336067203dc1b912b101be0438956803b03dc4ad4019865e08640598bde8017080c12b40038382000c00c82010289000e00183af0129000e001822d0129000e001800b08ca00741c2842700de02cc33886730cf217c433d81bd08520ec44a5807a80df01bc04ac01902cd01be0e181c100060d1434e80190016007423283b1075e1a8c1c28699084e1a842088bec80330064070806f037e0704481867480f706040bf814f02022fac29f406f845a006600c8003001602cc10c81c100de01ec34581cb045e085c5d186a90d5e02543b086b0812b024c05980b5036e104406780a30ada15042d1860880f7070c0df803b00de002c0018761093101be0e181bf0b2e00640598219038201bc5cd85bf0ae2126c049885880df02541718019016608640e0806f00f6072c11782170126126c053c1b50ada15bc2d185bd0c121504191407b816602d400580030d261a1421482690d1a0d2434a406f812a0064005800308ce070c00f845b003a11940df81c1002600ec053842907560e145b88427079601bc16582c715b62b6456a807b15ad029e001800b174601bc0a686d480df070c0df803b017202cc10c822f036a02cc05a83150382085c049806f0b06070c0df803b0da204a4326406f816602d40058003062a070c0df8429180a04942c14019865e0254001800b0166119c22d846508c218b41718627174614843188635014e072c314806f0c6e0eac00c8633058a0dec089406f888608da00cc1c3003218cc1bd81e115f9006600c81bf00260eac31b806f0822258c47c40a78c62070c22d81bf0026029c1628ab9156e0e345b88ab4814f18c422d81bf0382004c5558ab1071a2dc45544095838607040018345012a1a9431580b304321a6411780b30006002c0e181c1068a029c5d1869d0ada15bc35085d70b7a02f45cd86a30756127434f40bd838606fc14a829d04821a2204ac1c30382000c1a280950c85029e0e080b3042e024c24d40958016070c0e08003068a0fc43b086a2801702540058167012b025432c80a7038607040018345045a0c3a053c1c30382000c1a280950232196204ac0a702ae0252053c0e10282025605e83b1012a070c0e08003068a02cc00e80130c4a18ac0538142812b041406581c30382000c1a2801d0026055c0538095102219a204ac0cb02ae059406c8105012a052421a80b3035202d40e181c100060d1418a81270aca062c0b085b90b4a16cc3338927063a185c2a0827d0c11049e0e181bf024e199c01d8677025218f2093c1270c790256065801d00260804053809482cb036406580bd003a004c0ab80a70006059404a8bf70cf102560d480b3016a070404a89210425059600181c303820d145fb86a082c302cc05a8315038606fc2b2818b0b721694493831d0a82156414a821d04821a940f5867e81b3032c06c81c30382000c1a286990166007400980a70cd6050e0f58160820b032c08282e705e2055c335411982ae0c3a082c1c30382000c1a28699061e03660658156817b041433a80bd038200740098119040e036405388108233070c0e08003068a02cc0f5865705fa1a6205ec0bd020b070417040bd817a070c0e08003068a02cc10c866b0cf608bc187855b020a16e42d181c4817b070c0e08003068a080405e8699061e046205ec0bd05e204660e081bf02862a9a05ec0bd0cc208040e181c100060d140598659061e167c2dc85a31276046205ec201003a004c05380bd0cb205860e082f11486025404d8630817b0804009801d014e070c0e08003068a0c3c4084003800602f410081c1028b2044070894a82330ebc32e40bd817a000c10081c303820bfc184827f1222196205ec00303860704359811905ca0bf405e86a68233000c05981c10232072c34b85e90d4e07ac0a1c1e115c1046600181bf03822a9c1038ac481cf16fc18e40b9886e10d4367400b837e0462001c00301ce) (ReplayFast.packedGroup 6 0xdc4401418581ba1caa081c097086503760c28103040a0eb406e82a303f60b7c21685b085bf25241e240dd845e0b7c06e822111f10b7e0708103840a124416f8797084a148c07282a30f222df4081827e8a47124410282df0f2e1094480827f0f220f6c47c4491815a08bc10d80e504420a8c0fd85c70b61123e1bb8a1883eb07d41134205840a1b721e2c5c706b60f14247829087bf13c41b0429d8a46007a102c185096906ee110822e830b061414e8506830b0b7c06b84910a0d04d6110818481cb039409a857e81bb08140f481ba81ab035406e81b88533170c1ef41f383e608ba023c299008d13d6278867c853b13cc14e44918a8e13cc47c81d9045e0884248449b8952089a248c00d002a02ac24d43db96fa13ac1ec83db0922170a16fc31b045d04c64ae81d30b0e075409884f481ff03fc16f40fb81f6093a2bfca4f04222c2a2bac57510d20bd4447451d8fae147442243078afe220418387b6845f035c1174599820220222cbc4df011e0c222c5c09710b516064548b368aff0bec17c87ca899f229c090887a896f133c25b884e8afb23443e9457b8ff2048440a421b9242086a2bac6150f79105e0cb84168adb09942d64513806a2fa207dc0fb0a2515ae27985028acb073c4b8456388520e0221fc43f08c6160217ec0ff01f60bf412542ab88520e1a14cc2ab054a0a643ac45538ef2212408387c28aa314dc047454d843a07622a1c5d90ef5143e3c483c0831306242878786894f1e141f788be8543129c3f682a10e7915061e087890e450a7614e885f05421daa180c30110c90f963e987cf07ca1cb229dcb7d09a2051229ac01117ad095629a826504aa2a0a29acaf104b22a2a299c5550819105e0c78178824b105c09240b38f3202ca297c3ff08ae0e1c00d84590791049e0e481268a4311dc301434d89f20d32133c26504ce2a22233c00308cd147644683070f71145641b8297054e1d6a289c0ff03490a76158829d0eb9091612282d88a23235c43a82e91111143e1f488c48a1b0b9c43844ff89fe271c1c689cc89ff0e6c1c78a2c89fb1e9c4218301109d13de07e827e85530aa43a287930ff5134e17786ee899710b433e44c5880210aa253c2b1053a1cea1d8c2f50fe108b617388de822f045408b802081af0ec411680d70db90cde19b8a0a865f0cbc24cc1e706df079450941dd86de079c0ee8ac288a7284c1b58a0c8843169c0e3441f83920754093c02b024d0ebe1e2858709ee0d6a159c93d0a0505160a2803a83f707ec3b482b30f010dbe55e81e116110d9e50881e916650cbe50181e916110b6e16f8155062a0b6a189c8bf02ff107c0bf42b7810e1012102cadd040a295a156c961056e0a941568770856f215c15b82b30ea10bf618b81a485af083c1038ae08407080c4fa42d188a62302167c207041e27ba115c25309c9086e408820d12bd080e1018a1483f70adc158887e83f3129c0d941bb937e08445044135841a2962072c20f0422293a06bc0e101ae08ac26281350762038c10e820103760394408888b0a36146416782eb05ee2192072c56312420ddc40b40d7898a04d42798319040208ac07180d701ca087425381f903f6084c28f82d7002a06940dd82f103ae0a1c22a84e917c906ee27982b90a0d04d607081350376038c2b181e50576126a0ddc1350402038c11580e50576086a0c1c921102d04d60c180e3045604d426283b105a20c4c13984df102206ec0c082fc8627140c27781d512350b465e4836e8307038c115818309460bc20c1c2010762131409a83af16f208ac07180e50436060c13984df0376060408082fd0841060e28184ef03aa0bc209ac3af026a038c2b1837306da248c0ab8312826b13141d7822b01c6035c072820109960d9c24c893d062e140c2588547030609dc16881a5065e04d4006873103f5060e24c818304da115c2a6436786ce252417844cb8a0e14245e4854f09e224f411b836689932c2c527839b160913161d884b4898325241ad83c509ed12fe01d89490859128e0ea893303a5126e4898211040e2902178c8ed041e243a10dc8f906fa0dbc10d82d705e112660fc876503ed108644a88990f7e108423dc89517da21e21b7c8f906fa11ea1b3c36704220dba23dc12703a911c622b833e88d704cc27c8243052511a60a58736886b09040f58276886710d421944678956007a232c74d0fc620d221dc0870751040e0818b8a837f0c5c0d981bf087511862a781a107bd116e0658502889714942cc4135802a04d2220c25717990bc617881d283b7049c0ed4375831222fa1b7c36f120a0dd43ed40af815e2d920ecc12703b10dbe52f8a6506de270a21dc51f003d10de3b5888507ca222221aca39027a26e2219ca39137d062e2da818a885312940d943fb8a0206ca09ac01b026904fe09f83fa884f109c592836b163d109e1b28371165102ce05983c486cf17142ba8a2106ce28921e5c8a70f461f0a04dc09b01321bc21b4c36907962c7a04ec085013a07da20dc491119d0fee09e89d487db1ed4501430989be14e217ec2fd06121eda17ec2ff05fa1f2a1e9c17502de06921e5cb2906ea28321dccb0d04d62a12184c30911010e4e04380aa86f703dc010435181ba03540d243498dce1c1c08386f2868b0fb442b432f81f604d2190c4f106650c560f5824c86270c4c535820515d1)))) (q (q (q (ReplayFast.packedGroup 6 0x2b45a182cb153600d423b80f50676172c2c9820115362d0c2b68b2c80a303845ee8b43072e2d641658a9b02b20144596405986e604ec085405188ee266c132805100b228aa165c99b007e0b160bb811b81e6046a07ac3730f5628aa079c0f501e6173a122c0e102c905562c785f90b2200cc13584bb06560b1205cc155048900760b8801d0595004e00980b885a311dc19c429d80060a720e6c003039909d618b82da834f069c0d481ab0dc103f607e85570ab221f207ec8b30ab621fa06fc30b07fe118c02f83c901be03f211ac039064901b601c839280b301b42f6804d009e0f4a02ac1c90056121402a805907a507d60bb853e803b07d400e8275046a0df213ac54f0a060c6415f8274803b00741be41f5897a0df20f5c1f503d6211c3f582e5108107ae29484d305e60bfc41d409583d60252144c547024e0a22162c4bb09a9066e5e4854c829308540dd405182760dcc02841418ec205240a084b48293066c602854f02920b120cdc76103350b1619980f70ec20b14602850707320b42162c333064203dc3b0840f058a141c2788375086e1754264816302420bf429142c5866603dc3b082c4868b25443bd433386660c84023433392ca0c84156431581ae0c52190c96704bf1d8425a40f7927a0c3407b825f04a623f432440f791fa2f7410b841701ee14fc0b18b9f0ec20c842818344864323f413b84d107660ea419f834108aa00341ee836086370b0430782be8293035c0a4431580e61242162c21702c61754168414982ea05bc0a48490856b133418a8a9107222a3a079c0f306a107de0fe81f708ba0c6c05e41858ab20612141c56b057507fe2678283114d025604a81fe8343116422a834a83270f6423081b3080213da0c7c333056a1cac36e891701ae02b41b1818f084613c40c9893907b21184096827e832713c449a833f0326082c19081a10aa20b120c9c92f0702064c229852a832713c42a881b2831f13c4224818f032624e40ab81b30a3211921b1c2b501ae02b4199872b0dba245c27883630892063c0c989390416055c22f815708cb158c080445f8892064c0d9840702010d8e48b872b056a0ccc3d0842f01ae13c41a186ff101e20643fc87f3016e162a199c3ab0db90ad639586dd122e1e5c209840f0e860ad41d5854b082606f43b084f106c6149c199825709ee1e742ec43638a9613c4209880f0ec220640de81510a3e17640228363052a1fe406b855500ce103437f42b5902613c41d5880f03660c6c18b87df056a1fca16fc2df085903560bb80d483df12840f744538da623d4483444b80e60372209c4250f2d0ece06b83b286cb0dcc1b2441187d21f621b2c36514450a2614481d487fb052c47643f183d20c1201ec80b007a243a01dc58700750eee46083f30f090ec63e487c507d61ca21c4c3b10ff9061e23d8187112902261fe83bb011100f61ca803c82d305a40f48388829b0534476419183220e3e1c782f90af90c1627f830487cf0be43f443b984aa167a1c7c7bb0f6d0bc61c78395168504d610d813505e10eb6229837706da2ca21bdc3190ac60e0c1c08289017d082648780a3041223b20aec5390a12057218ac397071a2a62182ca2114360e544e1424984920c52177c8e711d90a162258285068509c61388726826f04dc1d6426783d22a2a082c485020907d613382ee812312a404840bf817e07d2175c1c306f504a6043812885ab02dc2c1426785ee0bac182886a81ff093407f824a84c7104442a411f807e240408f425f84be099c1dc425f84c2097c1318a8c807b00f424b82d48297052c0a643af876a117c2a24249862e09220c2c40d0f81041600185cf020900ee01d83ae8297052c1f9818487c711941f383e30e9d0f9e23287e30fe90f8e1f183f10e950c0644988a508321f0a17dc87b05f622aa17ac3cd06a50a0e20988aa81430284052802081ab2d9406a8432832320f442182e70f4d05e6422886705da1ee207bc199032205e205cc2e1023e02e407b829281f70fcc1f3872e812b0a0c14280fb012a06920a6c14d0a1a0c0416182f5029916960f089e48b3f11f4592457f86aa10b22bec2e30f610b8600782e085ab289c0ef8acc81f7069416a80fa8aeb02e414940f1945e27fc50889f101e228a2286c50d11011046429841110a1129e25388928827104c45243138ef20184387417f82fe15f418942fd91120bf41718a7710e9148e422812110a912ce5be877a8813054c20442fd91120be43e942d3812e03320ffc2fd0499024604882d303fd0e3e1c7839b16b912962528ba686730ce425942af8fce203415787408a2b200c43d88930e1e22ac35a889a8533089c11741cd839a0a6414e415d816214e2060c045034a05740608020853b073414e409b86b60d7422e88fa80f3026c03c43df89de0f7a14dc8370a2a1da414d885c84070b3c10144fd88522e8221dc08108750eb60bb8bbc860f0c1c27e41f9983607e407c43398c260ce21ccc3ad0a460e641cd8b1a8a4729641cb8a54892b12540df45098a8e1252248c8f901ba08a424881310f2112465e4821d083d11a611485868867173c5b243c584d202a21d6cb1516220e7452842a18f9a220c1738872853307c400f4205885a0a620a5c14b08d21dcc1738766830b18542ba40dd81ba061449e850881bb035c06e8043030a25941508a07140a) (ReplayFast.packedGroup 6 0x414248406d81e613bc0c984670282035c03680dc832708540428b93092105ee0f489d2818308bc2b282ba809f016c00b803f02d605c4060401d970e20c400e8bd8809b10940a981bd02f50076027804d0039060e10a88ee8247048c06b8447048206cc1148183033e0f541eb819283672404056841302b5060e09c818302b6192c0d94183884a100c242818284830f0c5e684250b9d08fe023828f055908de1f783e10f1506be3c182b11101043e0d7835b021e0544293416f836a2492086c03902de0432116c22d06e20d92116c22d06da0dac50f422d891e2cf20d7c04506b9018e3a4806305622082031c82101ae1c143a481af045a0c742df857100c608dc3a4422d8e9208b411bc82b07de2092116c22d0b7e15c406b87050e9206bc031c82500c618741d58828845b035c3828749035e08dc1918b9b0aaa20ac4178761045a1e9428d82f90612207211bc82d104a0fcc3a4422d9042207c48f82e90ec220ba10fc78f129e1f4a103c4dd09be037428081a5057602f428d81cf05dd07be0f7875d052e1d520f7c2a7053e20e20dbc0f30a3206da07dc0fb0761076e208873481bf185c16681470fa100ae01580de833700ac0cd4095805602520ecc02b09f9075601583d2818300ac06041c5805611020e0c02b055506e60158428836f00ac2b141b3805613da0d4c02b0869069e01581d8834b00ac1fd419980560c3a022c02b0089060e01582bc82b700ac13f4155805609f2069c02b01a504e60158268824700ac12b411b80560902087c02b046d0436015821e821700ac0e040bd805602f2084c02b037103ce01581b281db00ac0d240eb833a1e3c1f488cc81d300ac0b5811702e20112070c02b0496146c0d940db839e08ba06ac65b17ee11bc3d0822d071102ee01580f2811300ac0cc82230111007e26d84e3003d026e1d1809a815301041c9408b84ce2dfc4ea407f885a161c235407d834e178c138402b96fe12e447b81df005501a6261806500ce1b92025c50f14e101261d18ba6806b0c94213402f8eea1bc2016c20d14f1009e27a85e0804b02c429e400b80160e74003802d08fe2fac013803516a60cb41a38a23001a004409d896b16a203bc0ef81e5005e2b2c58b825304b20ebc01240358e3e001a016c00b000e00d4016830d004d00b61ce8007005a012423a81550af1012638f8a2316a62d44297832c805b00b41ce800702761c7c5a98b5107fe13444b680ed004900d638f8b56805b00b4003871f1651009e38f8a96804714bc5b8800f002210fa005c00b000e30444e5803308f2079452b80230ba6164c4058035040204ac0c1402388f2001c38f8a691822272c024836d027600cc0118483089e123451f8027069e0f341e78a73078e293412c80ed009616a411f827b021e048c2c781d5038e08840c1404b8ae60ca2013c71f14d2123451f8c111396079452b803306f20e7c5bc81830176009c2c480358bb6071c53d825304b211fc5268b71098e00441da402796f22924226859503da01dc238838480470db409d804900660c9c23c8909121a008c1a9839f079a0f3c1e88b7914e6060c52483c70942293412c80ed038e01a42c48591016e01f42bb858303520422011c0490115001e01a8395000a001c1078a5a800f00d41c68395000a299423c849f000e002e1868a3a800f001c49e8a7a800f2424486826b0bb605542c4859114e617342bb85e701d230444e5813b004e001c00480eb01da29341e384d1079a0fdc1bf839f00160fd403481b705a9002e1b6815714d100160028023006a0e345ee803f1526012c03f800b169e2c9423c81c70b1a181424f810c8017002c01a838d17ba001401f8a930072287c24f81e503be2c4c5638b2504de052457d876f15c9002e0708bdd006a0e34005807f841e2c92005c035071a2f740028023007e2a4c0258039143e11e424f81c70b2215dc0548afb01da04ec084815901062b9403f800b164902a6002802308f200d41c68bdd002200fc549804b038e16242ca8039143e131c49b82c3178e2b940548b130272085439c40a997ba00d41c68005002200e450f83b503be2b1a041c2150159001601a838d17ba14ac028800504a60354549804b84ca2c92002c035071a2f74025852b00a20014041816f02ea07145c2408381b6121a025c207048a2b92002c035071a2f7429580050096046c549404b800a00d41c68bdd02162d3c0288479143e00a40e3858d0c0a16442bb85890abe165409d832901de2d1c070852b093e02a42e780770106021411e845102b62b941e68401088e07b41e2821902660f540ed8b3d158e0db4025400588f200d41c68bdd143e00a40e385910aee01440bb8a9302b20012085c035071a2f740858a9304d62dfc50f81ef02b22c945dd85910aee001609d800483df23bc0708035071a2f740858a93040201445bf8a1f0bb616242ca80a900ee021457281ef0586163430285910aee09ac295847902b6111c1e28155004e2d1c0768afb078e30841ea842c82b7127c4758430821700d41c68bdd0a560b1402840f5879e03d2079c0f30e4103d6135847901de12ec0aa83bd0bb6177c25784d680a300d41c6839116920e545ee8a74806b00d453782f1061a00d453782f1153608446088a2b027624f45af85db04d616442bb800502b62cb201acbdd16860e5c5ac80e100a2)) (q (ReplayFast.packedGroup 6 0x12e07d81db076101262168b7d033213440a2808d097d01165438b7f02f5005e0a980ec800b011418a828300da01142b088af062a1404036804904520114002800300960eac21d804f002e2e34116809b014a028415d88ed0aea091c25b4017887606942808003001a005c06283a903822e0c028404f915e14045d9820500a5012e024822901ae0ecc027804b03ad013e00288af01ae01cc116806d008a23b417d8848809701543cb84848093012402280d71202059c0028b8d0766037421d80ab008200fc116804b023614040d2819d12a624e42ec84070c19012e2b5824902d22122024c0d7009202b2022c315008a00fc1a08045017609cc0fa8177022a05ac5bf8295000a08b4258808f0f2e071420581fe808b01141148b7f0572001406b8003009e01b4270850116ce08b402581d3001a005402a84850db21e5c0ce404b800a2d9c1168003092a012a027c04f17ba1572027c04504ee06a410a822916fe0ae400280d700062d9c02784850b9e074c128814312e2057424a829d085e13c40c6844900a708b40ce404f808a0854027808f0b41013e5b3804504ee08a45bf82b9000a000c069801703a60574116804b90f622ac43682e911d9011606b80ad008a01261d587610a2a2f745bf80050459011606b816716fe00141d9843b045e02ac3a980c7008208b42ae8003008a140c22d841b093501165bf826f00961b741898202803b13cc20f400581ae00140278049003a014c01f80030a06141c0368273062210cc0b8816b0f2e01141d983a702ca042404a80a112222ffc20480c0809f000c277804e80a7000c5b38beb08aa140c027c3df009e1212028c57505750016002801700a20f7c281405197ba001400d82c901ae24042348491052a014c2e7801102ca02e42cb8229002e1404137804900ae0b2406b83ab00a2032405981d480af0b24476890f07660edc1d387570a62075409688ed086e0484288405381ae005c164890108d2124415d856b00da11b42b08360800b000c029805b0142001402b8bdd07be03cc024850300da15841b0835f0756035c164806d03b20f6c2628451174a07ac1c5880900d2080a02dc053000a2f7406b80ad07be140c234823500da026c28e87ae80af035c0418003010a008405283df01e607e428185070a3614942b0815b05762df41b0400580a60f7c0248bdd01ae000c281850711d209bc16482b909d600141d5835d00a2048c105819700ae046428a87af01ca083c0c7880880af060c16c814d0f5e0394150810d000d01463cb8449015a063410a82d9029a1ebc07282a1021a0142002c05307be141c15c84eb0592140c27088e901e6000c1d9800506aa036421580e280a7016c06b848500ae07540298bdd092201743cb80710572059c1d98359000a09dc069815109020732002c4910a021384002819c80bb035c02d805700a6017424281d509221e5c0388283047a140402484090365038e3ab83b681370c1c476404983720122002c09b096a22bc06b823500da038c08680e5000a0622086c37106ee1692072c0e506e60dc451940e5969a0ddc51040e38a0e000c24984eb08d206fc15c81eb0f5d036e4e6820f138100a601488d48113041c17c808a81030f9c3fc406b824e075a012c013098e009422b84e308fe01ac30d824f087a006c040814103fa0e1c480821b055217544044081804a138c00982c080d7054453b802509c6004c263831b0ec205043bd822f044212442e38535049900960098761098e009404083f909ce01ac53b824302c6050415180e50a0a175460880dc80d7004c26383f900d609445d180130ec20d12035c011002e01ac248408198021db40c04025810214f46008025183e2f8413781410a6a0372012c08118021db40be84c703863014012801309ce09bc148814101b5020600983f902ea0434248407186ae0eca009c0130a3606940098a77000613740a0850703e6032a009c01302820374044801309be01c404084170302050420787610a6a24dc11f80e50af5022600980e302090206044808100e22e8c00184dd09be0b840fb821b0252137c1708beb03821662094c089023f14dc079408981021db45d1800309ba137c2a384f101963014279816d02e608ec0aa819f0112017c255408180260502038c08100e2004c082408180260204082c14101b90206082801302822e4c0408298820b064c009c5011746000c26e84df0ec204140d285370162047c5bf82bb039e061c07b8207014a004c09481b2840f0604463876d0525061e0018206823f069429b84df045e01b40c082e10a2d04162808ba309b2137426f82bb0bb204cc5be84d101e60cf414940c183d60e2c3d7818680db035c26f8105023e035c0368105034a154406087e10159030626e806d0a02041426f8003017a084c0fc80c109260a620ecc2090db9030606080bc820b1374114806d0a02069428c82130aa2137c5bf82bb069a2d9c082822d03b21d840ce41d983220c041b3410589ba035c5b3806d09be1404109822905760d345bf81a50a3207642a88587048204141d5848506b9041626f84dd00da14040d285510a3207645bf82bb042608a41a68b670b0e0414120c761014a004c0d9c8ed11fe0dd41318265056904160bf88fe80db2f2426e80d70006136407980cb00da04142558215010a2fcc248410581ae) (ReplayFast.packedGroup 6 0x121400b8b8d0921005e29f80d7002e02b43d58229003e138c1378b67004a0eac0168007007608b2016c005057d009629f801f01ae005c2e7853d0a3205841378253015a085411482010f561214002809b174205fc07884b303a6246200fc0050581005e29f80d7002e01d40be80250ec2001429e85190236301415f829308d2150a00bc53f0a7a146c04d80f901ae00940028003045e0b0415f8bbf003d001e43d80d70152001c14a801700fa00b438a877f0f8e0184037856f0b7a0c7419182f901fa0ae4426402d81ae005c03e8007052a0eac0168035006200bc2b785bd063a238c18382b901b100be06b8043005e18743e0404380960b4a01ac02d0756035c00b807d000e0a5401a84f30572010c02c831d0b7e15c402e804b00d1017616980c480b3084c0c8404381ae01f401787c10f4e18742b785bd063a084c1c74035805a0eac00b8007052a035c01a87c9005e061201ac007052a0eac016804317ee00d420c877d113a0174458404381ae01a40638890806b001c160802d01ae005c03e8295006a0284173886c806b183c600818d00921e42016c0d70e1d005e0548017112a02a400b80d70e2a1dfc030807b000e0a5401a82c1109a019c45a86cb005a236201ac0a9002e035c38a877f00c201ec0038295057222cc47182dd005b16fc05a8571104e033404c80c8802f001c14a802d002d00c606b8069112214cc44c402d8ec200b42aa88aa805b0eac06b808c802f001c06b87610e32155414a86e303620c8c2dc85a30b7e16dc1d5870d0e1606f403980170e06250c24e81c904ba1c4a00bc7190e160a5411486fb006204944878713050e089400b40078152035c02c84fb0ab207ec01a80e50756001c371870d0362238c01680cf0e0500b62dc85a301ae250c0e483eb0b8e1c42003c0d70ab20eac27d81fb005a0344034855909f607ec06880d702de026402181b511c608a406888ad0eee001c3a3402d8ec20eac06082290059039606b87150efe22b405a8827019f08a422540c984522012037c7c705a6225201ac05909f607ec05480d700fa238c2df8571006a1c543bf87c700c21524222806f1009031630e8890800f16e42d185bf0b6e250c1d081e306f2001c58e404b818a01843bb40358756016427d81fb01ae01f447185bf0ae2112c16f8229009603940648035012e01a202cc0d700b2259438b4059819e02a402c85071165016602c83ab0ec2259406cc1fb01b101660da80cf015225940fd88b30f920eac02c80d90ade084c2de886f05ce0c72072c6e307d61c4206dc7770d6e1cfa06cc0d70e2e22dc2ff8533113d033e27984f90f2102a606784430b0a02a40ce40cf888612d427980cf052a141a067c0d70ab600e40a78443094d023644d808d081900e601c87188153019c27885030a0e0a540d281210a320f2a037c229104d01663e48897018a227a01cc783035e018420688a107560eda01ac0c1019d00c638586fb095e1c62016c0d707561452015c023073600c4049805b005a27bc0dd8469005500b61cd8031066a12843d782d080570cd41b482d1065e127c2508a0f13de044c1e0822105120d0a011c1e900172dfc509802b166e002c592839b01ae01a2005cc110056024c59b8063000e0e740058b3300462cc41e78a1301ae23b41ed871d00c21e2a015c0db16122cdc06b8a5b01ca039c045806300561c7c594802d167200d401180f5166100d606b80db1612296c07280e7011600b459c802b1822284c09d80a900de03dc59b852d166500b652d88af0057296c03180d701b62c2407280e701162cdc5928477072e2ccc0158b31005a284c3d7813b00b2077c2b381591586094c12a84850b9e0eba016c0d701b62c2452d80e501ce022c59b8063164a0e5c599802d167200ac59880ef010e10140d28477106200e42b4803501b2080401283b8805b296c0728b2501ae036c58480e70116021c01680390ad200d410082c6805b035c06d8b0914b60394073808b164a1ebc01682c681cf01d44b940e5966e001c03140bb80ea02ea06dc0e701b6022c0728b25166e0e6c52d800704c20e5c5998477027a07940158a1316620b24213856681cf036c045813d0f090396608836e81c70e941b440db89320a5449881dc804300fc010402d91da2cdc016814905ad03660ac822b0a25034e0758237033903262ac82dd081a02d441140c78516225a062c097180d030605a80b71045011608e821f008902e63ca82be81670fc4057c007095902ae23c81c6814b08541174083823a020a050c12f01cd027623c842081373014085409580ea02ba047c0750239019e0098503002623f2032c11d06920112031c88300c6202406b871b036a019c3c280650f9a247446e854880cb019c253889301ae1c6c03287611186155420683ab1171019e158878480c7019c114806280cf224c1dd878507d222ec27888830562019c06b871b016a111436581cb014e230c43181c9042624fa046c31300ce01943734085835610544854083827e0fb203ac177000a1e5c16082bf0ef6000c0b8842d026604e40744071804a1392036c2f905ee1e8202bc2ed00ad00a601b802880bb0184145405b81b608441068a1480af051c60a4021800601d4042816b02e20bac010809d04460422029c11b047100b62c0820f0059014608e85530089013e08e81950089))) (q (q (ReplayFast.packedGroup 5 0x146c26f801300660474021403389be004c08e81ad0886137401985190a36142c2a3855b00aa022c02c805b052a014406f831f046216fc2f9805d010a02243c6405d89ba00cc00983e50f5a15fc25f4059823a022c02d80df00a20164337875c80b71d8c08387b280b308c414681d10335007e00b85470756018c19f801e80af22243e9811d01121e3a02ac2e305f21eca028c05704661f42025c201026900d61bb830480071d8445787ab006a021c5fb8ba10382117460684f30096137400183df0459012e14d8050808706540bc808a8073035c01c4003800602f2020c0d700c900fe00181168077035c03c40378006032a01ac0d7090900ce00180b08063035c383402f81ae1b7a015c0d70df100a606b8700804b035c37b402381ae1bd2010c0d70df9002e06b86fa8013035c384400180460004505830d127a022c0178a16800300044e088ed00562852000c00914160cbc0008253115e0092004ca15001208544f784a10402002c01b83710052283c0108a11072e0b42014c00b06e200dc250838d05a1008600583710012085410080d712ea021c202808b005200bc5018a1708fa094c12c88ed13ee131c14080fe8013002406b800104a602b401880d702ce02b40008253142a002401f8177012a00841c98a111406080c5078391055d00c6045826b04b2285c03889f6805f09ac0004009801223b40008253011e022c1358259142e27dc28084c70502068407084e8804b285c135825b011601d401f80248013126450140018016035c19781e711da078450a802f0002086411089ef0bfa27040188009006602ec0454009942a17f44e084a1001611cc0e385890b2216542bb81ed0bea002403b8a0f12ae039c0ac8111011500c650a800b08e6282c01b85ad0a42164450785c901c60cea000ca15005e002c2398289000227045ca858d0c0a0efc50780f3045e00b601682168003161c1d68289014a27bc0058a0d09122854017800501e600c401a803b141e01042fa859b0b2a17442c480ab00020bd41f140418126161c14480d7008200540af81d3028a010a020c0410126035c00186d90087062c3cd80a7019900ee02080050006021c36c877a806b282c19b8397071a284415b8a0e8063161c1d68a1501ae0eac252800703a6128c02a81a3066d00be02d8149059d00b604885408053079c00540258b5627da00ec0dd0a0e2f24114801c803f047c0db8100802f035c00b8025026e009410a8017000a007c06b8485171a08a45ee82010a5200b4129802f121e028c2508029013900be03581d30a6e09e2016c2c109210096477801f800a097a00bc017003e2dfc082401f81ae) (ReplayFast.packedGroup 4 0xd42ce8383002a069a01ac7f7016e001406a8bf7100e155445680da80670ecc5bc8b7f0002001414c8331017e202c02f80c3007600fc026401f96fe007a000c0010629007e00f80dc8003007c5bc822f16fe0b0415d84f306f60a140db81eb0001007e5bc801e8063001410d8031040204ac5bf8211121d00c65bf8201000a04ac405401f842e00165bf8004802f220445a855b007100165ee800509220afc003822d002e1ebc00f83ab0969007e16082bf0766007c1368243029606f44aa87970092043a00fc4bf0981004e4a4879d044d002601a80ae8007137426f80130012007c00180370f7205e418180310101000e019840f0006002426f81a5043a004c023804f08720112019c0090a79000e01984df001213740d2821d003e004c01b81ef00c601045b380031065010602084c9149e304404b80830e5900de02a803100d900ce00481a5043a137c0098047009d00c610e80f304ea07c401b401f89be1d54009811d00621ea40048017034a018c5bf81028013137c0048033003e2152019c4df0012211400987a90a3620fc173851910a600c420a848a8013146c26f8013001201540bc4009802600cc00f85b30a32010c00488870f7204bc0314043802600cc2d785b9003e1ccc152831c8067137c009803300ae007e26e801e8067)) (q (ReplayFast.packedGroup 3 0x2dfc47c8b7f00160374114800116fe002c00e83ab02621dea005c00b001e13c400083ab01a5003e0078229000a00b4079400f8016003c00083a307560a545bf8031002620143ff8915083a009c4748016802708b401382b2801f00c400083ab0746003c26582ba801f002c0028229057600b410e400b80020e8c1d580b8800300145bc821700c6007c14a800100620de4009800b0042003c01183a1013e177401285c1057200ac0148647005d004e0188013002a2002009c22f001f2dfc5bc800f070a117422b8013067e08b2007cb7f16f2003c00d801912920d04116401587662de40188379000e1fbc04f87dd0066) (q (ReplayFast.packedGroup 2 0x14031800116fe02cc49e850309da12c41a0800d0022106c5e6803c80072dfc25a8007000600143958791085a012a003c3ab00c6000400281570165000e3c884b5062a0afc5bf8229000601fc216853b08d22fdc20983fc80070c5415d82c10ad6000c029831505762dfc0008005000e002403140018016) (ReplayFast.packedGroup 0 0x3062a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16478 : (runProg 6 (evenMask 217) (s16478,get4 s16478 0) p16478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h42 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s16478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5374 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1076,Z6817,Z1076,Z1076⟩,Z2327,Z3794⟩,⟨⟨(R u65 Z221 65),(R (R Z5716 u96 96) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,Z7097,Z1369,Z1369⟩,(R (R (R Z2593 u82 82) u116 116) u118 118),Z4310⟩,⟨⟨(R u65 Z450 65),Z6038,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,(R Z7627 u116 116),Z1516,Z1516⟩,Z3101,Z4797⟩,⟨⟨(R Z722 u94 94),(R (R Z6528 u94 94) u118 118),(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z1918 u102 102),Z3460,(R (R Z5019 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5457 u42 42) u96 96) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1156 88),(R Z6846 u118 118),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2364,Z3927⟩,⟨⟨Z281,(R Z5767 u100 100),Z281,Z281⟩,⟨(R u20 Z1402 20),(R (R Z7170 u116 116) u118 118),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u49 Z2707 49),Z4494⟩,⟨⟨(R Z510 u106 106),Z6136,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1630 u24 24),(R Z7689 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3164 127),Z4892⟩,⟨⟨(R u79 Z752 79),(R Z6624 u118 118),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2001 u40 40),Z3531,(R (R Z5081 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5531,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1260 u17 17),Z6934,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u127 (R u79 Z2447 79) 127),(R Z4070 u76 76)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z7349 u94 94),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u113 Z2940 113),Z4642⟩,⟨⟨Z618,Z6260,Z618,Z618⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z7744,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u63 Z3234 63),(R (R Z4943 u76 76) u102 102)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6720 u94 94),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2109,Z3619,(R Z5149 u100 100)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5606 u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u18 Z1302 18),Z6993,(R u18 Z1302 18),(R u18 Z1302 18)⟩,(R u113 Z2533 113),Z4174⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z5968,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1499,(R (R Z7441 u94 94) u116 116),Z1499,Z1499⟩,Z3006,(R (R Z4740 u76 76) u96 96)⟩,⟨⟨Z693,Z6348,Z693,Z693⟩,⟨(R Z1815 u100 100),(R (R Z7852 u116 116) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3320,(R (R Z4991 u76 76) u96 96)⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z6767,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,(R u44 Z2247 44),Z3703,Z5328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5383 u42 42) u102 102) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1085,(R Z6827 u118 118),Z1085,Z1085⟩,Z2343,Z3823⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1376,Z7117,Z1376,Z1376⟩,(R u49 Z2597 49),Z4422⟩,⟨⟨Z480,(R Z6089 u116 116),Z480,Z480⟩,⟨Z1520,(R (R Z7640 u94 94) u116 116),Z1520,Z1520⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z4852 u42 42) u96 96) u106 106)⟩,⟨⟨(R u15 Z732 15),(R Z6560 u116 116),(R u15 Z732 15),(R u15 Z732 15)⟩,Z1923,Z3488,(R (R Z5027 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z5481 u42 42) u106 106),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u120 (R u88 Z1212 88) 120),Z6859,(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,Z2390,Z3998⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5772 u42 42) u100 100) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1407,Z7297,Z1407,Z1407⟩,(R u113 Z2745 113),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨(R u15 Z519 15),(R Z6158 u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7702 u94 94) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3177,(R (R Z4911 u76 76) u100 100)⟩,⟨⟨(R u15 Z760 15),Z6672,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2029 u119 119),Z3553,(R (R Z5108 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5544 u42 42) u100 100) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1282,(R Z6943 u116 116),Z1282,Z1282⟩,(R (R Z2503 u108 108) u128 128),(R Z4098 u76 76)⟩,⟨⟨Z349,(R Z5812 u102 102),Z349,Z349⟩,⟨Z1454,(R Z7360 u118 118),Z1454,Z1454⟩,(R u113 Z2952 113),(R (R Z4658 u42 42) u106 106)⟩,⟨⟨(R u15 Z622 15),Z6272,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,(R Z7763 u116 116),Z1770,Z1770⟩,(R u127 Z3255 127),(R (R (R Z4959 u42 42) u76 76) u106 106)⟩,⟨⟨Z917,Z6727,Z917,Z917⟩,(R Z2134 u106 106),Z3639,(R Z5155 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z5661 u96 96),Z163,Z163⟩,⟨Z1307,(R Z7006 u116 116),Z1307,Z1307⟩,(R u113 Z2540 113),Z4266⟩,⟨⟨(R u1 Z408 1),Z5992,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1504,(R Z7459 u118 118),Z1504,Z1504⟩,(R Z3016 u106 106),(R Z4745 u76 76)⟩,⟨⟨Z697,(R Z6438 u116 116),Z697,Z697⟩,Z1822,Z3372,(R (R (R Z5002 u76 76) u96 96) u100 100)⟩,⟨⟨(R u20 (R u18 Z986 18) 20),Z6775,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,(R u44 Z2251 44),Z3735,(R (R Z5333 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5397 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1095 18),(R Z6835 u94 94),(R u18 Z1095 18),(R u18 Z1095 18)⟩,Z2350,Z3848⟩,⟨⟨(R u65 Z239 65),(R (R Z5753 u100 100) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,Z7133,Z1392,Z1392⟩,(R u113 Z2635 113),Z4450⟩,⟨⟨(R Z484 u42 42),(R Z6094 u118 118),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7648,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3128 63),(R Z4862 u100 100)⟩,⟨⟨(R u79 Z744 79),(R Z6590 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,Z1932,Z3495,(R (R (R Z5040 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5495,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R Z6878 u116 116),Z1235,Z1235⟩,(R (R Z2400 u102 102) u106 106),(R Z4014 u102 102)⟩,⟨⟨(R Z299 u102 102),(R Z5781 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u20 Z1411 20),(R Z7305 u118 118),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R Z2775 u56 56),(R Z4538 u96 96)⟩,⟨⟨(R u79 Z556 79),Z6234,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7720 u94 94) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3197,(R Z4916 u76 76)⟩,⟨⟨(R u15 Z764 15),(R (R Z6702 u116 116) u118 118),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u120 (R u104 Z2076 104) 120),Z3591,(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5552 u42 42) u102 102) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1287,Z6972,Z1287,Z1287⟩,(R u49 Z2518 49),(R Z4118 u76 76)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5843 u42 42) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1490,(R Z7392 u116 116),Z1490,Z1490⟩,(R u113 Z2958 113),Z4678⟩,⟨⟨(R u79 Z647 79),Z6290,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,(R Z7784 u116 116),Z1788,Z1788⟩,(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R Z4968 u76 76) u96 96)⟩,⟨⟨Z963,Z6735,Z963,Z963⟩,(R u44 Z2198 44),Z3649,(R (R Z5173 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z5671 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1324,(R Z7014 u118 118),Z1324,Z1324⟩,(R u49 Z2544 49),(R Z4278 u102 102)⟩,⟨⟨(R u1 Z426 1),Z6000,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1508,(R (R Z7585 u94 94) u116 116),Z1508,Z1508⟩,(R u127 Z3050 127),(R Z4758 u100 100)⟩,⟨⟨Z708,Z6464,Z708,Z708⟩,(R u44 Z1832 44),Z3397,(R (R Z5010 u76 76) u96 96)⟩,⟨⟨Z1058,Z6789,Z1058,Z1058⟩,(R u44 Z2261 44),Z3761,(R Z5352 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5402 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z6839,Z1129,Z1129⟩,Z2357,Z3874⟩,⟨⟨Z263,(R (R Z5760 u100 100) u102 102),Z263,Z263⟩,⟨(R u20 Z1396 20),Z7148,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u20 Z2667 20),(R Z4470 u96 96)⟩,⟨⟨(R Z506 u76 76),Z6120,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7665 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3153 127),(R Z4867 u100 100)⟩,⟨⟨(R u79 Z748 79),Z6616,(R u79 Z748 79),(R u79 Z748 79)⟩,Z1942,Z3522,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5514 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1248,Z6889,Z1248,Z1248⟩,(R u63 (R u15 Z2421 15) 63),Z4042⟩,⟨⟨(R u15 Z314 15),(R (R (R Z5789 u42 42) u102 102) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1424,(R Z7330 u118 118),Z1424,Z1424⟩,Z2912,(R Z4586 u100 100)⟩,⟨⟨Z579,Z6248,Z579,Z579⟩,⟨Z1735,(R (R Z7731 u94 94) u116 116),Z1735,Z1735⟩,(R (R (R Z3225 u94 94) u118 118) u128 128),(R Z4938 u76 76)⟩,⟨⟨(R u15 Z768 15),Z6713,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2096,Z3614,(R (R (R Z5141 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5571 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 Z1296 18),(R Z6980 u118 118),(R u18 Z1296 18),(R u18 Z1296 18)⟩,(R u113 Z2527 113),(R Z4146 u96 96)⟩,⟨⟨(R u88 Z391 88),Z5858,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1494 u94 94),Z7417,(R Z1494 u94 94),(R Z1494 u94 94)⟩,Z2992,Z4714⟩,⟨⟨Z671,Z6316,Z671,Z671⟩,⟨Z1810,(R Z7812 u116 116),Z1810,Z1810⟩,(R u63 Z3271 63),(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R Z967 u84 84),(R Z6745 u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2236 u108 108),Z3682,Z5181⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5708 u96 96) u100 100) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z7034 u116 116) u118 118),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,(R u49 (R u18 Z2548 18) 49),Z4294⟩,⟨⟨(R u65 Z441 65),(R Z6020 u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1512,Z7593,Z1512,Z1512⟩,(R u127 Z3063 127),(R Z4788 u96 96)⟩,⟨⟨(R Z718 u94 94),(R Z6500 u94 94),(R Z718 u94 94),(R Z718 u94 94)⟩,Z1871,Z3420,(R (R (R (R Z5014 u42 42) u76 76) u100 100) u106 106)⟩,⟨⟨Z1071,Z6808,Z1071,Z1071⟩,Z2300,Z3767,(R (R (R Z5366 u42 42) u96 96) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5375 u42 42) u100 100) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z1081 18),(R Z6818 u94 94),(R u18 Z1081 18),(R u18 Z1081 18)⟩,Z2328,Z3810⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1370,(R Z7104 u116 116),Z1370,Z1370⟩,Z2594,(R (R Z4342 u42 42) u106 106)⟩,⟨⟨(R u65 Z452 65),Z6040,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1517,(R Z7631 u116 116),Z1517,Z1517⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z4803 u100 100)⟩,⟨⟨(R Z723 u94 94),Z6540,(R Z723 u94 94),(R Z723 u94 94)⟩,(R Z1919 u102 102),Z3464,(R (R Z5020 u76 76) u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5465 u100 100),Z35,Z35⟩,⟨(R u88 Z1158 88),(R Z6853 u116 116),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2377,Z3978⟩,⟨⟨Z287,(R (R (R Z5768 u42 42) u100 100) u106 106),Z287,Z287⟩,⟨(R u20 Z1403 20),(R Z7171 u116 116),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u49 Z2719 49),Z4498⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6140,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1631 u24 24),(R Z7693 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3165 127),Z4899⟩,⟨⟨(R u79 Z753 79),Z6628,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u104 Z2004 104),Z3536,(R Z5091 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5532 u96 96) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1262,(R Z6935 u94 94),Z1262,Z1262⟩,Z2454,(R Z4074 u76 76)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5801 u42 42) u102 102) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R (R Z7350 u94 94) u116 116),Z1447,Z1447⟩,(R u113 Z2943 113),Z4646⟩,⟨⟨(R u15 Z619 15),Z6262,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7745 u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z3238 63),(R (R (R Z4945 u42 42) u76 76) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6721,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2130 u106 106),Z3620,(R (R (R Z5150 u42 42) u100 100) u106 106)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5618 u42 42) u102 102) u106 106),Z159,Z159⟩,⟨(R u18 Z1303 18),Z6997,(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R u113 Z2534 113),Z4186⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5970,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1501,(R (R Z7442 u94 94) u118 118),Z1501,Z1501⟩,Z3009,(R (R Z4741 u76 76) u100 100)⟩,⟨⟨Z694,Z6412,Z694,Z694⟩,Z1817,Z3324,(R (R (R Z4995 u42 42) u76 76) u106 106)⟩,⟨⟨(R u20 Z980 20),(R Z6768 u94 94),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u44 Z2248 44),Z3704,(R Z5329 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z5386 u102 102),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1086,(R Z6829 u94 94),Z1086,Z1086⟩,Z2344,Z3830⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R (R Z7125 u94 94) u116 116),Z1388,Z1388⟩,(R u49 Z2598 49),(R Z4426 u96 96)⟩,⟨⟨(R Z481 u42 42),(R Z6090 u116 116),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1526,(R (R Z7641 u94 94) u118 118),Z1526,Z1526⟩,Z3124,(R (R Z4859 u100 100) u102 102)⟩,⟨⟨(R u15 Z741 15),Z6572,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1929,Z3489,(R (R (R Z5036 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5490 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 (R u88 Z1218 88) 120),(R Z6860 u116 116),(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,(R (R Z2395 u102 102) u106 106),Z4002⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5773 u42 42) u100 100) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u20 Z1408 20),Z7299,(R u20 Z1408 20),(R u20 Z1408 20)⟩,(R (R Z2750 u118 118) u119 119),(R Z4522 u96 96)⟩,⟨⟨(R u79 Z550 79),(R Z6160 u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7708 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3192,(R (R Z4912 u76 76) u102 102)⟩,⟨⟨(R u15 Z761 15),(R Z6692 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u120 (R u104 Z2064 104) 120),Z3557,(R Z5116 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5546 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1283,(R Z6944 u118 118),Z1283,Z1283⟩,(R u49 Z2511 49),(R Z4100 u76 76)⟩,⟨⟨Z353,(R (R Z5838 u42 42) u106 106),Z353,Z353⟩,⟨Z1455,(R Z7367 u116 116),Z1455,Z1455⟩,(R u113 Z2953 113),(R (R Z4668 u42 42) u106 106)⟩,⟨⟨(R u15 Z630 15),(R Z6282 u116 116),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R Z7764 u118 118),Z1783,Z1783⟩,(R u127 Z3256 127),(R Z4960 u76 76)⟩,⟨⟨(R u20 Z922 20),(R Z6728 u116 116),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2135,Z3641,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5662 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u18 Z1308 18),(R Z7007 u118 118),(R u18 Z1308 18),(R u18 Z1308 18)⟩,Z2541,(R Z4270 u96 96)⟩,⟨⟨(R u1 Z411 1),Z5994,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1505,(R Z7465 u116 116),Z1505,Z1505⟩,(R Z3017 u106 106),(R Z4747 u76 76)⟩,⟨⟨Z702,(R Z6440 u116 116),Z702,Z702⟩,(R u44 Z1826 44),Z3378,(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106)⟩,⟨⟨Z1025,(R Z6776 u116 116),Z1025,Z1025⟩,(R u44 Z2252 44),Z3741,Z5339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5398 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1100 u24 24),(R (R Z6836 u94 94) u116 116),(R Z1100 u24 24),(R Z1100 u24 24)⟩,Z2351,Z3854⟩,⟨⟨Z247,(R (R (R (R Z5754 u42 42) u100 100) u102 102) u106 106),Z247,Z247⟩,⟨Z1393,(R Z7134 u116 116),Z1393,Z1393⟩,(R u113 Z2636 113),Z4454⟩,⟨⟨(R Z485 u42 42),Z6106,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7649 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3140 63),(R Z4863 u100 100)⟩,⟨⟨(R u79 Z745 79),(R Z6592 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,Z1933,Z3496,(R (R (R Z5041 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5497,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1236,(R (R Z6881 u116 116) u118 118),Z1236,Z1236⟩,(R u63 (R u15 Z2411 15) 63),Z4018⟩,⟨⟨Z300,(R Z5784 u100 100),Z300,Z300⟩,⟨(R u20 Z1412 20),Z7306,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R Z2776 u56 56),(R Z4550 u96 96)⟩,⟨⟨(R u79 Z557 79),Z6242,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7727 u94 94) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3200,(R Z4917 u76 76)⟩,⟨⟨(R u15 Z765 15),(R (R Z6704 u116 116) u118 118),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u104 (R (R Z2078 u100 100) u102 102) 104),Z3595,(R (R Z5131 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5567 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1288,Z6974,Z1288,Z1288⟩,(R u49 (R Z2524 u17 17) 49),Z4126⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5845 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1491,(R (R Z7395 u116 116) u118 118),Z1491,Z1491⟩,Z2965,Z4686⟩,⟨⟨(R u79 Z648 79),Z6300,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,(R Z7791 u116 116),Z1789,Z1789⟩,(R u63 Z3267 63),(R (R Z4969 u76 76) u100 100)⟩,⟨⟨(R Z964 u84 84),Z6736,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2229,Z3651,(R (R Z5174 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z5673 u42 42) u102 102) u106 106),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1330,(R Z7024 u116 116),Z1330,Z1330⟩,(R u49 (R u18 Z2545 18) 49),Z4282⟩,⟨⟨(R u65 Z434 65),Z6006,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1509,Z7588,Z1509,Z1509⟩,(R u127 Z3051 127),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨Z710,(R Z6482 u116 116),Z710,Z710⟩,(R u44 Z1833 44),Z3412,(R (R Z5011 u76 76) u96 96)⟩,⟨⟨Z1064,(R Z6790 u116 116),Z1064,Z1064⟩,(R u44 Z2262 44),Z3762,(R (R Z5356 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5421 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1151 u24 24),Z6840,(R Z1151 u24 24),(R Z1151 u24 24)⟩,Z2358,Z3875⟩,⟨⟨Z267,(R (R (R Z5761 u42 42) u100 100) u106 106),Z267,Z267⟩,⟨Z1397,(R Z7149 u116 116),Z1397,Z1397⟩,(R Z2668 u56 56),(R Z4474 u100 100)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6124,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7683 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3154 127),(R (R (R Z4869 u42 42) u102 102) u106 106)⟩,⟨⟨(R u79 Z749 79),(R Z6618 u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,Z1943,Z3524,(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5521 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1251,(R Z6898 u116 116),Z1251,Z1251⟩,(R u127 (R u79 Z2437 79) 127),Z4046⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5796 u42 42) u102 102) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z7331,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,(R u49 Z2920 49),(R (R (R Z4594 u42 42) u102 102) u106 106)⟩,⟨⟨(R u44 Z580 44),(R Z6250 u94 94),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1736 u42 42),Z7733,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R (R Z3226 u94 94) u128 128),(R Z4939 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6715,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2099,Z3615,(R Z5144 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5589 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1297 18),(R (R Z6989 u94 94) u116 116),(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u113 Z2529 113),(R Z4147 u96 96)⟩,⟨⟨(R u104 Z392 104),Z5891,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1495 u94 94),Z7419,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2998,Z4718⟩,⟨⟨Z688,Z6336,Z688,Z688⟩,⟨(R Z1812 u100 100),(R Z7813 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3274 63),(R (R Z4981 u76 76) u100 100)⟩,⟨⟨Z969,(R Z6746 u118 118),Z969,Z969⟩,(R Z2237 u108 108),Z3686,Z5192⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z5710 u42 42) u96 96) u100 100) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,(R Z7035 u116 116),Z1341,Z1341⟩,(R u49 (R u18 Z2550 18) 49),Z4298⟩,⟨⟨(R u65 Z446 65),(R Z6022 u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1513,(R Z7594 u116 116),Z1513,Z1513⟩,Z3071,(R Z4789 u100 100)⟩,⟨⟨Z719,(R Z6504 u94 94),Z719,Z719⟩,Z1873,Z3452,(R (R Z5015 u76 76) u100 100)⟩,⟨⟨Z1072,Z6810,Z1072,Z1072⟩,Z2318,Z3769,(R Z5371 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5378 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z1082 18),Z6819,(R u18 Z1082 18),(R u18 Z1082 18)⟩,Z2329,Z3813⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1371,(R Z7107 u94 94),Z1371,Z1371⟩,(R u49 Z2595 49),Z4370⟩,⟨⟨Z459,Z6068,Z459,Z459⟩,⟨Z1518,(R Z7633 u94 94),Z1518,Z1518⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4806 u42 42) u106 106)⟩,⟨⟨(R u15 Z726 15),Z6556,(R u15 Z726 15),(R u15 Z726 15)⟩,(R Z1920 u102 102),Z3465,(R (R (R (R Z5022 u42 42) u76 76) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5466 u42 42) u100 100) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1161 88),(R Z6854 u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2378,Z3986⟩,⟨⟨Z290,(R (R (R Z5769 u42 42) u100 100) u106 106),Z290,Z290⟩,⟨(R u20 Z1405 20),Z7294,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u113 Z2743 113),Z4506⟩,⟨⟨Z512,Z6148,Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7694 u94 94) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3166 127),(R Z4909 u76 76)⟩,⟨⟨(R u79 Z757 79),Z6660,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u104 Z2007 104),Z3542,(R (R Z5095 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5535 u42 42) u96 96) u106 106),Z88,Z88⟩,⟨Z1267,Z6936,Z1267,Z1267⟩,(R Z2478 u40 40),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u79 Z344 79),(R Z5803 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1452,(R (R Z7351 u94 94) u118 118),Z1452,Z1452⟩,(R u113 Z2946 113),(R (R Z4652 u42 42) u106 106)⟩,⟨⟨(R u15 Z620 15),Z6264,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7746 u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u63 Z3247 63),(R Z4950 u76 76)⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z6722,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,(R Z2131 u106 106),Z3632,(R Z5151 u100 100)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5653 u96 96) u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u18 Z1305 18),(R Z6998 u116 116),(R u18 Z1305 18),(R u18 Z1305 18)⟩,(R u113 Z2536 113),Z4258⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5978,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1502,(R Z7450 u116 116),Z1502,Z1502⟩,(R Z3014 u106 106),(R (R Z4742 u76 76) u102 102)⟩,⟨⟨Z695,Z6416,Z695,Z695⟩,(R u44 Z1820 44),Z3325,(R Z4997 u76 76)⟩,⟨⟨(R u20 (R u18 Z984 18) 20),Z6769,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,(R u44 Z2249 44),Z3706,(R Z5330 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5388 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1093 18),(R Z6830 u94 94),(R u18 Z1093 18),(R u18 Z1093 18)⟩,Z2345,Z3842⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,(R Z7127 u94 94),Z1389,Z1389⟩,(R u49 Z2610 49),(R Z4430 u100 100)⟩,⟨⟨(R Z482 u42 42),(R Z6091 u116 116),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1553,(R Z7642 u94 94),Z1553,Z1553⟩,(R u63 Z3126 63),(R Z4860 u100 100)⟩,⟨⟨(R u79 Z742 79),Z6580,(R u79 Z742 79),(R u79 Z742 79)⟩,Z1930,Z3491,(R (R (R Z5037 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5492 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z6861 u118 118),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,(R (R Z2396 u102 102) u106 106),(R Z4006 u96 96)⟩,⟨⟨(R Z297 u102 102),(R Z5775 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u20 Z1409 20),Z7301,(R u20 Z1409 20),(R u20 Z1409 20)⟩,Z2762,(R Z4530 u96 96)⟩,⟨⟨(R u79 Z551 79),(R Z6164 u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7709 u94 94) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3194,(R (R (R Z4914 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z762 15),(R Z6696 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u104 Z2065 104),Z3559,(R (R Z5120 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5547 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1285,(R Z6968 u116 116),Z1285,Z1285⟩,(R u49 Z2514 49),(R Z4106 u76 76)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5839 u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1470,Z7371,Z1470,Z1470⟩,(R u113 Z2955 113),(R (R Z4670 u42 42) u106 106)⟩,⟨⟨(R u15 Z634 15),(R Z6286 u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,(R (R Z7766 u116 116) u118 118),Z1786,Z1786⟩,(R u127 Z3258 127),(R Z4962 u76 76)⟩,⟨⟨(R u20 Z923 20),(R Z6729 u118 118),(R u20 Z923 20),(R u20 Z923 20)⟩,Z2189,Z3642,(R (R (R Z5158 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5665 u42 42) u100 100) u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1317,Z7012,Z1317,Z1317⟩,(R u49 Z2542 49),(R Z4274 u100 100)⟩,⟨⟨(R u1 Z414 1),Z5996,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,(R (R Z7486 u116 116) u118 118),Z1506,Z1506⟩,(R u127 Z3045 127),(R Z4749 u76 76)⟩,⟨⟨Z704,(R Z6444 u118 118),Z704,Z704⟩,(R u44 Z1827 44),Z3392,(R (R Z5007 u76 76) u96 96)⟩,⟨⟨(R Z1046 u17 17),(R Z6777 u118 118),(R Z1046 u17 17),(R Z1046 u17 17)⟩,(R u44 Z2259 44),Z3756,(R Z5341 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5399 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1105 88),(R (R Z6837 u94 94) u118 118),(R u88 Z1105 88),(R u88 Z1105 88)⟩,Z2352,Z3866⟩,⟨⟨Z261,(R (R Z5757 u100 100) u102 102),Z261,Z261⟩,⟨Z1394,(R Z7135 u118 118),Z1394,Z1394⟩,(R (R Z2645 u116 116) u119 119),Z4462⟩,⟨⟨Z491,Z6108,Z491,Z491⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7650 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3151 127),(R Z4864 u100 100)⟩,⟨⟨(R u79 Z746 79),(R Z6596 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,Z1934,Z3517,(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5504,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1239,(R Z6882 u116 116),Z1239,Z1239⟩,(R u63 (R u15 Z2417 15) 63),Z4030⟩,⟨⟨(R u15 Z308 15),(R Z5785 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1413,Z7322,Z1413,Z1413⟩,Z2778,(R (R Z4554 u100 100) u102 102)⟩,⟨⟨(R Z562 u76 76),Z6244,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,(R (R Z7728 u94 94) u118 118),Z1712,Z1712⟩,Z3201,(R Z4919 u76 76)⟩,⟨⟨(R u15 Z766 15),(R Z6706 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2083,Z3602,Z5136⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5568 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1293 18),Z6978,(R u18 Z1293 18),(R u18 Z1293 18)⟩,(R u113 Z2525 113),Z4138⟩,⟨⟨(R u88 Z382 88),(R (R Z5848 u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1492,Z7413,Z1492,Z1492⟩,(R Z2989 u42 42),Z4694⟩,⟨⟨(R u79 Z656 79),(R Z6308 u94 94),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R (R Z7794 u116 116) u118 118),Z1808,Z1808⟩,(R u63 Z3268 63),(R (R (R Z4972 u42 42) u76 76) u106 106)⟩,⟨⟨(R Z965 u84 84),(R Z6737 u94 94),(R Z965 u84 84),(R Z965 u84 84)⟩,Z2230,Z3661,(R (R Z5176 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z5689 u42 42) u106 106),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z7031 u116 116),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R u49 Z2546 49),(R (R Z4286 u42 42) u106 106)⟩,⟨⟨(R u65 Z437 65),Z6014,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,Z7589,Z1510,Z1510⟩,(R u127 Z3061 127),Z4784⟩,⟨⟨Z712,(R Z6484 u116 116),Z712,Z712⟩,Z1834,Z3417,(R (R (R Z5012 u76 76) u100 100) u102 102)⟩,⟨⟨Z1065,(R Z6791 u118 118),Z1065,Z1065⟩,(R u44 (R Z2264 u42 42) 44),Z3763,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5424 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),Z6844,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2362,Z3881⟩,⟨⟨Z268,(R Z5763 u100 100),Z268,Z268⟩,⟨(R u20 Z1399 20),(R Z7150 u118 118),(R u20 Z1399 20),(R u20 Z1399 20)⟩,Z2700,(R Z4478 u102 102)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z6128 u94 94),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1627 u24 24),(R (R Z7685 u116 116) u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z3162 127),(R (R Z4883 u42 42) u106 106)⟩,⟨⟨(R u79 Z750 79),(R Z6620 u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,Z1944,Z3525,(R Z5078 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5522 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,Z6917,Z1254,Z1254⟩,(R u127 (R u79 Z2443 79) 127),(R Z4058 u76 76)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5797 u42 42) u102 102) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z7332 u94 94),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R u49 Z2921 49),(R Z4618 u102 102)⟩,⟨⟨(R u44 Z581 44),Z6254,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1737 u42 42),(R Z7738 u116 116),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R (R (R Z3227 u94 94) u118 118) u128 128),(R (R Z4941 u76 76) u96 96)⟩,⟨⟨(R u79 Z788 79),Z6716,(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z2107 u42 42),Z3617,(R Z5146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5598 u96 96) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1298,(R (R Z6990 u94 94) u118 118),Z1298,Z1298⟩,(R u113 Z2530 113),Z4158⟩,⟨⟨(R u88 Z393 88),Z5960,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1496 u94 94),(R Z7431 u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z3002,(R Z4733 u76 76)⟩,⟨⟨Z690,(R Z6338 u116 116),Z690,Z690⟩,⟨(R Z1813 u100 100),(R (R Z7815 u116 116) u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3317,(R (R (R Z4984 u42 42) u76 76) u106 106)⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z6747,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,(R Z2238 u108 108),Z3688,(R Z5317 u100 100)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5713 u96 96) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1343,(R Z7066 u118 118),Z1343,Z1343⟩,(R u49 (R u18 Z2551 18) 49),Z4300⟩,⟨⟨(R u65 Z447 65),(R Z6024 u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1514,(R Z7609 u116 116),Z1514,Z1514⟩,(R u44 Z3085 44),Z4791⟩,⟨⟨(R Z720 u94 94),(R (R Z6522 u94 94) u116 116),(R Z720 u94 94),(R Z720 u94 94)⟩,Z1885,Z3456,(R (R Z5016 u76 76) u100 100)⟩,⟨⟨Z1074,Z6812,Z1074,Z1074⟩,Z2319,Z3771,(R Z5372 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5381 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1083 18),(R Z6826 u116 116),(R u18 Z1083 18),(R u18 Z1083 18)⟩,Z2338,Z3816⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1375,(R Z7115 u116 116),Z1375,Z1375⟩,(R u49 Z2596 49),Z4374⟩,⟨⟨Z471,Z6070,Z471,Z471⟩,⟨Z1519,(R Z7635 u94 94),Z1519,Z1519⟩,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R Z4819 u42 42) u106 106)⟩,⟨⟨(R u15 Z728 15),(R Z6558 u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,(R Z1922 u102 102),Z3467,(R (R Z5025 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5469 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1181 u119 119),Z6857,(R Z1181 u119 119),(R Z1181 u119 119)⟩,Z2384,Z3994⟩,⟨⟨Z294,(R (R (R Z5770 u42 42) u100 100) u106 106),Z294,Z294⟩,⟨Z1406,(R Z7296 u94 94),Z1406,Z1406⟩,(R u113 Z2744 113),Z4510⟩,⟨⟨(R u15 Z518 15),Z6156,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7695 u94 94) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3175,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R u15 Z759 15),(R Z6668 u118 118),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u104 Z2010 104),Z3543,(R Z5105 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5541 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1273,Z6937,Z1273,Z1273⟩,(R u104 Z2495 104),(R (R (R Z4096 u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z346 79),(R Z5805 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1453,(R Z7359 u116 116),Z1453,Z1453⟩,(R u113 Z2947 113),(R (R Z4654 u42 42) u106 106)⟩,⟨⟨(R u15 Z621 15),Z6270,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7756 u116 116),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u127 Z3253 127),(R (R Z4956 u76 76) u100 100)⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z6723,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,(R Z2133 u106 106),Z3635,(R Z5153 u100 100)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u18 Z1306 18),(R Z6999 u118 118),(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R u113 Z2538 113),Z4262⟩,⟨⟨Z406,Z5990,Z406,Z406⟩,⟨Z1503,(R Z7451 u118 118),Z1503,Z1503⟩,(R Z3015 u106 106),(R (R (R Z4744 u42 42) u76 76) u106 106)⟩,⟨⟨Z696,Z6420,Z696,Z696⟩,Z1821,Z3352,(R Z5001 u76 76)⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z6771,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,(R u44 Z2250 44),Z3730,(R Z5331 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5390 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z1094 18),(R Z6831 u94 94),(R u18 Z1094 18),(R u18 Z1094 18)⟩,Z2348,Z3847⟩,⟨⟨(R u65 Z238 65),(R Z5752 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,Z7129,Z1390,Z1390⟩,(R u113 Z2634 113),Z4438⟩,⟨⟨(R Z483 u42 42),(R Z6092 u116 116),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7644,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3127 63),(R (R (R Z4861 u42 42) u100 100) u106 106)⟩,⟨⟨(R u79 Z743 79),Z6588,(R u79 Z743 79),(R u79 Z743 79)⟩,Z1931,Z3493,(R (R (R Z5038 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z5493 u42 42) u106 106),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z6870,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,(R (R Z2399 u102 102) u106 106),(R Z4010 u100 100)⟩,⟨⟨(R Z298 u102 102),(R Z5777 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1410,(R Z7304 u116 116),Z1410,Z1410⟩,Z2773,(R Z4534 u96 96)⟩,⟨⟨(R u79 Z555 79),Z6168,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7710 u94 94) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3195,(R Z4915 u76 76)⟩,⟨⟨(R u15 Z763 15),Z6700,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u120 (R u104 Z2066 104) 120),Z3589,(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5550 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1286,(R Z6971 u94 94),Z1286,Z1286⟩,(R u49 Z2515 49),(R Z4114 u76 76)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5841 u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1471,(R Z7375 u118 118),Z1471,Z1471⟩,(R u113 Z2956 113),Z4674⟩,⟨⟨(R u79 Z646 79),(R Z6288 u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1787,(R Z7767 u116 116),Z1787,Z1787⟩,(R u127 Z3259 127),(R Z4964 u76 76)⟩,⟨⟨Z961,Z6730,Z961,Z961⟩,(R u44 Z2191 44),Z3644,(R (R Z5172 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5670 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1318,(R Z7013 u116 116),Z1318,Z1318⟩,(R u49 Z2543 49),(R Z4276 u100 100)⟩,⟨⟨(R u1 Z415 1),Z5998,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1507,(R Z7578 u94 94),Z1507,Z1507⟩,(R u127 Z3049 127),(R Z4757 u96 96)⟩,⟨⟨Z706,Z6460,Z706,Z706⟩,Z1828,Z3395,(R (R Z5008 u76 76) u96 96)⟩,⟨⟨(R Z1048 u17 17),(R Z6782 u94 94),(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R u44 Z2260 44),Z3759,(R Z5342 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5401 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z6838 u94 94),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,Z2356,Z3868⟩,⟨⟨Z262,(R (R Z5759 u100 100) u102 102),Z262,Z262⟩,⟨Z1395,(R Z7142 u116 116),Z1395,Z1395⟩,(R u20 Z2656 20),Z4466⟩,⟨⟨Z502,Z6112,Z502,Z502⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7657 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3152 127),(R Z4866 u100 100)⟩,⟨⟨(R u79 Z747 79),Z6608,(R u79 Z747 79),(R u79 Z747 79)⟩,Z1941,Z3521,(R Z5045 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5511 u100 100),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1242,(R Z6883 u118 118),Z1242,Z1242⟩,(R u63 (R u15 Z2420 15) 63),Z4034⟩,⟨⟨(R u15 Z309 15),(R Z5788 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1414 20),Z7324,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u63 Z2826 63),(R (R (R Z4564 u42 42) u100 100) u106 106)⟩,⟨⟨(R u44 Z569 44),Z6246,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1733 u42 42),(R (R (R Z7730 u94 94) u116 116) u118 118),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z3209,(R Z4920 u76 76)⟩,⟨⟨(R u15 Z767 15),(R Z6712 u118 118),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2095,Z3613,(R (R Z5138 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5570 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1294,(R Z6979 u116 116),Z1294,Z1294⟩,(R u113 Z2526 113),Z4142⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5849 u42 42) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1493,Z7415,Z1493,Z1493⟩,(R Z2990 u42 42),Z4706⟩,⟨⟨(R u79 Z660 79),Z6312,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,(R Z7795 u116 116),Z1809,Z1809⟩,(R u63 Z3270 63),(R Z4975 u76 76)⟩,⟨⟨(R Z966 u84 84),Z6738,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2231,Z3680,(R (R Z5177 u42 42) u106 106)⟩⟩,⟨⟨⟨Z194,Z5707,Z194,Z194⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z7032 u118 118),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u49 Z2547 49),Z4290⟩,⟨⟨(R u65 Z440 65),(R Z6018 u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1511,Z7591,Z1511,Z1511⟩,(R u127 Z3062 127),Z4786⟩,⟨⟨Z715,(R Z6488 u118 118),Z715,Z715⟩,(R u44 Z1838 44),Z3418,(R (R Z5013 u76 76) u100 100)⟩,⟨⟨Z1070,(R Z6807 u94 94),Z1070,Z1070⟩,Z2295,Z3765,(R (R Z5363 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5447 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R Z6845 u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2363,Z3886⟩,⟨⟨Z272,(R Z5766 u100 100),Z272,Z272⟩,⟨Z1400,(R Z7168 u118 118),Z1400,Z1400⟩,(R u49 Z2706 49),Z4482⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6132,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1629,(R Z7688 u94 94),Z1629,Z1629⟩,(R u127 Z3163 127),Z4890⟩,⟨⟨(R u79 Z751 79),(R Z6622 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1977,Z3527,(R Z5079 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5525 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1259 u17 17),(R Z6929 u116 116),(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u127 (R u79 Z2446 79) 127),(R Z4060 u76 76)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z7340 u116 116),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u49 Z2932 49),Z4630⟩,⟨⟨(R u44 Z585 44),Z6256,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z7739 u118 118),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R (R (R Z3229 u94 94) u118 118) u128 128),(R (R Z4942 u76 76) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6719,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R Z2108 u42 42),Z3618,(R (R Z5148 u100 100) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5601 u42 42) u96 96) u106 106),Z141,Z141⟩,⟨(R u18 Z1299 18),Z6992,(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R u113 Z2531 113),(R (R Z4162 u42 42) u106 106)⟩,⟨⟨(R u104 Z394 104),Z5966,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1497 u94 94),(R Z7432 u118 118),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z3004,(R Z4735 u76 76)⟩,⟨⟨Z691,(R Z6344 u118 118),Z691,Z691⟩,⟨(R Z1814 u100 100),(R Z7816 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3318,(R Z4989 u76 76)⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z6764,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,(R Z2240 u108 108),Z3697,(R (R Z5320 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5715 u96 96) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1344,(R Z7096 u94 94),Z1344,Z1344⟩,(R u113 Z2575 113),Z4306⟩,⟨⟨(R u65 Z449 65),Z6032,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1515,(R Z7620 u116 116),Z1515,Z1515⟩,Z3086,(R (R Z4792 u42 42) u106 106)⟩,⟨⟨(R Z721 u94 94),(R (R Z6524 u94 94) u116 116),(R Z721 u94 94),(R Z721 u94 94)⟩,Z1897,Z3458,(R (R Z5017 u76 76) u100 100)⟩,⟨⟨Z1075,Z6814,Z1075,Z1075⟩,Z2326,Z3774,(R (R Z5373 u100 100) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16478 ok16478)

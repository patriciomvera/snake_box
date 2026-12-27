import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 7231925398996240449556) (lf 57349)) (node (lf 121508719730829) (lf 864770299735310352) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288176160) (lf 105559559241780) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 129757338239012) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188959098322862084) (lf 3375457) (lf 945857082320945188) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 963875879145439256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053962173196812426) (lf 8855365002464456196160) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991999184944) (lf 1004417078058942514) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 26939175854093) (lf 4496719896) (lf 8707773023381373927466) (lf 26939175854093)) (node (lf 62125695688721) (lf 119857237147676) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995624981) (lf 630578720997998600) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298289549712696230074) (lf 990906273606893648) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 14227767363) (lf 8117504239017405317170) (lf 3691192343)) (node (lf 12953526455) (lf 1080980470076670036) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 860280997248581652) (lf 68725987057693) (lf 68725987057693)) (node (lf 3285391) (lf 882782497342259212) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 3375425) (lf 7748515297854340235284) (lf 1335431)) (node (lf 1319063) (lf 8855401004873196158992) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 117654187327540) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 909832139229970470) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3309929) (lf 945870276460675108) (lf 5033271307)) (node (lf 101166412513416) (lf 1135023662652096536) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532684431) (lf 131955220676686) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023667) (lf 1004413780195098684) (lf 2023667) (lf 2023667))) (node (node (lf 88520417976457) (lf 89620667432988) (lf 990893079265738800) (lf 88520417976457)) (node (lf 133603213631667) (lf 9298239962830412316700) (lf 133603213631667) (lf 133603213631667)) (node (lf 990909030104334484) (lf 1004410478170505224) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980484317) (lf 1062972122370768988) (lf 16980484317) (lf 16980484317))) (node (node (lf 1677893641) (lf 702640708586242064) (lf 8707854095871248138296) (lf 1677893641)) (node (lf 138001394393259) (lf 954858784151732270) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 909808494965243924) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 945832893065068556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 91262686642212) (lf 2483200005)) (node (lf 2214830097) (lf 102265856147480) (lf 2214830097) (lf 2214830097)) (node (lf 14430101703) (lf 119858981978166) (lf 14430101703) (lf 14430101703)) (node (lf 1639371844329750628) (lf 1004423674591936554) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 15944059559941) (lf 3187075) (lf 1062940778772693030) (lf 15944059559941)) (node (lf 15772115115) (lf 1134999475544096796) (lf 15772115115) (lf 15772115115)) (node (lf 16174948497) (lf 138554572243056) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 990899682979577924) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 11678277678) (lf 107759119401008) (lf 10134659219)) (node (lf 33538661720085) (lf 116559507521588) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510256153) (lf 105012755988492) (lf 6510256153) (lf 6510256153)) (node (lf 2105583) (lf 8707529810309797806088) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 8855139796094808195088) (lf 8117513256112264724548) (lf 12550627475)) (node (lf 68723570860085) (lf 113261375242286) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 105014500835364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 81367081975828) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 103358119936036) (lf 2617434119)) (node (lf 352291) (lf 102258474123288) (lf 352291) (lf 352291)) (node (lf 13960249480) (lf 131953878499386) (lf 13960249480) (lf 13960249480)) (node (lf 16175194319) (lf 122609640030256) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973579) (lf 89619861766160) (lf 846770192460939306) (lf 1140973579)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 1135023662652194900) (lf 133605361361107) (lf 133605361361107)) (node (lf 17181884600) (lf 990900776048754758) (lf 17181884600) (lf 17181884600))) (node (node (lf 46732801187861) (lf 12483584058) (lf 1062964968028782640) (lf 46732801187861)) (node (lf 101717107957911) (lf 963875884648546368) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 909804096918732812) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 7305712368694143107080) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736230924) (lf 7895990169053459496976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 864791188308672564) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 122608834625572) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 7231889370199221420052) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548869) (lf 3408183) (lf 828743702276407316) (lf 548869)) (node (lf 8117414157133615939724) (lf 117657408552976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231151800) (lf 14362001460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 122606686961702) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 92918464454791) (lf 3490145) (lf 909830483788398628) (lf 92918464454791)) (node (lf 100616656707719) (lf 13825064984) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465358) (lf 9298113881832055013440) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347153) (lf 105015306682418) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 44533509398541) (lf 286744) (lf 882803388063301680) (lf 44533509398541)) (node (lf 1369155862660497424) (lf 927827291588378652) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5704818709) (lf 1004384089891045384) (lf 5704818709) (lf 5704818709)) (node (lf 14020102025499227553884) (lf 990907379560972370) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 1597536) (lf 7674692312553558081592) (lf 12282159251)) (node (lf 1531963) (lf 1080981569588297814) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 122605479002132) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3350935) (lf 990868890009763852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3506497) (lf 7453376399873705295892) (lf 1597579)) (node (lf 1269911) (lf 1080943082923098128) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 1080983764853276724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 1004418176765280294) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3244397) (lf 990907372917112868) (lf 9597722763)) (node (lf 12349415560) (lf 1080983764853276696) (lf 12349415560) (lf 12349415560)) (node (lf 8781650092566125265038) (lf 14227865684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 105015977771068) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 11275624500) (lf 891816085010481200) (lf 720655664502898824)) (node (lf 1089973376620322978) (lf 864786797241565230) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5839052823) (lf 1004413776705437704) (lf 5839052823) (lf 5839052823)) (node (lf 9445872513899808129212) (lf 630578717843881992) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 864770297587499024) (lf 8707746011679214305340) (lf 1269787)) (node (lf 138001260109979) (lf 1135002771930906670) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 945860935041040404) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 7231925394598193938444) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 945847186716147748) (lf 10000343173)) (node (lf 4362346521) (lf 116559507521560) (lf 4362346521) (lf 4362346521)) (node (lf 14430036103) (lf 8855364996966898057270) (lf 14430036103) (lf 14430036103)) (node (lf 16175177963) (lf 103360468844592) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206980094371930122) (lf 3416479) (lf 7231952430489609371686) (lf 1206980094371930122)) (node (lf 129205167022219) (lf 8855220867485170778140) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026200147) (lf 8043744299713359953998) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986667575) (lf 107764958167108) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 119857706909748) (lf 990900775847247920) (lf 12013723795)) (node (lf 31339772796951) (lf 138549740404788) (lf 31339772796951) (lf 31339772796951)) (node (lf 189122443132952) (lf 1004393985764278284) (lf 189122443132952) (lf 189122443132952)) (node (lf 2056431) (lf 882780298319003656) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 837761899331797008) (lf 7674755370644922777670) (lf 14698373275)) (node (lf 68723839311901) (lf 11677728814) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 12818186276) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 936830091722522644) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 114354578391076) (lf 10134560903)) (node (lf 1466531) (lf 117653515960344) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 8855401027962940342330) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 129749620613168) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 10939924496) (lf 936842186350526506) (lf 5301985295)) (node (lf 61026049810471) (lf 837755299040804892) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 1080981565830070358) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332443) (lf 1062958370959122502) (lf 8255332443) (lf 8255332443))) (node (node (lf 83418980840616371454885892) (lf 12885426211) (lf 6936804531906789441586) (lf 83418980840616371454885892)) (node (lf 7010591510958326464662) (lf 13825802318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 990896930777956364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105597) (lf 7674674271766769500168) (lf 2105597) (lf 2105597))) (node (node (lf 103914386186381) (lf 9664102416) (lf 103914386186381) (lf 103914386186381)) (node (lf 532543) (lf 1080963973643681844) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 114355585286180) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 8707628896098669903892) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 7453331363877431509012) (lf 77978150488493595035746308)) (node (lf 270351) (lf 138548129792016) (lf 270351) (lf 270351)) (node (lf 565315) (lf 16912449588) (lf 565315) (lf 565315)) (node (lf 197919140266084) (lf 1004403883113906214) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9731907717) (lf 3195235) (lf 1062952873400696868) (lf 9731907717)) (node (lf 127005875364007) (lf 786456) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967755) (lf 981890278326222912) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837136) (lf 882806688410271800) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 82209907356971112272592904) (lf 92369916755996) (lf 945853783786012720) (lf 82209907356971112272592904)) (node (lf 32439150206995) (lf 954848889352650780) (lf 32439150206995) (lf 32439150206995)) (node (lf 121510330785941) (lf 860278797419986952) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020088513050138345532) (lf 115455701016658) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14429905047) (lf 113260637192270) (lf 7453376419664914595896) (lf 14429905047)) (node (lf 32439015923739) (lf 131952670539872) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053717661) (lf 860290892853379092) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260681) (lf 7231871351402665394188) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8117504222524730900500) (lf 1089541)) (node (lf 1237135) (lf 85765396856856) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 1135039055815114804) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250155) (lf 1062954526560845862) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3375473) (lf 828753594659766310) (lf 11476787339)) (node (lf 10994520702000933650442) (lf 783718704608559132) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750412305) (lf 14362083414) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072819) (lf 1004411581708681284) (lf 2072819) (lf 2072819))) (node (node (lf 936836693155233928) (lf 105564391891008) (lf 990895278289027120) (lf 936836693155233928)) (node (lf 33538930286643) (lf 963865989043896366) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951430) (lf 1004418174752014344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056863) (lf 666607514057605128) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 1080943082922508304) (lf 936852083566051388) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 7084387489496965791790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 990873288258060308) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 7674728317161321299980) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 93461709930532) (lf 13221666949)) (node (lf 6510092321) (lf 131952670539800) (lf 6510092321) (lf 6510092321)) (node (lf 14027382981) (lf 105565599039546) (lf 14027382981) (lf 14027382981)) (node (lf 16980484325) (lf 107758515421232) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 3506559) (lf 8707745999584586399782) (lf 9731940491)) (node (lf 15906201741) (lf 864776894657495068) (lf 15906201741) (lf 15906201741)) (node (lf 102158438020456222141603906) (lf 1135020364117311566) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023607) (lf 1062957271447494724) (lf 2023607) (lf 2023607))) (node (node (lf 14161436819) (lf 837769597188259894) (lf 990902974870536240) (lf 14161436819)) (node (lf 30239992635415) (lf 1080963977402253366) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 1004400582834143244) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023615) (lf 765686706665242632) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477269) (lf 954855489643642896) (lf 8117513262709334491216) (lf 33537319477269)) (node (lf 12953559227) (lf 963865984212058158) (lf 12953559227) (lf 12953559227)) (node (lf 1892515) (lf 122607492284452) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 1062930883167944724) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 129749620228132) (lf 13355835527)) (node (lf 10773348927598900822020) (lf 12214255640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 1135009369001033786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 846774592856358962) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 981874338628845584) (lf 801734199140040746) (lf 13892722831)) (node (lf 131403384971431) (lf 7822284264148849655836) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 1135026961187078234) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599019) (lf 1004423676739420234) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848892909928580) (lf 927847087293972544) (lf 7231970451485188653106) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 1376352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 122604942589964) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105537) (lf 8117504215927661133832) (lf 2105537) (lf 2105537))) (node (node (lf 103914654638229) (lf 1080943082922737680) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581247) (lf 954865381221548084) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 122609640030244) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 882786895388868628) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 8707709960891962720276) (lf 1335429)) (node (lf 778267) (lf 8043735258429244735504) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 981901273039798324) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 882796792805621798) (lf 8255283307) (lf 8255283307))) (node (node (lf 1138699) (lf 3178857) (lf 990899676335603748) (lf 1138699)) (node (lf 8486285992611741450374) (lf 963883575726948376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967695) (lf 9298239982621621616704) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896979) (lf 882810542942093372) (lf 7986896979) (lf 7986896979))) (node (node (lf 82209907429036952849055752) (lf 864780749122306076) (lf 846777889042399280) (lf 82209907429036952849055752)) (node (lf 92487031301390908245950482) (lf 981870487116922908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832804037) (lf 1004400582565707784) (lf 14832804037) (lf 14832804037)) (node (lf 16980598973) (lf 120959097700444) (lf 16980598973) (lf 16980598973))) (node (node (lf 31337759301641) (lf 119857706958938) (lf 8117504242315940200504) (lf 31337759301641)) (node (lf 94905178124558541550665754) (lf 837765192095268910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 1004410478975811604) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195149) (lf 846753699786522636) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 8707809040083765051412) (lf 4630585349)) (node (lf 1826959) (lf 10469212184) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 8855301946572114755638) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930667) (lf 1004410480452206634) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 3506545) (lf 909818389160394790) (lf 13624500363)) (node (lf 12550791339) (lf 954855490448949276) (lf 12550791339) (lf 12550791339)) (node (lf 1513271052884099088) (lf 131956025983066) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2072789) (lf 936856487451033668) (lf 2072789) (lf 2072789))) (node (node (lf 3422724115) (lf 117659019796566) (lf 909834881834975280) (lf 3422724115)) (node (lf 33538661834773) (lf 100066832859188) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 122604674154504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 7305577260705321746440) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 85771570872336) (lf 909834883848290372) (lf 10537361555)) (node (lf 35738222026805) (lf 7822284274044454305838) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 122605479460884) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 8117504218126684389388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3490127) (lf 93465468026916) (lf 1543577607)) (node (lf 105563922071696) (lf 11677319192) (lf 105563922071696) (lf 105563922071696)) (node (lf 13960265924) (lf 9298023806540972556346) (lf 13960265924) (lf 13960265924)) (node (lf 7584210991) (lf 122609103093808) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 10939531331) (lf 7674755353052736733222) (lf 10537279629)) (node (lf 15839084684) (lf 981870486713958428) (lf 15839084684) (lf 15839084684)) (node (lf 102158438020456222074355730) (lf 8855401042256591503444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 936857580520210502) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 963870386754863158) (lf 990906273405468720) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 1135009371954053178) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 882782499154460684) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 882780298319101960) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 1134999474738790416) (lf 8707854110164899299410) (lf 51131384569869)) (node (lf 16980091067) (lf 1080959575597514798) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 107758515421220) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 7674593213570546450452) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 846777889042399268) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 1080966172666970136) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768011) (lf 119859653066816) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722499121) (lf 891817741525762098) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706439) (lf 89620666875928) (lf 882798992432857130) (lf 13892706439)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 107764958093380) (lf 6241820755) (lf 6241820755)) (node (lf 16846315707) (lf 1062972121162809418) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558702747780) (lf 1135012670153392192) (lf 882803390479368242) (lf 116558702747780)) (node (lf 35737953558553) (lf 1080977171541786702) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 122605478903828) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139))) (node (node (lf 121508719763613) (lf 7896044212248988041232) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581121) (lf 1135009369000722484) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 6980100132) (lf 7986798663) (lf 7986798663)) (node (lf 3244337) (lf 945837291111579668) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 8707664924895688933396) (lf 90117)) (node (lf 6936696433977169445004) (lf 9298023783451228373008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268019740704) (lf 1080969471201902644) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 860280998456541222) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188963496369373188) (lf 3408225) (lf 101162049536036) (lf 1188963496369373188)) (node (lf 100617059377319) (lf 105559559241752) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 7896161332227578953792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279995991998988336) (lf 945860937054306354) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175854089) (lf 100066497314840) (lf 8707800044979138199594) (lf 26939175854089)) (node (lf 62126769446929) (lf 10469769244) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 1004379691844468744) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 1004423677142073424) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 14362894422) (lf 936846586007912498) (lf 5838675991)) (node (lf 12416639145) (lf 1135023665605214292) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 1004396185324437524) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 909804095509135372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3408193) (lf 8117450179329202356244) (lf 1597575)) (node (lf 1319055) (lf 9298122862643030704144) (lf 1319055) (lf 1319055)) (node (lf 1459221260487139394) (lf 1080981565829988404) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040960235) (lf 1004413778718703654) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3342697) (lf 990906273405468708) (lf 2885804043)) (node (lf 12349415590) (lf 981902372551442456) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125297862) (lf 138552290541646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056435) (lf 1004418178241675324) (lf 2056435) (lf 2056435))) (node (node (lf 114908697043081) (lf 1134996726765027356) (lf 101162049536048) (lf 114908697043081)) (node (lf 133602945163411) (lf 95668786331694) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 891817738707189768) (lf 1761367) (lf 1761367)) (node (lf 16980484285) (lf 129749620686943) (lf 16980484285) (lf 16980484285))) (node (node (lf 3825410069) (lf 92368640606224) (lf 1062950674377801784) (lf 3825410069)) (node (lf 138001394393243) (lf 981880382318608430) (lf 138001394393243) (lf 138001394393243)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 3408145) (lf 990868890009862156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 828753594659684388) (lf 4630683653)) (node (lf 4362346525) (lf 105564391079960) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 12214599734) (lf 15503843527) (lf 15503843527)) (node (lf 1639378441600868458) (lf 105014769811498) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 6936777503711955402790) (lf 9887580933094851559428)) (node (lf 15771984011) (lf 783712100559470620) (lf 15771984011) (lf 15771984011)) (node (lf 131955422773392) (lf 7896161339924160348238) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896983) (lf 990899676537126980) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403094675) (lf 100066497314868) (lf 1062957271447273520) (lf 10403094675)) (node (lf 11363464596172608782356) (lf 117659019165748) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 189122443133012) (lf 76972189581324) (lf 189122443133012) (lf 189122443133012)) (node (lf 2105567) (lf 74770012209160) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 9297861653864642740240) (lf 990899677141106756) (lf 14698111123)) (node (lf 68723570860061) (lf 116559910174766) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 122606686879780) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 846758097832935444) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3293521) (lf 107756703318052) (lf 4765048839)) (node (lf 417827) (lf 105557411659800) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 120952655151152) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973575) (lf 819744752043212816) (lf 882798990016774186) (lf 1140973575)) (node (lf 26941189349415) (lf 100066027552796) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410819158163) (lf 9298239993616737894484) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056315) (lf 1004423676470984774) (lf 2056315) (lf 2056315))) (node (node (lf 83417800140907063963435012) (lf 927843788759089210) (lf 120953259130928) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 105564391342144) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 936825694683004940) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969249) (lf 7748434226463977652232) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 783705506442493968) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091037) (lf 12214255668) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 111057050353700) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 7453250299084138692628) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 8707691946493453205524) (lf 90119)) (node (lf 8117414155484147122316) (lf 119856431841296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 14630469684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621357445551800420) (lf 860285396503117862) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9731907719) (lf 3514795) (lf 936852081955274788) (lf 9731907719)) (node (lf 127005875314855) (lf 14227767320) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 963875879816708160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837136) (lf 97863514972210) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 44533509398537) (lf 1335320) (lf 891810587452260400) (lf 44533509398537)) (node (lf 1369155863667154960) (lf 8855364982673246896156) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 51132995510293) (lf 105012487553032) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020102025499227553852) (lf 990907373118521426) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14429642899) (lf 16107462768) (lf 8117414170323392626744) (lf 14429642899)) (node (lf 33539064487979) (lf 1135024765116842070) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766869) (lf 860285395295158292) (lf 139103053766869) (lf 139103053766869)) (node (lf 3457287) (lf 76972793561100) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1335443) (lf 3522881) (lf 8707754996888236507156) (lf 1335443)) (node (lf 1269903) (lf 1134986279256850448) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 1135026961187029044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 1004423674323501094) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3309933) (lf 1062964968028782628) (lf 10403029131)) (node (lf 1400875) (lf 131948912312344) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 131955623329876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 122608163815484) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674566190327676371080) (lf 11274838068) (lf 909830483788398640) (lf 7674566190327676371080)) (node (lf 1089971177395601554) (lf 11678318638) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 65426780905495) (lf 936823495659749384) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056891) (lf 6789032397843495747592) (lf 1056891) (lf 1056891))) (node (node (lf 1946378259) (lf 9663873040) (lf 7674737350748855124028) (lf 1946378259)) (node (lf 138001260044443) (lf 100067235512366) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827023) (lf 945837291984273428) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 7674674273965792755724) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 990883183660941348) (lf 13221568645)) (node (lf 6509830169) (lf 117659019165720) (lf 6509830169) (lf 6509830169)) (node (lf 15503777927) (lf 8855392018564662329398) (lf 15503777927) (lf 15503777927)) (node (lf 16980484331) (lf 122608163455024) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094170578948) (lf 3539325) (lf 7231970444888118886438) (lf 1206980094170578948)) (node (lf 8633913991695749628042) (lf 9297942725255005323292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 963883576398102606) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023667) (lf 107759119622212) (lf 2023667) (lf 2023667))) (node (node (lf 14161207443) (lf 10939531316) (lf 108858631045168) (lf 14161207443)) (node (lf 31339772698647) (lf 864791195288076342) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 860280996711710732) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 990866690986508296) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 864783497096069136) (lf 8707773038774536716358) (lf 1286173)) (node (lf 68723570810909) (lf 131953073193006) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 14965669924) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 945837291111481364) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 115454224236580) (lf 11208302727)) (node (lf 1315079680977813508) (lf 6442876952) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12175256455500754599946) (lf 9298122885732774887482) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 129757338239024) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 93465468076074) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 8855274910680699322396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361344659) (lf 1135024762163822678) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332411) (lf 1062972120894373958) (lf 8255332411) (lf 8255332411))) (node (node (lf 117108525670547) (lf 12886237248) (lf 7674674294856513683506) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 14228455508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 8117414143935113560072) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230797) (lf 954842291477315600) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 1135007169977434164) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 122609505796132) (lf 1941733) (lf 1941733)) (node (lf 3309867) (lf 801722100888240148) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 7674692292762348781588) (lf 1106053)) (node (lf 778273) (lf 7822347307946563190800) (lf 778273) (lf 778273)) (node (lf 581699) (lf 113256140750900) (lf 581699) (lf 581699)) (node (lf 197919610052710) (lf 860290894061338662) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 11342520453) (lf 3228003) (lf 909834881834975268) (lf 11342520453)) (node (lf 127005338427527) (lf 16107044888) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912858300559) (lf 8855419045659984740416) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 1004410481391730744) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 82209907429028706310520840) (lf 89620667072540) (lf 990889780730806320) (lf 82209907429028706310520840)) (node (lf 32439284424723) (lf 9298113862040845713436) (lf 32439284424723) (lf 32439284424723)) (node (lf 14295916741) (lf 1004393985495842824) (lf 14295916741) (lf 14295916741)) (node (lf 14020102025498287898684) (lf 122609640210514) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 963870385950048390) (lf 1080977171206242382) (lf 8707755016679445807160) (lf 963870385950048390)) (node (lf 67623924949035) (lf 138549740404832) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944788) (lf 1004406080929234964) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293449) (lf 7231889365801174908940) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3227973) (lf 936830093333495828) (lf 872488965)) (node (lf 1564823) (lf 819740897712504856) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 102266795671606) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 1062972118746890278) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3408241) (lf 846767993437683750) (lf 13624270987)) (node (lf 10994736881380318601250) (lf 92369446141980) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62127843434513) (lf 131955757547606) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990869) (lf 909834889686761540) (lf 1990869) (lf 1990869))) (node (node (lf 936836693155217544) (lf 1376291) (lf 103361072824368) (lf 936836693155217544)) (node (lf 31339638579237) (lf 95668786692142) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917328870719638) (lf 1004423672310235144) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007735) (lf 666607514862911496) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 756690508969115664) (lf 8707800054874742849596) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 102266258800686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1004423673115541524) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 8117450174931155845132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 882786900221427845) (lf 3359055) (lf 882798990016725028) (lf 882786900221427845)) (node (lf 10805813393) (lf 138549740404760) (lf 10805813393) (lf 10805813393)) (node (lf 13356277897) (lf 7822284280641524072506) (lf 13356277897) (lf 13356277897)) (node (lf 1135039063399416036) (lf 122608700391472) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537246859) (lf 3539327) (lf 7453376409769309945894) (lf 10537246859)) (node (lf 15906349197) (lf 10469408796) (lf 15906349197) (lf 15906349197)) (node (lf 102157552558725185994768402) (lf 9298239990318203011150) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 1062972120760156228) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 111057654333488) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 864793394311331898) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 860290892316508172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 801715503818473480) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 981877087407915024) (lf 990906274210873424) (lf 33537050976269)) (node (lf 106115557187741) (lf 8855401021365870575662) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 105015977410596) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 747678905225494548) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3342681) (lf 936846584397053988) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 1080963973643681816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 113262583201856) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 1004406082942500914) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 89619862126608) (lf 7453313361573549899818) (lf 11745222795)) (node (lf 855780147877691534) (lf 8043645193033766928412) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 9298239996915272777818) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599003) (lf 111063493050442) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558702747794) (lf 981890282822516800) (lf 7674692309255023198258) (lf 116558702747794)) (node (lf 1515577) (lf 16107503728) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1062926485121916940) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248952513) (lf 666609713080860684) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 1134986279256490000) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 963872580610506804) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 120959097602084) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 891794094777827348) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7305793440084505690132) (lf 1597573)) (node (lf 778255) (lf 954842292282884112) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 116554675683380) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1004410480183771174) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 3211625) (lf 107759119400996) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 1080977167783411736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717255) (lf 116562057658446) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 882808887433527356) (lf 7986896947) (lf 7986896947))) (node (node (lf 79724190736521) (lf 10940022812) (lf 882806686598234160) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 9298140883638609985564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330671253) (lf 1004406080123928584) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249050861) (lf 120953259155548) (lf 17249050861) (lf 17249050861))) (node (node (lf 1677910025) (lf 1135026963804553306) (lf 936849884542795832) (lf 1677910025)) (node (lf 94905178124558541550600218) (lf 864786790262145070) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297895580) (lf 891817739512496148) (lf 138553297895580) (lf 138553297895580)) (node (lf 3244301) (lf 882782497342357516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 990873288862040084) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 85768349646872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 9298023804341949300790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930661) (lf 1004411579963850794) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 936839987327270950) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 981877088213221404) (lf 11745452171) (lf 11745452171)) (node (lf 1513271053890756624) (lf 138553095848026) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1876181) (lf 936856481008582724) (lf 1876181) (lf 1876181))) (node (node (lf 5570207763) (lf 11275624544) (lf 936856480001851440) (lf 5570207763)) (node (lf 29140480991253) (lf 102265856147508) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272597) (lf 860268902083624972) (lf 6510272597) (lf 6510272597)) (node (lf 115457138689183988937637950) (lf 7453151213295266594824) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 7600761199080276983824) (lf 8117504248913009967172) (lf 10537361547)) (node (lf 35738222026781) (lf 7896071250339426730030) (lf 35738222026781) (lf 35738222026781)) (node (lf 843843) (lf 1062954525352886292) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 8707800028486463782924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 1062942977795899428) (lf 2617319431)) (node (lf 1335331) (lf 963865983540641816) (lf 1335331) (lf 1335331)) (node (lf 114362498449544) (lf 116560715481146) (lf 114362498449544) (lf 114362498449544)) (node (lf 7449731119) (lf 114354578513968) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 89619861536784) (lf 8707773021182350671910) (lf 10537246853)) (node (lf 129754989936780) (lf 85768349843484) (lf 129754989936780) (lf 129754989936780)) (node (lf 120410953392339) (lf 9298122900026426048596) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 1004417079401119814) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 100066497658934) (lf 114356189265968) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 12886278208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 1004410478438940684) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 936823494652854280) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 783705503489703952) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 1135002771931267118) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 122608700391460) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 8707610881700160389140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3178845) (lf 882806686598234148) (lf 1122313)) (node (lf 10846928735012479320070) (lf 1135009369000722456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173398212802) (lf 12885688384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 70926084153393) (lf 1004411580500721714) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 13892968591) (lf 11275624472) (lf 8707746001783609655338) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 113260167282716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 122608834625599) (lf 5704933445) (lf 5704933445)) (node (lf 16846250203) (lf 945870277333106768) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 13825761358) (lf 8707746006181656166450) (lf 1237015)) (node (lf 35737953542169) (lf 963886879764824148) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 860278798225293332) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 8117234002149041668108) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 105562780467216) (lf 103914386137229) (lf 103914386137229)) (node (lf 70922862534705) (lf 12885426228) (lf 70922862534705) (lf 70922862534705)) (node (lf 7986798631) (lf 14966128676) (lf 7986798631) (lf 7986798631)) (node (lf 3326257) (lf 990873288056373268) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 6936804515414115024916) (lf 155653)) (node (lf 8117288054694580748428) (lf 113259361976336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171361) (lf 13825065012) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 1004396186532397094) (lf 16577781927) (lf 16577781927))) (node (node (lf 1188963496839159814) (lf 3440993) (lf 1062950674377408548) (lf 1188963496839159814)) (node (lf 96218610196615) (lf 1080969471201902616) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 954868680561950784) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 1004418177570586674) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 26939175837705) (lf 105557411520536) (lf 828760191729549360) (lf 26939175837705)) (node (lf 1369129474381430800) (lf 131951865233436) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6241820741) (lf 860268901815189512) (lf 6241820741) (lf 6241820741)) (node (lf 68727732019293) (lf 114356189388880) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3691175955) (lf 14631067738) (lf 990889781536456754) (lf 3691175955)) (node (lf 12953526441) (lf 981902377785966678) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 105013292957716) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3318163) (lf 936825693676011532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3440961) (lf 882786897804951572) (lf 1204363)) (node (lf 1564833) (lf 981863890047156240) (lf 1564833) (lf 1564833)) (node (lf 1459212463387459588) (lf 1135024762163740724) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846266603) (lf 936853736994242598) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885902347) (lf 3178861) (lf 114356189265956) (lf 2885902347)) (node (lf 11342758024) (lf 1080981565829988376) (lf 11342758024) (lf 11342758024)) (node (lf 8191291231262545068174) (lf 117661971955796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990867) (lf 990896933999181884) (lf 1990867) (lf 1990867))) (node (node (lf 114909770817677) (lf 95668787241006) (lf 1062950674377408560) (lf 114909770817677)) (node (lf 133603213598867) (lf 819750800967778350) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839151175) (lf 891787499385962504) (lf 5839151175) (lf 5839151175)) (node (lf 16980353213) (lf 5460866824533992112136) (lf 16980353213) (lf 16980353213))) (node (node (lf 3825410057) (lf 783705503086870544) (lf 7305793462074738245692) (lf 3825410057)) (node (lf 102816351084699) (lf 95663954493486) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 936830092729516052) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 76972793659404) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 882796790993436708) (lf 4630814725)) (node (lf 6509830173) (lf 1376280) (lf 6509830173) (lf 6509830173)) (node (lf 13893165191) (lf 131953610063926) (lf 13893165191) (lf 13893165191)) (node (lf 1639378441399517284) (lf 105015306240048) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 7231925408891845099558) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 7084333436405832597532) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 954876377143345230) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 1004423676336767044) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 102265520603188) (lf 909835981346619440) (lf 12013707411)) (node (lf 1499191) (lf 11275075636) (lf 1499191) (lf 1499191)) (node (lf 1549291054145634328) (lf 122604942032908) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105535) (lf 828737101985251336) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 783718703803252752) (lf 8707854102468317904964) (lf 12550627467)) (node (lf 35738221977629) (lf 117659421818926) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 105014769303588) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 882786895388770324) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79187223900077411688054791) (lf 3162451) (lf 108856349163556) (lf 79187223900077411688054791)) (node (lf 1368227) (lf 426008) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 8855392020763685584954) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 122610311200816) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 891806189405732906) (lf 3154255887)) (node (lf 61026184060967) (lf 7084387479601361141788) (lf 61026184060967) (lf 61026184060967)) (node (lf 133605361377491) (lf 981902372954128470) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 108858631249990) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980732527781374738436) (lf 102265520914490) (lf 1062970465587003440) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 1080969474960392256) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 945832893937762316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 8707664918298619166728) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186389) (lf 8855220860888101011472) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135012671898730652) (lf 954863182198259764) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 122609103093796) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 7674611227969055965204) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 7231970434992514236436) (lf 155655)) (node (lf 8117414157133615890572) (lf 9664462864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 786484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621357445551800420) (lf 1004400584578973734) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11342520455) (lf 3539297) (lf 945859281344233508) (lf 11342520455)) (node (lf 127004935774343) (lf 14362001432) (lf 127004935774343) (lf 127004935774343)) (node (lf 100949364644899552838074382) (lf 8855401031261475225664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663541484) (lf 122607492726834) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44533509529617) (lf 548888) (lf 909824986230177840) (lf 44533509529617)) (node (lf 1466419) (lf 7896161312436369653788) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 74773166325768) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020102025499227422780) (lf 1004423677276291154) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159239) (lf 16912769148) (lf 7674728341350577111096) (lf 12282159239)) (node (lf 33539064422427) (lf 119858042503258) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733455517) (lf 801722103908155412) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178761) (lf 1062926485121433612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3547567) (lf 909808495569223700) (lf 1597587)) (node (lf 1564827) (lf 9298239956233342550032) (lf 1564827) (lf 1564827)) (node (lf 15369674949) (lf 131948912312372) (lf 15369674949) (lf 15369674949)) (node (lf 16040943787) (lf 105014501376038) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3342701) (lf 120953259130916) (lf 11476770955)) (node (lf 32438747488267) (lf 138546787385368) (lf 32438747488267) (lf 32438747488267)) (node (lf 1712209) (lf 138552693194836) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 891820491177246788) (lf 16846315699) (lf 16846315699))) (node (node (lf 936828446616682632) (lf 100066833752118) (lf 936852081955274800) (lf 936828446616682632)) (node (lf 1089973376418857106) (lf 927837192024866862) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 945860934235734024) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056887) (lf 7231754255613330292744) (lf 1056887) (lf 1056887))) (node (node (lf 1946378251) (lf 954842291477086224) (lf 8117459208518689669180) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 819750796135940142) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321745) (lf 1004418175557320724) (lf 6510321745) (lf 6510321745)) (node (lf 3277077) (lf 7674692288364302270476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 91266444738596) (lf 10000375941)) (node (lf 4362346513) (lf 119858042454040) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 8855401025763917086774) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 107756703440944) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206980094371930116) (lf 3359103) (lf 7674728331454972461094) (lf 1206980094371930116)) (node (lf 12684976269) (lf 819740897712701468) (lf 12684976269) (lf 12684976269)) (node (lf 50033618214931) (lf 8855401038958056620110) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023655) (lf 122608700686404) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 131952334995508) (lf 1062958370958917680) (lf 12013756563)) (node (lf 65424767508519) (lf 12215189558) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 105012756086796) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 74773770305544) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069837) (lf 11275468816) (lf 8117504250012521594950) (lf 51129237069837)) (node (lf 11658900736126696767540) (lf 138550143057966) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990887) (lf 105015306240036) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 990873288056274964) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3178841) (lf 120952453464100) (lf 13355786375)) (node (lf 1315106070263537698) (lf 131948911951896) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12175328513094792527882) (lf 981886979791339578) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 828760194346844210) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 954852740864573456) (lf 1062942977795948586) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 9297996768450533867548) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 9298239994716249522262) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255135803) (lf 1004417079669555274) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670533) (lf 12885450816) (lf 828760194950823986) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 14362673238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 105012756545548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 8117450172732132589576) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730843) (lf 963849490866274320) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 864793387331960884) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 115461539381284) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 828743699055116308) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8117414150532183326740) (lf 1138821)) (node (lf 221207) (lf 8855364976076177129488) (lf 221207) (lf 221207)) (node (lf 614467) (lf 1080977167783411764) (lf 614467) (lf 614467)) (node (lf 197919610052708) (lf 1004406082137194534) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 11342585993) (lf 3309923) (lf 936856480001851428) (lf 11342585993)) (node (lf 127005875298439) (lf 16912449560) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967751) (lf 1080969471202164800) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663525072) (lf 1004411580903374904) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 82209907429036952849072140) (lf 819744752848519196) (lf 97863514603568) (lf 82209907429036952849072140)) (node (lf 63225878470707) (lf 963856088607408156) (lf 63225878470707) (lf 63225878470707)) (node (lf 117112149942421) (lf 860285394489851912) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599021) (lf 1062964968028889170) (lf 16980599021) (lf 16980599021))) (node (node (lf 13745439023113) (lf 1135020366734786638) (lf 7674755362948341383224) (lf 13745439023113)) (node (lf 94902964506261946789871642) (lf 1135039058768003184) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510666338460) (lf 882810540257738772) (lf 121510666338460) (lf 121510666338460)) (node (lf 3326217) (lf 801717702841729036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 8707800032884510294036) (lf 1409359877)) (node (lf 1826967) (lf 837755296490422296) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 105565330604086) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 882810541734133802) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3457393) (lf 882796790993518630) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 864783497901375516) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192721) (lf 138552827412566) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980533461) (lf 909834883244310596) (lf 16980533461) (lf 16980533461))) (node (node (lf 1204243) (lf 1376419) (lf 1062952873400696880) (lf 1204243)) (node (lf 31339638579221) (lf 1080959579355742254) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 105012488110088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 6936642379230459625480) (lf 1007727) (lf 1007727))) (node (node (lf 6107127827) (lf 702640710196887568) (lf 990895279094595644) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 8855274920576303972398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 105013293416468) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 882782499758440460) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3408207) (lf 936842186350477348) (lf 1105927)) (node (lf 12953329821) (lf 95661001654296) (lf 12953329821) (lf 12953329821)) (node (lf 14027382921) (lf 864793389479493690) (lf 14027382921) (lf 14027382921)) (node (lf 1957999) (lf 108858027065392) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 11275624515) (lf 7674737338654227218470) (lf 86321394720901)) (node (lf 12617859212) (lf 954848888547082268) (lf 12617859212) (lf 12617859212)) (node (lf 102158438002440724053245970) (lf 8043744303011894837332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 909835982755938374) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 12215148598) (lf 1062960569982206000) (lf 1220629)) (node (lf 65424633159703) (lf 12483625018) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 1004406080392364044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 828737101985349640) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 92368641196048) (lf 8707854109065387671632) (lf 51129237020685)) (node (lf 139101174472891) (lf 9298122879135705120814) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 122608163455012) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 7231871355800711905300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 97863514603556) (lf 13355901063)) (node (lf 1368103) (lf 864793387331960856) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 116561118134336) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722695761) (lf 882810542271004722) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 7453367404769078444074) (lf 13892706443)) (node (lf 1071961176664260774) (lf 864776896805077020) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 1135039055815114848) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 111057654505546) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558232961156) (lf 105564055797824) (lf 8117414167024857743410) (lf 116558232961156)) (node (lf 35737953558581) (lf 16912810108) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 105013292859412) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 666609713886167052) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 100065222246416) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 102261024309300) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 122610311200804) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 909808493555744788) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 7453367392674450538516) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 8855391997673941401616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 1080980466318344244) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 891817740720455718) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3228009) (lf 1062957271447273508) (lf 1812045835)) (node (lf 8486322024707295297670) (lf 116554675683352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 117661569302606) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 1004410481660166204) (lf 8255332403) (lf 8255332403))) (node (node (lf 114908697059469) (lf 927831143905607708) (lf 891813885987192880) (lf 114908697059469)) (node (lf 92487031319406406267060242) (lf 1080949679992864796) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14832803989) (lf 882810539452432392) (lf 14832803989) (lf 14832803989)) (node (lf 17249050845) (lf 122610311299164) (lf 17249050845) (lf 17249050845))) (node (node (lf 18143619751945) (lf 131952334995552) (lf 8707800052675719594040) (lf 18143619751945)) (node (lf 103916399648939) (lf 11677368366) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 891794096455729172) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 891789696731316236) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 8707854076080038838292) (lf 2483134469)) (node (lf 1318945) (lf 95668786282520) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 116560447045686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 1004413778987139114) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3252619) (lf 990883183661023270) (lf 1155085)) (node (lf 15772016811) (lf 92369446502428) (lf 15772016811) (lf 15772016811)) (node (lf 16174948559) (lf 16107044960) (lf 16174948559) (lf 16174948559)) (node (lf 16980418773) (lf 945863680263340100) (lf 16980418773) (lf 16980418773))) (node (node (lf 5570256915) (lf 131952670957680) (lf 945863679390810160) (lf 5570256915)) (node (lf 33538930286629) (lf 105564391079988) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167513) (lf 666609717040283660) (lf 5839167513) (lf 5839167513)) (node (lf 2105595) (lf 7748299118475156291592) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 7822122127965194256400) (lf 936856481612562500) (lf 12550643867)) (node (lf 68723839311931) (lf 864786792409727022) (lf 68723839311931) (lf 68723839311931)) (node (lf 843811) (lf 1062930883168428052) (lf 843811) (lf 843811)) (node (lf 3440925) (lf 747678904554389524) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 97859890708516) (lf 4764803079)) (node (lf 303139) (lf 1080959575597105176) (lf 303139) (lf 303139)) (node (lf 13289160840) (lf 117660227125306) (lf 13289160840) (lf 13289160840)) (node (lf 16175194347) (lf 114362027737136) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 734172510832263184) (lf 8707800042780114944038) (lf 702640716170477700)) (node (lf 129754989936780) (lf 1080949679992504348) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605092925651) (lf 981901273442500692) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023609) (lf 945864779774967878) (lf 2023609) (lf 2023609))) (node (node (lf 46732801155093) (lf 1080963977066709046) (lf 1062963868517138480) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 927847087629516864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 891789698409218060) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 990866690986606600) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 95667175669776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 9298239972726016966702) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 108864469516324) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 765693303735009300) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3342685) (lf 891813885987192868) (lf 13745036271623)) (node (lf 10847144912193109418018) (lf 12885426200) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 981897982089117834) (lf 131954281152576) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129454063665) (lf 1004413779524010034) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842263877932630150) (lf 3489947672) (lf 7453376411968333201450) (lf 7600842263877932630150)) (node (lf 35737416622097) (lf 116558702215196) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704933397) (lf 12818645087) (lf 5704933397) (lf 5704933397)) (node (lf 16846250171) (lf 1004418179583852624) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 14227767331) (lf 8707755013380910923826) (lf 1677910035)) (node (lf 1405154423445291032) (lf 981901278274338900) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 68725987057749) (lf 747678908379611156) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227907) (lf 747674506507878412) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 7822284257551779889168) (lf 121506572181645) (lf 121506572181645)) (node (lf 96716463925156082222497824) (lf 954868679756480564) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6912794663) (lf 129755190755364) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 81370840170516) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 8117396136133673811988) (lf 286725)) (node (lf 8117414157133615939732) (lf 116557896908816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 14227767348) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 105014500917286) (lf 15503777959) (lf 15503777959))) (node (node (lf 1188963496839159812) (lf 3473761) (lf 891816085010481188) (lf 1188963496839159812)) (node (lf 127005338443943) (lf 1135012667535654936) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 8855392024062220468288) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192107217) (lf 1004423675128807474) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361882121) (lf 105557613084696) (lf 846774590507466800) (lf 44531361882121)) (node (lf 1369155863667154990) (lf 138548935098396) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6241820693) (lf 666607518017028104) (lf 6241820693) (lf 6241820693)) (node (lf 68726792364093) (lf 122609505992784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 1335392) (lf 7231970454783723536440) (lf 5838921751)) (node (lf 105565532897448) (lf 117659019247702) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839492374438441861148) (lf 81370236190740) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3326211) (lf 945832893064970252) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3473729) (lf 8707745989688981749780) (lf 1335435)) (node (lf 1826977) (lf 9298140877041540218896) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 119853210615860) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 1004417077253636134) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3195245) (lf 1062963868517138468) (lf 5033517067)) (node (lf 101166412513416) (lf 1135024762163740696) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125297806) (lf 119860995244116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990835) (lf 1004423675799896124) (lf 1990835) (lf 1990835))) (node (node (lf 114909770817673) (lf 11274715171) (lf 882808885621522480) (lf 114909770817673)) (node (lf 837769598262853778) (lf 837765199477293102) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7986667591) (lf 1004411577682149384) (lf 7986667591) (lf 7986667591)) (node (lf 139104127525053) (lf 630578717038575624) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84626873552489231146975240) (lf 79168327057424) (lf 8117450201319434911804) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 1080959575597154350) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 1004417076045676564) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 1062926485121531916) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 936839987327189028) (lf 9463472261)) (node (lf 2214797329) (lf 113260972589080) (lf 2214797329) (lf 2214797329)) (node (lf 15503909063) (lf 138550679928886) (lf 15503909063) (lf 15503909063)) (node (lf 1639378441600868452) (lf 105015708942384) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1206973497100812292) (lf 3391869) (lf 7674647266661679644710) (lf 1206973497100812292)) (node (lf 129204361715851) (lf 95667980976156) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 8855392031758801862734) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 107759119401023) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 105564055535668) (lf 936857579513495600) (lf 14161191059)) (node (lf 31339772796967) (lf 131952670539828) (lf 31339772796967) (lf 31339772796967)) (node (lf 189121772027928) (lf 860278797688422412) (lf 189121772027928) (lf 189121772027928)) (node (lf 2056439) (lf 846751500763168776) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 92368640835600) (lf 1062957271447568452) (lf 14698111115)) (node (lf 68723839311925) (lf 119858445107246) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 4228251684) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 909808493555646484) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 111055640854564) (lf 9597689991)) (node (lf 1400995) (lf 116553870114840) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 9298113878533520130106) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 12818645040) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 909820588183650346) (lf 5301739535)) (node (lf 25841409253391) (lf 102265050841116) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953375891) (lf 8855419057754612645974) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 122608834904134) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840614172431630340) (lf 1080966176089964602) (lf 129749620686896) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 1135012670488936512) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1004418175020449804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 7231952413996934955016) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572230805) (lf 864770297587728400) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 100062001020980) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 114362027737124) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 765693307493105684) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 7305757411287486660628) (lf 155659)) (node (lf 270363) (lf 131951059927056) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 16107044916) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621357445551800420) (lf 860288695038050342) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 92918464454789) (lf 3162467) (lf 990895278289027108) (lf 92918464454789)) (node (lf 100617059360903) (lf 14630469656) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300615) (lf 9298122889031309770816) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507124990160) (lf 846777891391242296) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 82208726765350394861289480) (lf 1597464) (lf 936846584397054000) (lf 82208726765350394861289480)) (node (lf 32439284441139) (lf 8043735265026314502172) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832804051) (lf 122604673597448) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792889672121417788) (lf 115461539561554) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 981897979403911246) (lf 882806689014251576) (lf 14429642887)) (node (lf 67624059232299) (lf 1080983768611553370) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053766813) (lf 828743701672427540) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211529) (lf 747674507178983436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8707773011286746021908) (lf 7158066364012550996100)) (node (lf 1826971) (lf 92369445945368) (lf 1826971) (lf 1826971)) (node (lf 14295801989) (lf 138546787385396) (lf 14295801989) (lf 14295801989)) (node (lf 16846250187) (lf 91266445205542) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3285391) (lf 129749620686884) (lf 13624254603)) (node (lf 58827831894059) (lf 1135039055815114776) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192783) (lf 119861129461846) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 891820484734795844) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233932) (lf 102265857007674) (lf 945859281344233520) (lf 936836693155233932)) (node (lf 8929061901273685835922) (lf 954858789789138990) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 945830694914506760) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 8117197971152999383048) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 79171279847440) (lf 8117504244514963456060) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 8855256906177794457646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 990896931314827284) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293461) (lf 7453367388276404027404) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 1062940778772611108) (lf 13221601413)) (node (lf 6509830161) (lf 11275075608) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 1080963973644025910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 107764957872176) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321394720907) (lf 3383707) (lf 882796793409601574) (lf 86321394720907)) (node (lf 15906349227) (lf 837755296490618908) (lf 15906349227) (lf 15906349227)) (node (lf 63227757748243) (lf 981897974907617358) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023639) (lf 1062957277017636932) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 138549404860468) (lf 936859778536783920) (lf 14161240211)) (node (lf 65424767508503) (lf 954863187835650102) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626206978123) (lf 860285394758287372) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023647) (lf 1062924286098178056) (lf 2023647) (lf 2023647))) (node (node (lf 18143888187405) (lf 927833891879370768) (lf 8707800060372300988486) (lf 18143888187405)) (node (lf 11658900734477227950108) (lf 8855392014166615818286) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892547) (lf 97862910623780) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 81370840072212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 6979715108) (lf 11208351879)) (node (lf 1315106069256880132) (lf 138546787024920) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328519691862294538) (lf 1080966172667281466) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 860290894866645042) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 963859940119330832) (lf 6936777505910978658346) (lf 11745239183)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 1080983764853325914) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 13087801408) (lf 8707691962986127622194) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 14631108698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 76972794044428) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 8707745983091911983112) (lf 2105585) (lf 2105585))) (node (node (lf 88521223348365) (lf 79171280076816) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 12482723892) (lf 516143) (lf 516143)) (node (lf 1876165) (lf 115455096930340) (lf 1876165) (lf 1876165)) (node (lf 3359023) (lf 846758097833033748) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 846758100785922068) (lf 1204357)) (node (lf 221199) (lf 9298086833846011674640) (lf 221199) (lf 221199)) (node (lf 680003) (lf 963886874261880884) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 882810541465698342) (lf 1925227) (lf 1925227))) (node (node (lf 756683911430455428) (lf 3342691) (lf 945863679390810148) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 954876376337989656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858267791) (lf 1135012667535917120) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 101162049855544) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849072136) (lf 837759151358033948) (lf 1062947375842476080) (lf 82209907429036952849072136)) (node (lf 92484965266054652776169490) (lf 8855401011470265925660) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14295916693) (lf 801715506838388744) (lf 14295916693) (lf 14295916693)) (node (lf 16980599005) (lf 1062972121699680338) (lf 16980599005) (lf 16980599005))) (node (node (lf 1677910037) (lf 116559172075604) (lf 8707773031077955321912) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 819750793317351470) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135028616763703452) (lf 882786897200971796) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178765) (lf 828739301008605196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 8117513229723985657876) (lf 2483101701)) (node (lf 1564815) (lf 864776894657298456) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 864791190456238134) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 882798991828877354) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3482023) (lf 891803990382477350) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 11275567132) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1513271053890756686) (lf 14630518874) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2072805) (lf 1004413780731969604) (lf 2072805) (lf 2072805))) (node (node (lf 1543675923) (lf 1376323) (lf 891820483057057840) (lf 1543675923)) (node (lf 33538661834789) (lf 1135002774884286510) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553853078) (lf 74773770788872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007711) (lf 7231790284410349322248) (lf 1007711) (lf 1007711))) (node (node (lf 6107389979) (lf 7084252365015470014480) (lf 1062952873401057340) (lf 6107389979)) (node (lf 1548349) (lf 105564793733166) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 81370840555540) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 8707745985290935238668) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 990885382684229668) (lf 1006706695)) (node (lf 12953329809) (lf 864786790262095896) (lf 12953329809) (lf 12953329809)) (node (lf 14027366537) (lf 8855301948771138011194) (lf 14027366537) (lf 14027366537)) (node (lf 7584211023) (lf 122608834625584) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940485) (lf 113260637044803) (lf 8707755006783841157158) (lf 9731940485)) (node (lf 15839232170) (lf 963856087936040988) (lf 15839232170) (lf 15839232170)) (node (lf 102158438020455122562727954) (lf 963886874932985940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 1004413780866187334) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 927841589735833654) (lf 945870276460675120) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 102265856458810) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 882810539720867852) (lf 121510733439179) (lf 121510733439179)) (node (lf 1827007) (lf 846751500763267080) (lf 1827007) (lf 1827007))) (node (node (lf 51131384569877) (lf 1080956279210246160) (lf 990907373722501202) (lf 51131384569877)) (node (lf 12685107357) (lf 981880382721572910) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 107764957872164) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 7453232284685629177876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 1062947375842476068) (lf 13356032135)) (node (lf 30239724199943) (lf 12482723864) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509461643) (lf 117660629778496) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722695729) (lf 1004410480989077554) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222791) (lf 1134996725959720976) (lf 7674728333653995716650) (lf 11745222791)) (node (lf 1071961176664260750) (lf 8855301932278463594524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 122606687084582) (lf 1744981) (lf 1744981)) (node (lf 16846315739) (lf 1062960569982378058) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848892909928580) (lf 1080969474624847936) (lf 7674728338052042227762) (lf 954848892909928580)) (node (lf 31339772813337) (lf 113260972736590) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605909) (lf 81370236092436) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 102264245534736) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 1080966172666970164) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 12818645028) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 936830091722620948) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 7674728321559367811092) (lf 1204359)) (node (lf 1319067) (lf 9298113855443775946768) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 1135023662652096564) (lf 1728707) (lf 1728707)) (node (lf 7449960491) (lf 1004411579695415334) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 3260777) (lf 111057654333476) (lf 2885787659)) (node (lf 101716168335497) (lf 1080980466318344216) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717199) (lf 13825212494) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 1004411581171810364) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697059465) (lf 981874339434151964) (lf 936849882931986480) (lf 114908697059465)) (node (lf 102816619585683) (lf 1134992876326617116) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295802005) (lf 882780300131205128) (lf 14295802005) (lf 14295802005)) (node (lf 17249050813) (lf 1062970465587028060) (lf 17249050813) (lf 17249050813))) (node (node (lf 31337759285257) (lf 138549404860512) (lf 990893080071340088) (lf 31337759285257)) (node (lf 138001394393267) (lf 927837185984856110) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 936825693676109836) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 1062930883168501780) (lf 4630618117)) (node (lf 2214830105) (lf 11274715160) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 117659958689846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 1004418177033715754) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3449251) (lf 91266444820518) (lf 15944059559947)) (node (lf 12550758539) (lf 1080956280015552540) (lf 12550758539) (lf 12550758539)) (node (lf 14027448465) (lf 16912449632) (lf 14027448465) (lf 14027448465)) (node (lf 138554707312852) (lf 1004418178778546244) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 5570453523) (lf 138549740724348) (lf 990899676335603760) (lf 5570453523)) (node (lf 31339638464533) (lf 1376308) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272537) (lf 1004384090159480844) (lf 6510272537) (lf 6510272537)) (node (lf 2105591) (lf 8117233999950018412552) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 702640713149677584) (lf 8707800059272789360708) (lf 14698127515)) (node (lf 33539064504349) (lf 9298023799943902789678) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 1062972117538930708) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 765693303332306964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 101158828245028) (lf 2617368583)) (node (lf 319523) (lf 1135002771930857496) (lf 319523) (lf 319523)) (node (lf 13960265864) (lf 12483035194) (lf 13960265864) (lf 13960265864)) (node (lf 16175194343) (lf 114355585286192) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 92369916657680) (lf 828755793683021866) (lf 1171471)) (node (lf 15839232140) (lf 1134992876326256668) (lf 15839232140) (lf 15839232140)) (node (lf 118211795902611) (lf 1080980466318442580) (lf 118211795902611) (lf 118211795902611)) (node (lf 2105529) (lf 1004418178912763974) (lf 2105529) (lf 2105529))) (node (node (lf 29139004465157) (lf 864793393975787578) (lf 990907372917112880) (lf 29139004465157)) (node (lf 101717107957927) (lf 954868685393788992) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 1004411577950584844) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067553) (lf 1062924286098276360) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280076) (lf 7822203192758487072784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980123837) (lf 837769590141796404) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 108858027065380) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 6936741465019331723284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 936849882931986468) (lf 13745036271621)) (node (lf 10847144907794593103878) (lf 954868679756480536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053955576127045770) (lf 138551351017536) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991999184976) (lf 936846585403932722) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1187857) (lf 10939170840) (lf 7674755355251759988778) (lf 1187857)) (node (lf 62126769446959) (lf 117658213859356) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995625029) (lf 860264503768612872) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846119099) (lf 990906280049344592) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 14228414548) (lf 909824988243640370) (lf 1677910023)) (node (lf 106115288719529) (lf 116559507619924) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555767837) (lf 1004393986301149204) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260675) (lf 76969035464716) (lf 3260675) (lf 3260675))) (node (node (lf 121508719730837) (lf 7896071233846752313360) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 963875879145439284) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 129749620613156) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 1062930883168043028) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p34607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed217bc2970536180417b5319828e05da3e2c7c504394c5e0218428901722fc40553158cc61a32989c2b907594c460de8202a61f17b4218530d80d601dc22e530b80ee181c22740f781ee03cc0174429882210a2984cffb2262074c7d151e9838a47a2278c41f09e14c1e0e380eb04754c16122888d03ba1f0641687c0a6071bd41d753018cbe19742ed52ff837200ba649cc87191a131c64952fd80d64bee0248096a5f31044021816723ea10a2278c6af09e14bde0dd80d3040513c60a884f0a5eb107431985da87630fcc1d852f38c3a027c2e082b5112e1fb640f87eca5e3051c27952efa5ca4ba2976c01f012d4bae27c8505212d4ba6035829aa5cf169c2d484eca5cb18143008758a5c70ae41d7431984c60c62970c41f028e13c296fc6f5076149ce3b59272a5bb107c27852db8bea01743088083243f22843c9c87f0f251fbe90f87eea5b3039417647898bf61a6c1a985c105021e2444b43b387e60eca96bc3f30dea0eca96ac25301b204ba17cc3f705f14b4e1f88255080d4b462f086108563098404f82b0a59f0bd4966c66b0cce176a2a3c5250a8d10962088424a597098404f82b6a593118422e8495089d4b1e2f084289e573cac7aa81071f2d3cae084810b1e554b167f681a11ea94b0e3a392c18e7a1b8295fccb9198215cc65e52bd8eba1c3295dc3f30d461a9c1da52b9807e10aa95bc3f30d461a9c1d752b584c2029c15b442b8bca10aa41bc87f106d4ace91d81668f5f21fc3d751f590721ec640f87b09127172c2e687008fd3181c8fa47df82c207723d2c76d0e51061625a824f0ec6167c32c83ef01ca0e244408887119e22dc3e187ef119a1e9445a92b105da045408b86830d0a0aac2fb805b013e00cc30e85df056e1fac3f4887f117a1e0c44987df0022170414081850d8a087439d81a90dc60eca958c65907de0c0407282ea9167231c46488b2a55f03bc09743e187c24ab63b6840ca5571d841ff52a98b3e1d8c25a85aea54f095c20651e581b2034c8f2806f005d4a9620885e5084d4a8e90b87cea5434a143b48758a53f106c2d585a9089d1ff605382b4826723043fe412d8266088c096529d83423fc294dc5db0d62194a94cc15109e90d6e1f6835aa52f1e3c41852958a764a4e29f8a8aa4ef0fa493b52918072109a947c41b00e203ec227528d86be47d2550c53b0a7e2a82191c02f23f20c8c1b6528b815e11f2502c4b5095e2812944c821250f233c3f747bb91921eea942c6f10dde176a14cc26505314a0e057847ea3eb09948fa440f87e21dc41c0840ea5030fc4207527f8de6163c394455583621552913c5ab01f6489a93ec0af0901129e20d82f9094e01dc22744e18dee13842b4527b8b3e094493b85af24f320a4444c88b111149de1288402a4eb1bb40db8398a4e719743ac52718b4e0fcc37f8758a4df1abc0a8832aa4db095c094526b8a9a32ba106c6a10d9a176a105c20b043e0832929c5c124a61912138c5e304e149a62fe80630879173e05a85d10b9e172c16581c1005d499e8b592658102498e3e8878f91861e3a930c04d02dd497e09180dca4bb013492dc1fb02dd496637a8758a4af22a43e952558eee20ba929c8a51182223a928c61b0c81493e30e8640a49b109c3229249906622a645e88a88fcb49243f2524b8db606441b64847908e4926460882ea48f211c46087ce84df00fc13085e904dd49160fe8170a4871ab437f832ca4831b6c0c88534a47f045c46388c90f4548f60b4923b8faa1eb645787aca473032c91bc84711821e5a91ac1d5019948ce111822105f21d341b7522f8cc60be20bcc6f30ad105ce0bc801702e5191e20e922e8c87191c2d986428d2b48640b7468f8d1e1d0434a52318c361912917c633017211fa916c6fd075d48ae2ed866f0d461d62914c5b70c1d48660a181410475484601b80350062040c908884f1f811f6e90c87daa44f19b4253522587ee0bda911c5ab0cda12aa8f2c1e303de034c11d814104ca037401781e303de47928f7c26923dd1f8e2d584a68f131e243f1484390fe210a910c73b0d0a233490fc8cf116120ee46088468eef1ddc41d521d800e00042fb827ea43720ec90cc8c11131213e20c884ea42f23043f25215907a2122907c61d241d21ae00380030c3a0ad23c0c78110d5484e00480010bea10ea44dc6110ef71dec44d483d8ef620f2872d0e908a24392434c4511f391ffe42588bd10d11f763ee88c30ffd484601c803720c5483e4528644a41b1e143f5520b908e2304452520991861f72427c5ef0a3e10c2179c3f705e51e163c2884ea40f1f7446187e6a40b23043ed48118fb623044085203917a1fa2900c5f70c2147fe44391fd916e1e928fdc18b031e00ba8fcc18d031200ba206c3f1081947de07282fd022d47d603b829a918b204c46788c488030fa420051f3828a0caa8f8c089011e00ba8d1c67d0cf2468a8f7c1450d4e0caa8f6c221045208228f5c223045608228b5c25d04dd0c8613285cd06420a72198d16b23d60cc419e9072a3d745cc199908aa3d31d1439e82bf076546de8db86790cea44ca8dbd1350cfa46da8b5d16b20fe0cdc8c451e780de4796039823aa3c7013c21851e1809a05da81bc4fb0a0a40da8efc4110a121092792d1dd1e4a00cc01b8f729e4b4774798803d1e49477601a803b00823c9a8edc25107fd) (ReplayFast.packedGroup 6 0x4aaa9d7c2b926ce08ac96b53ad87921d8420053ab84824e949bdc3c326f54ea63b5864f26294e9e07282fd02294e962c0875f0b5d4e8e15c873d0e820ecc1159366830b0c040c253a185724e7e9b3874907654e76373839aa7371d849ccc401272f1c3c9cac895104548be141836f046248ba9c9c0f125a91e6606586110ef61e629a1c0df042e4d0a977c76325de4aa29c8c77b114d4e3e3ec8838a71b4a1c3d0408f811e035c096538ba3f20dba9c4c0e909154e1e37f856ca70b06ac0ee53838d1e0b4c09653818c9a176a9bfc0d701a200ba9bec56d0ad6136c2cd537b8dce16043af937991064dde44a870ca6eb12d41819336a66b195c99a537385fa03949b75371809a03729b7c401267a04529b6d3010d254dae37c81c1064a0ed29a0c65905fe4d029b4c0ef26cf0ae49125341a68222ec34153658f761f123e0c7c111954d8e04a812ca6c303c4098535f85960b629aec0ef25a94d6e0358298a6b34bbc2d75357a67a10029aac1bf0ad54d4e26d8564a6a3195c244534fa4ae19129a6c8b90d094d2e0e486ff0ad54d260ad81dca68f110425493458e9a14da9a1c39b055648929a0c243267f1d94200533d8f4e20a299dc0ef24494ce63b38400a65303bc99453378ece100493cd2790b5d4cd60738488a667225c34253318de615aa45dc82b11754cbe3db8828a65b16bc995c88911714ca63319224a64f19b491253138cb60bb2983c78110694bce3728552a5df1c3c44a8882a5c74aa48ff8116a5b31fb43e552cf80ce01a411d52c7843a2242955c1150d061ea445d529b803a025a948c4410a6d49ee0738116a4e7130434752678cc60bd240dc81b111949360a886af065948d6009801f02ed48ce25680bd025906161f98184a3cb01348f244a787ee129a8fbc26125e50c8e1fa8322a3bf17ac94d51db8822493217bc26505ed1e2612f878891a70fdc96748d184ca4bba467c03724cd233601d923491930fa493d48c787e64c4a461c5a7260d230601c92c68de31bc493948bf87de4b6245ec3f725c522de1f492aa8857104421548b588224a423fec6210ff915562d08554915f0894919427184ba09c2445c5e322d50c5e131831684d70974135440387d2100a175c3ef05d50ace13082b2856f098415b42b584c20ad2238c41508e121fe12691f68b5f167c2d74437882610da21ec41308790d761f6835c8503097c140427d84be09f213fc25f04fd09ee12f827a85db0fbc176446d882a11b21acc3ed06b10d5e1f68356872f0fac1cb426d84ba09b2139c25d04e50c76131831c8637098c18d487987d2476a1ffc3e907fd0ff61f483fc884f1044213482d8086477a211c4110845135620b84d48873104c21c443b882610ea21fc413087d134620b84d089b3105c26c44d3882e134a244c5a509111f0e41687c2905720b4415481b905a206a407c82d101d1fd641687f48f5320b43d4421d911608723dfc88b0f7d21664458858903f222c43c47a791161e9a3dbc88b0f6d004640f80108ff7207c3fd47d9903e1f623cfc81f0f3d1e5640f87948f0721fc3c1486390fe218a3cec87f0f39019645b8064912f22dc45a4857916e215a402c8bf1009225646488c690ef232443b481591922052401c8c91005223e467888e8f0f233c3c34875919e21d2429c8cf10a5204e4678812900f233c4034871915e21c240ec8af1039218645e8860909722f442547f9917a1fe23cdc8bd0f3521be461886e90bf230c42f47f791861fda3e6c8c10f991dd6460877490cb2304432473b91a61cea448c8d10e75223e466873a8b8322442e047cd911e17023e5c8970b811f2644a85c0843b1f2c10e47c78f9208723e1c7cd04391e2e3e3821c8f0f1f0c10e40658f160192008c78700211e0e3c180108eff1dfc008477d8efa00423bcc77900211dd63ba8010a64b09142cf85af1106232446393238dce1c32990c0510a3610c21cac3eb07290e661f5839887370fac1cd45538b42154a246c5a50919122e2d2848a88d71054235446f882a11ba234c41508d1135e20b84d6a06f142481b530f88324c3a981c3f3260505e62d38178a5d3099497451e38832478a97ac26725e94b7e1f992dea5e3107c978528d8c0e4a32954c24f255149de3b39276a56b188495a531f84ae4aba945c41d25154a663579298a4fb107493e524384d2490a93ac3eb24e94a0e20e9282a4d3104c93444e18b4e1382917c3f7245d48b61f9922c85eb0fdc17a42fb87ee0bea255c5ab09554c7620e91e28acb169c2b24431883210c2241c41d090511f620e847c88f7107423d51f384d247ca252c5ab0949128e2d584a2895316ac254436b87ea0daa1b7c3f506dd0dc61fa837089db107c27643b587e60ed21d7c3f3075d0eb61f983ac8537099414d429d84ca0a72193c269064d0cae134832a89eb107c27a44ef883e13ba14bc265052d14e62d485388a6f16a429b45358b5214d21b4c3f506d10db61fa836c865f09a4197432984d20ca2196c26906590b2e13382ca889f106c227447f883a11fa240c41d090113ce20f84f28a6316a429845338b5214ca204c3f10811102e1f8840a880f0fc4203456d8b4e15b22b4c5a70ad1159e2d385668ad7169c2b5530b88364c2a973c41f25cd0f8612a83e0a48316a4920526f84d249ba925c3f52495213e028884ea637011c04b47b5917e)) (q (ReplayFast.packedGroup 6 0x362aa7cc4d50c221dec4334e83887a16e426a4da980ba13dc1f983f50d66144c1948e831b6a36a46c585f50a4a04fc34f843d09aa3c3e3c088409d0700d402e81a101061e4443885471e1e3a0ca628deca9ef184445187d904d953d61dd9336a9e71694074821ca9e3020ca77c78f29db1f448b554eb8fae45aaa74c1a10105531609c833b2989539e3c187d6a9cb0fd41fb94e38c0e01dc14e54e180820cfc0cf94c4a9bf189c93e54dd8bce09cc92b9230a9b7007406e54d98f9e1f5c3e9883b0f3a22a423680c709661902a6bc0a10fae1e7406554d5891e191aa69d3e304e553462fa8436a99f155c93e54cd814e188423754cb8142032aa64c5ef0a32478a6e0c6270ca534466888dc0a95b300c17e8ba6a947177c718c6770c812fe61dd8bf89c5b027c0654e21878e3142709c51d1c1707f40b94e03804a05d26bdc7030d7d351e30e92ca9a23527c7058d1106760cdc6bd8e131c5a178c71081fb1a8e00f48b58e031c4b1e6c3e94e2187e60fc4a5181729c070fcc1fb81cb03f6351c0658099013e02847018e210c660b2a70bc7e3089d344671685e31a22385c02282711c3b1f5c41b84269c1f07f48f04e078d4a1c8435f4d119c5a383c3aa83f707e252b47188e1d1a220254703948d0cee300c5d382fd13e13876a568e311c5a178c01b82710fa21dec30886150bea19d47128e1ca95b52b470782a5298f17b4a5754ad9c5a178c27b851f1af652b402082710fae1f443d7877b02ce18442fa81a11c3a114c6884acf95a22b3c1de8adea9871f443bd87d31152178c33b94c2a98b059c91d8270a98748a432054c18bea017421e54bf808252f60b3923b04e552ee3a287510dc152e62fa92d0a96f1a7c09f84d4a96b0124a59c5172943051c0ba4e0f9c1e527c7054e0f9b820fd41f894a107ea2ce41fa83f1070e383aa58c5ef295f012c21854ad87e60fd409a8139064e382aa52c6a525e1383ea5283f11c1e52ae51f8379167952a61fa94a787e20e1aa52cdc1293e382c1fa83f129430ccca5054a38d720f92712c4511c4952861c38e0ea93f0fcc1fa949d8d4e0ca2a4dc3f507ee52660358296a8731964a1c5497878e22da1f5c3eb0dce223a0c3c3bd030e1b24187837506b622dc4038820a92b1d94126830326dd524e022949188464e3e9c7916a9fc301140208fe0a91f099c13282f4a91b1dbc34646a98d5a1aa2a45c6e70e1d504e01780f728255226020826aa90f489417c82bd050e176aa0fc677283e11729e2c0e9278952162618460a9071cfc3a6868ca6f315cc372875f048a4e941e59378a903072437f8568a8ff03ac076802ea67b4cf4201547d835e51ee3738398a8f30f6496b54778db20dc2a3ac75f0ae616baa39c3dd08194f9612784b127c90d76364818706b951c612b9467870a519aa37c58103bd51b64058816a8d71f643e554698bd210a2a33c771250151968fd8536a8c7064411d54618dca4d620a7c14f029608eaa2fc4db0a61517654a85811471516e37285772579516612483c70ec20dec1ff5457837a0ecaa2ac73d0d25514e33680fb0951514622982a4a84f061ca13544f88a60aa2a26c1f12431512e1cd8401102a208aa00d401084d4ce61289338a89306f496f53db849a4ac43b292871042100a3efc1b10af21f7a9e8c88f27a14aae8ff811490ef06f49ed47bd8ec6093c95547b990ee0452081c4db0a6904060d783eb0482040c0ed8101020a1e2e3c587b5034d040e3de87b90f6a1e1c08181a6a86f50dc0e18326a88f0b441d9544580b60a02a21c7490ad150a63369428a8830bcc1188370a86f49bca1b8328a87f08540d3543d82b208fc0ee543b8dca1c3aa1cc3010d051ede3db880ca82f505c0ee54378d5a15a2443c18906d1215e42b8886a86b06e40b58204a8670c3c93a542d830e50b2a18c145064d50be0c88536a85b168c1f586c9061e0d6c407c80f0e754d663af9358a85703dc17c542981f60be2a13c6c906b5509600f816ea8471f0c42d5421838608eaa0fc07b022d50761bf928128371cfc3a0940ca8331f040ef54178f7e2062a0ac5e1084d4c962c09324a8270aec912541184ea0aac17a540f845615aa2e0c77b0b81502e14182f505e61d34a054785891612242fa878508dd503614182f9281708c41b7540989b649029d1c3d12745501e15c932781f64c9aa02c79f1071500e15b805b270b1e0c3f5415782ae4e12a00c61127ff1dec41853fd841647ac10493fd02554bfe2d584a90476111497f53fd8092022c9eb53fb809e4c3a9fcc6fd05820eca9fbc049259e00ba9fac04927e74b3c04b53f1845604c29f7c7bb03bd4cde1289336a7db05140ba53eb888211629f4c40103be4f9e3df8828a7cb039c08a53e3a71e10a2955c65701ce4aaa9d1d3a30572103410f8223273d4f863a49366a7bf1dcc95353dd837206ec8f853d984a603649ec53db85724b5a9ecc09502514e760d7939ca7af06e40dd802ea7ab18dc16f539d87864e72956c25725594f4e0df820890ef47f43e3485590ee21529e8c8b10d054f3e0dc816b040d4f3639f87470e514f2e3cf88aca7931dac327868ca78f1b4c3ac53c58cb61222354c6a90eb14f0e12a93c18ee610329dfc65b05d54ef62f193bb84d64ee630893b78ef61f429d0c1bd27411e163c287c8a76b18c416553b38dfa0eca9d8c0e50cb2) (q (ReplayFast.packedGroup 6 0xd7c14d4d538bee51126a7c5f50c21352e1af832a9a77113c036846097e300f401b8f2c97cb0afc0e283ac974317a40228d4f0fba0cdc6a9869b1ad21414a484ad5a60e10a234dc3f307e207fc34d47dd8bd254221e6c55725e10c56022946883a32eac18a81d109ee1f5218acbab293e39d46ca833b29121f443bd8c3f1a22480476441d19756074418a83cc8f9709cc18c81330f9d09f63e587cf04e616d42d883190fba09f23e5d205026655c21e6cd57293e39d46ca833b07ee0f345d082cd1c6a555c61f43cd9b2a141c3e58ec0862b07445d58d811a761424a4f8d4f15aa352c09c833b0bd2011420883f307ea0fdc5f28bf117420c5413987cf0fb20f3256ac1390676142456a4d8b8f0e208256acc3f07e60fd41fb8be517e22b545d04d818faa14143ea85090f9636ba6bdc24327d12f862f4952895ab0ab42f480450822097c13b94fc8c7f04fc31f481d8bd201148b547d58bd2524a3e5c3f307e2080434dc72507c918fe34f84d683a32eaca4f81d11cde3a646c880450bd20cec13987d7106e10a42848d90879f1c841a3c5eb0d7d07465d5949f044a08b40e88d571a9e34ec10180450bd20cdc13987cf0fb20d1a1e6cc3f04be0fcc1fb83cc868f04e42088be1068e18fc1c583cf1a9518fe2088c3f04be0fcc1fb8b9904ee1dd404c9530879f30fc12f83f307ee0fc418a83bb17360f3613c82770f961dd430b809905950d1e2848ad483a32eaca4f83471b2a527c73a8337187e0fcc1fb81d11c6a0e2caab8b9883a35554ab08ecf0b8a174c35f870300820cdc67c85e704e61f3c3ea87d3242e04cc40e88a903a238d4ab086171c9e18fc159c6771d91074609c8c3f07ce0e2c30e82b3056e0c6c1e683cf062e18fc17482e7014a1a6c34e876503a20d449634bed860209fa1a3c3f3068e35d46c5833717e20e2c5f64d758bd201141a094d2868f0d1c2848d8a868f0cdc1a3850917d933f62f58e0697db17a40228d812aaa55846dd86170b8a174c13987d3115235ec3224347866e17a40228c3f07e60fdc1c5827317321f3c3ea87d105c620743bd8d8507160fcc1fa8bdf187e0fdc5cc8351068e0b9c17182770822097c09c8775014a0fcc1fa8bdf187e0fdc5cc827907e22fb41f38a610492056c1e78761080620a43088cfd04392eaea4f8dcd1bae35045d58ded1aea14246e983391bae30fc1f983f71bfa37141c595689bfb374c19c81391bf937b66a08dd71bda375c61f8d111bee17dc6f9d2d1114220dc2114ded809a13dc27d85051bda37cc0a39244aad355a45cc4dfdaaaa55846fe86170bca55ba5d5d49f1b9a350461f83f307ee0b346e28dc905c62ecc61f82cd1b8a372417183f507ee2e741878baa97c30fcc1fa83f117be2f841dd8accaae309f42dc8318aadf010c1f983f1085220e441987b1115205a432283c92adb0f0c628556b87e60fdc1f88bb7077a2ecaab4c2e31b91559e902827eaacb005c01280dcaac710a49248640aac30fcc1fb950eaabf10a4aaec8392ab71f6444553e3a7c609c2aacc5d30651555e1718e4eaaab0fcc1fb86292a1d554e2a6846eaaa309b4aa7d2570c8155362fa954b8cea183aaa4c0cb0af648c2aa3c5f52a8b19f430755438346059a67fccff007200cc6ab4cff9a3a00fc67f55418bea183aa9fc0cb279648c2a9ec5df0bea19d430793910c812856349812f0cfa042450a553ba42a11b2a9cc7eb0f3a38b2a9bc3010606295aa9ad263291154ce28f8174aa630fcc1fb9526aa5f1a942ed552d813e028471a93bb1d6554ae01c8429252e0202a94c04529a5549e16f82d50c520b2a96cc62125b24ad2a92c8310ef64b423f2c7e5084d545e3c9951c9a2334442f185e11bad344676485e91bed30fe61f95171a21548e2e58652aa431dec30647ef860250e43f788be97730c0c1808bb8aa3f189c9415517a9ca52eca8b845ca95752ac59c551d80ba020aa8dc6a5028e145c96e55198a4a10f2a8bc29f2935545619483270b9a544e00f829caa230fcc1fa949d1ce9543e05682caaa1b027c0635507808a541aa85c7d922d554260228e1d9c3a09caa83d38f084d54162e5829caa0717d4a80c0371a454eee1f983f71a6b18cc05c82ca9a5b19dc3074d23a77245aa61fc5ef187d342e2e086109a0b4edc3074c3f9a2230fc685875129ca08cc29b83f507ee10c4009801700a2012c14e8d051a46173496e8d2d0a4a13f46524d0b9a220fd41fb9501053a17c42e68297187e1d443a28d0b1a2b0a7c3704d0b87e60fd469a93bb0002342c2f186111146213c19487d91a0a345419d8270aa0330fc688805500d64eeea728d231a6a17d468585e30c2222643bb8513087a14946964ddd8bc60cfc9dd4d9b8c4211b261fcd111b3630fa6d4c30306022eda6cdc84f293e366c01b80351ae9366ea728d9b0a4a017429183f707e237746da8d750bea178c96d853d0c2222843c980811b5236145e182fd18e9377602e81a101061e3c3e88ddd1bee3a2419d826a9bbb37746f686a50a264b7473cc017086137762f192da9b37366c6ee8e7903420cec53254ff83425312a7ec7750f9e09caa7dc9fb13ba0bfc5074c3f9a220fcc1fa83f7187e53ec2188013002e0a742e6832ea9f70fcc1fa86b3065130fe3a88d1129ca08cc29b8a8d03421d4468894e5046614dc1fa8c3f07e631744278c09061e) (ReplayFast.packedGroup 6 0x18fc09f877e8fdb014498744cd8b5216ac2fb85f5086b38ac9858ee284df14041378b0f109e3c1c5798ec5007e14042f0957b1e1a028420a85a90b4e16ac7668ca5194e326c4be842909961334232882f0eea1f3402a84350fd93b36abd84fb1e192bce783874b1e26178478e850515e538e62d385791c712bceabd80bd15e63b3478b4f1d89fe4bc2789d57b017a1d2c113822f0b4e3afc2a692f1196e15f42bf8cbb16020f8c1044f07aaf602f47778ef11d6e13fc7838ef91d9b089c11785a7194e32a42b98575195a3b3457e4f07aaf63bbc7788eb709fe1d2c3a185a70c6e329c65485730aea32b4ac38afc9d9b1c8c1044b0faaf602f4113822f0b4e36cc6d182051b5a153476684f9161d3b366d18db32af636b42a6874b25e2169c71cc57f196d09be28084f704de36cc6d18e391b7e3b342898d990bc200fc773c42910721f644458d789d9b36cc05e8227045e08142d38dad0a9a35e42f18ecd1b2607645804ecd807a0b3ca348d828c7f153431f4e39814213dc28085df0c3638e46d685131b3200fc214882f107220cc41d879f11523b9a71cc61b0a02534c41d88a50c36177c6fdce311b112bce01f8429105e20e4419883b0f3e22a4783426f8a0213dc28f851715e637ec04f826104de3c347788ec5082e18842f0803f085220bc41c921710ca38e47208e87027e1a7c26a80110f9a149402a87ed8be24a7c771426f8a0213dc28f851715e637ec3f68eb70bc200fc21488390fb209bc6f247ed8c423b3475f854d29a6214442687ed0f0218fc73b8e391c813b3631085e1007e10a4417883910761f64a69888b1be139063538e3d828a0cb271cc389259537ee71c8e3d1c7e39042f0803f085220bc418883b0ef6534c2db92d095e7145c28f84f70b52169c5798ecd1e263afc75b8dfb1d893c4e28085df08224ae441988a91e263bc430d8e311cc93c4e20892b9106622a441c879f105e20ec01f85010bbe3c1ca498de49e0f028430d8ee788de0284aa44ecd8b52169c77c8f211e2e37ee2a68caf196e14fc5474af38a2e147c27b850115e6376c6fa8df11bca178401f84290a9a0284417883910ca1e7c31f8dd10d4e0514196839d1baa07640654af38a020b3c27b851f0a2e02f43a58743044e08bc2d382091bf63afc75b8ec51d3a15340ec8b190d722b6458d840d078e2bca6fdc03d0bc610a401e955c905b0d7c8f74501905a3b3428084f70faa37ea6c8c6a71b213aae00a8025039605ba6dcc1d51c5935c62d385ab251534e63908598905b14042898f13105a147c6dc81a11a72114c77385250a323c742d484571e0e2c362d68cb08a0356c476685ef109e10c40278d710a023aacabd8f13105a16a4113822f1b72080c0e984fd161955e6a648227045e169c4279578ab6b15046614501ab6a3c74ad88ecd0a02213c6dc4501ab623b34abd8f13105a16a428081a11a72114c77384570a4a3c1c2d68cd6ab6b169cad9c7250b2556c6abd8f1309f656c2586cb0d0a7e2c4221dc0630bfa10eaad8cca9105a14fcad84d8b9b160ffaad8c5a919491dfe3c0877eab5f01b494f55ada47211baad5c61b0a9a11a273cc5c71cf156a6289957aab4f16b42438c9eab4b303456985751815568e39085a70a3a164a990c5ed2641558e05e8227045e169c2ca95630405568628a9576ab3f169c2d580b90c66120aac1c7250b2d3a36353832c905b560c3818e8d0b4e164c2cc84f70396146428e850f1d9a36e47898043105a04ecac75583ab061ae454a5583ab06169c5478a8b098e55ec789559d8b4e16ac23e847b002a17142185593895e2a4a746ce8d2b254cce1819332ab374e5438555978b52169caba4e8d9d1a3c742d38a39152215d45474e8d87c6089c1178eab14ca565cacd8209009a37ec19b8e8d028a1ae40ba559bab2e566635c8172ab2f3aac78e8227045e36e410381d71471564e78e9593152256562b98a94ab27169c54754458d4e0514a2253bf81d24efaac8c5a90b4e32bc2b98cb4a6574cac2d7558fa3ea0592ac6c54510df21bc418558b8b5228242d485ab2b1212c464e55898b5232c2ac3c3e30e514cce3b28657049a12cc9998402ab0b1d8c25a92a926574cac3424dd3a80a374a3cdc79b0ef94cce9998826ab0716a45465581a72a1c32ab8c033020a53bea778086a40335c42f092012afa55c421488390fb245ac6a2557f85c609faabec4f709f655dc6b352019a7e35c428480430bc210a4418877b240155de2d485a72aed55ee35292e6aaf3080c2ca5577828e13baabac41f253155ce1a2831897db183c5f680809abf357c9858d48aae301146a2556f8b4e16acab4c62708f5558e2d387270b2548062f085a90b5652e46af930b24023522589cb130ae62c3aab0c6ff03920eca9ccc7610dca4e62aabc61b0bca558aaaac26505452bce2b785730ad22bcaaa9c76f0dc149663b59258aa17108ca84d3ff0c1d53f61af832106555366031827ea9a70284aa954918b7e135a3e3c0a10c365362032c0650f8d51a6310809f08de542c428544587ae0cb2978c4c50ade4bc29f4c6f30ac94bc62b2923d8a9a329a796c34103a639be91e82729c0f189c23f4dfd8b960a626f6c6330901374e05080c69b9b164c0df859a9b8b164c2cd8dbb837e15b26d7c61b0cea19026c8c39d06593606920832a88db028430d846c9ad3)))) (q (q (ReplayFast.packedGroup 6 0x3b7c735813b034200d42dd85bd0be216a42d58f1326164a7ca238f071c2a015400f878d1abe1dd4196809f073a3812789c7530472387c74f835f06560ca400f839d244a0a72783c5f70bea565c76f813b034200d42dd85bd0be216a42d5930b253e511c70a8055003e1e343ba832d073a38140538d711e0d39ae2fa85f70b62001c6bc8d5f1bca0514026803729d613342dd8837118254cc5874e0d8b5216ac7064cfb8f9617d42fb80071af2357c6f28333067a39ec7358e9e99ef16a42d58cfb261633da693ce1f10030a7c0358d688f971334a6f85f50bee16c42dc85f10b52169c3e58edf083e4a646fd957b0a261a947898b0f09ea010c09a801f08524be494f882f0342387c6938e7b026655223e5c4cd29be17d42fb85b10b7217c42d4950d100237943e58d790a3e305e60d853f182d1f2e09d804103423a542298e1f28460d141af87cb1cf52006a8684cd100255cc6f247ab8f1e1eaaab9c5f70bea3a5426685b1006e09cc3eb87af0f26020c00695729003537c2fa85f70b7217c42298e1f28460a7c0358d69068a39ec6f2813f063220043d795739b46558e0208166aa9355cca1155459d3e4c2c70a550d961e13342d893e31bc953de0fe8594899b17d42fb84f72af6133476f84fb161d133627b85f50bee55ec76f84fd09f2001c26694c91abd4f8e02293e29c1b39ec9858e0ca9bf1d3c3a186e09dbf16a42d58e2926163b7aa23d29f00aa020a74ac5a90b56349c9858d129c2316a42d58e95261638426afc5a90b56357aa11c29f25d13b9e260845e9bcb16a42d58ee69a2b35e400385010e9608bc2d38dfb1a2a37c46a294df109e568c6f28ddb1bea178427f8423105e219431f8dd11c820b4ca234e1d84720be268acd790a02345442795a31d8a01146fd8f0d0bc613ecaaf4d159c3a14042f18d79000e169c6d18dbf29be508c68a8eb7008a13fcaaf542385a637ec3a5822f1d460cdc74294471c8139ae0a281fb23c134560038da31b7e508c2a685010b5653dc0918455098619c4735854d0e861d3c2d38d1516dd39ae27c85e329262c3c70d8eb11cd6183aa7bc5a90b4e16ac22e930b054a2dbaa11c0071b4636fc70e8d790a02178c2d485ab08b2118420d8d3b00da17442f8942305a653dc0229400a9ef3a7419b8e76a84701343a5822f028a390401780ad24b60eca91ec795108938766bc85011c3a178c4278b0f29ed387670e8500a40313fc91e4e1d808a178c70e4dfb8a2e55da6dfd2011ab5368e4278d789b07048c97e4d79800e140469f8d791b06368c6df4da786be0ca26d1c5e31b46541c6cc4da38bd6169ca6f8da3009e53246d38db29b5b178caa24da78862144c6d38dac9b07360c6fd53ff8b4e16ac05784829b07186c30e8da32b3e360a6fdc5011af24ffc6d6957b0a2613dc6cc85e3084620cc4548dfaa7ff35e40038d3f0a023c746cc94c91b6635c46d18da78a9a16a42d38caf196e16b42928da708a2367a78ec5e32a0d3be663083b9181d39ae29288990eee49a2718c50f2af5324e8ed87031925372e9ff842682ef00940bb4d05804a05ba34bc05b119d146e41c879f2a1909be682916a800f001cab780072b3e02f416c40078a02169c1378697000e178c01e95a31c6200243eb879d0a36372c77c85950142072c0654dcb8a02178c01e80090fa21dec33b8dcb1e0e182a28dc7d7106e13dc28d84291d6e372c7694e3184de1a5c00395a3007a14042f18e591cd600246e5c61b01421474a1144c98fb20022263c14502dd002601e888a800f09bc34b84c7007e001c9908dda800f14043a987430d1a3c747008df11b96177c01f80090006001c2d48eb71ca62c3c30d86771c62229441d87cd08de132c264851d19b1372e2ef80331bca372c687861b0cee114c7188de10f9317d43e44e4b890e10ea649c5a70b26166427b81cb08522856a0280ca898f09bc34b84c72b463802263c69704de14043a987430c6e1a3428e8f1d1bca285426386771b95285630d80a10bbe398471888ab0f3a285406544c78c3602842ef87430b52089c2d395491e4210347258c930c822294455883b0f3a11bc06583c5183a131c61155498c3602842ef85a71c6222ac3ce80cb03961652236cdaf090e229441d846ca8d3114c6f054238b4e1f5c3e9879d1152032c32281cb0e06165a973c04925da05d2790c1ff0b4e1474ac14f1d8a2255da773c5f70bea36266e1930b1bc128560e581728d2f09bc6d186971dce369c2438da7017a14043a982390e86089c2d58a151b113b9e69c80a11b3200fc28085e1084e20c43bd88390f3e3c4c2d5860b0ce235fe26180ff018d34e62d385192b6655e23e4d521114d1a5e05e8239044e367c34b8d9908a634242288da70256041c4d5958b0a7e283234bc26f1b4634e42d585a91b3e4c2c6bf825f082a140478985e1007e3b9c21388372ac636fc30d87c90d2e4b9c6d684c91e393b9e01f85010bc213dc7734f1d9b46140401f95570cee362269cc227045e02f469c82031e3a36647908500a5e31c9435f4f21807e178478994009e3b169c28c95b29a73169c69c8d990a32165269cc5010142169c2f0803f084e20bc41d846f0c3634e46df4f138b5216ac2fb85f51afe4c2c6cf4f078b5216ac2fb85f51c464c2c76b4ecda8461222587c5a90b5617dc2fa8af39c364c2c758477f882a) (ReplayFast.packedGroup 6 0x3adc2a68e530d1a19dc6734b0f9da61d4c3a185a91ca61a3433b8ce9154a150466c4af3808239ba551cb13162129365268dd1068239ca526c33b06723752523ccc719be12c450e48018a9a5244a6947cb8bc25002305c0010851120e4008d4900ca1f2c71184831c361784003803b084e20c43bd88390f3e028421984590b5635fc266860a90030194219848308b21174091880109ee386c2f084cd0b56108c418877b0986182e338860a9003120c70d87cb1c4601942d485a7148e35244008e2b0a0a55ec71485250a9a3352523c0650b52001c11a8a472af638a2523c525194920062418e1b0bc20194219845d08b213342d385ab0246130c2ca867103fa35e411a80430f1b542421444838f1a352424194c91c55120e3c68d49009e120c3e6c5ef0861120e3e58e2300ca120c28f8d1300ca16a42d38d790342144c71485250a9a2a8a3c6c7cb1c460194113822f017a001c0aa8d391c56081424181d50f191f2e3e5956f1c66177c3e685192b391f36acf8e052ade38cc30e8d711a92027c003803b1926386a3e5cd711a92001c715959f1c0a08d43e58e1b0bc2010c2148d71107235243cf8db88f9705547158227045e35c46a4820503aa16f471384570f1b344c3a7c1a1147116f62d68b02890716ac22b95a71c4d11b619d833f068211b470d8e9d1d2639dc14f86a70b7911b63a1874f0dc217bc025833b046a01943a987430b5216ac241957b08ae478cace930f08da1a2c2928cd91986335c2578e811c4e1a9c35f822f00d60a7c1af8329052e1d5e15c94788907019419d83410b52169c2d585130a321d5c353878d1c2a3a9c751806b053e0d7c6b485250656172c01284831d4215345c2478d8d4e146428980650f1a38a414f85bc8f1b14943c685bd08ae1f2a2dec753047201ac2de47cb8b5238ac5868e268f1b0a7c22b80952b16389a3abc1550b52089c1178e871d0a14943ab8e7d1ae208146a881d5162a115c2d68e808eaf16a42d385ab0a9a332424384571d0116f61af829706520e74912423589fa08d427b84ffaaf6142475f446d8bc6359c7778efd08da3c5a11acd390469132e42187d6846b13dcabd850709fa3c32032c0650b5216ac6c441cfaab6228a032c4cb0f1a3b7c20b80651d2a00dc0e78d7909fe08d428f85bd2aba2302265c5a90b56395c9858e08846b073c0328d7909fe34542d485ab046a4c2c18dc84f08b908d63a987430d1a0a9471986771701073e18d80651d2a08d4a708e110f1a3b7c20b80370bc6097426685a90b4e16ac0d094c5297a38341a086a7039e4c2c70482a52ae229345238a4b1abe132c30888990f9a185c2328756839f073c0328e95006e178c70f8e571e260d7cab885cb0652357c9ff8389073a3b5c71d888b25464ad23c6c0651d2a00dc2d485a7083e4a64706957b1bf613dca7f8d788eaf4ffc71145bd8b5216ac57944ff800e357c6bc85a90b4e16ac27b95771dbe16f49858da31d6213fca7b8ee28b7b35e427b95771dbe001c6af85a70b7a386c27f94f71c5516f627b83498bde478a11ac13b027208d476f86af1c19073e2d485ab2a8901960e780651db6115c7588de10bc60d246bc8dfb1dbe13eca494349839e37840328edb08ae3ac402285e30a12557a032c1cf0eae3a7c72b867d0e8612b43a986931c3e01942e584cd1bc2178c1a48d5f27fe3b5c3c68d7900820d042de478d882a09742d485a70b5637ec76f878d182a308c614826d08ca132ca35478d866e0cf4706882d1c211d5e0e78e570cfa1d0c25687530d26387c03285cb0b4e37843ab80071af2357c6fd8f2127fe3b7c7718ed70a9a2e3c614828b053e47bc70883331c191d5e0e78e1f1bc2395c03580650b9a1d5c11c80410b7a0cec19f8e0d1c220d7c14f8329073a0bda2dec4cd0b790d2603285cd0bc60d222ddc041068209ca1a4c007046a0104796831b89ee55ec27e8ede846b16a42d38135027613d476f41cf8b5616a49858dc30b5616a498584531c36073c6bc85090bc2010c21488310ef6115471384cd1b5a38220e7c5ab0b524c2c22a8e2708a6386c03285cb02aa37ec0038d151dbe357c6e18e3309f64ffc02286752aae388a032c0651c1a2004a6f4065ab5e387c035807b19ee13343a98239046a16743a78263061a16ec708836d053a378491285e30666567c76b84150f9604e402082730f9e1f5c09987af0f3a2c3c76f869f06320c6c3c683491abe02843ba80cb018e06bc0e780e300c91e36131878c961f55ec27b95428f9737842f18263099a001c6bc8d5f1bf63b7c34f878dab3e3b5c20a826d0f9e1f3430d82d11dd516eead78e1f053e4d6c6f085bb00820cec266878d0bc6115c758850927c51e3676d8e570b7b178c6d693b704e516ee70f829f099a1d4c11c80071af2357c6f08d830bc6395c9128edb1a2a567c6d68eeb1dae22744548dae899b17c42fb85f50f96133474a95af1c3e16ec0038d791abe37943c68e0d0b7a0cdc7088e9f053e07ec6c181730a3e11623c6c5f10bee17d42668e952b5e16ec6f28d790b6220047088cfb09ee147c3c64801ab5e349a2ddc5f70bea133474a87cb0be2387c6f2833b067e38344008e10899b17dc2fa85bb1c1a13343e585b11bca0cec6bc884f0f1b524c58745bd8f960ccc6f245bb8e861d3c3708e6b0f961a9c2dd83411bc916ee2fb85f52b2e)) (q (ReplayFast.packedGroup 6 0x107c35785daa83b0dfca0e8283115d550e227807506e154ce227845caa53099c13292aa89bb1374298550d80260a72a7fc0fd04751e3e29b878f0a6153ce2b682290a712ae60ae8ab8a9df1b940d887c18e1a07763e081dca9db1b9c1cb54eb8b1e4d523cdc79b019553865e484b11781537e403881306ae0b8c1cb54d983220dc22dec2150b794c1698285aea9a70a0c15154c58496091c4ea480f80da1292364c3ed0d92203c1ae54bd84a633523c7c18b09e51de63c78778a4f31d9c93c8878a94b20841ff54918bea4ef2a43c53f19b151f690c8192a8e700dca77546f829a08eaa35c5fd087d51860e481c109e54ae695c916aa8ab00dc714805d24c9511e0c8836ea85f559c3e7542387b61ca2456c61d0c82229445692170fb221ac8b552b9a5721f3a088d1ff022150862fe94d88fef1fdca764f6584860f2445b4e25807a0324712916a9e833d0419d8f64a82705640d35247a48e11baa00c04122d54ffe3da8181034d39e63af8e78a7fb4c2c94782f2a55f00042134c15982a27c42588c2ca52f4abc94b53e3838247c24e7c9d7139e468e25789d4a337468c8ce867723354a5e94b812ea7b749341b853b194a22e042a08b90a75b07241da53a780ee0a629b7c07326dd4bbe07992ee8fb71f6c3074c81990212c464a53a58306060462653a18cee46fa81fd3a10cfa19e481f53a1a06a19dc81953758e821d34370537380d601a41b85207a61a0a6a13fd20704fd210e3f0884324d14dbe1b2829aa6834dbc33c9340a6df42bc33e90a6a68319dc8524d898dce3622992c0351e914c5e30e8eb0a5f307fc0b952ef815a0bca96cc5f70c1d4ae690b87fca56b08c4094529781e219ba6e9c257250122d625f8130819b0a0c1b740c9819a000c064408180720202208c03f1ba61042040c081252e22d2955c0ef05e54a66178866e84c70284131526b843e08ac094525986c2052419551e584a6080a8edc5b7294543563bd86149e5b17dc30788991142481441b921d084d3c5ea8484269e27186c7584f0782d2003c0654efd84a604a25f6c05b105e20e441892050f2a1dec5f6477f84ca4792253d28f094d098e131877e9de3179caa84eef882a4b62776d48f28253bae96694869dbf1d24a2a4edb86024ec276bc24d26dd175e31584808647175c1914eb18bca476a67dc24d19f52e86a4f8ba09d4f177caa54e9f807e109a696c5df1a593a562b994609d270104a6247ef8cb21fba3dec4b30f793a1e122946e9d031d949a04e7d849a4dca73cc3c126492346a4d88d09853093c6144e77807a45aa739c5e1262d39be1f992589cd7177caa64daf8bbe36ba72bc3ef29e5394e18193da9c770f5c9d04e33849a4e9a715c24f26e938562f48e1499fb143c67e4289831a0a2227fc4f709fd38a601b888a97e301145f84e27878651f243bc3d910ed388e12193ac9c3f09149d2441188224ae2460c41111811ff613087fc90f31d9c43c4e1b8a2e529270ac045084d384610f822b025d38362fa85f721a9382600c801b260138162f088b48a1717a428595289bf72da42588b709bcb187415a4dd58a1210a26e1c557090136e612993fc9b471b6ca174d898b024bba6c1c25528e535262c68d489aff0f5c6b8c2b92ac1359e05680a92449357e2d788570915352626d8d289a63009400b812503ee0372694c1bf0ad1349e114822104093456038823a85130a241b74d1381d2196c2464cfb85fa0ff494488be99ef094c076823a99cf17dc13f4ba19742355a66bc6a9065933562d580f104752bc6121824d0492268253fcaf119aa2ff40ac8a7e99ab05840ad8a6295e328dc568815d15e133261dc83bb15b5331e1878342998718cc05c858f090132be1ef92ac993b19942ed4c938e921f8a614c30101ca12d495592a891931d9c4644b8581ce12cc32b848a961b169ca10440b84aa102a3a7c6572b0913fe27e84fe8b7b09140ee44ef9cf213ba11ac2352b5216f43a78d391e191d3e2de8065046a149469c884f2b1235e42d48c930b5216ac64e87530e863c0c24384af1de232ccab7868a8b7b019458682350b52089c117856f0b7a149442782050e9e32c42d485a70aea32ba3a7c5a915fd16f62b78b0d046a56a4113822f1ace001c0aa820503aa16f43a78d308b7b115c2de8efc961b08d4ad480650b5635c4a64884f170a2c347778c2908ae569c77e4c29846a17bcad480652992213c5c28b0d1af2013c21885a71a6206845478a910d725652586d5a92992213c5c28d791ae216a42d385251852115c586926b1dd92c362d48b0c985316a46618c291a51330e2d485a724d52e166bc8d710b523c347788525170a324e22b8d33185306845464b858b5216ac7818487193911b629294b6846b08d46bc800708da2e142f084cd1a8a55f40228b8faa4a10a25c2c065086608d468a845908ba048c3a987430b561a342614b138d4a13d211ac46d046a1784021842910621dec587c4cd25a1120e3538d4a88db0194219845d161e16a42d38b131d7e38c435284f51bb604d400b8ec5046a178c020846d297a11b42f1848300d608d4032843303463a4c14f809708b2048c6ad81d515e52c4e587823500ca120c2d485251bb611b458981a31d260a7c5a14b138bc604eca5f4b0f80ca1d4c3a185a90b4e001c6bc8d151ab637ec7698ebf0a4a2c3c28e8ec51ae2) (q (ReplayFast.packedGroup 6 0x104139923b02c5043e1269357021d596e35284ecacb312cca4a5657a27e457c2818ffaacab0f749535581878e1d84ac09458aca718bc23d555baab6492a9edc1911b4649049d393daa89746dc89647f18e921cf4346420f8eca196410782eb0422085ca25420f8fe24a1c40a88210736083c99f4235846a1402b28c76f0d25539e12e805b29ce09aab27cab1157e0bfc55a564d83aa07647f75645883659125a9cab516ce0f0c5a9561dac3a2e0c2b98b7cac970bc4b0b564999de33d42bd8b1cac3b15fcb0e4dd5806a375294cc62d2531586e2f4961aac2707f4b0955f7848e57daaa6c6d12a99137636984dca713196c9c454eb806e09c2a24c5e71ced511e37994eaa83f1b6ca2353a78c0e4e9a1edc3db28914b2633a941e9d9b1694766441988324b22b23c2ff165559162ff85daa4934924211451b8a36109ab21c12308b15906aeb82dcac7f048c16f563d8c5611eab1dc54114f958e68348be12275521ea438cdea65f4cbc1fe561780d6585ab1bc7490e9a14e4b1ac2290ad1588eb118b72ac6713040965631848622eab17c0ef025158b653e853f18ed521ea438a9f2c5714ec55254878a82521a996c763265a1a0ab03d60716c52d465288a3d94860bfc51e4b2596962c9417f8b50917722ecb0856298a7e2e225c3c53d170d4a663009298a1e7186c30e90f2ac4f29145ad8379169958965ad88c916e1588e5b884af16d158862ff84950cdd587e99f88bb917658326cdc0a71b3558762b88aba965f2cbc5af82ff170124e65b6853f148923ee47d89390a7e24eab0dc5e50bc242bab0cc5e30bce17a48e356178c020a62b0ac5f72779584e026851126313fe67fa8ffb1fe248047fc560797220bfc599532b8ec64caa79bc0411e6d537602094dcab97581cae5485790ae4f12aecc575194d572eaec95caac231d94201560f8bd2541ab06c7650d05582e11082310255106620d841908b9582615d80d105b1581eaec8249048628eab02c2b9037a0f5c1d947b78f6e069aaf2c2b907b20b5aaf0c0bd05a91c3e37281b10af6154a0eec1dd0e1d4f6607793d89037387c40d939cab8f070caf054dfab8e2efa93fc805198d2c861f1927e842b2084409821529bd2b165ee8b2107962b12646c7550ea618b416595e5016208ea10ac21507312f765ee8303191955e61e08c509f570604abc4f699f5604147b4560384ce0b524f3ca030796279ab00c3d105bd57fe0318280a693160c9a455fd86022e72462c8c527392be61df83c115f157ee02380dc83c305640f055f985fa2f22ad7d5af18fd2f3e154836505492ee65dc8bcf190d57de124823f136d2f7664682fd17b92f3e17e8bce93fb08fc0ac95ea93bf27f450e82ff13bd2efe311865297632efc5cd83c1176157d68029169067641e222dd3fb08b554de32885daa95b22543844111822216baa35d56524c145de2208da295ef0f9416b4ac595ee0c045624c8d99320c045df4bd3896a31f25dec06328d52eee3af8d5e8f4b0f7c3d24a5d867645da4e1c9c3078e0f244da49c393860f144f949f191ea0bfc47349db93e2276a514d4ad06060c045cd49f193e20bfc4f34a21861e389a4ffcbcb05fa31f24f0ca2113fe27824f1ca2913c52886510830105fa3232514ca5d06062ef2510cbbb06062f4a4f1c9e3145127fe4ff82ff1441297664a82fd17b1269652e953713520bfc4d24bbd86022ef252eca8513620bf452e49e393c60bfc50055518e9a554464e55f3a49a390429055f18032009c06e55efa50208841b754db8026536aa79c7490e9a53caaf6c64d0d1d57ae1879416a30b17ac32950ada07642b419d9184abd30afc05d53e3838a4f8aaf3c76507fd579605a95d686af06041ab55e38bfe113a8d9d1b30cee46c2af0d5e10ad9315e353832a95bb2b746018c57077e2bdaaf0c56b09c6166aaefc749059a0ec4aeb55dd8bea34b2ae8cadd2ba1576e26f8534abb30944122824b146d575e31682caabab094c06c8128aba7009419652b584424ad203cc0ed031a01e2ae3c5c32b8d574664c8af70786315aae7c28906455196aa4946495db0ee41e283c715d9560e1109582ab9b0b6416f83d70595572e541823f15e94f9e13382d8a5934b242ff845c83c30f14ac593e703c1572663e8c7b095e31caae3c5c50cdd2fde2bd8cb6810317940404aeb84860f14ac593e703b52b765758add07762fda575c3c507722baa590cb2105fe2b2e1e283c715952c861e283c7164156f63aa87490ea61d04ade55c58c5611faae1c0ab015208ea6fdcdfb13995706009801501f956fe1879426ab7b4b9414e55bb9476058453553f1843e4fc2adcc62b250555ee11583b4a9170884abd48c5918a522aadbc17b06e156ce0d8821c916b03c404a88b4ab6315cc60555af8af631e2ad4c0690325569e0ad8b40a883099c13282692881568e69d8458ab3b1c8c35f559590b220a2ac5c243078a0ffaac4c5cd0ba619baac3c36d06d6063414c5583846204c2abdc231025d55e61df8100aaef087c20647c18b061f02ab9c5310a261172ab7c4950a6d559e2208530a87706c40ee943aa46701ec919555f812a0a9aaaec26504d20daaaadd24d2481505e71383c3035e505a932c03724ca38a2aa8c44109b932763348c9ca3733ed494191b8aa9b0a0c1c19446aa93107c20d8530aa8b06441b8924104d2) (ReplayFast.packedGroup 6 0x1e743fc8ead0562187c1828309018619ec12181af1b15187e08484551d71183674c860d05a6355a306ce4f187e3b2474c82cf1e0638d43068eb30ffa1f9c90b92090f9e375c90e888a8c1b54b405e8e4f187e3b242fb83f3046e0f9c11283f707e2118c9dd8e351e062c9c5948dd71a2200f444596a90f9e1f5c3e8806300c2017c90b879d0ef63ab415a861f0c1a03fc09780c3095a123c12181af1d9a2cb2306c9c50c1916ce71a8c3f0b663c0e61f82e31c693b8e90c8ec5809205d2732c249049a26ba6fac61d0c8936ceb268f7503ae3e62699cafd195a160465444359bea14042f18db3086a3c0c33e8e64886b1404771960f1d8a16ac22b84c31a6603fc21a92649dc75b1433885011b67583c76284cd0c1e226445187770fb245ac7148001008234cc6d984532b423b8ca8c8f0cad8b178c28044358b5216ac02d805d08695b0629294c0ad6b17b46e056af809e0372b54c09f0b655a9e0e181528b675a9c2d985b104ff09fc15a56a7a2d6158c3e785b72ce3485c15a542f8bc6540a2b1d42f22d5157e2b1855f0a412afe5288abf02b22d1a137c04104dd49fe3b9868c902f0c3c713816124fe205ab31c0e50f7158de1ea92dea95f1b3c29854198d761acc2ed540f87ee19ac3ac53eb84a603641044dff838e5b3266ec0472d4d265e36787710dc114e61ee93c08a5b174c35f449fa602594224dd6bf192615aa20ec41d09b9107ea0c870c883b1074b318f22880f095c203441d895a3c8c20e86a5083e1104b62444d82b2306a20ecf23095a10742f793ea883f12b429c849f295e3c8a20ec4ad1e4614e420e849b0b3a167c226899709b637fa20ec41f083a106cb60444d993a1134b6596bf0bb611cc3f182370a5a1d6229cc49f1e46126c2d0859f095a59c466e449fad263c8c256849f0882503a24fcf230936167cb1b822b093e14e43a396a90ad158de2568f230936167c22084a92c6e5aa626d8ca888170e042055489ad7e176c239856aa56752240208139256559c62878dfea95f155c6ff52918d461a946944f238b3e168c6584f1583921bfc1d84e699e2a140c768449b8b46167c24d8cb083c30dec0f0449b893608c46f1c6cf2521217622c94af08bd14b63a3852d2d9114e611b82310b3a12b43ac84410a721584251449b895a126c42e8de30d4a37fe22096c69bc71d3427b84410f1d2176256885c992710742f596b4893712b424d885d888212a2350d66f0d4a1a841198534893712b464985ef10ba126c22c4c93895a324c352874d2a92199433496d30bb521762f7885d1bc63ad476586752d5d378e6ff969d1dea378c33a96709bff20ec417884910be5aa470a8df890bb17ac77b8f231bfe21747344c938e9a5b1c29a849b19255b4e27b8019086212b49f55663895a1d0439f9662889b17342e8844d2d955b46a238172ad9f168c2cf844119615b360e1802e9a0b005468244dd8b4a167c64f447989b61374a2f85330e8e1b5c11491fb0bb611e42b656cb993a128c2548473046259ec2ed4c93845208c4649856cad9308ac24e856cad8f14cc29882310e9a12a29cbd39707fd5b1625184a50e9a5b0e1188538a81f128c2528749281d4e1e0e49386ad8353cc25156bf8dee1bec2ed56bd81e212a20b8c019005605c20bbc01502ed5aee02780af01b911ae2d285a108d55a7e1148534999716942d1859f1995150eb4f8542ad7318943138564ad6f16942cf8441193d5ad631385da908f00fcb4c8847084d5ace2d285a1014e188423856b18b4a16842d1859f19ca110466756af8b4a167cb4e84b710be2122345c76f0d15227e438889ead5b584c6de45438b46167c2a156ab90765a2a86ad0d50fa121762d285a10b3e19f425b885d10c620ec45084690b6e36b2b54c5a50b3e19d425b446b907e1ddc425882f08d6000c213486f90de150ab4cc5a50b425a621e6c51107991576023927d093a02bc2ae823b02420372b53c0af005d5a96056802ead471ddc21c56a18b46167c0d084fd0a8a5a5c432886cad3f21c4420569d8b4a168430d8468a9a316942d194d0ad3721c42a25699814211aa983c0430a06109498396978b42168c09d84d2ad2b051c01756938b42167c65b569180ba10e2b38c5a50b3e59c2b47d217014a0adc0d98774ad1b1db4204568b8c3611bab44c7d91c5154962fb9524ad0f16041e48e2aad0b1d8c2d75683896a12cc609527984a249e2b40c6b10d6e3272b3fc3f50da21d629c0c649270159f633196509bdb02e46f651e7a3ce0a72b3dc6d70a6d59e63548328acef1b4c3ac86ab0a7159d60799224860f00243e987f9060d59c670a9671096d1fde3fb8306ace708fc12089aaace32184419566f8d461a843ac566da4fa1bf431983b2acd705ac0b680f6a62703a498955378c9654dab34c65709661a0a99ec24d2679599e36d93daaccb1b3cb31c441252208c4254533da67a045a942c3032c21374e3b88dd28ddf1bcc37787470d721adc3c78447250911d623a84aa9773144c21844eb8d9e14da043c4eb0ad90216043800101092cd64e28b3513ae0bf45b249df9772277aa16c6030eb128a632d942c93b728a44ed49c5acc60c0c17f89c4acc72ca418089caacc3523c01780f700d60be217dc26505f5597e126961e96272c4c2904c5387820f1c629565d849a10029abd33d022948ee187835a82c7))))) (q (q (q (ReplayFast.packedGroup 6 0x114c43585f70c1e228444e88631152275c1339095097236bc84949d7813619dc3e3886b0bbe17dc3078899242e4814456845320a522b6171861d19ce002c15a44b988a6115484a806d083633747c0924f0212414c25c84850c8d21ae22990448f8f026c33b85df0f8e0c2c8b547c78082106c036845308aa026c3e380470cee177c45690cd203e17dc4eb860f005e2264056921721ee0b8c43548ad8082106c036845308aa026c3e38047115a3f544eb802f01a605ba4ebc04704ce496c16b48ad88a617dc6d68899113a4814454921d1b5e0b8c45682671fc2497416b48ad808e01b420d8cdd005e02b487a47c78bbe1f1c004916b1f223ec401885f71b5a226444e9205115248746d782e31f5e594c7c947c78cee177c185c7d323b61f4204dc45508a610cc4eb9619115a541c8de90cf1d8e3b2c8e38fb5021219e404d803d289238943eb87d30f8e218c3fc88a909720c2418586431a2656547b248ad88a6275c22a806d0836011c87c802f04ce22b287cc0ad115b5a548de90cf238e22b487c5695ac32541a4ebc45513ae4d0434796599526150465e49d788aa1a3c229806d0836426c9a090af2c36108c41988a90c82493c4eb861b20b20244b29909e93af1154852806d08361904927861b20b2427c13380b919ba00bc7c580930212275ab29c267017200bab26c1471d89591ea3e844f19aa095c1c395b38da20dc2272d48b1c221392ad0d5c70b310bee0a2804904d201b420d84c7012e07c40fd82faa5f3147497c40c78ba6031aac9c0f101d611fa272c41b088e11042ed86d309d214d4a3f802f09ca55a405d44e98836111c0c584e8aadb02a43f144e98a6a13a42ed4f178bc217dc78b556b8d4a324a0bbc0d302ed558e16f80ad05ad54e6418883323b71dec45491db0c1d54b61639224832f193c16b4137832e04dcab1447788ee1f8aa95c6612bc5546636786e0aa2f554ca88c74d2ca1539e07782f8a9b305cc7fd547d8d9e14d2a37c2450aea16baa36c875042e154aa10c4c12cf91a0638488b30d014f1e36d94d8a77754e46a34619897e5af21fdc2c105cb1bf41da40c7857a234a04ec3c1061e50cca369426813751243e987f90fae1e743e792050bce00f408486791c4a031c184830b04be002c04d809d05ca090c1fd85b70c320a041a5834d258d133e02e84170eee1dd426794c084fb09f49854f0d8a1e3c329ced21f0c2137f624093331bf9156e317855b09014cce6f6932708f948f6b4d8840a41702cc249847ca41348f4a8e51f78ab6594a8ecc54b1bd9475e2f786bea31f545c3eb4f0d8d4a3c0e2ab84f28913039c12183e90b4a4a1499988292b66209c44b882910b21e9c1818765049a59a432b80e70bbe122408a861b017e1914905968a9de30de417f88ba83bf06bc1e181de9d9f476433a91d68a5b17142964ecd860627aa456c5e705c619e44564ec98a3e05ca572c2072992080a567cacf15da2be45724ec18aae386a75cc70307c93ace1ef840c9d5b0c3c8b44eab846a59ba74cc5a9278d3a1e9ce81af1036206425687bf025e02f47434e758b8e194a727c3030966587a363c6c50d8e47da71ac2ab072d14e612a85389baf070c27185669b2b14643e6421184a6081a08cc0492d29044e08982110231362e1f681810f8535ee5488d57ab262a226a0c761036215ec6bd4d1d81ce596267fc733073133e63b98408976b0f7cb464baf80b61784a954ba78ee2360a5d0c5c30b9a1afa205c77108152d665ca8b6715820bfc1dd8b3705722d62596c3810da21b824e2c5cb0ba60cb4ac3496f92de25ac017490f921e242c017467b8c4e120230fca7d186a0ddc5fd460d974235022ead47d04750316a0280c48b672d6cb238b7287cf0acc9f3431383fe0b7a182c5e90bc6463a17dd47f025d0ace2ea85c90ca50ac613382fa84fb49043f4427b9b464e9ca0f42778ede0e0c370426d87ea0624a37826b8da20db2061d3010d19017ea4f8e751c9e030c781805f1d9e0fcc3aa874507ea0fdc764868d0cee2ed45d7830f174d030e6eb8e4f0186355c1fb83f31a6a3acc02f8ecf0c360acc12fc5e72a9e5122061c05f1d9e0fdc1f98d351d66186c05e82cd1d32375c0e880c31c9e527c73a833700be3b3c2f3826d0fa622a41f983f11de2191417f87071d8207f4ab68aee8187375c1668e99293e39d419b805f1d9e179c13687d311520fdc1f98d351d66186cab5864480bf017c72783f307ee375c13d8f030c520b441658d5701860cdca8840c39bae00f4012826b0f9e1f5c3e8879d0ef60c4c73a825f1d56375c01e83f707e63c0c69a8eb3014230fc06183011d92344496c425f87ee0fcc7818d351d66028420a83b7187e097c11283f507e2365497b81d30272030c3ba82fd04ee2b8213dcdd700be0fcc1fb82b11c6a34d431482d11d660b2c6ab84150142355c01e8025187e0c4c73a8337060a09ac13e87cf001a481413d431387e60fd419343059aae393c1f983f7066e2e6461f803d066e09ac3e7920528423ab418994e71a3a187c3e987f90fae1e7418283bb01850ac66eb83f307ee527c73a838b066e2e6202fce4f187e3a641678e351e06017c68e805b05a6355c67f96a91bad017e7278e99059e3c0c71a8c3f04ea33e41f38ec90c1a0b4c6ab8dd7054654b401e800906e616cc3e787d70fa6018c030805f242e) (ReplayFast.packedGroup 6 0x50647db904525861a3ca43868f2c0a061e0c38aa5143b150467447b7816e0c8a23bd03502aa114c22a8323012602547678fb526ea4b0c2ee90550d1e01b420d807b1fc23e1c3db8477005e05ac05b47b784ea321c4ef8a9f143a09341418eed189641141bc818119b21edc1ae4f878a2e3e1a7f0c323012652cc191809501263ed49ba92c30bba415422a868f00da11dc82580b688ef181c20d802502ea506423b8fe1089e4904a9694e2a097181ca72841b005e05040b5904513be4c2c16f928f03e24bfa81ac32301263ed413a823529ca4dd482a8455083613dc0b98175004a051c0a28141208a09ac98594e301f64bfca2681ef05bd3e1e036841b02324c6470d9613015e4d52767cfbd2682466c7be8f1d207e524c27b850509f61f7419e833302e605d459881ff028e051476791809e3b0cfc2848be086473ed430385dd20aa115420d93a70646011c024809105b20af4a0c868f0f8e4ec478e919a8f8f268c521830314a10c8e7da87e9274e09d411a937508aa01b404b80ef26760c8c129826d0f8d0c8e7da93a726ea01b404b933b01de09d411a87e90da2181c82a845508363e1c81a802f064647e435d8fcb25ea129a7dac06d08aa0a8c001801720b6025c96a845308aa17741518003002e01b404b8fbd0d1e3ed4825505b8006005c15185dd08a63ef422a868f00da416c7da8097209703bc8254fb58462000c00b82a30bba11540368fcb0d1e025c0778fb4a0b7415400182a326ea177422a868f206a0be4b038b510a7e275c82bc4df20894156132802b000540d69ba80b71f0e41543039034a0ab4dd405b85dd08a63ef422a868f05f2412eb038b5127621504824d34129263df2822c18b28f940d6036929f26ea4b0c2ee93a70fd259fc3b49367206a411402383e505bd41162ee83e501ba0b7a81ad375258659fc3b4806d08360244017826d07ca048416f4fc78dc21da435f4fb5ac0e275c29f8b509f0f01b420d8015004a000c77693a68c6b1a9427940b7a6ea4b0c2ee845508360254aaa82a304b209d4a728607046a3e1ca0c8fc708ee4c2c7f08fb5244a18d4a7180b728c53ed6a7280b5058e3ed411d4fe1816202cc31a4fc78546181caaa841b1f0e50642ee809501261154229806d005e1ae413a823529ca09649ba92c31f8e4864136814f29c6148491286332b413f1e1188fc726163f2e36795da9f8f1a3c22080fb1e193e1e22984551f7a3e1a7dfc0b905b111de07a84769f7b5864b0d909d0bbe426a7dbc6b10d6e176a7dac19129c5218e9138f0c8bbb1154229806d0836218caaa82a30c0e4a7ca33877104462cb437094e30e9a1b3c36584a7244a18cc97a94190bba3e1e3478fb51f0e4d027dad65919553ec61ee92d29f274d047c8d6191f0f541c7becf7d0cfa4e827bed1bd0cf2471a431cdd300da3df44314f83896a39e27bec7e91e5b1dc45964f1d834640fa64aca87078229d24d8ca6d06ea2a120c3cc950a7e29b44d88a8514f229cc557824f030d32566168c951cca313c67a818718dd3c364f18e0b934a14fc4f04c598a7e32ca61cc68f15252fa6a14864697130c0c5af4af997f62be456783cb18b11f1e3e3812e96b32d6456783c916a52cc68db91b293ff58a45c849d797122cc417f8b6090c7000c26bc017012d12e65f48a7306f630e2064c9ff141d026e001845508a612e406484d70136275c74f44d789f6142485081471f91026e064809b084e010c26b88631fa213ec0a390aa90c7010c27b84fb10c6051c7de8f730bee183c44e88a91c153b1e04a8a509c17528c6d78617299e3f1a431cfcb1c163e1a26bc4fb0a0a42a40a38fcc819304d484e9095208a17dc30788991142227490b920510ca1e7443188a9115a414c0648f8109ae426428392eb028e3f1226bc4f7026a528c6d785bf0c2e424c6f694cf2506152c84b848509b24a5425b40c989ee042425d80c9294636bc32185ad0a76072c2df90930e0642642cb854b0aae136484b44b988aa114c25c84d693af3b1c418904f0ef64b6226bd095208e108c2fb95088973000c22a868f08a6026c211909d208a17dc30788991142227490b920510c622a44569053097242642d684b7090a36bc32390928973183c44e88a911322194655813508a6143c84b94a31b5e16fc84991d909ad026e418877b0c1e17dca9c904e8007026c25c85e113ae19f478e95390846026c25c89d71e3a3b1c2f095070cfa14140018f8920961f1c79682e320ad000e25c850909f6275c78e809b0bc219f4a838ec72a724a940018f911efa3e1c7b985f71e1a386c3078f830a965aac44c4f918972142427d84f71e3a026c2f095070f8e3e4430e94a3114a485c90288ad2092584c7de4f919c1e3efa78ec09b13ae19f425c85e11e3a413c2fb860f114220dc74f8f8d0f8e416c1718f2c9e3b026c78e84b893af026c25c85e108aa3e448538045271e17844eb8429008e13dc2848505206a49148ea4f918bc2115433b8f1d208e17dc30788991142485c9028837115a41543e38e9f1f093b1e33b85e12a723a7a689c6030d9e113a4ebc5e11d3e3eea25cc09b08aa1a3c22984b9237e19f44eb90fb0f8e3edc0848b73012a283a4ebc09b08a612e486885f708aa46fc171909d2c3236b4435c899114648143ec921d22d51f1e133806d0836011cb5244b98f8e026c33b85df08aa)) (q (ReplayFast.packedGroup 6 0x360c1e88abf100e19f44ec89d5138e26cc73c89c881371dc4001845504ae103404d8239164d026e03684550006095c3b8840d01362ccc1f88ab1094d2cce301844f01e22c9e169812e894f4614001409b800604341f8877104ae10341db84a70c6e114c20d85a9088e110436785eb156259541e8872d245624ec492893f1222026c49744a7883624f45c88a510a822e0425385a9088e1b3ca0c8ab18c4618943ac4a9b96b60bf45954a878afa2dd24d8cb831d2a2df2463d5c329fd218e59e89c705fa2c8a04dc6e70b02091404d935905c619f4867960f2099201e1808b3716662c9c6c48ab08ff7170ca9147f992620c0c46f472da85201b420d80912a524aac07782bb05f200bc3a684e92bc5139e22386db2a890436001841b04ca181c08686b12a6d043622a810d2cfa4e9a086c10d274e1fa4273827d26161cb43edcb7316b60c0c4e644d789ae2d1a3dbc5eb0f671a9435f472da74649341c0924a89cf000c9d38455244e189c8c244d7967a0c0c4e34323a59a176c3149224821b01b430382650006115420d8091012a4e9c077810d1c220c8c0178eed057619b405d956b04f90c8e22a8095274e0434a45806d04ca5394303929f0fd2000c26b832304fa139c91345dd992e2a1c29f8c8e89cf324c36a86a72cde1b7c1b64323800602549d384550646489c13286072ad50c8e1328003012a4e9c3f4818726161b6c19144d7812a4e9c1328003030e1d34336930b064717ac274410d812a1fa49d3826500da106c9bf818902190c2e9eb8253047604bc06791f886131da437041878c4618a499d409b8ebe1604462400380da106c82a8323013602440018186821b01b4303929f004a03bc04a83f708aa0484586814f1bfa02de913827c80070094001809b012a0c8c05b8455021a181c946936f06125a9c13e9333244d0c26086860700da4a7c191809b01de0fdc82a841b029e095c090825304de4cec9b382df057a3edc1f2426f85e20b62086c10d0646026c077809508aa1a3c036942905f21d34af1818b0a6a137c9d840038646026c077809507ee02dc82a806d0006051c0a28141028609bc17c85ff2c8d09be04a83f708aa106c303827d244e4c9c66a863304a650640b940038646026c077809501220fdc05b905500da106c001816f0c0e4dbc9eb8253253e08ea086c10d0646026c22a826f09ee4d740b9426f88aa114c7de9048821b114c22a84e6813711542298f9308aa02dc19184d7013605540368049012e0a7c00183850282051ca1483730d1e01ec507810d04de1ecc3da8807104a32041848323016e0a7c001814502860edc46384550d1e3be2184c37307fe21e445b872d155633d41c1947d2bca313c61693a5247631ba137c26f09622aac0d38183030233a41ae8c4e84df2a6c0d38183030233341ae8c48813702dc22a868f01360a7c5b9409b89ae0c8c17084531f7a50a4137809b1f7a42bc7e7909b0a12010c9529557107220cc84f87fb11520c2432081090c2e4a0c7c5426fa8520b84a83826f204a471c020916b0fa61fe445483090c82042430b861b237109bea83826f061645ac00080411faa17dc3ed8ce684df43441379026829750a4ae2814a89af02dc229845509ae0a7c7c985dc84df17dc13745dd86460b842298fbd08aa1774a8390cd237a17dc435860e8bbb114c7de84550136429226bc06d09ae177419180b720aa114c22a806d0836000c303928d012e4bf401882d9057a1edc85291bd230640cc19d87dc8f6f1a3c3db93411f924254284941917011ede7de84e721aa45aa2eec06d2635139e7de93411efa40fc2849492894f27fc76342c7858e199c99d447796f212c45c8432388aa0c8c9a084531f210c8e22a868f08ee2e4422a868f08ee2944b1480b70646115434784770006062c7e593b088ef02dc22a868f012a11dc1c289a488ef02dc1c284550d1e025423b80b70646000c4f089e3031615047e589de88ef025405b84550d1e148c1c28f0c86bb4f1c0a8924086470a7c9d34187ac1200ba0a5c64705e902de82a84550d1e114c20d93751f6a09d430382350646024c767818709ce02dc98587b706ba05440a5826b29c6129c99386332832521a1aec45520aa4dd41918093030e3ed405b930b0f6e139c23b8453012a3b3c13a82350c0e1774347841b10c612744d88283264e18cca0c8fb7190e338c54f8c4b19b209249b3876106f20d746328807077a52924d8c49d0c0e106ca7189df04da1ae4a0c852108e607dc2cc486388aa0c8c7da80b7261602542ee868f10c51ede036841b005e3374ab640b7830e0c8c0498fb526ea4154036841b016e4114920802f1ace538a05bc32309ce114c22a80931d9e1a3c05b84df1955139e191845308aa1a3c0498ecf2cb102de0c3832301264154036841b005e034c05b418788a611541918093012a3b3c7da860726ea177482a868f00da106c0c384e70f6e15043478eed13c51ede01782d91dda0b0ca0c89de89cf115461c418788ee114c22a8323012602547678fb50bba415434787b71f0e05440a5826b030e1b3c26f84e70dc21da425c859319564afc6078a9302ba401a0c3d4e304ea08d430393750d1e106c98584a7264e18cca0c8fb7290e0ae40c344b9897226c41bc837718053e1e767868f208a3c348228275046a181c9ba841b05064a3c25392250c66) (q (ReplayFast.packedGroup 6 0x178c2fb886b0c210d4e133826505e6088ca3342b19322093c2cf894121a2099413382b1131e0c0c1c593390f7a523c179874d0caa037ca20835312ad0e2e4a082b1131e0c0c1348267221e0e2c874498fa1f6262a158c94113220ac4134826504ce523c93382f30e9255ec4b34963a1a20994133926713250ac612790d104d20c0c158933726721ef44b18713131e15d42b9891d07b626523dec82910b21e9c181927b170a01ec219845e8563434413383b70562258cb0182d7017a18dc3de4991928243444c8893b21f6267432b85a504d209941339529291e0bcc47990f70e9a1d2406f822b044651041da895b12ca0d4ca33897486a70fb4134826504ce0c0c3b2824d221e43a485d839106a30e4c1a88353258d43ee132826724cd43de4a090d121f643dc47950fb9282434425a84b3132143e6715933721ef12bc47545c98bb2172435f42b184d2099c1d683af04561d2415850f5928e253c1de8944991f093464750d5877a5972868c0fb0cda0ac2867c1a11d25433631b93e6a157193c854d5f127cd429e373939aa14309a413383d926054266134826707ae30e284bc0bd27cd416e06c9602a0ab0f7c825c267032d412613390332be20b5281ac265216540ce1338caf27be3b3e15982d699ff1dc4b2a472b99fe0d6a389c1c91d9d1c46389872b0e21408e0ad815d15a53f8618f83b49f9714649874fb58d0e1a24b374fad89fa41aa7c9c5f70bc618427c8c5e90bc241ba7bec0431ef93e1e36686089efb563c2144ef9878e2c1a678c5790b0615fc6784db39b664c2276dcfad235e07548094ecf84d2099c37f83b49d8f090c12088e6971357c4b014b8197022e244e84eb380361acc35d8eea9d0f093c727c4b51db538761c28bb49c2f1dbc98a4e0990fe4e3445f4d898da20dba673c7790105338e90d8d4e99b3094c06c962e99ab52b4441476d8eda3aca666d037204613f48e04c8f8cae393a643c4f92041320682f960f22352cb63b0933c93130e14151498385be0b641e882ca805b1d9417f86848037006c016490fa5921a12016cb2d130500a69c3859880471dc4206401b805a008c014801b131214fc4874c65845e1d62625c51d02e93126368836a987306f41d64c038402497a26cc5a30b4213624d8c771254d24f64d8893c97f300dc2f3954f22d52e563b8840884ef1b4413b4b83a4aa10a25bec5fd2bfd2de61e18e8686cf0d9c14d4b6583020fb49b2943c96bb47fc9544b59a6f6387a42ac3df05bd0f563b683d52aee4b7a2aad35110aa15525a5c2b905a92cde1148221040d2cb63679548965309441de8e94964b4f949c693be95db03ec91141799d1a49340a68178959f0e042044a9b87021b441b68221081d275e2e185cd01851aae35584ec93630f24567493d959e2bb45fc49258b062c0a462c9d506062d8a191c5eb06451fe61e188c48e5b095c20745bd95362732272c3d7262112860e295e8883709142ba9304865f1604122935885f718c41d082ca821b2cdc59e409b927a249417f8930800701b422a8003021a026c3b786930e9a188c32f952b26ea17acaa282fb01220e1c2f5876f254e0b3c169893509c90bee001809b08361154086876f0d26193c2f5866100da54ac32f86230e9218dc229872d0a72025c00a80191c12381ca0c84a70d4a166c11482210ad64f044e683b716e237ecb0e824f23a246ec27d89b081370434001809b0ed20bec19786510c962d44b0385bd0dc20e1c27384a08b7b106c36788fb04190cbe17d809b00da32bc3b48b2d012e0f7c00a8017008e549c20686b1043e0cac96f42fb81361da4086800300da106ca148d130d6217ac38a872305f64ab420680970446089c00c940f06450bee001809b00da0434a148d130e2a17ac358876908360bec077872d05f10bee3fc9537259a3874a07409b821a026c17d85bd065e1f1a3fcc7f912790cbe036810d05f650a4689809b0b7a000c04b80170032011c024872d05ea0be4167822b0446080c11882b913ae08c415c82cf0c5217ac36f84a706de4a3c2e6832f09ae2d64afa8abf86f60ddc5a549d78dc20e1c74683708e5b188c9ba95e30bd6139c1c345bd8006061c2f5872c85f7026c55f8b352c0e2d44125809108aa16f406c939325aa2ca417d8b370ade0f1c1bd962324f10bee0868b350122581c5a8824b01b211549c992d51652522c708825300f60824102815505f6275c59b837128b20dec59293ff10492ca606f82530866106c5b28b2912622d7432c947f095e2eec2b7857d286a2d7a2dec09b157e593cb03858116a2092c03d8b5b07922cdca2c837b02b2209441487b50f7e16f40d34b37968e0bfc5914abf966e2e5417f8b6693af581c5a886cf094314fc4eb409b8006026c0368097008e1284403c2d50c0718a48c244a78836111ca97947c8943129c036809b012e012400c877108aa0fc4086800308a60b3c1e88603157e088c940823108361b745588807283212843db947d2bc52afe1e8877107e22afc20286e126ea59bc3678c931c2d2afe3b883f125022afc3119184966715044ea4abf88361b74403cab10eb217acb3796bf0e01180e00c80170ee22cb41f8841b0b8617342ff8443088e180c46987592b82064c3708893080a1afc2af823a894f01b404d809700921dc408680030c6e089c11c87530a0235e420682f9076e) (ReplayFast.packedGroup 6 0xab403083110af6057c3be884b29992526327894781ba4f9a489c2b11226253c0cb83b707ca251c38982fd0ec2388c4a488230dca15ec9bb51c7832e0f8c1f34d158bd65672271c4e302d6148203ac0751a2947068198204a37f431c10251bd81f200ba8ddc0db01a63b628dcc7250d4a518496f51b7896a093c97151a38966468a369c5311b461b4c1954167800200340b343a387460f928d9c14303c605ba8c1c3e304152df602881470a2a05d2421c84316f94606352851325b91856a608777113252e2309c6150b62184a87dc03529d1127e2ff942c8037006c24f430b80360c2a191c01b06453ede00d8fb6a1ef006ca9b49d78036275a87ac01b2855031e00d80c68233006c08c50ef8036506224dc01b0935337600d8cdca1d3006ca4450e180365afa23cc01b08f1030e00d80c29bff006c6ff50d580364db2868c01b2cc1433600d966aa18f006c9eb46ef80361bba861c01b2715426600d9680a0ef006c9c0507380364f8a82dc01b27b9412e00d9550993b006c64e4db9803636e2776c01b1dd9412600d947e9dd7006c775503580364b32819c01b27ed3f8600d937e9e0b006c98048d38036234a3bfc01b0efd3c0600d92a09df7006c8ef420d80360832777c01b23f13b6600d91fa9d9f006c8f8402f803600ba2edc01b0bb53aee1e094328e572094410880b10261caa755c647266658f4b3a4e879c2202ea73fc3dd032d39960cb90a107c6245a67dc65b19f5397e2be870c86d30ac4170826904ca174413383692b0e08a43a383b49c9300fc2124de98d9e554a632c22d18c9369613482652b65358e3b090d4805b19640164c03808e300a625c049189524f61fc893c9a830f649d74d2b879235025c4cc3f1d551a862d486a08f1302b4aef45d98bb21e22567c1c11fc127c63b88ace933b09447324993849a4a12043c1c3010d264620e8da4930b107472f4977883a3aea4b3c41d1a55257620e8f0492ab1074780494d883a39fa4a2c41d1bd1250e20e8d629283107477d4915883a3b6207bc01b05c20ac407b48ff848a4c12088c24f022123d62bd94ee919708fc9a441e1849207823c4c6d52b9d1b262d186c8872709847774351a64e4ff2173c3e3032f264c47a819711960f8417382e985620ba417e830112ed0ba64f882b085cf099c16b863705aa23a4173824f049a25d2173c2650f1242cc13390e1130a392405e82e705d21d8c3b2897485d325dc3b3899c85cf0ac4173894107260ba41c8878907de0d4447f897712ba14ac4ce48ff8562393c4c347898f1223d682d819690d703c43f1472f849a1e848fe9287104e22fc397886a8f13264c3c4486b85fa100a3c4c19711960f844c882b105c221ac1dc894b11c225344ed8251096a19643c4961106e623d44a1837911fd21ae435899104d2099c4659303056223944b3894512ca0bf41268659096a1e24b088375122921ae4c8826904ce232c981895510d625124aac9910562099c1dc894b11c2253483989549323099c15888e712ee580c16b80bd0c6e25d44acc7631d0d2556128960305ae02f44ac4197a092065c134826711964c0c4aa89191322257a4aac19704d2099c465930312aa245c1dc891292ab09a413388cb2606065c1dd83c51289065e76789551282065c5c480ff12d640cc474419784d209940cb90c3061e40d415882ff132625324a8d33925120bb20cbc951209641dc4c282b105ce0ba42cf88cb07de099c1c8830f06a2065c839507784a2093c122891920662372839c7631299412e767895104d2099c465930305620fbc13289651242256c0d7898517120b5c81989930c6e25d44ce8e8104861d9432c82ff083a42cc17383509d9f263c49a4993a096232a295c59f05620fbc13482650ece4ce44148821043a14ac4474951919625449568b8892a32504465826705ae193c4a8896a93230efc4a3495192a20eec48d49518562099c87082ff13152506134826711964c0c4b0491f92c6247c2b98920922b263c4a84789904e225c41487a70562099cb0687891c6523e6410928710520fbc072824d117e0d5410e42af87320abc1cd48db8ec20ac473e88e89197264449a9555131a250447c909911960f1c87a48cbac0623e40e5876106e6099c16b8637122a1b9c38588cb1056236c45b4915a132258247cc3731d9e23e413382d71eca208c44a87610c6e264c38548f99d9e26144898383122a0c3c47c89169d9f0f1c1e4891291f3426448d48db849a092446d80d911f1264e13482670dc61b9c1d78960932325044b5498f84d209941c18c48930b0ac4134826504ce43bc88382e3218514ae36095b6891b169442983eb0f0e14ac24649638af626124a0d03304ce250476749598c6e393a4abc3851729254e12a93d28f1318dc05e82dc855f0abc3c449418ee6360c5c4493f817a4332158c94104ca099c95582b091eb09a41328c4890d70ee449747bd9fa20cd483b43538a4e23ba158c2b11282434487d84c2856325044c882b12a5243dc4b184b121f623d2158c941056254a447442b1856226444a0826904ca099ca4782f30e821d241158223076a0d4c4978931081a24a46c183df122239e449f435392820ac4a47874d2882099c13282f304460d4ca338952871714dc4ac435392820ac4134948f0e92099c13282f304560ed41a9895f128e0c3c86390732306)))) (q (q (ReplayFast.packedGroup 6 0x7362a78551049e0ac4072830108661d8c2cf82b10cb20fbc134826505d21a1491088b911621b042938e57250e05ec0e682ec85d3177c2fa9231055f226c45342ad88ce093c07283010ec619649588b250fe64a1c44487a7116251bc08b94390d0a00cc2ef953e842b10cc15883010cb20fbc13482650fde1a0c9e888b90d82149c72b817b039b0d541b8838a82bf06d4008806103be4cd401082b106021d8c32c81cd0fe622e495894390d0a177c0af41df83be065a0e6c2b1032e07340efc99507be25c20e6c24f01ca0c043d38115022e00cc3b188890b5e167c1f79335170a02840ef85290a7608740e68589055a21f20efc0e5060219640ef88b1250e4ac417694cd242a49a20efc3010cb250e4342968b242a53020dac061032e23dc0da83df11cd076e26d8532836b018447b88eb00420ac40088659032e0edc17f90f926720944b0f88291042209c42c9287112e4f149df802d0bbe0b9c46e857502bf533441d920e80c3004401087630b3e0ac432c8197076e0fbc03088eb02be0bfc87c933904a2587c2be85730e0a20a441088ed11e2223c42c86c1271210cc293945f11dd057e4738e7f11ba06d44708e7911c90186010801100c2093c3b182b103be393c07283010cb21a0c45c87a7022e00cc458928710b24cb42c08197076e3a540ed815e83bf077c31b82b10b02425c61441df85620c0432c80e50ec6057c0ef934d05620c040728659049e077c3f982ed256218e431d87630b3e0994157885b0f52045c08a807b00b6085415288d4855f0ac418080e50cb2077c3f982ed256218e431d87630b3e0fbc12d9335170a10540538063055e08549f28c290f4215cc382888f0f0a1b143618842855f0ac43f992b1266a0c04072865905da17dc31d91b70ae6533444d8848842b20640cb83b705620fbc12d8033277638b4373879711225a3c15741df8c72093c44487a710b251d408b811500664cd405095ac82bf065c48e83dd12e1055e31d83010cb2093c072882910421e9c9438117022a4ac41768033013e17dc3cc4061856200441808659004203943b1859f032e0edc1f796872cbe525487c933912a218ec38288291042209c44787a7250e225c2fd887f256200b4019809f0f310086008802700c223a401580210032055c4b7406180c200440cb83dd0ce257c41f3406180c20b9c48d406191e6065c03081cb004e0064391894682af0ac407283010cb2065c1db815e80c300440ab897b133e169412082b1060219641f7826904ca1d744b281af0dce23644a58061017a4f9c31b87ef2cd24f4445c86c11cae05ec1aa837112b5057eb2f893f2929055e0ab90a11319055e0ab88e102ae1c0c0e5819707a2244a0abc0110eba1c4c1c482b10cb219c40cb83b707de0f441748ec702ae23ac47888e70b4a03a40d886e50af64e6420085550c7620a4410881f10b24a1c44792f327124efc2fc815e82af1c4c4b1838900560084013801902ae25ba0afc6990725055e15880e50eba19640cb83b704b6597ca4a965d0c7202fc060882910421efc3d38859250e055c43f92b105da016c96587eb0f06104c5c288d68023065c1db82b10022057c1a9852b12ca248438983d1214209044cc8975133e252c37282fd042a247c9cd863703bd14ae0cb852b0f461eec1e8892f04ca26223ddc95f0e2642844b9897926f2244a3d1c197076e0ac417e93370b0215d44b087132142266a295c197076e0ac448b8e650e260f444918919123e0bf499b435382be004446e88f311ca06d638988f1214223dc9bc88e082bf00444c58197076e0ac41f781b506a6237447588f3048a06bc0af85a501d2239c99c9337105215bc2c085750afe216410e88f711e223b49e293890a521bcc231935311dd0d4e008898b130e1e8c1fc905506a614aa3d1c3890022065c1f280112156262a0efc2b101ca065c1db837507fa20a43d39097022906d600882b104ca06d417e852b03be24ec4c489748a57099448c89891221077e0da898b03be41541a9c3531cf226321a9d3ab129d077e15881b505fa00444c590ab16b225e20dac0111316009c00c88dd11e6057c0da894911ed06d61c48eb9032d057e82a88e11cf223da008c19707ba057c0cb83b70562004447588f311ce169432d876726724cdc41488210ade21649e2938908c60b9c47b857d0ae623b447881bf0e26159c47284db06a60faa008c19703be1eec00883e3133d00460cb801107c62652008c2b1032e0edc3b38e7d267220a43d3887f006620849438859266e072c32d93c527124efc98980a10022153c3d1401180ba10540cb83b7267220ac4108767049e167c15880e507de096c39d852724d2211441f8011109653340da87870a5623e40cd89028f77065c1f189788f4700cc15893c5277e029c91c94cc855b1e7c065421592b6263c49d41df832e0edc15881df12ea1d84b2e88290f4e21fc03d893b04ca0a920efc2b1032e0edc3af896b26724cdc73e8829104215cc3d38859250e21fc019897b03b74f149c493bf2626533442888490f2a20f4a8e853f24d1057e1588e7f02be0bf44b5415f832e23cc47383d707c6237c47288f711c21b9c0af898f11c5057e0cb83b705620dd4187821510f101860d782410b4a0ac40728197076e0fbc12d81150f721e843d192871026214c3dd93bf2626389c9e281df03b6) (ReplayFast.packedGroup 6 0x8ea20bca830a762a020dbc1b7082e2dfc29f8b7a882f15045c341b79492292c29d8a4e80cb19e45fc40078a02001c2808065082e06dcabe8d3e836f13dc28081b7086a169ca7b8d78882f105c2808d79036e384c21a4417882e3512280c06500861554a0a85008aab20c43bd8065161e140220bc41700c9140e2a08c20899b12d45bb40658f32376c0db84350a06356c7098d9900ca1404266822e8a07001c3cc8501099a01941178dda89ff1f443bd9540883706c420d441780ca2f8212eca6b0a7629a211ac79521f501960db84351c621d2c03287990a0213346f88ddb0a061e82032c0650aaa14042f18743036e10d43928f210b2e14642f786bf0d4e1fac68c40658aaa08d428087530e96010412e81b7086a38c42d385ab0f0a55a46df84ff1a423afc75b81a100ca105c09d80a10ef21eaa3c2d60f1a42356c76981a12892498c3d5455589fe15543a98d5b0a02178c26686110992228a2aac743036e10d428082350bc613343928f211c62165c28c85ef08a61afc30886a711323a142aa8777091913fe210874b09fe1f523a9c7850e851d2e3a587438b2e06dc21a87bb0ea61d0c1a08d79000e1474625814502e607f46a847438ea61e44751874309fa1e643ea8e9c8ea714042668791036e10d46f8875309fa200428c87a290031eec2cb8dd10d4e1d4c3c882350a0206dc21a83cf0f3238042ef8df109fa13346ed8801008610a441884550ef6552c6f548019be237847008ddb091a17940218b828f77165c0db84350f76346c6878d190682342428e81451c1e001c68147bb8a02165c0db84350f7620046e887530d4e05541e787eb0bbe3802400c501099a178ca8047eb8a0201942668d79273a43ea3ddc50100ca06dc21a84f70a3a14646bc90fb0f2a20e44608ddb06823a723d6c4fb0fa91eae01b805b01051e460db8e310869165e2cb8339066e1d4e0db84350b4e35e4003851d29ee35122cbc30d0ea629343a9833b027206dc21a85a70a0238c439282351be213f436987ab1a1e00d402d81a121f61e443ca87ad1072059446081cb1bb614642cb47ab836e10d47188df109fa1334a3487a39bb61e8602185e1171d1e660db8d3908691e160db84350e4a169c10085988ea71d0c3a5c74b1af11d3e00994248e9706dc79084348e87364c0db84350a3a169c00394f71aa91bb602484c68dd320ec4328800839b07342c0857315b11b4e292848d1e1e52da360c2df05b20b041f2465b86ee30da2d4c04902dd167604187ab02c915566cf833b1cf5153e2b98aba8a9b010c0b491f508491236292926885cf0b9c6624465aa4a381211cc83b299908be02093bc844f28642be8a26836f06dc11385a90d7217e2113c1b70b4e153a0dbc6d318f6089c36581b6844f11943698c7b181a1b0462f83b90b3a169c65b856f044e08bc2d582091d464a2c37441b788ca169c65b86c118be06dc3698c7b07d2167460685ab193e16a4658875304720f8c65f87610dda48945e480e90cb61d0c2a6848d0aa91d0e3a98239244a2f247308e3f05c608d2376c3e3197e0ee42d38cb7036e1bb4155839b10261556548882128b1119623286b90aa91b063698c7b0b3a30342d38cb7045e1b042aa8b0307b251e41e2959f1d461ba62a68ea08d831ba45e486d318f616742d38cb70ade089c11785ab07ae4fac1048a0d25160bf43608e608dd31d2c1179605057251e42aa459d8b3a31ec369c743044e10346c183df0aa91b2e1248a908b3b565c3658c5f181a16a42d3859d197e1ae4b2d459d87720fa42d38cb7036e1bb42d58c9f0b5232c43a9859d1522060c12494591052208410e8e5710264d0c5e446cb8e9608bc1d883d907ae1552361cc4306ea3032360c54d1cb11a66508857314151a162b98bc68c8b31e42b98c7e8bf72dd42b98b6e8bf34a5454685411949162614f94e68aab169c2a9c551197e32dc2bd8b028aa314a458385731601153eac8853f0a572a542b98a8e8a5315d42c08cba899f077c60844658b4e1194233c4670afe5762233cb010ae22bf2032c05b00ba019212dc05d04b511965818e391951104e36686cb0e9a41dca4643938b061c321c5d5ed21a90d5629f84af2b690d4e1a984af153e14eca3e8aa486a72a5c29d947d15310ba600a929a85cf12c42598cde855f011c9f942ad849605642c0943f2879096e29281a102761514436877710ca3a0a10ac6d3031614ca0efd5b11819073656d857b184d055e41388970eba196425a96872872055c34240218ee6057a008c021002206d633084bd2ca1057e33084bd0d25008649a802102be09941518385032e0edc1f380bd12d6236c4c6415f832e1c8c17390a880c3093c08a4021895a0044010898b11d212d44c340218cc25942008c8e9002225ec25889868023065c1db82b1002219640108061036a0c0407281cd02be597c99c89511042209c9438897256200b430e85df0bee0abc32241cd849e039418087630b3e196442d88530fea1ea445892b105da045c08a94390d0a016c019861d0bbe191445288ab242e48143c9879d1a8e354c0418e2d035e362a0afc01100c206d40ef8021049e0ac418087630b3e196499a8b8502be0734996854f0aa208520e6c2b1055a1194233841501ca0c0412d81cd255246dc614874f110200cc02e85df0bea21d43229253114a1ba4b4784cf0aa5)) (q (ReplayFast.packedGroup 6 0x29260a6823a92632b645ba481b952229dc54a881b147124b65a78a48925324a4496837512612bd63248922927724ec7324ae995d22bd460083bf18a92bd666483c517e92ba657a8cc915d13ae60e08fe09b3f0e141f24d7984920f1c3b09396927749cc49d8d79012a0b449948eb89af3348449d4b5f8ec2566c45b4b27968a2e4c1e58abc927749cc6cf963309822d7c48b8e11070e095c3a1893b0ede1a4c3308b272bc635e2192c2c1064a0ec274ece9d1ed53ae6260845f1d6f538c1524d519db214d25afcb5f012a0a946a88ee69d5b092c53e4ea3816a0b2a274c02b09d13a861d382d496a724f45a94b5f89822d7a74ed1b5211e50bc8d64e6f8ede39ba74ccd330afa15fc5834e6f96ee1a3266ac75f19aa16ba6cfc2d327be0e1a5afce6f0ede49cc349865f1b3e04b4169819727be32ec521854116bd398629c83869b3f3a6449a8b27aa220244939864d0c921dbc3498e611af24a9c12b8d9f164d3a66045876f0d261984af188fb1af1275e367830892eb5554378c76b12ea520c4eb86f11f6d3a163918196952f2a5c21a4e838ede275a73dc6a502a50e7e1068715086903561cf8328819f033c06a802e99ef06fc67b4e6f87f20e1a732c4c12a2d39863b784c116ee1a4a72cc4332711395e22190e89c9f1d243944e4980d63e1a67bc22d18ca06f467b407587ea01d26bcc65f012235e422c46418bca49243204695987e1a5271fcd2702da381271cc7610e164e54a2c4e318a2651f2713c1970412082c02490c69c1f37fc2b34e05845202ec77740c5807e03147244e01819e03546f54df18bf62dc2478c3b3038223c41d7460d8c1a07426f5c3f51dde00bc11d814d06e137860c9823a969f2d7c1bc8b4e971758b463d4a5396c22d8a4a7cb8b14a614fc5c945798e86253a233c467196e32a42bc8b028f471e8cb3d85da9bb71784a854dd180863dca534c6d714d136fe33196169b3f13a48244d99a0d244ec7fb8f1d223d364e1f9823a9af332ec3e64d5b832e3eda58dc57116353556224802e814f188405384872a76392a6a8d42129c535162f085df228534fe8248efc9a73010c7e04d21812a58ca68dc1a3034a3cca68cc62f09552d86521853f16c1343e05784aa9a13014c82442a185e20a82162c2c50cdd340e37f93ac99ef20043804cd78bd6212435f4cbb8cba43ba599cb331345064e00e819299174c3414e4c85844a08dc0944c838aa25922625c441098530de12982049843544c1954bed824a047411d4bb98bc6058a5c7c6d90869259600e8964970f291455b8159167d2dfe2fc8ca896f750a42614b77870e4dd24cad085132a402a5a1ca3f168a14fc5a14b0f8cc60b8415883f70ede083421a4ad9956e206c5aa4abb80061162558c695053508569378214953f054c017465b9802196c5414a998c4a1be42ed49658026259254bce990dae176a540c58115a5292e8bd833b204d105e20b8a4a94d3111c3044a4d896231ca525cc832526321220bc4170a8214f46454a278982096250cc45d08c212f49854227844e15c42b98a1e9427092c4d449eba6d60ed437e85da937b284c2578a1a8db31b6436a85da935b07942ea49a19bfe15aa4cfc2e10562266e335866721dd26663178434932b0cec8b7498f8dba1b7c21a498d8c52176a0c9c0250325262650289ee92f703ec261426380b6098a4bcc0b101f925d63a287550d1925ce0cb9073076525c69ba948c8c0b49ac8f243678c0a0d9a4b7d4e308b9259600f90d092c71d9c0f049618456088c103495f83ee07ac11d42358a1206846ea8f7d1072003411a495ba64e130a4a8c33f297d253e0c9823a864b0c942ed4597841a165a4a5c71b0f211ffe25584c28c7f1ffc31f49498f22176a4a3c29f26b504be12b812e927f0d7ca71492f812a0aa2491d5530bd6083248fc145005d107e0d886e5083d203e033880e8f6717bc28987b2923b247448f89a702c2268248fc15b02ba26d248ec9ad13d605644de4919867e41a2164c31f059200ba3cec79d0fad245e1128237025d244e8708564922341a419f9159229e457483481cd29b91e7601d87af0f3a3c1a481c15307660ca247cced90a6523de30d825e91e7186c92348f18d520caa477c7070c8523b6870856a87570eac16548eba49a4d2caba485790ae387a474c18902a5239e1bb8eac838b0b140e2939e91cb14142a24073891e4c2a037c07300de08ea471c1510d5e352a27ad477031213d2470c5ef1771237e2fb8bec91bb078c11d48db8a3a383a46cc535031605d246bc0490aa923569d394e30706492a468ced902da349a463c24306f6504a45cc255037a0f4c101456988fe11f43178568913708ec86385549123145c3db46db870a33e203ac6db03224f6c1ae802f2092071411d4007800e01d243ec00727e50abe00382ae893f001c24f4851800e4702424c0071f69210e0039678903f001c4634801800e2ac2185c0070615175600385d48fd7001ca0747bb800e3b8a136c00704d91576003855c8f47001cb3b47a1800e335a3ccc0072b851e46003966e8f0b001c8f3477f800e59fa3bcc00719ed1d660038e6e8d53001c354414f800e053a3a9c00720651d2e00393f48e87001c96746f1800e1bc234ac00725c916ae00388d08b4f001c3bf4597800e3c022aac0070d2914060039218886b001c3ac423b800e) (q (ReplayFast.packedGroup 6 0x31ca458da5161634ecaf185c30b960e7c3fd51ad870e589c8d64b0b86ba599c5858e86818f3c3ca7380c70cd63bea274c74d10d6344a185c459213e08e4132891700d602443f493a701de0c2c91386072b461b4439691db2c120b6416f802f057a0ae427486b707c9476e132916f1df501d603a8269278d46b6b11911ea13f427c8d64b6583622d92281c53d0a0546b655d91ac991b12942519453044608c4646500b8ee21b4480551ada35a427e229804b0022427c49cc93916e14766318862d131d47461ce8e8c9aeb24b46ba50a9a1523fc28e0d4a9131d23d60ac88f4a37326ac54984b5152146b611c8e7522fd468e1fa86d11001463660789e9096a30328bfd13b2c1e41a2819c6df20651e8e9a287a29c233844a2184a89f1f3e3c7ce8f950da63e828b7c5cb030e4d6a862c045218943e611184aaa1eb11543ff4b8f87ea2e3a878d1af1f72074c81850938296424a597c6b121ed28f659796070a8228f49d850df8ca20e7a23ed5c508fe11f437d898ea15313f489e4a27857a289a7cbc0451f2d2aae892911f224642a488c4a1d943a58ac5554a1d8a7a2872868c43529ce0bea462c7c709ee150446293b09ba300fc6e850c5807a01047bb50c3941a327c2598cbca15706f475150a98cea574284fc6cf09d65194a4582e8a12737b478a8d348877495421d505996562d6c5b98a451de22d32712c5e31c49026e787809a9c93004404b8e490bb5414e0088c9315da130a7d6cca9140e12d46554b1d85d21d2c8688b34873f1da41cf4b0b857e00ba4e7cfad1f811f763ee85091f8127062fb87ca899b2c2c4e084b1163911de4e78477139e468c266502d993a12a27f3d03505f13ebe7cd803b1fe13e5e01f8f7e9ceb2dcc4e684b516e139865828afb095e2c0a2a6c54d1cc11e7644986948a9b15343ee85e31f363fc489f81d50f3915367bf8fc120c641b40ea854c9cc345043ee906e8a37446c7cb912321be178401f851a85ef526c035949901de0bda513c2910bb5212688d87dd20bd1e362e98e748e97005c9764307a74e181c1a8423988b60ba411c83070e961dcc93f93152c02575a3a5c45b00360c1c22a80110ede39bc3468da31976108e5bf85f9196214f4548430788b6006c11c82ab08ae115425682e900221a2431482cf0c9e1934a988923041a212430492fd060e526415c83871b061762183c45b00220b3ca9886290c9a1a2442490770be2248c343820d0c12193c3388da31e5a0c1c1488cd709ee108a2afc3c716bd108e2de90971262376c1d1cffd20de0cec88a430786be1aa4304423985b21dbc22d801b097a115c22a84ad05d2004433886370c9e381c32486870c9a248c10682d5076e0e8c1c38e6107e20fe41e884050e9621244c78cd710861c0483b86090dc613dc2a5855f0be2526443e82e100620c1c11c432f8bc21e32183c32f060e108c3fb905921e20cec7f34423a13e45fc19d902c860f376c183842320a61fde3fe920d2999108e2f187f6860f424c1838fae847313dc11c832f95a630341978c108747116c00d80110c92248c3b7864d05aa083434382e9097a381c327845708aa19c41fa8da31e5a1dfc4248cd720ee182427b85f105220a5497e835f06ca03f41d1823b144e0f5c449854b0b7a108a850c94f16be294a211d097047324c47c884231bb620bc8a9823921d5425e6048c0d20ab14fc53243a399ee0e8a819c6dd100243ba065ce2d01960284873500b870257ba7dac22104050b2613382c887270f2c1c941578606055a72fc75f1cbd3ace7878eb286473c3c1914ef184923bc265dc65f19753df62f38df49ee7143c8dc44e38b1a138a397c2fd0e5d3c86a4790f4818f17140634eeb9e1e3baa469cf0f11a5035635680d49e3b189cac941c581e6071237bc4b32669021e37b80869e1f54a40084f078aae14342e28481004a171c2794f018126023404a8011005d1a5613a869496cb08fc5b244a7894e13aa244c4b309111a063ae86809de3196477848178786205a773c45b252d3b8e181965e9c130bf470444e789ce368a6dcc1971b711e762a690631f361e74139454d97c2153409c905c949b27ec5268c7a9b7f2d6c522837b167d08be2fb822e855f07dc0f582ae8c13193422d801120ee3c14304401b8d1e1934324864f08b60ba4008876f00363b7c34985cd0cc236fcae28cbb10ba1edc229800325ce34ec273947d16ee08a429c856d0b362e1c7fc474b8b52050c3a54d75a232417c88d8d751fd939ee07e823a864b07041924af981a600ba49ecfd50676431249dd06520ce410483480a720a124c67f890630676442236cc93d15f117664988b7089831a9c73d445b92761b443b786d90bb249cc26094210d26197c7719383025a560c0cb837119764e9c22d4ee38ede1304349927312761b4436c85d926e602447718dbf01a20b4c090811b032e37aa771c93b0da21dbc36c85d90d26522c6df83709da731fc2c08aee9d8f0db4aae8eee8ad715b42b5850d0b353a1e01790491d0d3afe16c82cb073b0b641ce82de9ccb191c16c46d98db249ca690d07f0faa463236cc64d04d21304353801a8bb324ec1c1893b24e619243268d2101ae034416985d9032e41dc36c828b21853326aae90c2969f15b428688ec95b30c3c0d7872a92eb193c4ba46c38826554a32dc6c30cb50c960cb83250765) (ReplayFast.packedGroup 6 0x1acc35d86df0dba031ca5482e90046000c11c82c88903178c69142c98022130c64e8480818b0b6416482de804f22e41ee95268047031c0118015003a009401382e901d6049c22a80c50a9a16a40ba90c719d2374cb1385171c8e52bc2ea454d818a008c17480c708ae00946748c571ba621220ddd16f18d10316063802308aa0ba409380ff003a115c0758027004a026400a81bb0b5205d43ee81cb218e13dca548da304760d841b2951b1f1e031489b8427a16a4424369913c8377008c1748239235a1cb46c981bb00460ba43b8872d0a9a031c01184571f7a009417484550e5a315c55784268a9b5824a4c41bba35a08e40638023004a0ba422b84550e5a1dc46c983f1097e049c07f80eb0d721534ad48579118606ec87c454d89ee1b740128c57155e009ca2f94af09d6061c2878229017622ec8ec90ef0be215343e589308a9b2abc2a6451b900231a223dc82f10ca11b20c3c62b08f5008e0c38049018e008c093811f0116146c4d6962707e2140446b8e7f005d26b60638023023e049c0c3808b08aa146c3ee80490472391c28088d7238e00ba3eec049070e0fc43b8840d0a02235c4d681750d9e517c70d94ae8a37008c06384550116061c0248127023e0fd46d1850111f600ba233c2d923b2260a0c3c0c708ae33a428d8023030e374c42481c38d4e0e74194418799d2146c0c38023018e070c1c34427884e1f720e1c3f10dbe1b74093811f0122022c22a84bf08fa4f9c0179465029e2dfc6ba91bf2cae119c0e185669aeb103439296550b3533a60638455218530166e185d31e0524b617b92aa8a37061c0638023024e047c07f82390122022c6028d931ba6146cb138ce88a3735d449682cf0a35364e36e838707e23692602cc050c9614b2602c6d107ea461439181971c2237aa466d4a92382124423e41878046022c048818727ce00bc82b893883730fd47778b0d047606e42cc4187818e008c08f81270122022c35d86b9095a08e431b8c6905662efc3128187005e47041368dd320b122ee7de8aaf22823e947fe916308525014466475398ae1a9c21dc14d0292364c194402380221d2c21d83f1117616a412a875303ca008a45dc43b1176392460291da884f24c41d1842710621dec3e594b90bee42da8edc771018e115c7de874b18ae2abc22a87dd12620e8c21388310ef62dac498850929723fca3eecc0714ca1f746c190231fe143e62cc8b12980b10ec3b88c0521a3546449c4c05818e115c45d8e490d761acc21d83f108aa004411c84c3193a263c2ad94991f0e176c31882d88ab72bb4999855b18091206275945f046212ac31584809f5f0d048ed4e4988760fc406384550472346472490d1098539261f886250c4614b44c78fae9a331dc41f8801118d2172c311862720664a0487c84c288db4194835846d20b922ee796843b818e08e445d91e725ce130c97e84551a324dd421d8f870d761acc97a82d89a33012404b806725ce0044a5486bb0d6632747248d19131d479e06388bb235a115422b874b21864744424443b818e08e4261848508aa115c57691e72c4e526421d51e7818e22ec22a93750472130c25582310e96474413551df9a520f928edc33b220d46b60638455070e430e6d18938a13f57dc47a4efb91da2c4a45dcefb1176381a7dfc94f078e294a78ed0610faa449a45dcefb018e189c31b84ad047222ec1fb90d09df718dc0638455095a08e42618aed11772d6c5b98a45167e2cac4ce865906f622ea708c5eb0ca63bec585c601073d2aee28285091ff5162e3fd9032818f031c2c58fbf1576427c063931f0b1631ba55dc239018e2aec585858b08a6430a585cb0b15763e7c2c5915d20d2114c8ad85e3228e17d49dc94488b1708e455d80c72d6a012c2f6843108a646b42c580b90cf71c8c16a458b9e3a19ec703858b0a2638428d6c01105d2025c7038067213212a26e5c5e1297200fc6e550c38b66514c7324abb9576430a868cced2309430e585917ea163114cb1193752d793ebe391968c9dcf1a9c35f4e87867e0cd482e4ced8bd61c8c3588197193a0e7a424d627109133a688d85091fd910ee88d905f223a42c421d8e149093212482f8fed06764412637c2d90c66260a634c6b9230926664cc86be989f3fc47e08ffd062a20c43bd8f931fa52666ac487908c5718ac4cc4c4d8c56305633490ee980b15842904bc58c3a4142502ca0521852c5e275947d088e43bc31a4b0b8472291473a948b2c462dc46f1853f16d92ac60258d94955f3ebc021803f1ee92aa60ac8ffa940b281450784b119412a966028c0f095e30324c4cc152d062622272c25309c929e60e78f92923324647fb4a738a5a461248bc06b2c9613a63bf8ab086172f1429f8bc885930ae41f240c7818e114c84f948b09d624e2162c6b1206a0e7a04eccf519de31bc627809d19d104be0978aa514e62abc53c809d155104be29f8c4d19da2c5c4fe8c68818f2aec22c8239213e0c2c03684e9018e04bc04882c4825f245c98f82570ee204bc6e9840d01d60b6417d90d123b2127c77342c5a3b64f9c274948b235a0dc458585ff2bc60d747468e87005e0b241624b0ba91613a41b893e729ce477c58595a2a3bf172c2e68ebf073a574a063c06d0616427c11c8091018e476e2208938818f245c2748da5018e46b26d2c771195e20048c240c7922e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d41c3937529ce16ca03ac6d11bd500ae00d808b0046048c22d809d0056114c03a937529765af4b11915b2176447c08f90691fee246411740c78d9e52bc18487b280eb006c011811b0242022c04e8047070e1b4403a80d111f637aa015c01b0116008c05e802b018e047ca4f8e451c8e0fd45d583332955047e08d81210385031e00d80230056022c091845b08b24dd4a5d8d992c46110c220886b036e036408d812108b61ae435d86b325ea370416b8c8107ca031c1b48928818f3f840dc81c113d500ae011801b02360484045809d070e0fd4368802b11ae38040fd819680570e1c368801b0046046c090808b013a011c06c80d11bd609a49e381b7032e00ac35c90f90e260f9203ad3c700ea0d7413492ef005d024633a8ffe8037008c023809700361dc46c194da8037008c0238097012252ec063809129764dd40118047012e01b403484eb00ce0ba404e80dd04da0abc22b85ef003612a442e8b1d023e1ae47df8466855f008c174804701ba0244a5d82af012e01a404e806d26ea3e1c6c492c309d61d2c22c81b700222c4c35d90ef0d6606fc9aa8473093639bc261409185d2008c02380dd05ee02441fa838685ef0e1c04e86d10046011c04b806906e201b427582e90e960bdc22b80dd017a074415781b70a422c4c475924d0dfe233217bc2f7070d119e502915b217641a41178ff685ef008c023809700d202741fa86d106e2006c0118047012e019c034806d05d20374157826d05ee2c742bc8b3485ef008c023809700da01a427581b700460ba402380dd0036025c036845900d213ac3a586b91d1a46040de94812cda203c502912d1f7e2d0a136c1f503d208ea04ec023008e01ac04b8121013a1dc4207846708190276011804700d6025c090811b293609947f0850101b2048c22d809d26ea4b0c13684e929320bdc3f4876928a60ae416882cd0c8e1164ae395a10942589c8cd8add1906462a250c0230246116c55584a112223fda04ec38700d6008c023809704ca3f84a4d81210236053c82281b90a02034406c812308b60d944748b0d038237f405b85a9013a06da2d4c06b26b6170c2e7885d0d721fec57b457988b2267c26bc5ef10b902de05b93a68943008c091845b2161119e16682f687430fd40dc8886858f28b467a84b119a50a463ea8ff084731f5482f41c38a02235c0fd8197019d06e60a48a48824f19d4892411f88ee44b2063d4db0123011c0f181ef10f9009e28081748047031c04880270046000c3b88f2d0372047c093808b0fba374a0dcc091004e1d2c6c185a88123009c0248023000602440ba814109d606da048c0c70122049c08f82390046026c01380490006022c0e193750a2e1474a57829103723e1c87794bb0a02235c44d802f1c4e064c1eb86d113890a4601380c70122049c08f82390046026c024949b0a02226c01782c70325070e048808b018e049c08f82390046026c013804929520e1c44d83650b6606e64cf94e6812308e4011802700924b9c59a899f1639009e0638457012206dc04880270372031c01180030ee232bc093840d07a2595425694af0f6e0e820dcc1b90122009c1c393750046000c11c81b70d9e52bc18486a50d7e170c97494e7147906ee36781b68373024401180031b4606da04ec6b30d760fd47f390350522205c91240918472008c01381b91ba616cc0dc80c726ea4b0c01384bf0116024435c84670472008c6e9809b024e047c00183f7125a539c48b864703761cfc0e196090f8e4da4b1f9465029e0f946dd8b432c4e22e44ca8677148a316404e44678472008c01381b9018e049c08f826d1ba6026c001809101164dd4017846718923e1c74690ef0942189c1ce44679ba6026c163c5b305220b1c8774367968a293c5c88b93157a2e343ae823f11e906e601381b90e5a0fc411c836709ae00946c9846689af08e406384ad0046000c01381b9024e1dc420680910e5a135c04583f1023e15e435c8d932caa4f9c6ff90f889af0fc436794af09d6369435c850f1a4e0f441d0c2d9055617621b3c0c7004e12fc04580910372049c3b8840d0e5a0fc408f8023000612b4787892d133e0aac32394e70f220d9c97485ab0d72172c1d0870128be37fc26b85791bae15bc84b881b1176310c5818c5f13fa32fa45dc81b0a7e317465a8b7915fd212682a8c08902f476487741b9804e024404582390046026c063811f024e0e1c35c81b90b661f1e4cf8eec83730fd4012814f0372148226bc58d186d009e0118239004e135c3e387712a3206da3e3c8c51701135e01380c705d2008c0018239102e4b0c9ba84d71e5a1dc494085ab04460be463787fe89af009c35c9375102e1d2c17480110046000c11c8b350f8e135c16f82d923a20ae415e83e521de15344248abf132a22e433b89fe91734024841833b22d92126a5784eb0a1e234240bc0c70046000c11c8d19018e1acc011800304722cd482986b90ff51f2e5a68b75156e205c5aa42c9943a521a013c2c9004e06da164c027018e0ba401180030472368ca5784eb070e08841198771081a1a9468a82d907a20f7c8ec82cb0d7e170c9748b7a804f1d2c06382390046000c17482c9004d17564f789a70a7e27b22adcc2d14da14fc611454d85223e1a013c6b90d661aec36f86dd29520044261851b193a47042ad8b35004e260c37d90f88593) (ReplayFast.packedGroup 6 0xa7c0014c6f88aa047a60fcc1f18f5275653689a706022952469c8d326d6286a4e7c9cf2c1e42a24e9d29d1eb126ce8c689db2c7123160f788c48a9f268c4ec89d5138e26cc4e994c502b2153c3af83cb2875076669a8c8c83af075c0ec8f789757017c3ea8baa97d3017c3ea8dc8892b2fa469a411f823e12541ef82b307be0fc46274c6987a2226a48ed03118d6247250eca1d180d286e07b82f29297252c50d4a25968631bc7b6960f1e95270e6348ffa929728ac2bb8a24892b047c4d88197023e0fc46278461023e065c1f884c308ba270c24a894b21ed2c4e4f495fd181d2bde57b8b12990f0dfc75b4c838c8e0b52638d0e30faa4142637c1051f121f547d94c6d895a226a635d1591f7204147b84477966a11dc5b98659165531a679f81051ef52f765ee8a10958b0c0c63a48df91be2302468c9db158a2342633d3271bda2bb227ac5cd2aea13d2301c03900863cc208fc11f0c524614301811f05a21174642862904ce19440e14b8da4d62e348f2459784ce0a1c178859698b3319c1524b47968e2cf44e38e531645139e1c384e7036d180e08f8c590c05319e1c194e290fb05b443e4c5d88ba3076261844108452ff660e8ecd17f931664e1811f04ce2cba62ac78d0ff617ac6498bbf0955314e0698c4981b600ba2c5c35f2a290ce619c8faf20b9047e2c582d3023e31241528197070e0fd46274c498b16047c6244c4f8ff640cc5394c498ff60b4c0cb846108ba4c3462784c3264e3122627c275187e12fc092811d1fc24c2c0a7904498934e9c1c1829c98574984585d46b0282050c5f6411f823e162a162c275187e192c3288b0a823f192c32882d3032e117408f82a5070e0fd40e1411f88ba1184325865105a6065c1629621023e538a585cb0b165d0b161fb864b0ca20b4c0cb82c4984714243ea4c1f97920bfc65e4c19ac1e44da1b2c06f06ca39ea604cf7f0faa3e6a5ffcbe5154d2fce14182a4972716448c14aab955616625c8d0450845080e115822304051e1615283830f092e0627c913c8cf7118424b845c8b1719ec5398b81054a09d461f867b0566162a5c7c7fb05392e06a548b8096c3581c93c8b60971b05ac0b68d3e97031b7c28d4b7f933e2dee07b922496f31f548344b43a0da583c89f40b38166381a1d4c36106c60ea4632823a963f2adc1e58b7494f732541dc83c714f52c761e083b90bb92c6e8f7926f0a412c4e58383c115cd2c3680f87d51f912bde1e583bf18c52bd647583708cdf19bc21a4add81ea46f255fcbfb15de0efc62849bb8a7e2a4a29dc4af137507ce1aa853b17fe2fcc1de8c2483cf07cc0f3823a955b0054701466f8d2a19ba05dc0bb1db12aae3fd8dc1125911de23b8ab716b658c45b945638bee158a356d43123e61ab4a2b43a984760ea42bc4aa79dde0dc2355c6f30d551e763ce82989543423c3ea91a6952f2adc2c18b74950f490c6944a49983e15cc60c49c598a632241dc8c6688cf15c42be8c2a86ab119c1aa83c7077231c239fc73f138928f61e38126945b298453783bd14c5119e2338c00943b30342bf8ad2942f077c61749ff896a33ca4f5c57713d628946678c8f19dd27b60df856693d70ef42bb8c6c93cf2c7c2bb8b18938711844e1845c938b1d1c3a68a969387110c26149bfa2ee130a4dbc3ef2cc526b66088ad307862fba3eec7dd0652562442147dd876623c411595890fb9146e36e851a896713344df84b3161110ee21d832a9307127c2ed44a788b220042f584a703862e84ad1481f98f62f245068cfb193d022e045859a83d707dc0f5881e925b43842b6492996e22a1c5b549259d32249465f491785fa30023d0c1450f4124461f99481030d23ee22d85bc91eb02a468748d78172424a468c9c313ce26da466c2311c0923160b581e3000e00ba2a7c5810a9d230e4b8845b1177004457a48b981b6034c66442398472446a44dcb3f16aa2adc5ba8e7916e1221e681859890fb05ac776481b9a364b12407c6310e011f760dc832a8f8f1f548c3474b9e563da488f46278cea184a2ffcaa1154d173e12496108b9310bc01745ab8ae651d48db8881042e21d497945a98e4a1eca2bcc1b906591546195926f20891406a40926f1e2913a664e84a289af33c42be8b1a894355e463f44738a7e31aa233cbf5077a30ba1cfc3b9078e318a1b4d037199a141c64341f98dbe1e440fc4367a902477a1aacc550782325a163c2c706aa28ac2598cd086ab12bc25a8a1686a733ac29e8aac85ef0b241aa835285d331d465683c7180d0abe0b0815d147104be0978bfb15a60f2460841f98e02263a0f6c9ab141a14fc50441c3965e17fc1cf41718c96437a097c12f18fe0f2c577412f878a3be2093cce11542336a08fc71b0e2a2e3a04ec2291f69022e0fc81ed047500ae0939122804737fc2b6401b832e07ec0b840038046027400d81230116048408d802b07e21dc48058dd3081a047c1db81c300060abc65782d307a2135c21694c90a2652bc47d86b30652034406c837308b63f84816847d2c46375c59f83670aa204bc856867723a90abe0e180030036590c01141c38036008c09181c308a6135c28994af1271070e00d802b0046048404583f1023e027408d804701a232bc0e185c9005e053c82281b68387036427b8b87189d00ae00d802302360484045845b013a011c015809b01a2)) (q (ReplayFast.packedGroup 6 0x1b432485eb002205c436e876f04ee0e140af83470f6e2e8435186a7161e0a54b28885d0eaa538c63582a51a96023404984a72b46008c11482211aa2164c1d892f70db2154c8d38aa10a12405214ac3470d0e0966350842282e300440b88cbb2ca105c6036864900221a1c0b890ef1f0e075e22a82a482e312f43438689095a01b41b986490c6e004413a829f187e2e2463590770dba0e144c782870c0e0a3422e86e32ae6144c28c842f1c1e05c467b820b040e02f411e81d70d32096450b8295192e1cbc5ed42958abe31ea12cc4cf04b22f34397864484b314ac4e8864483af3a7426381d700ea096463d82fd078e2f6a12cc9af14025604515407599aa284403a8a5f03ef14fc5ea41d78b92175403a891682e3154c0978e9c80eb33542ee82fd119101b603a884f02e20d1c3b786a306ca01b20b8c0110c9201d442788910c6e147403686890d0e12f463586dd21de1b5c0b893c302da27b41c38003295207e43bf8a1908ba2ffc64a8ea082e3213c03684ad0a3a13dca3594a9131e2e9407ec0030aa628942a740758c9217ac00881d7278601d41a387b7174208343b786a30d4e2c3c07e83810d2621743308b772482550a07ecba126b64e9c1c0845e80eb004432481d727861dbc2f586b321aa12f436e8cbb19ee43bc00194a9070e263c12c860914d205c4228844b00ea082c59b85212a3e2bd203ad3c3070e004432486b30dba1634380829501a607dc06d80fd00e90a5616a809d074e0dc212cc60706be0a5422e85130a3210bc4748af90415075e00182590b360d1c35386a30ede17ac3db83810d262174230866104fa4fec46b8dfb0aca075a1c0c3470d461dbc1b2c68719ae1dfca534259800619243b780110bd61acc86a84bd18d612b465d90ef0dba18dca5484f508a2144c28c842f1f0e55cc59383810a9a0d7c14a8ceb04b21e745f28364964f1dbc36e84350dc60e1c9e0823d043e159c2a98e9d164e33544a744f58ede004465d86dd295210d432485eb0d66435425690ef08ba181c2238c8d190614845d284f4991b13dc31b83872782087c6418b1b11363c541d685530a9e0b445124c838b322e9637f889a8b932e9466a8ba886cb0fcc008836514320a540e085c898d74a0c641472f8e5e38ca058c2cb1d4602c46f046998d322832613ca190549306e0b585a697eb2fd45fd4bf7a9c20bf4526410998d6042467a4bf585fa2e724bccaad2942354226bcc0d180e15f460841d783ae135c48e451b85de25e20e1c5ed07e2004436e851b189e070c4008ced098621725d1c1a10f55285650a8e9e957b2af42a08a2e973708343704b4fa11e45d4199918a955717ac67e8aaa96772cec5a483bd1679287628c872114e527ae8d79013211645cc19d8a1c8aef15dc29d89eb19212ca618f8d1893ff0d542a08a7a919b23346c445718ab62d3c2ea87ef17462ea45cd8b29173114ee2b8857d13fd119e29d8467185e15dc6134b4f93de29ac1238c2f18022fd41aa90a691bf00e446f425b89fa096a599d4db191914a62948bf68a9b19ac2a64aa39e1e3f9a36bc6d71ae9139606c84e48ba31744741491f84d2247a4c6c2671319262e008845b131529261188e3e855b0f2c1564a47a1c22d3a20fc57b083d126e2f5849a93cf0dec6bc49d1878e38e226bcaa309ae279a4decb3313a114ee5248c1a85cf291c17389bc899b2a64a2b40bb845208c405d44b3899a12cc25a84cd0a7612ca173c4b505cd37ce0b6816b005d075e0eb90f08213042c0848f2e86db23341b64deb853e11826f3cbd313f5370e1958329029a4b5a6d2c283283d1b562e686d52b0d03de07b8d99a06a48922d3c275187e169a6c9cc1117f60ef45f74a15807e2852036c45908c201b497d4a97952e34ca3e3c7c720f1360e60789e906062fea5fbcbf7197d35d622385309ad329945f18bfb173a3bc460747e3ab5e2bba334c4430cd2128a357c6af02a21f8a6b3ca1118fe0c0c6604d4b88a63162014c02907c9262650e8989235d34fe6b3922512c20372694c383054a0bc4ade4d2388ae0a923f1cadd193a1f8a68dc4cb1c9534668f4802e9a1f0b5406e956523d20cb2053d153217e43ac053914a99f733ec01d80411f0933ee7e4803d1ef1075e0eb8eda99eb3d740838fa299e711446d14cef86062bba675c9130ace0a546ff44c799d6458a0a1c4c702852ff61428eec929727145fe4227844e252a675cf5d20da50bc8a447ff88a21ffa172ceed0539050e0b783e502860b92674c275187e0b54a35816b0b4d1b4e89490b3225e1b4c88348f9828e23e266dc0110f1a37042748a0499a7352c2e68d6883cb07c40f2874299a341943ea91368c4717846f9417185ea0be41688202823f188c22c811f02e21e343fd80950022130c1a39033046e3152667d1410faa41ba46bc8d705a931be83687d5227d188e637862302e24612666c0931e02286e15d8a1a98df047c04a8c6f02e217ac0088c4f14e6370411b805f09ee1f8c3ea8a051bcd3256008946b01a62312597d1412c1e41ba4f0d025067645e20b8c11f012a00440b886510d620b1422c8b2f1f0e327426149df934a278429e89de991b0044ab28cdc82e305c408f41c38c96194474281c282e3192c3288455012a1ac4008964521ee1ae40b8844307e20fdc02f8721140a397477f850513bd025604a80029913) (q (ReplayFast.packedGroup 6 0xa8c1548093011a37043fd82d3059e004412c814312b60a720a1cf2d06da51140a142598176008c167895b00460b3c16980b70176047c3fd85eb1b820a8c8c282a90c4a2efc22a8a7309ee024c0088c8b1e5a130c87a848515ba2b3c1f281cb04b22abc5978c711812334406585f50f2e188c41d8d9b227109666458f2d1b463c320afca89152629f464789aa82232bc451b40bb802219244918023016e1dbc0af8011082619c416982cf076e18dc1b9838504b259f4b288461071637ac3aa865f1976024c35286a7094e568c4bc822901764aec0c383e5252215bc08882f7149a26741fe8823112a1c444e78cac85ef042489d85091fed044617b832f02222fdc4d58541140d044667d832502210cbe63d95f914190c9693c963a85ef2fd44f44111961a044484a9047214a17dc1974259816e1dbc32480110d0e0bdc83b90ef04b10bde22584f505490b9e0499464853336a40644295910e0f92088c7d514b904265bc913a81fb0a5464540b78006042401180fd07ae0f8c1ee811105ce0b4c167863700221e343fd8a731926117c23087b3143a10bc4f680b705ee2334b13874a8213008c07e83e307ba044417382d3059e00443c687fb0bd629cc8c28c930c4a1a242618b350c120a640849355064a589c3688a4906dd0c966f8912085ef27644e489a3138e272c34c86e713cd04261db856f25f2206c52189a314a238ac52740fd80461c8c01180fd05ce0b4c31b80110f1a1fec23085eb19261ecc50e8913021103f60118723095a044401182e7076e18dc07e85eb0d122cac55b8b5b1d022dca07ec7fb0f1a0b4c31b80110ee2130c940821f044617ac5398c9315562efc87484f70ffe03f2173c11111750b9628c8c4f045a0812088c0230e460b9408885ed177e194c31291c08213154c084854e85cb04442f68023002219243b782e507ba0b9c76f8693161e197c65d843100260a6427342e780460b941ee838707ea004408885ed0c9208343b7864f06e60b4c1db86370d0e33cc3bf86e30d46213c66b8cf70a32081411e90a085cb1dbc088802300220b943498cbb00061dbc34987ed0cc2193c169859b1bf62a5c48e42e5802204442f68649041a1dbc3278023000612b4343845107021464a5490ef086a31a41f283870dfe15342a985bd098d044600184610222047c32783808223047c324864f0046000c1b982d3076e18dc00884f719761184a54845d095a12f4877898f088e1b8c08882e507ba253c2af8a5285cb31a41f286ff01f904464c7811f0c92193c67e91f702220f5c2c681f8822316649c3889a804700442f580230c961c5438d8111058f3edc10687ea858b01340ba41118046192c2f58011022201b214ad50d0861089e15482a3011a07ce34a829c838714143ea411180461c6c325864f0e4217ac31b801106e6047c42786b903860b149fd8431041600540259531054a33b423b40f7a0d244b41a08ff680db083418440238cfa0a5403685eb0c6e004408894d3172a03dcb5a87b30c8a1e7415482a325864dd4913808d0126114c01182e51f9652bc19283c1068e4fec35384b3028207cc17b822708ce0cc41738577058d0bde5a785d50ab507ce1aa81f3044e119c198853b138907ce1aa82f70b2607cc8ac44b384161b644f584b313110f06759851b1d661acc5bf851f045608c4961890281ef19f414a82a9012604443ce806d0bd600443c68a731dd6263407b80fb20ae130cad14111822219f414a806d05460f0414585eb0f1a29cc4c68ce887830aa40468b8f054504460368a73052a19f40888645002201b43d996b50bd61464217878d0ff6194c4c68913172a0aa4151808d08a60a7466d80c7234613341e08b29245913368d89013211646ac8c4804108e70cfca4843c186aa382c8ac9069223e3fdc19f84ce822301b453984f70cfa0a5403685eb0c6e00443c687fb1b82194c4c68b9529760b5415482a3017a01ec046809304ea322c36891a30eb6235c06984cd218e3c047638eef249a24b482b852112be037c0888f0d1e3904462b78355078204448c68de714f62c741e3847282230d54088857114f62c7429f89f891af17ac32991a30f1a1fec4c682d51b820044afd95651a1e02ac9258aab1df50f064ed8bdd07823882403c1a313490db6368836c89672d3c2598cf105cd19f60368a730cfa01b42f588070a3210bc28f878d0ff62efc4c68d3f05a9201e00185eb0cfa1acc03687fb131a4c9ca4246d5804a0c94165467d852a01b433e8347172a1a9c36a8b352c4e446482f9105066e2cec5a382ab256d19f6001829500da13dc33e851f100e01345ca8b3517d2325422e467d852a01b45ca867c900f01b4403479d850e0a8a397d3fb05a91c0653e8a930d430c0c4d546898f1a1fec4c6895a8cfb000c59a881b1489191622b82a88c1303e42228c54852b01b4008811f052a29ca2ead131235e19f48da41f383e6252a2e4c6df04ea0a7c5c4845f05e231622c9c9ff13890a563d996b50bd6146428f87fb189e244c1f8822d044a0fcc57282948abf26745af406d80da230a27ac60708b905c68638a9e80db00440b88891109e1dbc0af806d2ca2118422c865f19763b148228d3a80db1dbc343806d04b20d1a036c68702e2213c448806d0c92004487786d7184e112e22a829f1f0d0d962f088de852b1b642a98ea482e3) (ReplayFast.packedGroup 6 0x8fc120824313510cae40f8b6716920f1456043218a76194a145c3210bb60a2c195406d812a01b2225c0ef154501b62258629230a17ac133806c88970b4495a8c85025a17ac3148267023e461438a871b0d7210c422880130f46263c69481b681371ae4327809b023e02ec04a86510c9610c49fd8019134a0a940478c85097e1c8c38a871b0e5e083422549a596d60b1e522854116e1026e05d8095055202ec1048caf0c9e19443258dbf0ed21ae40b989a50b66026c38a82c6934b08245c38fec934703bc775491f9a0a247a4cec249078a4cbc463498d8cea2fe24c4c9890eca1d84660498998fa1d7463f44f3a99e155c2e9920b09e634c40a748f389c243a23e4c8990eee484a2bdc6750f9236ba266c0a1289223cc30d86890af613324c1c7d10ef6184a2aec5e30cea48a412f449d893a257c2ae4979806e222c3e8877b0bee4b424add4f31b7612ac3a396c2929729ec51649498456088c10249238a0a2e0248ec0d31a09245e65d948c922709d415147ab9f26487c3d54911909e02f4488805f1756141427d804d1c265284784491189ee147c5d54903aa0a0b2a1b8caa706e2035c95a486390c6116c08648df8b96170c05d845b0ca513c610a84f091af093445b48cf86763e5226fc4df18191ab628c91d68d53127422c4697837a1ab41d64305860a3d14841907b175e410a182c3050faa3d9c34b90c887531aa41d4403d807a29e2466c8cd15722aca466c1592b4d22f69f088bc87772afc1dd8ae707722b4a1ddc3bb078a2fba39fc73f0a61058e006807d02c522ee07f8fe100aa233a004d4c30011073e0e78dac89ff178c27f8e289173178c27f9400910f025405d4849a892097c3e885b72a41207e40f83cb07922cf240fcab3078e2ad2403cb1f167d16464eb820907c60c249e6859108451e7e104879e9003117424784608fff1b4445c91ed1b1102760cb91bb01391fbeab18f00841302ec04a80bb01b20f8c39082088fd7065c5c647b787c61edc05d80d90fd64c846dc93eb08ae49aa3f5c7b7017603641f182031726531caea47b78bde1e7c35c87108f3f0f8c16f4797a06a575a0e3c0952ba9045608a8061038d0b96a3282e51aa91d666f38c7a8047008c06c87588eb744ec8ae8ff7229e010c7894759812a08223a5c3b928651c4606d84308d97016c2a746af8d62030a351c6f528451a4e63a8c5b0772301a344c03d29ae39da343ce2d279637d221dc45b01750ea61d4843a8cfb49bca4094368c931b44a06464587ae4d7a044c089000518c69b18003025904c600181308257025409546098092014422e45fd97962f242578bc08a231444a5045d58c3a0ada2e3d0c51ba1164e2c986cb18f5164e1288eac8aef31ec548837b18190afe16c9563057e0f922b8c37906f62f8a13fc5fd04fd15a63a08e4e8abf02549b043d387a614022a7c03729e10e0611583808413094c93582088a9b170c2e38c208a7717b408f451b86be10ea27ad2b509d6108a274caf7135909fe171806304fd139e25f9532850317dc14044dfa66e2fea266c5e7269e5122259cb312895129e81a898e894317bc36f91d912910eae89f91c30cee471205ac0b518ca18c41d5447781425a2a239d12f2262449c900912a88cf099403b802e88974a6421a442598222a0460643f5823e0b62116c22d045606e462b43c19fc24ad21cfc2cd2569071e4ce81c7048e28021c5d14317c241c21c0c23102a62b721b7c3630eb10db61ce83e486ab0b0416b435181761a3a19bc0bb05bd0cc60fd946a864b0e7c25041c7933a071c5414323848e26da17bcf9120c6178c8a042e5804a137c6a842159b460852167cc1714cd0a6619b8fea84b30a0ca14423d888213a20e3c24f1425061e7f78faf20c1057e2b48566828720044c140c98e9a4f1c1b8818d2a5502ee011872300e902de14c94fa80eb02dc01182d3059e004405d807501920aa4a27808d01264b0c9ba8fcb2ca25ad44d08143244a088c7e585ed0022213c66d8cfb237e154c8cc90a323a6473423990308287008c05b80bb0192513c03a93752ca25ad425180110552024c7e592c3011a268415182750bda0edc31b87fb19b60a747968da30efe1d6c0af81ed0616091c3f78cbd19823a5465c40c9816e004401180bb00ea050c1698a730192213c11283f305ca367a0a1c5ed2cfa59446a58cbb10b901d605d80b7002219146918275187e03243248cd721de0a1c01180bb016e19141c28d2304ea30fc064876f0022104c34384350dc6115c66b85190f661144ab984bd07060dcc1db863700ea11f40c380b3038e064c488823b047a207c424962d16be1d9c6518cb518c6311c5148bcc8197309429f8c2e819300446274075804602dc05d8d2304ea30fc322838506e6114422b84ad0c6e004432484130ede1a1c66b95730f6610d4877842f0a321b8c1468e0f03f20f5cae58553098e01d419740bb816e008c16785eb0176047c3c687fb177e0aa4049825908b20324191835116f608c4a3e90570f6d032612c80bb230a17ac5df80b70046047c15182a9012637043fd82d3059e00446458f2d06da29cc0a184f71366032417b8a05090a599435785210052072c0f68299155e31c460480cb0f2e1e7c41d88391b36109489c42f7961a201c48c40c99a4232044f180c9096a53ea12cc0bb230a17ac05b8023023e)))) (q (q (ReplayFast.packedGroup 6 0xc0429889b90a6e0edc1e883df13ee2c4c508875d035e1b9c50682451cf2160433c81dd02b226aa29bc32f060227344ab80b68a632e9c05b432f816e51c429b832f016e000c2988ab707ba1faa29bc0b70a6e291465785b316ea2dc42c089b10e5a0f445a689fd16a916ce59f8537a8e202da197c32f016e51c467f8ab68a63036455b432f816e0cbc4d881cb016e0f44298947116d514c605b825728ce374c39683730f962cfa286c1cb08c62a2c1578a6488c705640ad8c06865f32bc05b42ff88ba14dc298850d0a2a1c8a074c70f18f102de0748a7d016e116c19780e90ce2262c20d82ad88b602ec48b40e9816e116c2fe82fd141a116c4d5803d08b619c44c584130ede150450386b30d763c140618075086902de05b80e90bfa0bfc54986b91956150460f40b7816e17f407482ff1526303c1bd8cc128b2209441487b511121efc42c846319661b3c60f85b3160a160470f82ad2466258a2d9c0b70b6603641298095116a04b495a8ca1095a396429b446381d217f417f89bb183d03a653e8c1f01d2106e2a08c7481d31a2463995c918fa307c3b185fd01d21ae420d40e98bfa1a2463980e92b9231f460f8763016e164c32c85b3012a036453e896b2baa4ad407680eb1be61ad42b78d5f086614fc328441b98fe29f45fd8aef025e3b4c0ac8e7910ae106c47f8c5108c631e40d486ff26fa58b2344cc1f016e025425f845f088258b218fc017063e3b1a32ac03d133119462758c768bfb2edc1fc8651016e29645ce85fd06f619522fec09514b212b42fe95831bc60c2a32aca59179219542a08bc28b6723ec2d94655973a0fe432880b7012a195435c8bcc8cab2f241e39279061615cc2c086cf178e2b1c08182312ba9194615883f908b602eca46832f1976192e5e1854114b118a63478a048c1b0a1c54c45bda9c649049854419828a236a1d9d0170766106480943b39f860ecc79a8e290766084480c8f351f8619d43e8877b1d4e15762db8bf88a1715749db94488833084480c850b07663cd47e18419201a114427f900e8767106480684570765142e33b8fee8767106480684532026084480c900f1cd6084480c86751f86179c44e88a90766493c7ef43b391321ddc2fa8fc3042240647f781cf0af60ecc90943f78bca1f943fe43f3a42e481445643b3890a191c80842cb832e176c16586f90da9020602d808080cb142c80b83b307e6404c7f7821120323f0c03280370b6e073a1d9c0951e690846443850b0422404c79a9017076602ea108c50b095a02ec10885ed032e116c036872f012a1c84286812d27e2237c6e0892d01b21662108c197202a0fdc28585ed0176116c04a93f1025a08449fd809b11be5ad4523855287ef0fdc285d00d0833583c7e143f78176405c1f9c4571e6a0ece228900f01fe51547e1422582b20892179c2b9244a0bcc142874916963ae41d943f18572234a1d6cfd11f8219dc7e7423785720eb411588bc8467558cafd82de844b0dec8024215a2b617d48a341d18bce178c8b3406186020394030416996ea2adc22d868f095a201c0e8821507a205a441488891c3e2dc210ac68f095a1fc422d89cd1656039455b8241044a49fc9e08b710caa1984522821f0ebe16045b4853f0762357c5b684330429089634784ad08b627345958b5b0ec239f405e82de83a331b4347416996b616f471141618d7a192a098c5cd0831017e4668a8b145e058451f403d80be30fc13a94bb007a115c15294a8807b074401e8c3f04ea1d543a283f707e204c432882a5012a05a44f14131807a1d5411b8745044a0fdc1f88131166a02ec34841118c5257dc08841d183a200f402f8c3f04ea08cc3a883f707e20fcc1529451012a14dc4ef43f383a200f402f83f707e22cd40018349190907463aa87450387116c0e1416980be08cc1fb83f11c62382a01ec03d1b0a3724a4f8e450676010461f96151ccd00f66e48c3f1cce244401e8d4c80bf183402f803f02d2270461f41c381761a320b4c1690386390c0e88d6d07ee0fcc69a8ef31d520fc46fb8d110d12072c1dd41d1817a27fa0e1c1c3055605a4af081d0838705a4733891105560b6c48883f707e2070c21d80b683870254642416980be05a434d8f19038637da0b4c05f1bee20743eb87af1b6a28041f983f1293e3a2409c833b02d20f94392850b1e3105a602f803f0396272c0b44a0193fe35b2306c60d13ff24440e8471d8e2e1c7434a46b581b21ad461b49f99f4e041c8ae49eb8d4e1ab22cec035034216724f3c10502163eea4ecc48f250527460e98f9e939f06847ab457b8bbe15ea4e5c50900bd2726a64846085db196417649c79eaa446c88e86152245271635392f0936f3c1c2868431002a005c60249b383fa2c2c46d47978d4a143c35f41b98452088411881b906c24b5c19345cda08a3602266c5e70999171e13387968a770e0c00144758842171a07ac0f508e908b610f822c8537193429d406d88b601b214bc29b0b9a09942e18d99052d23760f7891111b91e163c282a8935f0f2c84f45ab896a16aa4d6cc870551231602688c48b2f0fdc2cb49a585663152478cc590551207e1f988f08f4724446154339876e0ce23b5c267144d01d622d871500e90c961928d928e4746ec69342d588b60b7c03682d48d6b416c935465188761a42325c45b00221dac35a80c28c53) (ReplayFast.packedGroup 6 0x2dc4c789af133e1a240b9858307660f9415c82d9017a55940f08c571a0631e2112c03d05362efc4c741a9807a08941018169016e3c3c123822d025e318c15c81a91ace198c3b78e170826499c21a864d0c1906a605b82b9040631fc1ba824308b64da49558cc113122a543a482752bce05640c088250f6a202c463835700f60c341da81a924d602f4575422d82d202dc11682458d6e1ac44d1422d816e4ea40e38203048a08b462882f386063182116c2b907b21bd43ab822d075d091610180b727521c040ac89f713f60f641e28244848f071c1018169016e30cc62383d92752076c04e89f4844b089412381c714e2071c151cc430a821ae461e42a1848629f2141c45b0505091e187820302d202dc1238975011603bc141815906ee0a841ab827526ea0be2150c3bf1012200c6634283861e0efc0d780b714fa2a4c12183752bce2094410880b10260e541cc82ab0e664aac13a8358848f091c1018169016e3c3c35b86b1206a268c9e48700848f00f41df80b71e1e056412287190d6e1ac42534245ab320eca112c3bf035e0e2410183e518fe071c6238375061e2a540ac818107661caca18958b1312116c73881011421071e0b480b707060a0c36888af245e071c045420382d251c40b48385048a022a0edc0ef1e1e0bca0e3c0ef1e1e502c14183a10576539c76782a0838b29941ba8a70834f15c430f4141811603ce05b809381de071a045c0931f62024c3b88093176a02dc9d185fd01162a4c54a8a7714ca28e47c18a908117024c05b9281044605a40458b030a823acc57e408b81262ed405b93a30bfa05a4a0e808b188a2f8c6198c431f06311a045c093176a02dc9d185fd09d205a4a0e81810116303462f815906ee0c3c0808e6d2862363a045c03d01264a04111822108122ed40b480b701763acc0b9846301163a6481e900720760ddc33b8c0e8127024c6c140e781760b5a04ecc3506063112049d37502d202dca698093076e1c0405b84b9013a039c2c88d670282283c4fd89f513ee092407995e68283039c2c88d67013a12e404983b70e0202dc170824702220c0c61a8c51061e050413a8357101a202442c881529da50cc0c1c2ab0fee4c9c37b8c7282830a8c0b44111816e31f46228c61292e03ce18788251042202c4098357282253b2073c09d0972024c1db87010d420f940ac80e701e60c0c6228c61030206bc18781010e561cc4ac540f3807a056461a8c5103020c3c0808d8f1cda1da43d040e78d42044425c8093076e1c0450789fb030627d44fb8ad92bcd027604980b705720f5c9b380f3013a1ad2066c30d1a050276afd86bc81271c0405b80930d42056404e80cd025e35041dd40cd876651ac19b409d82d202dc3a6809d0506502c1b580cd05720624746409d816e19b438080930d42056436186b500f6091c25c809d18e630d42d280e707da06043c581af036231446b88c78813b12e438080930d42056436180b706060f1462282251d1e0604a35810116963182049d3750e0202741bd85911ace1b0c1239497104a1ed418181c50d6a05a405b8141076605743448cbd012619440bdc53f20ae32ca0a0c0b712ca01ec0aa804910fa069c9f6817b030214c204ec1c50d6a1c040b480b7013a01240ed82030ca205040a2823722d209ac628830f1869076e0b480b70e9a1d24b028c5103b630d4a1888e683b70a0ca0582bb199102760e286c30d6a1c0405b8f0f07660574344899b0e0202dc63d8bd3040614fc8c48c770986115404e81db18cd080e0b480b70c92187a0e2c5911ace26240b480b71e1e0f1c1928c7d057238ec11b81c52c0a4c9ca058697040649bc3a386e30e9231cc25c8c3501b60bd432b8d5104ea1b2463b46c393f61b0c1e383c5142216444dc46c38e02060c35a807b13f60dec1248a0f0eca05a405b83ff104a1ed40d3815d0d1207b49ba9057012619420c1c169016e06040c189f51b4a282235ec0bb05b11a865828cef137112e625c861f0ae21a8235ac2a902d11a6e0128a1a8d131a246554691878a0ee4582887718c11a265628a068ca32ff479045d99da631ea0b4c1690ca229145b885d90d1215045b545d996ea000c05b80ef2baa2adc5b8858108b62dcc3ae933b26ce0aac5aa85d90cf21fe2344c99f016d194605b8b750a6e273405b87db16e62e9c9d18ab716aa2cfc7c18b708bfb28444d589b913ee27a4b3981590bfa57aca0b89f5061a2a6a2fec581141916ce05b85378176385a0b4c169279205a405b85370fb60f846a083df176a27c41b989cd148a2adc5aa8b71167e2e1c5a6859f1f5514de05b933b0556000c07787691a8232bcaea8dbf077614dc5b98a45156e2d543b2823f035e0ffc410881307360e54371877f169a0c3c59f4537995e2d6a0eec6b10d6e1dac1c34169816e199c3358f0f1f6d02de05b81dd0ee605a432783df065f1744346865d1ab505a6197816916e90916338898b048905a619781dd016e14e4381845b017605a2197c1dd0ce2262c05b8245870a1b0a0eec0b7065e07745078b73048a33045898cbd0a6e2e9c582453784821604a338957070a2a4c11083d102b23184a0b89fd061a14c61358c44848b07745b98e1d016d077605b81dd1656091470e8bcc848b077419789dd165602dc5898245174e2b1a122c24517660f444ab42459f062f220eec32f016e)) (q (ReplayFast.packedGroup 6 0x136c65b45318b4a168c5de44f39c523762277c4511d9513b671b96b31d69132e0328e50897301944c244a78c1610e2250c6310175127e92a94d0893b16942d1969088fb17d42d285a300c645ac265843e88c712fc05d444d8b3e31ea21ac26b2c4d107e6f48422883713bc2764413849a4d5a207c241083d0fe68f1845c868f2a742268b108127024c5b5429788123fe2122c37b180d024e5e18093012a103c5e1829707f20ac4122841324d60b541f282b925760d1c16c441385520a1414380ef01ae3f843e68deb024a139c0a79044881f025415244098a1a2bf214bcbc318ea095c54582b101de1024a388771081e000c2068129195e2e9c16982cd25560a5c00f8413180e056457e4413800634cc2cd903d1e7e3f342f388ba8813009c024804d0251098e820906b1efe419c82e82631e850ffe19d92b287db53ac01b918e87970d7c06a403d807a26ca1d7c03d09e506e601e81b8875300f4a5e4027807a009a1d0c03d0939079601e81e4873300f439f4395807a0ea21c9c03d09410dae01e8816828700f40a140b1807a02c21acc03d11890bd601e866e85e700f43ee41e7807a079a151c03d0f0907ae01e81ea854300f44af41f9807a07e214dc03d0af10a0e01e91d884db00f4136424b807a18aa123c03d08f9090e01e8bec847f00f44c7406f807a01ba003c03d000d08ee01e849e846f00f4428422d807a1eea112c03d0f31080e01e879083c300f43bc414f807a053a0edc03d0e85071e01e8554835300f421a4183807a08ea0bdc10309b658d20b4c333067e400205bcfc11fe63ff479981d12a0502766e193028117092c11f8b0280cb022c032820302d202dc0d4809d02f627ec07785892ba905ee0458203013a2fec0e38c35016e01940ed80f318a20c3c0bd83251c2e31f453e8373035231fc0c195bf06ae31dc13a942905f20bd46398231055653b440c8859170a10cc27541838116080c5fd81c7186a02dc03281db01e63144187817b18fe1b9c1928e1718fa0b84406880910b2205475d8183072d076e04e817b087607061908625044906a6101808b016e199c3358f0f14fa43bc0e0417b840602dc0b493a90116019463d93d90d72106c3804141802a00943284111802a1a6a080c5e30ac503ce1eb80cd85720b5a045c06502d202dc9ec80cd013a0dcc0458065040602dc3808d83049251646b3887701e60ee4348830313ed03ceaf388791979033604e8373011605a410180b708b64ea4116832510f2033412488b7197d03364d588d7152902760328169016e090c0a0408b807a080c0b480b71e1e022c04e845b0cc61dbc70b8413275208b44d584350c6e2a54192824d01990276032820302d202dc9ec87008117022c412880500ca05a405b80f3020202749ec82030d12360c1e3815d02f60d0a04ec03d0202022c04e80b72cfa335c70b4101816e3c3c156806502d202dc9ec8101197a0c0c5064101904a202c04580b702d201949ec82031b0605ec1ab8275020204420bdc065016e0c3418782f307ae08da088c2a502d1040605b816900ca05049ec829f0a7e333482b817b06062822079c08b013a01941018169016e32fc2a08cad01e64f646b340f3816e3c3c156409d9042204c0328203016e21dc104876916421ae404e8c5f181a1d2c65b409d813a1504653409d9042204c2a0869318b650cc603408b838e29c404582a3188d022e01e8703038e080c0b480b71e1e092404589f5013a198c3b78e17082608b421a8637064a03363718b5e811703cc032c203022201940e38ae3186a311c066808b1ec903360e381db0406069a045c1db00ca071c571823f040630d40d4808b02d202dc4128829100a1efc0f08c33057215c45f18159020230f43ef8343019a31020f0c7bf022201940e38c4701162b8c0ed81a9016e03bc0b481af11963acc61e41db80ca071c53840658352022c22d8203022226240b480b700ca28e453e82a114ca0dd4ac58283104a20a453b88050f7e0ae40808a650a1a2a2c3ef8343019a2a3a032c20300ca022c0b480b70202070663a854118f504060778eb280cb06a4045845b040604444c480b701de05a4124837907fe209440581c102020f94759850d02e601920e0cf0f05724da4955874904ea0a141ab830d076a41cc0e08fe124d506a6045820302d202dc1db81db077504460458169048a02da080c3450776116c05b8a39160a2bbc5738ad3049215c40c095e7061e2094410880b10260d5c1ad82750e6638d4955408b840616cc350808b0e0606a46c1408b807a04442d98203048e0d6404e812f1b06022c1b986a10e0205640c081e10e7a1d2414d83e518a2210c1878e7102010a6e3a48203016e1bfc9b387e318f2037c2d08b64822316cc101824706b21a84120812f1b0626246b3808b06e605a405b8f0f1eca0c0c411889503c21c04371874907260444344829b0dfa0a1c8774359840616cc38082030b661a8404583731ace27ec7b28825100a091c4fa812f1b0626240ac81e1135e331c50586ff13ed0bce17989f68537080c2d986a1016e0ae417a874903c1091e2d9808b070605a2121c03d1e1e385c3b786630f221e7483b422d807a385c3268f0f0826198c3b7843505722a64143926683c300f405b8f0f03c2198c3b784130869078601e82030e0205640d48703011608944c481c70796) (q (ReplayFast.packedGroup 6 0x15140d18097053e3a4210cc1031b420ebc6d841e782060ebcb0985828323051c2d39370807b16942d185e52d3a11ac41d8439105e4aba006c103009e0014006845711c22502006c5ef000a040c42791e309ee144c6d5860d1a5d00160028103001a13dc27c84fd0322086c26c81e7109e00f4761400d800a0034433883d04320034433883d047a115c324423d801a219c41e94d112b9086e433883d000a213c10cd4d11d9500362d285a10b46134c268800d0b72150c21f42139aa635f20c8c1030692365a002c5a50b42168c27d821309a613440028190842716942d188670f0220f441a8437087216c430541e78206253420c8954832300342da8b830871055628485051b61040e2d0859f196e040c0aa81910a1e15642cd859f0b4a327c2d18cb1130e426411f89d68323168c2cf8cb10b4a327c22094ae820705541e6859f00ca2c0c08181d51cc5040e03281031b0d055626e8103097208f4210841d0e721684109821b0e62168c2cf81550416349c1db8cb7196201940df83a9040a283412a844d080220a441387a7112e12f42208cbd121e1a0a0aac4dd0972118c2d0859f196e137425c84bd0ade072c11e83cd0e721cdc2d1859f0b1e05546588065197a32fc22081911dee1a042f0884683230f3411e803f0b4a168c2f292a5108e20bc50a84791da905562c7858d09ba12e425e856f0396040c1e6823d007e16942d1848f0aae05542f292a5105e1ddc50a800b087236749838edc82ab040c11e8421083a1ce439b87310b3e36f47748e69093e337c670867f11661c22081c5330d4a040c97096930aaa12e42d2859f193e06440aa93310452079c35292e10e9a55ba0f3c22b0b4a167c64f8441095505562cf96930aaa06449a58c5f020632a40aa87370432084c3988cbf099614cc35281030322167c2d28c9f25c25a4c2aa84b926aa1d240f384eb0955079e29986a502065adc97041918b3e261c2d28c9f0a661a9408192e10aaa12e4326859b09d6079c0c8852f0bd6269478284aa832314cc352810325c216942cf8c9f2d2619342cd81ff0aaa079c297819115da12ac8f78f15155a5902275c231092e13aa326d69302061554b68453382065a4c2aa81550b3e3c8c654864d0cc61c5c2b682290b3e169464f84410a65198e0aa85552d26167c0818ca90c9a169464f8f230b3611044ad464da70e167c62f87370432084c39893e913da32fc265c4cb1605040eb4985550b46167c28e85170aca159c3a38229020632c22aac5a50b3e327c25c848f09223c8c11e84210b3e155470d80f5130e1b3ca3280491001155625c848f295e3c8a265c3c30f8113262d085a30b3e147428b94812482339223cc00b2d4508f61e684790996365c11e8f230c9a15540e5803b0b42167c65b858d195213f475e84c90aae3ad22aac4791e461374220823d079a132c3268d970b3e3b0c69385330a0e1552326cd970b4a167c64f841d0e6e084c10d87310b3e12fc2208eaf141a019458181d503a63b0c74d87250b3632fc27b870d0c1a48fa23cc4cb08f208f2264d699246e532a24ed6a11db911e6228845708f20f3424e84c88b0f21143ca8586893b11442d1859f0c9a377c24e81a11082152643885488c9b11443268845093a3b940d085e32ae23952326c4510f2a5a24772858780ba43ea2c2c5070c19132622884571a6e343469294d10992211223ccd071b3a36dca178d76847b132c4bb89910b0a08f41e6895503aa17bc2d285a10b46167c584892116322c542208a3b08f2012c0d0896688f311e4218423d8bde26446ca80170032012c4b396a112821a944db9181047a13722c2c9910b42167c2c289551562259cb508941136e1ecca238cb68b0b072c2c3896712ba193443d85848c9b1ddca6884531229161e4c885070b3e0684b5089410a262a72265c587079a193422884ca8c9b1934328c84f1d5d161e42789768b0b16842cf85850b0e13e438187b312811936427831b012a193405d8ed08c9b3b2ca6888450fb2177c73b8dd88c93534424e8d36879b192469e83cd109e35621e6cd43079a168c2cf85e9008a21bc21443cd879a35743248d3d128616942cf84f70a0a13ec6b58d652a3614bc0b9865103cd0f363248d3d0cc620fc425866709ee141427d8d6b1aca1a941e68d612d3a1932333c6630eee20bc18a8d428cc753446b74651892e327a26cc69f027e1362324cd6f0ca213dc337883510e2198c6b586491ab2250c2d1859f093e23943338d5c8cdf19246ac80430ca213dc33746638c923564021865109ee198a337cd6f0cd7178421446638a1e35bc6b285e115aa5a5a324c65109ee1922328c6511ad6250c2d1859f0a0e198c6ac80431ade1784214849f106a357443885450ccf068422a8d008cc719446b585070c9119464a186511ab2115c2288d0123ba35bc6ae94d103424822328c5090c9235643288d010cc635746b7849f893e39ca331c455128519463248d590b46167cb5081a11aca15143528871106a37542f2864d879e35ca324c94308ae1144680860d1ab918ae2288d9c8c1b168c2cf81a1247a12722fec451097116ceb098ee08b1301a403388dc89db02bc05684ec8b07341c6d0846b093915e601c80431a0d129e2d285a30b3e151443688710eee20d425345558aaa32a22b1c5a50b3e332c26d8cc48aab16842d1859f1962) (ReplayFast.packedGroup 6 0x18d458b92410452315c3c4422188b600440568c48837311242114183849627620a6cf811eee0cec7d4414383420ffa090c64705ad046e01b8f3681b7036c02940ef93ce27e2033c06704d901e635b823b01de01e435386f51b4e112c1968025276a0b5a03cc76901de08ec394809500f22724096407980f2087c110824304b903be03c8221043e08ec35382690e361c540368dc306c6050c0a686310242117a03cc23b08b61a9c13480ef052e1c6c38a806d047a0bcc0dc8363028601e40c1814d0c62046c22f414d84860b5203cc35f00da09a4115814d05360a6493580791fc10a664b98002852f08ec353829705361d4c1b08183074a0b5a14bc29704ba047408d846081df112c077851a852f097435c91e284bb08ec16a423d84d23274078839484771ae40bc421b8da20e0c7e341798d4e0f6419680170f9a1a9c1ec83290e3e1c643bf86a707b20cb4012924d0e4a05e472083e30bae019410d421d812a118210dc369052d0866b0790708427116c0088f0483ff140c12e41eb85c20ac481a41e7a22e41c419d8ffe800b001419141dd800a4b1a0c8c0051b15061e00283ea82ef00143dc4155800a1f120a3c0050439048e0028786823300143e14103800a1cea07cc005111d033e11f82a8812f12b4314407180e234e48314071808a01047f8403d830e0ce414c8fc0803708ec22e400f80ca0f8c1048591001e0b5c6618ded0ad21bcc11f400f84120f8c2c886dd0d72511c0078e1b05be036c46c8422801f164410483e30f3e034c16b87690d62003c01e887707b61a8c92c801a807b0a0c35886b70b8e543c11f82f90e2e2582007c00f002216441418fb70d6e1da410483e10e3a1a5435193b50b2e077200dc20907c616443b4832f0f3e1edc00780110e061c5c150823f003642640f5401b81f2130c502875a801f0364007801b03fe0b5200dc0951dfa0f8c8f5400f812a0f8c302400d88761dbc35b845b00221aba002c00f1bf200f400680050a12006c0d087d51a1900f600780968037003400285090086168c2cf958d0cd5003e0068c23000b00340028103001e3abc48a804f08ae1f3469285130939003e2fe800d12ee115468f96a11d7a068427781030b46167c00d800f1d6a123c94585571d86141c2a288730fb213ca00dc00d0342168c2cf85491099003e08196b31c6e5a741688ed0801b0014006800f132218ac6cb400f801a003c08181ef109e01c2007c00d020624740078103009a00f40678071299217bc28f931d2d62006c91a8e0e819f145c98c407192ee1e8c081403d801e040c02685a50b3e07ec0f181fd032e0d64a598027007a3af44bb8ec3092e13e4662403d820617bc98e85672d61003e0028650801b003400781030a2e051c01e80cf03de478201ec1030a2e1a94970803d0022051c70d804d000a02a456e802f0ac601c428285b2819f040c28b86a525c200f402680cf0156078c06e40cf8206145c35292e1007a0044026818302ee3b6201ec147009a4c6400d81e303de033c824818f0305003e2d2859f193e0014b678d9c801b001400689911b3a11540068db7001a341c2bc8dab09f600f400781a51b1d003e2d085a3118220bc902886509a6136409a8d8d18ae0d141af8212801b04640068103009a16942d085a31e2213ec7098315236620bc41d886509a6134426c800f026a16fc745925d24c211c47208a872cda3bd201ec5a30b3e13ec01e8544823300346fc403d8b42168c436887110ca20d426885b508510036006803d012f251400284551bbd00f6006803d0f5a250201ec00508aa1eb476e400d820616842d1800d1a5e13ec6868315105e219426984d9026a025c68b400d8bc200e40068429105e219401e81030b42168c6f784d309b204d46e78097858a39042648c56807b178401c84292d1220e2006c10309f60642002c5a3000a003401e80971a5e18547884097807a19243bb882f001a040c04b895d12ce055446089910a0a051c46d8954812f055404b8123023200f40068db70bc2079a0aac03d001a1424306849f1a6d046601e800d0af219243bb882f023217840aa8428823300f408c4123807a00342bc86490eee20bc27b850f0852178408ccdb71a6e161478d40978232040a01ec005020616942d18047012e00f4788895d1b6e048c28b81470022086421c805502ee00ba10cc103007a025c6fc8db7000a3c440068777105e0c54b0985051e3500f604b8005007a2504a5a8990807b0034a688777105e025c0028103007a36ac6f78315032314147098f0a807b0034a688777105e025c01e84f70a2e0c546bb403d812e00f40818047294235da01ec6a5001a53443bb882f012e0c54282964d1b6208641e7803d02065ab478f4097801a142424f8df9001a142424f85e9062a129c41781a30eee3a5c2988c891c5d0036006800502063af44bb8ecb29a2211441f87d9109613b404b850f2c260ebc6cb8eb52d6638dc0c88d1f18060b4474d8dd91f7a16ea0c8c00d02063b2ca6880051d7a025cb0985871b2d025e00680051d7a040c76180971a3e16146cb8119809a52ca04bc00d12ee3b2ca68883f1096040c27680051d7a048c00895fb012e365c2c48118812f00340028ebd1d9653444208871020620fc42584ed012e38646ec85e3008211f204bc9770206048c02385a30b3e06440358d970a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac85d416381423fdc8bf80830a26455c09d84f722b641a42f194bf01ef04240508ff703420822041c10900060414084917f0bde02847fb808322b2141c5a0817901ed020e8ad8f5b01423fdc0d0810520d2178c8bf85ef138a478c89680f71f3e020ca3981d302c50416834810922b645fc2f780a11fee396c88781390676085485d826505fa0c547ad822f034253ac5dc84fd07da1f3c3eb9157228e485c099879323c61a9430393a70fd243ec0428f9f0bb60b841a2800b00b2015c12081d30c2e0ad418b83190dd6041218ad10f05fa52c48bf42fd821213dc001822fa0d2456c0508ff7219e3d6a10ad10f01423fdc19d915b008209c43eb8793042a2e8c7ad4215800604268ad80a11fee085485d90690212443c19d822e821304248bf85ef042a02847fb9069008242ec8ad817901ee585210ac10922b645fc2f780a11fee41a402085e3042a3d6c17e81a1225a03dc13887d70f2643ec042816323c6274210ac0a11fee01048ad917f08a60a7c10a8ddd223d0bf6834810922b645fc2f780a11fee3d6c0d08179221e3a4c28384fd22b216a48ab41798d4e05e435f410985fa042415242fd8212117c0508ff71eb606848bf851322ae04ec27b915b0bde0bf483485e31d2652fc88780f70d4e24fc1af80d503d608fa17ec2a9021302847fb917f0a26455c09d84f722b6114c17e9069053e178c084911e85fb45fc2899157228e14940508ff7027613dc8ad90bb091a21043bb8781113213542da8d4e8213068c4a840a1909e042483482fd2276141427d915922ae028417e913b09f6455c2828cfd22b10bf627b80510f990286760914f22ba186c70d854b1c2a20bc41d846f0142584c7cf427d804612820c1c18308b909ee7f0960a845329f454989ab1a3a2a22108c0450c05010e0218041264908260018f5a83830bf4b2e4083808254d4041419380ca456a0c4c35f11d104a61128bcf0325048666084b5197d02ce0078172804707040c480bb01360acc3c680950166008c1698315256a04840f083d7186e3bf471e80eb04d637cc15496270fda019464041218046026c0e083e50176025416992b5062a0edc0c487fb05661e340368463016612b49ba92c30552048468a849b076a29142a9820928fa0844263812910c50846228844f0e9e1482094c12906f6294a104d57504f649ba011c1c1031202ec04d87fb05661e3403680950166008c15485eb230a324c1048553084a5ae4ab088ed11221b649268229086a57d2104c32b148a462c0d28f6a838306246e980ba8313026c0e0412996c2131a08fc189078102ce39080b3025214742cd40b3823e04a405d84bf00da025405982090e4216642cd956109ee1464287809508ba03fc154827d060a2d4c52281a304210826169872707ce1e343fd8c930e4e04a42cc859b041202ec04a83150a1e15b2104c625230902ce657840704ae4a042cc82b305a60c5439e926d016656842b58d08823f04a408f851904110c56169926a84131c842cd4129841202ec12980950b2203643c687fb02524ad407686ad19fa51f42734209817612fc10483210c4a025466c94df047d0be602780dd0176558a0ecd45303b104160d7814710320e6a040c1050101052e30d8861109622a425b84690ae618f2088c11102950bce310827e85a301947f642cf8c422632158cce32d8100fe1b783d4807300fc01c80451e4d0a8621d837312e10a66270846108be10b472b429788b614da0aad3ef02a9022e22d835080eb2adc5818a39052e025429f8aff0d9e150457e808b06e601d448d806528e21ae457786bb2ae60a842208e6111910a5e5818a390a7e2bfc367854115fa022c1b98075160a246c03289b9096a2adc1c28aef0d72232435d82a081170a645778a3900ea2c145818065052e2b8c1bc85cf105222240458763123614fc2a08aff15fa1b3c35d86b9054216bc2568e6120965992150c56f0aa605ec26d86d721c10a663b8829715c628e4581891b00ca2e541e88ad315ce15041bb830f15fa441435d955917350a5e5818a39011601d4582853f0a822bfc57e8da3248250248bb86b9086613145808afb1cc22c1c2a986e50cae51d45dd946d110101d63b78b03123628e429f854115fe2bf43678cbb035201d4a46412180da4cea034c18308760a5c090843b08b600442e8948d0de219748778067053208042cd4067a9b601a403342998876116c008948d0ba2197487786612b721fc4a418047030626842118269a95e1a943c7412184d21b6c13b843b1c2e060c22d8011036a0a6422b808d291a1fc4378812119760a846e28dcd09e21e2416b42a18cba1fc4a41804708b600444d080e70466558caeb90ab28ca0ec4b2d91ef00ca0da4239829b882e28f416742998876060c14bd48d08b6004465d825c84d308840c1845b0022197432f90ef0006097622e85ef07f1092e55d85071fe108f60328b4284431dbc0e14183830606e621d876f08b6004465d868c8307060c22a843b0372385c47841b988b6559421d85d1003e14e43b784bd262a1a3422793a706ba2dda0c1c1b908b60044629843b0ede1a3425e81b91a2600345d0844f0b361dbc0c1845508764c5411084ad047a3a3446a82a5113508f69a582d711e218d41e8924116ed088621d876f08b6004405694d504424c5434686f10cba54acaeb859b2696) (ReplayFast.packedGroup 6 0x26ac8dc811502ae085c0898a58821304240108a89021e46e44d5803f152a2a440638a7d15261d7403293391dc6208c39a88950e15044e1cd8d7f14ed043e548803f152a15f4545852b037e15bc4858095097e0a62084c03f152a031c0808a7c81c7008403280e31af6043c01080e31af600fc54a8109018e29f4548890b00ca0254aea822b01d603b453283c7266e15bc2be8c371be62a2a071c10900ca038c12980f101ce12fc04140e7895a04aa071c03f152a031c53e8101004226ac01f8a951526031c53e8a9100ca4ce40ab80e681c33b5c089821701c60384908839b28f60ad418893848213031c53e8021152600fc54a875d017a042406c89ab2372069c0e28e7d01cd071605e8109007e2a540108a9301b2069c4d58a910e0e30a407341a79356031c548803f152a00845498065151208a49f2870716b90426063859314fa00845498065034e2a246bd86570212587a0d3c0bd15220084549932714b2256406c89aa818f069c12b81cf038a01d4548803f152a29940638e7907a229da0e7ca91004212b42af8d56838b33fc0d3c1a7152226ac1278021237200fc54a8a93121224349d183d114b2061470f9475255201d4547856f08160f4a0d3ca77007e2a545488a65004246e473c8193974e01d2087c4c3010500de01b8074821300fc54a8101878e2992073d32714b100fe00780750d7229940b9850d007e0ecc1e28a7d018f255c522403f807e0f6453b403f801e00845498a910ec6242c03a81af0d721ac435b8a650a1a2a2c1df857f11fe46e46bd80c7088217e201bc173062d0086073802107be0084073864f10aa039c9e0821f004229949e18075006e0efc53b92d705564e8c52c83d5152233e422d89ab00ca02f4ab28b2518ae2a24330803e806f039c9e180210e06299422d867100ca193c89a8643115620dc42a823320c251ac17c8f57006e0ecc89382af0855008652280e70db62a4454a8a6501ce116c4d583dd07a201d453b8e790962008454440e785422a4453e806524ee20a444480e70bf2242c15640e794fa2a443b3845b13560934485810101ce16bc25684b115121984b3241018d9e1dbc37786b10d6e3c140d440e792162a54295857d15161aec26d86d70a560854a2e409b91ea130a036c09b08ae01b206ec9890b2601945498a91152a26ac53e8a59078e055c20040c7993a1862053c9251a65026e082802326ea17bc345806d012a114c00880c710ba1ae4502918d03a6037c11582232372029c04d83771e5a27d462184b51889029e558807b109e0194168815903da01d45728205076e0f7405e8989021e2e2a04dd18d0aee0dec6f3406d909e019440d82a91489008e036843b0045023e0328db3041601d2036c5ed00ca020c21d806d0176026c5df96b510d6588a036c43b0bda019405d808f00da025421884a127e2026c06c82d305661fec32996b500ea4ecc52385290b3213a4898406380c6025459940638006018c04a80a700ca583c8a040a7abf6115c22980ad032602a414f80a68153019489140a780ca029a031c06500c6000c054829f190102a604a806300ca57ec05680e7066201c4b0780a194f242d2031c09500c6028431b95fb0152114c22b868f094a281422995fb015a178c00180dd053e0be40848e0d066234b444c88a3240a1f648b5940100023f94abf8fd881bb114c0d340a188a6025403185e3017602848c985f508ae44948ce81cf2a8e121c3e440a1abf602b404c80bb0bc6000c14f82f90662115c0508fff22ba43048a68d1b2801028606e91cf21ae40ac2fb80a081bb17d406e82f3220602847f440dda1ba3f6c050c041039d018e00180a108a60254afd80bb015a472c8cb9101053e0be48aa90db0662018c171902f00820402050c453008e0284056809501b9028604a80032bf602640508457232a43fc8e4829f0c3a042413f90d8814357ec04c86370bc6000c33a81c5053e0b5c19880a1280222e43e790d3228a0fcc87e40a19fc640a47eb80a11fe90716879953d2321069e032911f0af644720b0c50905a1057e491915f09f644fa028c191111900c630f81a70389006622d8022802f013413e804d065a005c0f88019002a004c6f9804900a200c4b17829718ba1182018c00f0a5a191200bc0170a3a05ca00dc8930035005e304804900a211840b9804d04fa145c00b91d105b201940248051002a2d0c0af94d500621fc42b281610aa500c602480310552312c49c4031a9aa019402880491686145c27b804d006200641b585f10c0e098c2408cce82bf2d0c93584bf02be1ae42a9432d85aa0cda13ec0bb08b609f2195c4bf0b7a117201cc03917e23d240198f80864705cc007852c8643199460a4319849a0ff441487a724f621fc5cf403ba18a3e0401d8fc4862f14341d9431580ca3d5217ec4f70f9908be0078074842b43846a442099e9e1f547b7417983423ffa025c0952962147c1d9804b110e115c22984b3012e422c8d888b9235505ae9b8816b1e01012e02581972962115c22981d30446221c0bc80950006023411990c715c9074e2528c4d095105e628f94b082c70194899410580ca020a07bc5e71091028630e827e810745fc041851322ae13dc8ad90690bc603dc0508f5b08a6451c2a3889f1a9d028608280a102c6246488f915b20d2178c7fb804101ee042496d9147251a)) (q (ReplayFast.packedGroup 6 0xc048db41bf9f163e3433b8f7e835b0da403e41a7802e52820cbc7bd2109062e19f83332005061e013926083070be416f415b82b62b4451883791599056e0ad8a3706ea28ca0adc37b06ee2b820a3c1470fe60bb209ed5bb02b6057456d411185223f0207ac15f00f903ce00b81c68087010c7e240e7870240b2034c4c300d1038e92b827281c312fc07140a7870a265a043c287285101f60c180bb00fa2f0c04382e92bca1a4a043c0a701ea0dcc0c18c7500ca024c12683fd180e2dac1c18021187a0604043800f07b201d456c8c5a810f01f45e182971956024c0c18c75017632b4043940701e6031464d80bd1a39021e07a8b6b070630f40108373030631d40328093049a0ff44108813104a202c03e8bc3180e316c187943329da0d5c65387f704ea021c088910c814f03d41b9818318ea0194049824d07fa208440988290f4e01f45e18c0701762dac4be8981226a0e0c61e8297226632ac01b85df0eca19cc33a800f01e632b462d86e70c720c3c0c383970d8e038203ec093030631d407a8373017601f405383d7037a039c61c83b105561fc47298caa81cf060c03e800f05d2019405d80a707ae44d45b591330bbe03d41c18c3d18ea024c1268c0706e632b4a4b8829104a202c07283e9061a00849378181284e0d5c1ad912f028e09e4362813d29f1029e0c18c750126093460380f506e601f40078cad292e2084409882510160ba462d80a7061a49d4653808798b6301c07a837316d60e0c61e8327065256fc01281490ba6021c6528de308fd029e0c18c750126093460380f506e601f40078cad292e2084409882510160ba405d8b6b12fa26040328383004230f40c0830f06b6445ca7691150be61b1430e85df1a1501f607a8373030631d40328093049a301c03a83c507fa20a407283e901762dac4be8981070600842048173187a3ffc7fe8181028e039c0d781ad035601fc03e87750efa226490186130baa394a049c0bb16d601945038093012a0b84053800f081205cc47880b6814f02ec04a809305c2062c03280a70b361024a6c418babaa036429680eb2b99060e07a838516d503d605d8b6b01ea2ed47d88cad014e166c03a8ca9083e32aca388a072552060c4408bc3102650749d18c3d18b6288460341838cb20194954958501ca220403691b7250e0eac23282ec81eb008463a8065049232a43b3818301ea4a1c41082450805060e5b58bc3012632a44bf80650846107c94a86cf1b4a4dd47d6806d187a05040418379183a0b9c4e340f596d601940c182752626326c21186cf08824dd40368de304d211740c580f51e01060e63a8183187a507c2114183995201941bc927719522dac211841f0d9e32ac1848cad02ae557c5034175ad0e01d20b5c18308c1041e55d824b227d01a6502810480bf01a4086805e80d32dcc086800300d22a5c22d81c50b3640c44de8f3f020e3dea034ca9708b601a42cd89c31379043629c8b72803b094c115801c81db094c06c9435000649acaea820502da412200ec0eb01da37cc1024013802600741478cc88177006405d402388b62d44b2781590219006600c802304390556242863f2b5504a636792c11a91034e0d78154815b09540df8953004e081a026c8bf28060baa013c1cf01a607bc0f1806f053e03640ba81fb032e01340568df3004e04a40b5897b11e20a742e183f882d70e0c0e7412980d205d2056c1cf01a607bc0f1806f053e03640ba822502522f3c03480ad09864c9c22095bd0135034e0e981cf02ea075c06980d9039e05d40fd819703c607bc03484c32852069c190816b1f0e0a8a0d3c1fd03f603640ba8069001e130ca14819703de01349f68027058a528424c81a71f0e3c340ed815f05361b4a0edc175039e078c0f784570545074e1c281cf8006073c18d417582ea000c0e7845e82eb07ec0f781fd02ea4f3c0cb81e303a6076c62941d382ea306c15241cf82ea07ec0cb80d306b105d602694a1172205d20e2c43b00d21a3a0d3c02511f1063e16b81fb05b1046e01782851e41018625a80608113179c927403b88ea00ea033c08900cd0116022811a8257009418f411384ca0a2a087c06509bd042603296248203093c2d540f187424a0a073c37b133903761338392818f099c1b5403f8e9e005c48f402180ca2a4401f80dd28ba031c53e8a9500ea0f24485802115265a1c4d59337095a355c0718423012a04b49f880bd1a562a3c4e4829881c7025407893470316063c13d40dd807e2a540638a7d020203740638a7d1522008454980651c564cdc4d58d5704a603c406c80e681bb038c15580c714fa0fa45488021152600fc54a875d00ca15bc295857d151603742428657095e191c9aa89ed26961b8c26d8a77151a0ef499c88291042216440980f90736149c10b848a81bb00fc54a8a910a56038c15580c714fa00840328a8902121c1c99c88211026299408780dd1afe29dca76830f14e20964522410f821e02f401f8a9500422a4c08487050e0e2a24548857d151614ac0df856f01c60aac0638a7d1216019412983a927d650d41cf83d7046e29dc15d820f14b1043e01f8a9502121c143838a89152215f4545852b037e15bc071890b021e094c1d480d927d60814a1a839f02da08dca5980b913d9043e03280c714fa2a4499c8821102620a43d380e3055600fc54a80211526) (q (ReplayFast.packedGroup 6 0x142483180bb20e241bc2ef861d1b8e15bc1db88c110721e544179217034208d487d80850016015c02c824101a60ada055c06503f602ac0838b87022102ae0c68243009e02ac17e80d700ea2dac289856716de15d45b840d783f6019402782fd000604f40b280bb1ff641b48b28f5d0bce050c0d0911319a61b2c85e40118022039a061c0110185005e00b80d680d7005c0354171802205c20c1c0170305091600882e4839f005c0e74243802e5aba11ec0170eb1026e00b809a846f005c4df4233802e3072115c011064108a600b82f8844b005c7d6421f8022314a04bc017012d087600882fe842f00447db4215802223ca08ac0170229083e0088398841b005c198420b802237ca103c0170d31081600b89d483fb005c8c641fb802e51aa0f7c0171bf507b600b8a0483c7005c0f641e1802235420eec0171ce9072600b8a4c8377004465d41a7802243ba0cbc01119b9063600b96ba83170044866417f80221bba0bec011041905e6008964482df005c4ed4165802e536a0a0c011193904f600b9564825b00447774125802e27ca08fc01713dd047600b89a6805f0044017411b802e2732089c0110bb5043e00b89dc821b005c50f410b802e27a2081c017136903fe00b89e481f3005c50740f5802e26a2071c0170985025600b89fa80d3005c515403f802e288a014c0171405006e00b8a108033005c03440118022005e01f8017012a03d400d80190052118201fc019069200fa070c0e31ef9006e22d801b2c4624d4070893881eb374c04a80f5055236fa07ac06501db01b464040eb83f601f206cc9950316065a061c76f0185035e0089057133e050408d8f01085e5212068c0d10766012c05d91a918464242014c84f0bde144c01440d180ca3d5a02fc671001a04340b9805e819f060436280f90d3a0d6a044c7d311521f5c41b8675254a022487140c5a0de41048389063012719d478b408f811e02ec848408fa7aa023c228908729920d240b185df00963d1c049851505624232049c4f7211e058c0258f47076600d40d08513211a04ec29296c104b6211442087b10f0205942ba84d2811f53240258f470126058c8458675211e023c2d684bb10be229c2f7931d2112186ca5190608127147c00e83b2811f012c7a3908b0216418203cc0e5020607743fa834b117d01ae4f4831917f5014e0be817f0f0500fe04a801708c100a600b809527e2560c06880d708be0a94233806b0c0e13040c489a3053900760d080208037005c0824019812a04b400bc0170e9a1d1c04a80cf002e081c0f1809501fe006436e84f70da21b34b139207060900663a687470d9e033c0db401780f2006404a8093003a005caea8cd901d600a43cb809501264ad400b8cd90a6a078c19589392abe025400b95d501d6024c93592b503c20ea466c801d00324f9c01486df003500a62e295cc8037025466c807903c6116c32a8df30b1a143c22e84e50a6a006c22740238512044a00bc017003a15bc0498079040e00640f18095095a03fc2cd84f70046019409780750042043c4e981591eea3ffc2088ff48047024c00c84bf1cc9005e00e809300f2081c00c803f002e12fc323829505b5005e0328017003a05cc27b8511012601e4103801903c603fc0978029224e44d47cc84112255007604980790032078c07f802300ca0074029801702e605bc27b8dd70aa6454489f916508223e8a029c07500f2081c097802100ca12b4047934b0239007600c93e7012a49ac0f182532baa081400e81a701e9008e06c809500465754075811e804703640498079040e006404a845b05aa0b6406281fd07ca0bec6f6802305520a9436f80ed24e1008e049801905b237b4103807905aa0f94a40836d012a07f406282fb27ce116c0118387047e0dc424892988047006403c820705aa0db40628095256a078c22d8053086a2dcca59817905a22a5c01184f70471047e25f847e81db124417a40d98126078c22d80d901da18cc1fa40ed8b8a172c00c93e7012a49ac03c820711da019408f83fb064a03b4aea801d0a5903b61f280ec811f01e41038095011d047e00c80950ba601e4103839d1c7a023e0f7808e823b154c554810e81b324bc06c40ed8aa644c206cc01901264f9c03c82070d8203b4296408f87ca023a049c093059a081c03c80d907ca04740928095027a166414a81c90e26090c08f8752827b024c166820700f203641f2813d0aa6078c11e413d812a07243898d030486047c33e409381b201e4103812f023a036409280f3012a0ecc03289cf004101e600786b902e6019403c8725012501e600786b902e60634032807906e6081c25681bb0ade04f41d985951e2a0eea09ec13d119229fa0ddc00f0d7205cc032809383c603fc0838092831b1ae449781bb0611047e0c6811e827b04f41a3405383c6025400b8052840f095c3b8840d28e212b410386b919fe31a2103d471058e03fc04941fba0460082029c0d700a5049e09383530a8217fa0f1c095109e078c28c81ef08a2006407f8065016e07ec35c84250042056403a41fd81a203ac93682be83f7458c7ae914928aa41b20f7c2532baa0364115820483c717bc228809523c613d20bcd19f224219dc8d0407782f23d7a035c06b00ee117a0edc7cf0c3a59c20ebc0bb05b1032e0658a6e83a702ec3f741cf8db20fc446841c781ca) (ReplayFast.packedGroup 6 0x84c0a080590d72003c381809d03fe02242a08adb185a304c5a2811f014e086c600865b17ce06042444089813a1adc35880930282084c55281eb0e4a15bc02c800f023a23f4480820514da29ac52a92a9030a28fc0488e1d0111027611783bf078a003c05795cb0d621adc049821303d60504392856f2b9202740528a84813b1ae411783c5015e105c00786b10d6e024c39280590a822ba45b1821b013a15443168f7302f2083a052ca8301ea295c482890714ea1d8c05240af8d621adc049874d00b21ae40078fc7070a2af41df80931e5a1ac435b874d0d723f1c1c28059015e15440598f732d3e58da059ca410a822d5a057c0930d621adc3a686b91f8e0e140db40938e4a1c5c11f968d0e2e1da439280af0d6e024a057c00f077502ae35c80b2814b06142d740938efe06a440f82c102f9024600785410122024c99b857f00e9024e1dc83c5146902460078541146229842bf94f4806300c435d86b3022618b404987710d761acc08980bb01861ae416082c307ca024428f820b03ca0064222845c8147009c0fd409b81761e9204cc0bb0fe1009601282ca8037048400d40978176025a018c0c7172a069c16086b9064a00c488c4093818e4b0c3bf81a7057a089c8684091859a0f5c04989491a4e1acc35d83dd001e02643d9842f012212546f68d3525ea02e43b5829306ce03540b84099837213dc29095f3003202640638283047e110c0fc85610955026613580310471024e35986bb09ee003c356858d101e024c11f80210472068c08840938c5a084c0a0817901c61162048c6b30d76003c4f6880f0126084c0a08090812708fc0368520812307b40718082811329d451b83bf14c501be1f7834d069e051a033cf7f20de418c6e5906480c719b4ade4043a07e010c7fe40598d7201f202bcaad2b9a05ca023cebf004a4742022c3ef01ca0462021c0910105001e10880450085001603281c5001600140f48201004e07d402c8521008e1174230800701c619ec0a7821e808f006400280270402002c02c8521001e015c0318455095a011c05e837304561b7404d84ab0006091406f838513122e2c20981e280c7121417b8071020e02ec04184590cd2489c0fe8441128e23ac49883a303ce10a40498675106642e40a590bc80af001401382010a4207d4033880100ae053c03186a880cf02bc123406389c6482c0a74059801600141008027020e01f202bc067032d002e00584570116020c02782fd044a002c22b808b000a3224100808308a607b40f4842d0456128c7c3821524fa18bc11f400b800a009c02782fd001e07a40fa81cb0176002c152806f07ba0b341eb821f026a07141a485130312527482b815300ae08c422f80b71d6612b415185f100b2079c1d185df0c22226445188650fb2029423640598196156c6b480210c7606845798f4280af1144a718083264e025a005c005038a077404180e30016114457683dd07ae0e1cb3389388017013c057849307ba09b40968386800b0714032805703f60b3409e81650176002c0c68243009e026402c8063054a039c00291171ffe41c406b8f5e800b059409e82cd03f6015c032818d0486026402c8063054a039c02780bb0146022400280a520a23d0c833905d04c200d420a81a10272339c02e94c90692144c83282fd20da41ac0aa85bc814b0744a004005831a0b343e988a9015607440028f5121ce43ac0708daf014902ae3e988a90fae1e4c8378f4320ce43ec6d7805d0155001612180990f9e485c2ea83890fa622a40e8800508be26b41f287031ef900163e792170baa1f5c3d7804f017a12b422880e11ea60cec1c882fd021604dc00283fe81c301043eb879303420384a8e914a81c31f443bd804f1a9e442c06bc2fd028502260c680bb06e63f047ee8ff51ffa022479981d1059e1f44041877b08a2353c7f940a3848602640c680bb06e6028c7ee81db0111018e0c6837300c60a7c2298457127502267e08ffd00c638a4799405981760b8402c808901463f047998fdd1ffa076c71440a38146414483790671bca177c3f392170ef622946a78daf01574194052c4510105028e0e8804122d61f3c3e987d1242e22a43bd8de521ce43ac6d78d4f21c902268768fff20e245540e880412571002e032805703f604f405d80ab00b20a940b5800b2286079c070400b85c20b349938057054a05ac03282f703f601c405e80bb0016022482883f720ce3aac68180d70e06367a044c0bd059a07ec032960f00170bdc0388e4d20c6438c7ac8ff1228245ac30e87cf242e0ad400580a5014649942a7819d032a02240bb416b827a120a055c06503f601c402b813d02ca0dcc05580e7054a018c8378159a0c6270482040e7a9fa162a070cfff0a120e2a055c0e1015601940fd807501ce24c4b078fc102b20082073c07500ae0b341db80bd181e042c3ae840f1816340c6cf40e180ca0bdc0fd82cd0176035a055c1fb00ca01c402b82cd0e0602ac152896f0706015a06bc07101a6035cb078bc51d61035e038906321c624c407040d38432450a055c0bb06e6018c8389051262e418a02cc29f1999015e032800300b2117402b81fb00b2000c16680ab060e1fa40b5823708c102ae05d81d10156308c7998fd312f23ff2055cf59216a274c3654059a99202aa02bc00303f63f041669051015602f4a648f4320c6)))) (q (q (ReplayFast.packedGroup 6 0x5a144409287111a1964996932b0ec630a40e392b1117e00cc9dd838d071e0114035819906fa20446a94029810a042c01c865907de30343b18077049e4aa418081c7110a2204ac2932d00f6202c94385df256222fc30e82750bee01e40148ab280f30f747d8895708160dcc51f8079019e2ce2042c015039613dc606857f0b3605cc03280eb1ff501fe042808280f31844493892b0b8101ce02c831480df409c3d6903880d71964072830107de01bc03c405d8cb20c042c0958480b3014402e87d500a201ac02e805908aa41f484185f500e6376a02cd07f00a201ac02e905f0cf2016484140738cee417a035c05d00a202ec3ea908480bb017402884fb296a4204b07805080d301ac039837b0391016632085b71bb500fe1bd802080530e1415340278bbe01fc343401b86e6003c7d8801b192e0dec617401b86e63ec4014800f0036009c25a8083007e02142ee403f8036003c1b98fb118760ddc00d83731f622fea00dc029001e0dec1bc8beb034a0dcc1bd801b0106003c01f8085129d00fe368800f0dc2506c02c80cb1752507c32c82751c1100a6007806900521504086401b801e006a014c00f0036003c5d380290106049403480910a7e00fc3678035012a081a006c00d039d022e0068b72810b003411b401b801a006a040c00d07e901de00681fc80e700346bd406b801a2a92033c00d03b9018e00682c880bf00340b7405b801a03fa02cc00d1861015e0068bd880ab00345644047801a2f2a01cc00d181d009e0068c988033028c00c81730a3e011c64484610a3e011c6448039004e20b405d8fbd0a2e147427b8065001631bc6678c0900ae41ac831905d0cd604fc41786e910ca419c02a94b680af1f548b587cf10ca44f488484cd296e44e402ac52300e5011e01380bb0a3e13dc00c804708aa00e402a80650faa02846674055801a0a945b980bb037e015402b8209213a42bc1b2904e80af19dc84d904d01023d3202ac03902b2333a023c00d00ca002c6678c09010601d433a850b01f2030406240278a2e147c27b8019004e322437680650176002c02384271f2e10ac3ea847a808f306483240278a3e117200cc047004e02ec16f83d7031e07c402a8003003101561418047018e145c1c180550dae02c202ac18b1d65011e05d802705be07c4032802701760c4c427800d001e02ec00586dd06462e8455681cb06e6011c03d8049296a08b404981e1165e057c06f81270592105c33a8c092b9a2cb49478e2500cd011e00684610466117200cc00d0a3e117400c8443018d00d600680e28017034c42791670016015c7af8fff20e2011c714400b80b23ffc02b8f5f006a41c48b381d100be01ac1a081e7226a1a9c11d85ef0d7e1ecc27b91610b9a4b6c09d914d0016167402a805b21820d7c1e5930b00c608fa005d0711ffe01ac1a0913503ce08ec4f5916500b207540058fa680d7017c02b907122ce3ffc7af803507da09c48a687d70f5e1e4c87d808502ce141c8b294c908a203ba02fc05700ed016602b8fff1ebe44940cf802080af015c2298fff22ce453483880410bea120202bcfff228614243ea9070808f1f5c41b91431a8a3752006c05900be230c02b8387001a022c0dc8cf308450036461805700be0a5c1c3876f038a015c05d81b903861174006852d008e4e9c064405f80ae06e402f405d82c2014202cc00300af071414b8059017619c402b806500d601747af809d229a13fc838405d813201ac032808b00b201742fa886900b217d4338809d228a23dc832409d88a2022a02ec0590bbe0264035806500ae022c338860f08a2226445087770f2602742ef860f11461f644508793113220ec3bb944920ce41947a1847700ba10f4b60854b21f6148c8358fc10a2a106a04ecf291f3a5b0402e8fa121f62df47ba4099836a02ec732406b80ae23c422e4057844209dc045845500f6115c03286610176022c3a08099044e0dcc16f83b70cba12b402c867101a60e140dd806700d6011c02b960f01ee053202cc065038a02ec0da8fa522ce19c40eb864722a6186c12f906e80a301b4032911a8063150402c4017802e31ec0108541037201f200bcb5b004201445db8c7b00ca58b42a0954d00fa005c0438031264d0256220945e80a308f404a8c7b049e01941f780e5004201443d4809f022e066c08c405198f6008404a8c7d0a8201f4b168051111a216c9548b8518e61ae4220809d0bb1027e63d802100ca02544b6896918fa08f42a0807d0cb203943b1824f0fea1ea495888bf022a045c04f805b00661ae463f80a5110222c470f9439277606cc3cd40a598f6008404a8c7d0a8201f4b1686cf00a2214c43a8b8518e61104ab3809d28be1314074807480a706440918d5300a61f82026c0e500990146219805100ea02760108c7d012a31ec032962d0a821b3ca57807d28be131463c86b918fe040403d821c80a30084219809501ca31ec63e8763047a093cb1685410d9e368c03e945f186a31e4a3781b100a101360d781ab009902261eb8f14806f16049548883112a1d7c9914015806e02ac02c8089006e02ec3b4809d0e521ac435b86b923c61f3400a80a507b2171c16c40a5847e01b204ec0bb015600dc02c86b9001e1c640bf86ab03060da2049c385000502260328106806f022435c800f0e4a00da048c37b1191022635886b70126) (q (ReplayFast.packedGroup 6 0x1ec039803b008219dc04581d302a2052414f802b1f7a3f5481092d91132228c44e8777240a1f64454848d22d6406c0008455050204141a28daf293a40741aa80f1163606b2020c0130012009c03d8073017601bc29d926e80773ef4004801300f601041a094010fae1f4441b877b01a219dc04592d9053e432c284866a806f583c00480131fe20d04893402b81760b7c004c009084202ec01b845708a6041400c80511d920f5c0c781d9005500de01b80050075011600a87b28077002401b803908ae019405d801300160e8c041850b119e3dd201cc0bb0a765274002839c806f01b4004c0370032583c01b820d008a004c03d8073066600dca5a80390176002201cd1090f5a444201bc039000a02ec01c80451f7a00dc01d916b0fa21decb078fbd0026292c4f0867701164b6414f893c808f583c4984039808a583c01c404580ca00dc02493ed09ee1f540a280bb001639046c8838921c6011492e8f9a808b179c73b92a31a8d00deb078037000a02ec00585e700e245ac8a087d10ef63e6c285808308aa353c89b4037ac1e00da004c01300a20ccc8bd8fa9001245e201cc01302d2014201bc01300a20cfc7f84035811a1bb40a2821e8067004c028833d066645c2013c33d004d00c6051832c8037240c0eb400f8036064c007402da746008a00dc03116ea003c045806716e2046c49989371c3e2d6400d802d16a9003e0098021002e0dec03380170062022c08d8b7516e204240ba8929001e24e2018c02100622dc2016c3d1030a008e0118017005a2cac4ab8023002d00b61e8802c80472f24023810f060600dc00a8033096a00d4464856f0046140446486851799008e01a8037002a00cc595802300261b441c182890dc204ac02c84f723d200bc21787c7159605b406d4035807e004a011c047021e2f0c01a80390afa008c7154039802a00d45e1854114bd00d60108bc3008e043c01b80151656004c1bd815d0a7a264c4128823100a22545ed8bd1078e0ecc1a1945b02e60c345eb8089176600d41878bac806f2f2432586b9179200cc08783d7008e05d45e64033979a043c0238bb300662f0c2be92a91106225401b83bd1c5500de5d986e7005a2ec472f4033976600b401980170d9e0ef4715856f0ae62f1ca2f817b088e1bec0d340358706556a019c0330616296a019c53f004100b6010802d00662cac70e8bda8067005459580a703ee00b6595802d04aa519a016c075176600b45e48b59096a043a016cb2b00b6015c1c28fb100aa2d6425a804680573ec4034402984de0a92007c0650006003c367821d08821fa40f7807e801f0194014941f002e589c05d802b119204a4007402982360dcc00b8303096a2324041800f1a92136c3a395670069003e00785fa804f0cfc1d94023878e004a00dd3a316a9004e0858015006e2fec606803900265a1c6084013805200dc02f8c0d049e00e403b80bb004e004c005806b004600b40198707003629ba016c039005200dc02f8bfb181a093c99f81571691009e014803717f6303401c876315862b7c0ab812f0381004e009806b004700e401b8bfb1326209c44b88290f4e01dc60687631ca6055c030887f287200b40138a6e8027004c0148037181a00e40118ac315be28c40ad81a50a7e071c56b94090399008e02283b700450116014803700be2fec606824f007201dc99f88290f4e01ac0ab887f034a29ba011c029173a00a401b805f181a093c01c8077006600dc192856f06e6004c014803717f606f49fc8c11004215c40ef806d0d761b443ff808909c6008a009c01300f900de01b804507be013405380ca808b01144ab804d806e2d22022c04d0072303405d876d04aa0b5c15592b1008a1fca026c037005200545d44037806e0194606824f007201dc05d800b0c7201ac1f7865901ca2e9c03c85811c3e017461481c71102223406080bf250e24ac493804d117e014c51f4079806e2aca035c029173900de0148c0d00722e9c4ab83b707a201ac5618037173101ae1c28ba7007201ac18086590fe6244c45f406b80723034022c88900d64aa2014c029008a15bc0358fb107ba003c05684ce80d715bc21295a50de6026a022c03900ee2fec1818b3f0106011401a8087264e0af410b404597f600e41818b3f0052135c03b8083006a03ec75940298176303401c802917f638ac1db8045002a033459d4045808a00e403b8c0d283a2fec18188c906e6534a022cbe3181a00e4954888d105601dc0148bfb060638ac4648379008a358c1db80bb05ae0ae45f74045802a29ba014c029002a3042014cba700ea4e8c606803917de4aa444188950dce0f0c95e4013821601e40078045181a00e403b806b17f60944b42888d105600a4715899300262ea41de8b9914aa0de45918b9701760edc368837302560a2410f82de80270114606803900ee01ac5fd82512d0a2234415899306e638ac1db830300f2003c05d801329a60b5c15c894b00360de41de8bde80270114606803900ee01ac5fd82512d0a223441589931c560edc03c800f01762cec1b996050572589c3a3812b0026087c16e4079808a303401c807700d62fec1289685111a20ac014808502062b0c4c9837302b6534c559406b981a02145d38541146100a6014804589ee005426b402980720b840428077181a00a45fd805f04a2232499b810b0067) (ReplayFast.packedGroup 5 0xd547c38024804702ec00882df002a0b5c01082a5004617bc35f825d08a21722015c03d0bde3b9a011c021054a02ec00882df009e558c16b82290dbe1b7402280c70a320a0c3008037051a1a5459b804700a200bc1d3815280230044a588011000a1b7c00a85ef0d7e080c5d08021054a0e0c05d804d00450046216842f003a114c22b80450d6600e4008809702090086001801d80ca007200fc08308aa007a00ec021003a009a014c03505b1002602c80ed005602a41548008804700a4011401b85c2006a000c001011d0156170822680a700041d6402585c20092028c2e10169013617080fc80973acc0114049a852008a023c2e12a1d010ea0e802280830004837403b800241d201bc287004500d6177802280670004831402b80024212013c0011f8100860008f42803f0004832400780fa05740104001801e000415480190026007c00380650745007e01580a3003e004c003802680570cb400fc019003e004c0328007008d007e00c800500020a9405d82d9003e0a1c17880dc803f0004792888b0fa21dec3e988a90f9e04cc0098045054a178c05d8037067600d40158f33006619dc928869f027e3cec69a8389063a0d14a719541003d00d60008f2511161f443bd803b006a000447840358bc6540c05d8035205500ee05d8001001602dc7ba84510a16020a01bc0011e4a222c0098007006e00aca618f52806f0004792888b0fa21dec00388f1285e184c885867722f900d633b855d1a5900ce00380011e7a0cec7b1402b800e00047a0401f800e000479c833b1ec1001e007800700020aa41528483003e0d7ca4e80bb05ae03341d395bd047d001e003800105520a941e5835f0d4e17bc11d84830d7e1b7c11f801f133e07ca003c00f0176001c015800117e60334a4e40098cee022a003c00f0012001c0198001054900ce27b835f0a9a00547734007801202ec0158007028a061c16f40078002001c0098009017600ac1528fbd127e45ac3e887d50ef600cc1a08ff12036409caee90248067058c78e91a92bba4692015c00f0012000415283cb00020a94241801f11c61a9c098823e8013003c154800180260024000802b0032583c0198051067a012a015c0010012004c013c06500790006004801300f6000402493ed003202ec27b851f00e61f5419e912723520b7c0b18677006a022a000c009002600040258341004e01947fe402780020024009804b068202ec22b8043065a5324045806d053e178c032800b1fa63fec96c939111dd000600980090002058c1a0960f2049000601b80130012009c03d8073017600ec02086770002260c40e4001806e02ec0098009004e))) (q (ReplayFast.packedGroup 3 0x4b0c02a4009800e007402c8013000202ec01680030086527400680d90012519c05382230096018a004c0530cee0cd401d4007800200161c2800e8003000400980bb001200fc00b40018032019405d8001000a002c7de8041004e00cc038800f0552142433588310ef6189c6a7801e800b01940028013000e009a002c06509ee000405d8fbd008200cc038842910621dec008800505ae031c2f892d080230004019804109ee020406385f10c450006427800100d900360048e87004d000600980210176004400a82df0002013c0118c8908a6115c0e98105004a00ac2f787110019009605d82d7085a025c02481d90456) (q (ReplayFast.packedGroup 1 0xc00482a9001d002600782a500020dfc0048031000d002600380bb1a0a1d3c00083d1080a03cc051801b0051001e0038001003a002400187711e5a) (ReplayFast.packedGroup 0 0x8ba7000e00043b88f2d000a4b0c001946702e60154111804a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34607 : (runProg 6 (evenMask 217) (s34607,get4 s34607 0) p34607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116 h122 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,Z7097,(R u1 Z3 1)⟩,⟨Z717,(R Z4855 u112 112),Z717,Z717⟩,⟨Z1630,(R (R Z5538 u90 90) u112 112),Z1630,Z1630⟩,⟨(R u113 Z2633 113),(R Z6228 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3758,(R Z7232 u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R Z5006 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1922 u102 102),Z5729,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2881,Z6424,Z2881,Z2881⟩⟩,⟨⟨Z356,(R (R Z4067 u76 76) u90 90),Z7466,Z356⟩,⟨Z1192,(R (R Z5160 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2143,Z5955,Z2143,Z2143⟩,⟨Z3175,Z6639,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4595 u38 38) u102 102),Z7614,(R u15 Z518 15)⟩,⟨(R u124 Z1427 124),(R Z5295 u20 20),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2364,Z6110,Z2364,Z2364⟩,⟨Z3324,(R Z6907 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,Z7131,(R u65 Z26 65)⟩,⟨(R u79 Z743 79),Z4891,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R (R Z5573 u90 90) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6262,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R Z7272 u82 82),(R u1 Z201 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5041 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2022,(R (R Z5793 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6504,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z390,(R Z4174 u112 112),(R Z7508 u88 88),Z390⟩,⟨Z1274,Z5191,Z1274,Z1274⟩,⟨(R Z2184 u108 108),Z5992,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u122 Z3220 122),Z6696,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4733 u76 76),Z7683,(R u44 Z580 44)⟩,⟨Z1482,(R Z5424 u90 90),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6139,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,(R Z6953 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R (R Z7174 u82 82) u88 88),(R u1 Z43 1)⟩,⟨(R u15 Z760 15),(R (R Z4925 u20 20) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1796 100),(R (R Z5620 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6336,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z258,Z3866,(R Z7318 u88 88),Z258⟩,⟨(R u86 Z1058 86),(R Z5072 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u100 Z2075 100),(R (R Z5815 u38 38) u102 102),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3018,Z6554,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4334 u38 38) u102 102),(R (R Z7528 u88 88) u116 116),(R u65 Z434 65)⟩,⟨Z1305,(R (R Z5228 u20 20) u90 90),Z1305,Z1305⟩,⟨(R u44 Z2255 44),(R Z6034 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3250 127),Z6746,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4765,Z7755,(R u79 Z656 79)⟩,⟨Z1507,(R (R Z5473 u38 38) u102 102),Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R Z6170 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R (R Z7039 u82 82) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R (R Z7204 u82 82) u88 88),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4967 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z5677 u38 38) u102 102),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),(R Z6380 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3994 u90 90),(R Z7400 u88 88),(R u15 Z302 15)⟩,⟨Z1129,Z5116,Z1129,Z1129⟩,⟨Z2115,(R Z5849 u112 112),Z2115,Z2115⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),Z6587,(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨Z478,(R (R Z4478 u38 38) u102 102),(R Z7555 u88 88),Z478⟩,⟨Z1370,(R Z5262 u20 20),Z1370,Z1370⟩,⟨Z2338,Z6071,Z2338,Z2338⟩,⟨(R u63 Z3268 63),Z6809,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z697,Z4807,Z697,Z697⟩,⟨Z1542,(R Z5510 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2544 49),(R Z6200 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,Z7072,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R Z7115 u116 116),(R u1 Z7 1)⟩,⟨Z721,(R (R Z4870 u38 38) u102 102),Z721,Z721⟩,⟨(R Z1654 u88 88),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2645 u116 116),(R Z6240 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z173,Z3762,(R Z7240 u82 82),Z173⟩,⟨Z951,(R (R (R Z5021 u38 38) u76 76) u102 102),Z951,Z951⟩,⟨Z2001,Z5737,Z2001,Z2001⟩,⟨Z2899,(R Z6438 u116 116),Z2899,Z2899⟩⟩,⟨⟨Z369,(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7491 u88 88),Z369⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5168 u112 112),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u44 Z2151 44),Z5960,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3198 u58 58),Z6658,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4608 u38 38) u102 102) u112 112),Z7636,(R u79 Z550 79)⟩,⟨Z1447,(R Z5300 u20 20),Z1447,Z1447⟩,⟨(R Z2373 u38 38),(R Z6116 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3328,(R Z6913 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,Z7137,(R u65 Z30 65)⟩,⟨(R u79 Z747 79),(R Z4898 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),(R Z5578 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2733 113),Z6272,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7279 u82 82),(R u65 Z221 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5048 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2028,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2028,Z2028⟩,⟨(R u113 Z2953 113),(R Z6522 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4198 u20 20) u90 90),(R Z7513 u88 88),(R Z400 u88 88)⟩,⟨(R Z1283 u90 90),(R Z5211 u20 20),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2198 44),Z6000,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3227,(R Z6717 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z618,(R Z4740 u76 76),Z7695,Z618⟩,⟨Z1492,(R Z5430 u90 90),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6146,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,Z6961,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R Z7182 u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z764 15),(R (R Z4930 u20 20) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1800 100),Z5629,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u86 Z2783 86),(R Z6359 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3875,Z7333,(R (R Z271 u22 22) u38 38)⟩,⟨Z1069,Z5099,Z1069,Z1069⟩,⟨Z2089,Z5823,Z2089,Z2089⟩,⟨(R u63 Z3037 63),(R Z6558 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4402 u90 90),(R Z7535 u88 88),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5234 u20 20) u90 90),Z1344,Z1344⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),Z6040,(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨(R u127 Z3254 127),(R Z6754 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4772 u20 20),Z7769,(R u79 Z660 79)⟩,⟨Z1516,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2529 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,(R Z7046 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,(R (R Z7208 u82 82) u88 88),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4973 u76 76) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),Z5695,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6395 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4014 u38 38) u102 102),(R Z7404 u88 88),(R u15 Z320 15)⟩,⟨Z1142,(R Z5134 u112 112),Z1142,Z1142⟩,⟨Z2125,(R Z5857 u112 112),Z2125,Z2125⟩,⟨(R u63 Z3136 63),Z6595,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z484,(R (R Z4517 u38 38) u102 102),Z7567,Z484⟩,⟨Z1388,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1388,Z1388⟩,⟨Z2344,Z6086,Z2344,Z2344⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6822,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z705,(R (R (R Z4817 u38 38) u90 90) u102 102),Z705,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5518 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6207 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3521,Z7080,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,Z7120,(R u1 Z18 1)⟩,⟨(R u15 Z728 15),(R (R Z4875 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),Z6248,(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u100 Z180 100),Z3767,(R Z7246 u82 82),(R u100 Z180 100)⟩,⟨Z961,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z961,Z961⟩,⟨Z2006,(R Z5743 u112 112),Z2006,Z2006⟩,⟨(R Z2909 u88 88),Z6455,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z375,(R Z4122 u20 20),(R Z7495 u88 88),Z375⟩,⟨Z1241,(R Z5174 u112 112),Z1241,Z1241⟩,⟨Z2169,Z5966,Z2169,Z2169⟩,⟨(R Z3202 u58 58),(R Z6663 u116 116),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4634 u112 112),Z7652,(R u79 Z557 79)⟩,⟨Z1464,(R (R Z5307 u20 20) u112 112),Z1464,Z1464⟩,⟨Z2393,Z6126,Z2393,Z2393⟩,⟨Z3355,Z6922,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7154,Z35⟩,⟨(R u79 Z751 79),(R (R Z4907 u76 76) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1763 u102 102),(R Z5585 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2744 113),Z6286,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R Z7308 u88 88),(R u65 Z232 65)⟩,⟨(R Z1044 u22 22),(R Z5058 u20 20),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2039,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2039,Z2039⟩,⟨(R u124 (R u122 Z2992 122) 124),Z6536,(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4210 u20 20),(R Z7518 u88 88),(R Z404 u88 88)⟩,⟨Z1289,(R Z5216 u20 20),Z1289,Z1289⟩,⟨(R Z2236 u108 108),Z6008,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3235 63),(R Z6731 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4748 u76 76),(R Z7715 u116 116),(R u15 Z622 15)⟩,⟨Z1496,Z5443,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6155,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,Z6994,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R (R Z7188 u82 82) u88 88),(R u65 Z70 65)⟩,⟨(R u15 Z768 15),(R (R Z4934 u20 20) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1845 100),(R (R Z5654 u38 38) u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u86 Z2797 86),(R Z6363 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3885,Z7360,(R u86 Z276 86)⟩,⟨(R u86 Z1112 86),(R Z5104 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2104,(R Z5834 u112 112),Z2104,Z2104⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6563,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4422,(R Z7542 u88 88),(R u65 Z452 65)⟩,⟨Z1355,(R Z5244 u20 20),Z1355,Z1355⟩,⟨Z2304,Z6052,Z2304,Z2304⟩,⟨(R u127 Z3259 127),(R Z6779 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z683,(R Z4777 u20 20),Z7819,Z683⟩,⟨(R u86 Z1528 86),(R Z5495 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2533 113),(R Z6184 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,(R Z7051 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R (R Z7213 u82 82) u88 88),(R u65 Z127 65)⟩,⟨(R Z888 u20 20),(R (R (R Z4982 u38 38) u76 76) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1897,(R Z5704 u112 112),Z1897,Z1897⟩,⟨Z2859,Z6407,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z4030,(R Z7420 u116 116),(R u79 Z335 79)⟩,⟨Z1168,Z5141,Z1168,Z1168⟩,⟨Z2133,(R Z5865 u112 112),Z2133,Z2133⟩,⟨(R u127 Z3152 127),Z6616,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4522,Z7578,(R Z507 u76 76)⟩,⟨Z1393,(R (R (R (R Z5281 u20 20) u38 38) u102 102) u112 112),Z1393,Z1393⟩,⟨Z2349,(R Z6092 u116 116),Z2349,Z2349⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6865,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z709,(R Z4823 u90 90),Z709,Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5525 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z6212 u82 82),Z2594,Z2594⟩,⟨Z3538,(R Z7085 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7126,(R u65 Z22 65)⟩,⟨(R u15 Z734 15),Z4884,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5567 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2705 49),Z6255,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z194,Z3793,(R Z7253 u82 82),Z194⟩,⟨Z966,(R Z5030 u76 76),Z966,Z966⟩,⟨Z2013,Z5751,Z2013,Z2013⟩,⟨(R u49 Z2926 49),Z6494,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z379,Z4146,(R Z7501 u88 88),Z379⟩,⟨Z1259,(R Z5183 u112 112),Z1259,Z1259⟩,⟨(R u122 Z2179 122),Z5980,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3210 122),(R Z6690 u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z573,(R Z4694 u112 112),Z7669,Z573⟩,⟨Z1470,(R Z5419 u90 90),Z1470,Z1470⟩,⟨(R (R Z2398 u102 102) u112 112),Z6132,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3373,(R Z6948 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7161,(R u1 Z39 1)⟩,⟨(R u79 Z755 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),Z5605,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,Z6312,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R Z7312 u88 88),(R u65 Z239 65)⟩,⟨(R u86 Z1051 86),(R Z5066 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5808 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u124 (R u122 Z3003 122) 124),Z6542,(R u124 (R u122 Z3003 122) 124),(R u124 (R u122 Z3003 122) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4230 u20 20),(R Z7523 u88 88),(R u1 Z414 1)⟩,⟨Z1294,(R (R Z5222 u20 20) u90 90),Z1294,Z1294⟩,⟨Z2241,(R Z6020 u116 116),Z2241,Z2241⟩,⟨(R u63 Z3244 63),Z6739,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4759 u38 38) u102 102),(R Z7745 u116 116),(R u79 Z645 79)⟩,⟨Z1501,Z5457,Z1501,Z1501⟩,⟨(R u49 Z2515 49),(R Z6160 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,Z7018,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,(R (R Z7199 u82 82) u116 116),(R u1 Z90 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5662,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6372 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z3959 u112 112),Z7370,(R u86 Z287 86)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5110 u90 90),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2109,Z5840,Z2109,Z2109⟩,⟨(R u127 Z3062 127),Z6575,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,Z4446,(R Z7548 u88 88),Z471⟩,⟨Z1363,(R Z5257 u20 20),Z1363,Z1363⟩,⟨Z2327,Z6063,Z2327,Z2327⟩,⟨(R u127 Z3263 127),(R Z6796 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,(R Z4783 u20 20),Z7838,Z691⟩,⟨(R u86 Z1535 86),(R Z5503 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),(R Z6195 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,Z7061,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R Z7227 u82 82),Z139⟩,⟨Z935,(R Z4999 u76 76),Z935,Z935⟩,⟨Z1917,(R (R Z5720 u38 38) u102 102),Z1917,Z1917⟩,⟨Z2875,Z6414,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z344 79),(R Z4050 u76 76),(R Z7450 u116 116),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),Z5147,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),Z5915,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3163 127),Z6624,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4550,(R Z7594 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1400,(R Z5289 u20 20),Z1400,Z1400⟩,⟨Z2355,(R Z6104 u82 82),Z2355,Z2355⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨Z713,Z4843,Z713,Z713⟩,⟨Z1606,(R Z5531 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2608 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3547,(R Z7089 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7105,(R u1 Z4 1)⟩,⟨Z718,Z4858,Z718,Z718⟩,⟨Z1631,(R Z5539 u90 90),Z1631,Z1631⟩,⟨(R u113 Z2634 113),Z6234,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3759,(R (R Z7235 u82 82) u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨Z948,(R (R Z5008 u76 76) u112 112),Z948,Z948⟩,⟨Z1923,Z5732,Z1923,Z1923⟩,⟨Z2883,Z6426,Z2883,Z2883⟩⟩,⟨⟨Z359,(R Z4070 u76 76),Z7472,Z359⟩,⟨Z1202,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1202,Z1202⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨Z3177,Z6640,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4600 u38 38) u102 102),(R Z7615 u116 116),(R u15 Z519 15)⟩,⟨(R u124 Z1429 124),(R Z5297 u20 20),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2367,Z6112,Z2367,Z2367⟩,⟨Z3325,(R Z6909 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z7133,(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z4893,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5574 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6264,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R Z7274 u82 82),(R u1 Z206 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5042 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2024,(R (R Z5795 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6512,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z392,Z4186,(R (R Z7509 u88 88) u116 116),Z392⟩,⟨Z1277,(R (R Z5208 u20 20) u90 90),Z1277,Z1277⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨(R u122 Z3221 122),(R Z6703 u116 116),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4734 u20 20) u76 76),(R Z7685 u116 116),(R u44 Z581 44)⟩,⟨Z1483,(R Z5426 u90 90),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3393,(R Z6955 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R Z7176 u82 82),(R u1 Z44 1)⟩,⟨(R u15 Z761 15),(R (R Z4926 u20 20) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1797 100),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6338 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z268 u22 22),Z3868,Z7321,(R Z268 u22 22)⟩,⟨(R u86 Z1059 86),(R Z5088 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5817,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3030 63),Z6555,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4370 u90 90),(R Z7529 u88 88),(R u65 Z437 65)⟩,⟨(R Z1311 u58 58),(R (R Z5229 u20 20) u90 90),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z6035 u82 82),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u127 Z3251 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4767,(R Z7763 u116 116),(R u79 Z657 79)⟩,⟨Z1510,(R (R Z5474 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z6172 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R Z7042 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,(R (R Z7205 u82 82) u88 88),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4968 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R (R Z5679 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R Z6387 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3998,(R Z7401 u88 88),(R u15 Z305 15)⟩,⟨Z1130,(R (R Z5118 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2116,Z5851,Z2116,Z2116⟩,⟨Z3124,Z6588,Z3124,Z3124⟩⟩,⟨⟨Z480,Z4482,(R (R Z7561 u88 88) u116 116),Z480⟩,⟨Z1371,(R (R Z5264 u20 20) u112 112),Z1371,Z1371⟩,⟨Z2340,Z6075,Z2340,Z2340⟩,⟨(R u63 Z3272 63),Z6812,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,(R Z4809 u112 112),Z702,Z702⟩,⟨(R u86 Z1546 86),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2545 49),(R Z6203 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,Z7074,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7116,(R u1 Z8 1)⟩,⟨Z722,(R (R Z4871 u38 38) u102 102),Z722,Z722⟩,⟨Z1655,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1655,Z1655⟩,⟨(R (R Z2668 u36 36) u60 60),Z6242,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u100 Z174 100),Z3763,(R Z7241 u82 82),(R u100 Z174 100)⟩,⟨Z952,(R (R (R Z5022 u38 38) u76 76) u102 102),Z952,Z952⟩,⟨Z2002,(R Z5739 u112 112),Z2002,Z2002⟩,⟨(R Z2906 u116 116),(R Z6439 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z372,(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7492 u88 88),Z372⟩,⟨(R (R Z1208 u20 20) u22 22),Z5169,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2154,(R Z5962 u82 82),Z2154,Z2154⟩,⟨(R Z3199 u58 58),Z6659,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4610 u38 38) u102 102),Z7639,(R u79 Z551 79)⟩,⟨Z1452,(R Z5302 u20 20),Z1452,Z1452⟩,⟨Z2380,Z6118,Z2380,Z2380⟩,⟨Z3345,(R (R Z6914 u82 82) u116 116),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7143,(R u65 Z31 65)⟩,⟨(R u79 Z748 79),(R Z4900 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),(R Z5580 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2738 113),Z6280,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3816,(R Z7281 u82 82),(R u65 Z225 65)⟩,⟨Z1023,(R (R Z5051 u76 76) u112 112),Z1023,Z1023⟩,⟨Z2029,(R (R Z5799 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z6524 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z401,(R (R Z4199 u20 20) u90 90),(R Z7514 u88 88),Z401⟩,⟨(R Z1285 u90 90),(R (R (R Z5213 u20 20) u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2209,Z6003,Z2209,Z2209⟩,⟨(R u63 Z3232 63),Z6719,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4742 u38 38) u76 76) u102 102),Z7698,(R u15 Z619 15)⟩,⟨Z1493,(R (R Z5434 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6147,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3413,Z6975,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R Z7184 u82 82),(R u65 Z65 65)⟩,⟨(R u15 Z765 15),(R (R Z4931 u20 20) u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1801 100),Z5635,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u86 Z2788 86),(R Z6360 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3879,Z7343,(R (R Z272 u22 22) u38 38)⟩,⟨Z1075,Z5101,Z1075,Z1075⟩,⟨Z2095,(R Z5824 u112 112),Z2095,Z2095⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6559 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4406 u90 90) u112 112),(R (R Z7536 u88 88) u116 116),(R u65 Z447 65)⟩,⟨Z1349,(R Z5236 u20 20),Z1349,Z1349⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨(R u127 Z3255 127),(R Z6760 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,(R Z4773 u20 20),Z7774,Z671⟩,⟨Z1519,(R (R Z5478 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2530 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7047 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R (R Z7209 u82 82) u88 88),(R u65 Z117 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z4975 u76 76) u90 90) u112 112),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1893 u38 38),Z5697,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6396 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4018,(R (R Z7408 u88 88) u116 116),(R u79 Z328 79)⟩,⟨Z1153,Z5135,Z1153,Z1153⟩,⟨Z2128,(R Z5859 u112 112),Z2128,Z2128⟩,⟨(R u63 Z3137 63),Z6596,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z492,(R (R Z4518 u38 38) u102 102),Z7571,Z492⟩,⟨Z1389,(R (R (R Z5278 u20 20) u38 38) u102 102),Z1389,Z1389⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨(R u127 Z3292 127),Z6835,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z706,(R Z4819 u90 90),Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5520 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6208 u82 82),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3524,(R Z7082 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7121,(R u65 Z19 65)⟩,⟨(R u15 Z730 15),Z4876,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5562 u90 90) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),Z6250,(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u100 Z183 100),Z3769,(R Z7249 u82 82),(R u100 Z183 100)⟩,⟨Z962,(R (R (R Z5026 u38 38) u76 76) u102 102),Z962,Z962⟩,⟨Z2007,Z5744,Z2007,Z2007⟩,⟨(R (R Z2910 u88 88) u116 116),Z6456,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z376,(R Z4134 u90 90),(R Z7497 u88 88),Z376⟩,⟨Z1247,Z5177,Z1247,Z1247⟩,⟨(R u122 Z2170 122),Z5968,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3203 u58 58),(R Z6664 u116 116),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z562 u76 76),Z4638,Z7658,(R Z562 u76 76)⟩,⟨Z1465,(R (R Z5309 u20 20) u112 112),Z1465,Z1465⟩,⟨(R (R Z2395 u102 102) u112 112),Z6128,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3357,Z6936,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7155 u116 116),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),(R Z4908 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R (R Z5589 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6288,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R Z7309 u88 88),(R u65 Z233 65)⟩,⟨(R Z1045 u22 22),(R (R Z5059 u20 20) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2040,(R (R Z5804 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u124 (R u122 Z2994 122) 124),Z6538,(R u124 (R u122 Z2994 122) 124),(R u124 (R u122 Z2994 122) 124)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4217 u20 20) u38 38) u102 102),(R (R Z7519 u88 88) u116 116),(R Z405 u88 88)⟩,⟨Z1290,(R (R Z5218 u20 20) u112 112),Z1290,Z1290⟩,⟨(R Z2237 u108 108),Z6016,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3237 63),(R Z6734 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4751 u20 20),Z7716,(R u15 Z630 15)⟩,⟨Z1497,(R (R Z5445 u38 38) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6156,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,Z6997,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3680,(R Z7192 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z786 79),(R (R Z4936 u20 20) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1848 100),Z5656,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2800 u102 102),(R Z6364 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u86 Z281 86),Z3886,Z7362,(R u86 Z281 86)⟩,⟨(R u86 Z1122 86),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2105,Z5836,Z2105,Z2105⟩,⟨(R u127 Z3056 127),Z6564,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4426,(R (R Z7543 u88 88) u116 116),Z455⟩,⟨Z1356,(R Z5247 u20 20),Z1356,Z1356⟩,⟨Z2318,Z6058,Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R Z6793 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,(R Z4779 u20 20),(R Z7827 u116 116),Z688⟩,⟨Z1529,Z5496,Z1529,Z1529⟩,⟨(R u113 Z2534 113),(R Z6190 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R Z7054 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3732,(R Z7220 u82 82),(R u65 Z128 65)⟩,⟨(R Z889 u22 22),(R Z4988 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1911,(R (R Z5717 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2860,Z6408,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),(R Z4034 u112 112),Z7426,(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),Z5143,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z5867,Z2134,Z2134⟩,⟨(R u127 Z3153 127),(R Z6618 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4534,Z7581,(R (R Z508 u76 76) u90 90)⟩,⟨Z1394,(R (R (R Z5282 u20 20) u38 38) u102 102),Z1394,Z1394⟩,⟨Z2351,Z6095,Z2351,Z2351⟩,⟨(R u127 Z3299 127),(R Z6884 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,(R Z4825 u90 90),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5526 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6218 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3542,(R Z7086 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7128,(R u65 Z23 65)⟩,⟨(R u15 Z739 15),(R Z4885 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5568 u90 90) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6256,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R (R Z7254 u82 82) u116 116),(R u1 Z195 1)⟩,⟨Z967,(R Z5033 u76 76),Z967,Z967⟩,⟨Z2015,(R (R Z5789 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u49 Z2927 49),Z6495,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z380,(R (R Z4154 u38 38) u102 102),(R Z7502 u88 88),Z380⟩,⟨Z1260,Z5186,Z1260,Z1260⟩,⟨Z2180,Z5988,Z2180,Z2180⟩,⟨(R u122 Z3214 122),(R Z6691 u116 116),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u44 Z574 44),Z4706,(R Z7670 u116 116),(R u44 Z574 44)⟩,⟨Z1471,(R Z5420 u90 90),Z1471,Z1471⟩,⟨(R (R Z2400 u102 102) u112 112),Z6134,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3375,(R Z6949 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R Z7167 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),(R (R Z4917 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),Z5607,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,Z6316,Z2764,Z2764⟩⟩,⟨⟨Z244,Z3832,(R Z7313 u88 88),Z244⟩,⟨(R u86 Z1052 86),(R Z5068 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5810 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u124 (R u122 Z3005 122) 124),Z6543,(R u124 (R u122 Z3005 122) 124),(R u124 (R u122 Z3005 122) 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4238 u20 20) u112 112),(R Z7524 u88 88),(R u1 Z415 1)⟩,⟨Z1296,(R (R Z5223 u20 20) u90 90),Z1296,Z1296⟩,⟨(R u44 Z2243 44),Z6030,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3247 63),Z6740,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4760,Z7750,(R u79 Z646 79)⟩,⟨Z1503,Z5458,Z1503,Z1503⟩,⟨(R u49 Z2516 49),Z6162,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3452,Z7020,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R Z7200 u82 82),(R u1 Z91 1)⟩,⟨Z811,(R Z4960 u76 76),Z811,Z811⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5673 u38 38) u102 102),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u63 Z2826 63),(R Z6373 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3974 u76 76),Z7375,(R u86 Z290 86)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5111 u90 90) u112 112),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2110,Z5842,Z2110,Z2110⟩,⟨(R u127 Z3063 127),Z6576,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,(R Z4454 u112 112),(R (R Z7549 u88 88) u116 116),Z472⟩,⟨Z1364,(R (R (R Z5259 u20 20) u38 38) u102 102),Z1364,Z1364⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨Z3264,(R Z6799 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4799 u90 90),Z692,Z692⟩,⟨Z1536,(R Z5505 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2540 113),(R Z6196 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z7066,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3742,(R Z7228 u82 82),Z141⟩,⟨(R Z938 u20 20),(R Z5001 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1918 u102 102),(R (R (R Z5721 u38 38) u102 102) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2877,Z6416,Z2877,Z2877⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4054 u20 20) u76 76),Z7451,(R u79 Z346 79)⟩,⟨Z1181,(R (R Z5157 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u44 Z2138 44),Z5918,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3164 127),Z6631,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R (R Z4590 u38 38) u102 102),Z7595,Z512⟩,⟨Z1406,(R Z5292 u20 20),Z1406,Z1406⟩,⟨Z2358,Z6106,Z2358,Z2358⟩,⟨Z3320,Z6897,Z3320,Z3320⟩⟩,⟨⟨Z714,(R (R Z4850 u38 38) u102 102),Z714,Z714⟩,⟨Z1624,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1624,Z1624⟩,⟨(R u49 Z2609 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3551,(R Z7091 u88 88),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7107,(R u1 Z5 1)⟩,⟨Z719,(R (R Z4868 u38 38) u102 102),Z719,Z719⟩,⟨Z1644,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1644,Z1644⟩,⟨(R u113 Z2635 113),Z6236,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3760,(R Z7236 u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨Z949,(R Z5009 u76 76),Z949,Z949⟩,⟨Z1977,(R Z5734 u112 112),Z1977,Z1977⟩,⟨Z2884,Z6428,Z2884,Z2884⟩⟩,⟨⟨Z365,(R Z4077 u76 76),(R Z7489 u88 88),Z365⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5162 u38 38) u102 102),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u44 Z2147 44),Z5958,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3185,(R Z6643 u116 116),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4602 u38 38) u102 102),(R Z7627 u116 116),(R u15 Z524 15)⟩,⟨(R u124 Z1438 124),(R Z5298 u20 20),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R Z2370 u38 38),(R Z6114 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3326,(R Z6910 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7134 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z745 79),(R Z4894 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5576 u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),Z6266,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3810,(R (R Z7275 u82 82) u116 116),(R u1 Z211 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5044 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2025,(R (R Z5796 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6518,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z394,(R Z4194 u20 20),(R Z7510 u88 88),Z394⟩,⟨Z1280,(R Z5209 u20 20),Z1280,Z1280⟩,⟨(R u44 Z2191 44),Z5995,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u122 Z3222 122),Z6713,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4736 u76 76),Z7688,(R u44 Z585 44)⟩,⟨Z1490,(R (R Z5427 u90 90) u112 112),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6143,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R (R Z6956 u88 88) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R Z7178 u82 82),(R u1 Z45 1)⟩,⟨(R u15 Z762 15),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1798 100),(R (R Z5622 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6350 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3873,Z7322,(R Z269 u38 38)⟩,⟨Z1063,Z5091,Z1063,Z1063⟩,⟨Z2083,(R Z5819 u112 112),Z2083,Z2083⟩,⟨(R u63 Z3031 63),Z6556,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4374 u90 90),(R Z7531 u88 88),(R u65 Z440 65)⟩,⟨Z1341,(R (R (R Z5231 u20 20) u90 90) u112 112),Z1341,Z1341⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6036 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3252 127),(R Z6752 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4769 u20 20),Z7764,(R u79 Z658 79)⟩,⟨Z1512,(R (R Z5475 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z6174 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3462,(R Z7043 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z113,Z3697,(R (R Z7206 u82 82) u88 88),Z113⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z5690,Z1885,Z1885⟩,⟨(R u127 Z2846 127),(R Z6388 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,(R Z7402 u88 88),(R u15 Z308 15)⟩,⟨Z1136,Z5127,Z1136,Z1136⟩,⟨Z2121,(R Z5853 u112 112),Z2121,Z2121⟩,⟨(R u63 Z3127 63),(R Z6591 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z481,(R Z4498 u112 112),(R Z7562 u88 88),Z481⟩,⟨Z1375,(R Z5265 u20 20),Z1375,Z1375⟩,⟨Z2342,Z6079,Z2342,Z2342⟩,⟨(R u63 Z3273 63),Z6816,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z703,Z4810,Z703,Z703⟩,⟨(R Z1549 u90 90),(R Z5514 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2547 49),(R Z6204 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,Z7075,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z7118,(R u1 Z9 1)⟩,⟨Z723,(R (R (R Z4872 u38 38) u102 102) u112 112),Z723,Z723⟩,⟨(R Z1656 u88 88),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2669 u20 20) u60 60),Z6244,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩⟩,⟨⟨(R u100 Z177 100),Z3764,(R Z7242 u82 82),(R u100 Z177 100)⟩,⟨Z953,(R (R (R Z5023 u38 38) u76 76) u102 102),Z953,Z953⟩,⟨Z2003,Z5740,Z2003,Z2003⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6440 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z373,(R (R (R Z4087 u38 38) u76 76) u102 102),(R Z7493 u88 88),Z373⟩,⟨Z1235,Z5172,Z1235,Z1235⟩,⟨Z2167,(R Z5963 u82 82),Z2167,Z2167⟩,⟨(R Z3200 u58 58),Z6660,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4618 u38 38) u102 102),Z7645,(R u79 Z555 79)⟩,⟨Z1455,(R (R Z5303 u20 20) u112 112),Z1455,Z1455⟩,⟨Z2381,Z6119,Z2381,Z2381⟩,⟨Z3351,(R Z6915 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7149 u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z749 79),Z4902,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1752 100),(R (R Z5581 u90 90) u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2739 113),(R Z6282 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R (R Z7287 u82 82) u116 116),(R u65 Z226 65)⟩,⟨Z1037,(R (R Z5053 u76 76) u112 112),Z1037,Z1037⟩,⟨Z2030,(R (R Z5801 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u113 Z2956 113),Z6534,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4202 u20 20),(R Z7515 u88 88),(R Z402 u88 88)⟩,⟨(R Z1286 u90 90),(R Z5214 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,Z6006,Z2229,Z2229⟩,⟨(R u63 Z3233 63),Z6721,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4744 u76 76),Z7701,(R u15 Z620 15)⟩,⟨Z1494,(R Z5439 u112 112),Z1494,Z1494⟩,⟨(R u44 Z2465 44),Z6148,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3417,Z6985,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R (R Z7185 u82 82) u116 116),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),(R (R Z4932 u20 20) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,Z5640,Z1808,Z1808⟩,⟨(R u86 Z2792 86),(R Z6361 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3880,Z7355,(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),(R Z5102 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2096,Z5825,Z2096,Z2096⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6560 u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4410 u90 90),(R Z7537 u88 88),(R u65 Z449 65)⟩,⟨Z1350,(R (R (R Z5238 u20 20) u38 38) u102 102),Z1350,Z1350⟩,⟨Z2300,(R Z6046 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3257 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z680,(R (R (R Z4775 u20 20) u38 38) u102 102),Z7778,Z680⟩,⟨(R Z1522 u22 22),(R (R Z5480 u38 38) u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2531 113),(R Z6182 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R Z7049 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3725,(R (R Z7211 u82 82) u88 88),(R u65 Z118 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4976 u76 76) u90 90),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1894 u38 38),(R Z5698 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6403,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4022,(R Z7409 u88 88),(R u79 Z331 79)⟩,⟨Z1154,Z5137,Z1154,Z1154⟩,⟨Z2130,Z5861,Z2130,Z2130⟩,⟨(R u63 Z3140 63),Z6604,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z503,(R (R Z4519 u38 38) u102 102),(R Z7575 u116 116),Z503⟩,⟨Z1390,(R (R (R Z5279 u20 20) u38 38) u102 102),Z1390,Z1390⟩,⟨Z2347,(R Z6090 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3294 127),Z6844,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z707,(R Z4820 u90 90),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5521 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6210 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,(R Z7083 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7124,(R u65 Z20 65)⟩,⟨(R u15 Z731 15),Z4880,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5563 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),Z6252,(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u100 Z186 100),Z3773,(R Z7250 u82 82),(R u100 Z186 100)⟩,⟨Z963,(R (R (R Z5028 u38 38) u76 76) u102 102),Z963,Z963⟩,⟨Z2009,(R Z5747 u112 112),Z2009,Z2009⟩,⟨(R (R Z2911 u88 88) u116 116),Z6460,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z377,Z4138,(R (R Z7498 u88 88) u116 116),Z377⟩,⟨Z1248,(R Z5179 u112 112),Z1248,Z1248⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨(R u122 Z3208 122),Z6667,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z567,Z4646,Z7660,Z567⟩,⟨Z1468,(R Z5311 u20 20),Z1468,Z1468⟩,⟨(R (R Z2396 u102 102) u112 112),Z6130,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3359,(R Z6946 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z7156,(R u1 Z37 1)⟩,⟨(R u79 Z753 79),(R Z4909 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,(R (R Z5599 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2750,Z6310,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R Z7310 u88 88),(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),(R Z5062 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2050,(R (R Z5806 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u122 Z2997 122),Z6539,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z406,(R (R (R Z4218 u20 20) u38 38) u102 102),(R Z7520 u88 88),Z406⟩,⟨Z1291,(R Z5219 u20 20),Z1291,Z1291⟩,⟨(R Z2238 u108 108),(R Z6018 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),Z6737,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4754 u90 90),(R Z7727 u116 116),(R u15 Z631 15)⟩,⟨Z1499,Z5451,Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R Z6158 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R Z6998 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R Z7195 u82 82),Z88⟩,⟨(R u79 Z787 79),(R (R Z4952 u76 76) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1851 100),(R Z5659 u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2806,(R Z6367 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z284,(R Z3907 u20 20),Z7363,Z284⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5108 u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2107,Z5838,Z2107,Z2107⟩,⟨(R u127 Z3057 127),Z6571,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R (R Z4434 u38 38) u102 102),(R Z7544 u88 88),Z459⟩,⟨Z1361,(R (R (R Z5249 u20 20) u38 38) u102 102),Z1361,Z1361⟩,⟨Z2319,Z6060,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R Z6794 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R (R Z4780 u20 20) u112 112),Z7828,Z689⟩,⟨Z1530,Z5498,Z1530,Z1530⟩,⟨(R u113 Z2536 113),(R Z6192 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,Z7058,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R Z7224 u82 82) u116 116),(R u65 Z129 65)⟩,⟨Z917,(R Z4991 u76 76),Z917,Z917⟩,⟨Z1912,(R (R Z5718 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2871,Z6410,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z341 79),Z4038,Z7445,(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R Z5144 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,(R Z5870 u112 112),Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R Z6619 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4538 u112 112),Z7584,(R (R Z509 u76 76) u90 90)⟩,⟨Z1395,(R (R (R Z5284 u20 20) u38 38) u102 102),Z1395,Z1395⟩,⟨Z2352,(R Z6102 u82 82),Z2352,Z2352⟩,⟨Z3317,(R Z6887 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z711,(R (R Z4829 u38 38) u102 102),Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5528 u90 90) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6220 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,(R Z7087 u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,Z7129,(R u65 Z24 65)⟩,⟨(R u15 Z741 15),Z4886,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5569 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6258,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3795,(R Z7255 u82 82),(R u1 Z199 1)⟩,⟨Z969,(R (R Z5038 u76 76) u112 112),Z969,Z969⟩,⟨Z2016,(R (R Z5790 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u49 Z2930 49),Z6496,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z383,Z4158,(R Z7503 u88 88),Z383⟩,⟨Z1261,(R Z5187 u112 112),Z1261,Z1261⟩,⟨(R u122 Z2181 122),Z5990,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3215 122),(R Z6692 u116 116),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z576,(R Z4710 u112 112),Z7671,Z576⟩,⟨Z1478,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1478,Z1478⟩,⟨Z2401,Z6135,Z2401,Z2401⟩,⟨Z3378,(R Z6950 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7168,(R u1 Z41 1)⟩,⟨Z758,(R (R Z4922 u20 20) u76 76),Z758,Z758⟩,⟨(R Z1789 u36 36),(R (R Z5618 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2774 u38 38),Z6320,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z247,Z3854,(R Z7316 u88 88),Z247⟩,⟨(R u86 Z1053 86),(R (R Z5069 u20 20) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u100 Z2062 100),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u122 Z3008 122),Z6547,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4242 u20 20),(R Z7525 u88 88),(R u1 Z424 1)⟩,⟨Z1299,(R (R Z5224 u20 20) u90 90),Z1299,Z1299⟩,⟨(R u44 Z2246 44),Z6031,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3248 127),Z6742,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4761,(R Z7751 u116 116),(R u79 Z647 79)⟩,⟨Z1504,(R Z5460 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2517 49),Z6163,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3454,(R Z7037 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R (R Z7202 u82 82) u88 88),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4963 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z5674 u38 38) u102 102),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6374 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3978,Z7381,(R Z295 u102 102)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5112 u90 90),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2112,(R Z5843 u112 112),Z2112,Z2112⟩,⟨(R u124 (R u122 Z3101 122) 124),Z6579,(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩⟩,⟨⟨Z475,Z4458,(R Z7550 u88 88),Z475⟩,⟨Z1366,(R Z5260 u20 20),Z1366,Z1366⟩,⟨Z2330,Z6067,Z2330,Z2330⟩,⟨(R u63 Z3266 63),(R Z6802 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,(R (R Z4804 u38 38) u102 102),Z694,Z694⟩,⟨(R u86 Z1540 86),Z5507,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2541,(R Z6198 u82 82),Z2541,Z2541⟩,⟨Z3500,(R Z7068 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3749,(R Z7229 u82 82),Z146⟩,⟨(R Z939 u20 20),(R (R (R Z5003 u38 38) u76 76) u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1919 u102 102),(R (R Z5722 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2878,Z6420,Z2878,Z2878⟩⟩,⟨⟨Z349,(R (R Z4065 u76 76) u90 90),Z7453,Z349⟩,⟨Z1190,(R (R Z5158 u38 38) u102 102),Z1190,Z1190⟩,⟨(R u44 Z2140 44),(R Z5943 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3165 127),Z6632,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4593 u38 38) u102 102),Z7603,(R u15 Z513 15)⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z5293 u20 20),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨Z2360,Z6107,Z2360,Z2360⟩,⟨Z3321,(R Z6901 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z715,Z4852,Z715,Z715⟩,⟨Z1627,(R Z5535 u90 90),Z1627,Z1627⟩,⟨(R u49 Z2610 49),(R Z6226 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R (R Z7092 u88 88) u116 116),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z7114,(R u1 Z6 1)⟩,⟨Z720,(R (R Z4869 u38 38) u102 102),Z720,Z720⟩,⟨(R Z1653 u88 88),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),(R Z6238 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3761,(R Z7239 u82 82),(R (R Z167 u20 20) u36 36)⟩,⟨Z950,(R Z5011 u76 76),Z950,Z950⟩,⟨Z1978,Z5735,Z1978,Z1978⟩,⟨Z2888,Z6436,Z2888,Z2888⟩⟩,⟨⟨Z366,(R Z4079 u76 76),(R Z7490 u88 88),Z366⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5164 u38 38) u102 102),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u44 Z2149 44),Z5959,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3197,(R Z6644 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4606 u38 38) u102 102) u112 112),Z7633,(R u15 Z531 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5299 u20 20) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2372 u38 38),(R Z6115 u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3327,(R Z6911 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,Z7135,(R u65 Z29 65)⟩,⟨(R u79 Z746 79),Z4897,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5577 u90 90) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),Z6268,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3811,(R Z7276 u82 82),(R u1 Z213 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5046 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2027,(R (R Z5797 u38 38) u102 102),Z2027,Z2027⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6520,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z397,(R (R Z4197 u20 20) u90 90),(R Z7512 u88 88),Z397⟩,⟨(R Z1282 u90 90),(R Z5210 u20 20),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2197 44),Z5996,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3223,(R Z6714 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z586,(R (R Z4737 u76 76) u90 90),Z7693,Z586⟩,⟨Z1491,(R Z5428 u90 90),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6144,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R Z6957 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R Z7181 u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z763 15),(R (R Z4929 u20 20) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1799 100),(R (R Z5624 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6354 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3874,Z7325,(R (R Z270 u22 22) u38 38)⟩,⟨Z1065,(R (R Z5093 u38 38) u102 102),Z1065,Z1065⟩,⟨Z2084,Z5820,Z2084,Z2084⟩,⟨(R u63 Z3036 63),(R Z6557 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4378 u90 90),(R Z7532 u88 88),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5232 u20 20) u90 90),Z1343,Z1343⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6038,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u127 Z3253 127),(R Z6753 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4770 u20 20) u90 90),(R Z7766 u116 116),(R u79 Z659 79)⟩,⟨Z1513,(R (R Z5476 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2527 113),(R (R Z6177 u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R Z7045 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,(R (R Z7207 u82 82) u88 88),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4972 u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,Z5692,Z1886,Z1886⟩,⟨(R u127 Z2847 127),(R (R Z6390 u88 88) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4006,(R Z7403 u88 88),(R u15 Z309 15)⟩,⟨Z1141,(R (R Z5129 u38 38) u102 102),Z1141,Z1141⟩,⟨Z2122,Z5854,Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R Z6592 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z483,Z4502,(R (R Z7564 u88 88) u116 116),Z483⟩,⟨Z1376,(R Z5267 u20 20),Z1376,Z1376⟩,⟨Z2343,Z6080,Z2343,Z2343⟩,⟨(R u63 Z3274 63),Z6819,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z704,(R Z4815 u90 90),Z704,Z704⟩,⟨Z1553,(R (R Z5517 u90 90) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2548 49),(R Z6206 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3519,(R Z7079 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7119,(R u1 Z12 1)⟩,⟨(R u15 Z726 15),(R (R Z4873 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6246,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z179,Z3765,(R Z7244 u82 82),Z179⟩,⟨Z960,(R (R (R Z5024 u38 38) u76 76) u102 102),Z960,Z960⟩,⟨Z2004,Z5742,Z2004,Z2004⟩,⟨(R (R Z2908 u88 88) u116 116),Z6451,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z374,(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7494 u88 88),Z374⟩,⟨Z1236,Z5173,Z1236,Z1236⟩,⟨(R u122 Z2168 122),(R Z5964 u82 82),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3201,(R Z6662 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),Z4630,(R Z7649 u116 116),(R u79 Z556 79)⟩,⟨Z1456,(R Z5304 u20 20),Z1456,Z1456⟩,⟨Z2384,Z6123,Z2384,Z2384⟩,⟨Z3352,(R Z6918 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7150,(R u65 Z34 65)⟩,⟨(R u79 Z750 79),(R (R Z4904 u20 20) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1753 100),(R (R Z5583 u90 90) u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2743 113),(R Z6283 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R (R Z7290 u82 82) u116 116),(R u65 Z227 65)⟩,⟨Z1038,(R Z5055 u76 76),Z1038,Z1038⟩,⟨Z2038,(R (R Z5802 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u113 Z2958 113),Z6535,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4206 u20 20),(R Z7516 u88 88),(R Z403 u88 88)⟩,⟨Z1287,(R Z5215 u20 20),Z1287,Z1287⟩,⟨Z2230,Z6007,Z2230,Z2230⟩,⟨(R u63 Z3234 63),Z6727,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4747 u76 76) u112 112),Z7714,(R u15 Z621 15)⟩,⟨Z1495,Z5440,Z1495,Z1495⟩,⟨Z2478,Z6154,Z2478,Z2478⟩,⟨Z3418,Z6993,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R Z7186 u82 82),(R u65 Z68 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4933 u20 20) u76 76) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,(R Z5647 u112 112),Z1817,Z1817⟩,⟨(R u86 Z2794 86),(R Z6362 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z275,Z3881,(R Z7359 u116 116),Z275⟩,⟨(R u86 Z1111 86),(R Z5103 u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2099,(R Z5828 u112 112),Z2099,Z2099⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6562,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4418 u90 90),(R Z7539 u88 88),(R u65 Z450 65)⟩,⟨Z1351,(R Z5240 u20 20),Z1351,Z1351⟩,⟨Z2303,Z6050,Z2303,Z2303⟩,⟨(R u127 Z3258 127),(R Z6762 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z682,(R Z4776 u20 20),Z7780,Z682⟩,⟨(R Z1525 u22 22),Z5491,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2532 113),(R Z6183 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,(R (R Z7050 u82 82) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u65 Z126 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4978 u76 76) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1896 u38 38),(R Z5702 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,Z6406,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z4026,Z7412,(R u79 Z334 79)⟩,⟨Z1167,(R (R Z5139 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2131,(R Z5863 u112 112),Z2131,Z2131⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4520 u38 38) u102 102),Z7576,(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R (R (R Z5280 u20 20) u38 38) u102 102),Z1392,Z1392⟩,⟨Z2348,(R Z6091 u116 116),Z2348,Z2348⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6846,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z708,(R (R Z4822 u90 90) u112 112),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6211 u82 82),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3536,(R Z7084 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7125 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),Z4882,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5566 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6254,Z2700,Z2700⟩⟩,⟨⟨(R Z188 u76 76),Z3774,(R Z7251 u82 82),(R Z188 u76 76)⟩,⟨Z964,(R Z5029 u76 76),Z964,Z964⟩,⟨Z2010,(R Z5749 u112 112),Z2010,Z2010⟩,⟨Z2912,(R Z6483 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z378,Z4142,(R Z7499 u88 88),Z378⟩,⟨Z1256,Z5180,Z1256,Z1256⟩,⟨(R u122 Z2172 122),Z5979,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3209 122),Z6668,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4658 u112 112),Z7665,(R u44 Z569 44)⟩,⟨Z1469,(R Z5418 u90 90),Z1469,Z1469⟩,⟨(R Z2397 u112 112),Z6131,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3372,(R Z6947 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7159,(R u1 Z38 1)⟩,⟨(R u79 Z754 79),(R Z4910 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),(R Z5604 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z6311,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R Z7311 u88 88),(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5064 u20 20) u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5807 u38 38) u102 102) u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u124 (R u122 Z3002 122) 124),Z6540,(R u124 (R u122 Z3002 122) 124),(R u124 (R u122 Z3002 122) 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4219 u20 20) u38 38) u102 102),(R Z7522 u88 88),(R u1 Z408 1)⟩,⟨Z1293,(R Z5221 u20 20),Z1293,Z1293⟩,⟨(R Z2240 u108 108),(R Z6019 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3239 63),Z6738,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4757,(R Z7730 u116 116),(R u15 Z634 15)⟩,⟨Z1500,(R (R Z5455 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R Z6159 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,Z6999,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z7198 u82 82),(R u1 Z89 1)⟩,⟨(R u79 Z792 79),(R Z4955 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1857 100),Z5660,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2814 63),(R Z6368 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3943,Z7368,(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5109 u90 90),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2108,(R Z5839 u112 112),Z2108,Z2108⟩,⟨(R u127 Z3061 127),Z6572,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z465,Z4438,(R Z7546 u88 88),Z465⟩,⟨Z1362,(R (R Z5254 u20 20) u112 112),Z1362,Z1362⟩,⟨Z2326,Z6062,Z2326,Z2326⟩,⟨(R u127 Z3262 127),(R Z6795 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z690,(R Z4781 u20 20),(R Z7837 u116 116),Z690⟩,⟨(R u86 Z1534 86),(R Z5499 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),(R Z6194 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,Z7060,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7225 u82 82),(R u65 Z130 65)⟩,⟨Z934,(R (R (R Z4993 u38 38) u76 76) u102 102),Z934,Z934⟩,⟨Z1913,(R (R Z5719 u38 38) u102 102),Z1913,Z1913⟩,⟨Z2872,Z6412,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z343 79),Z4046,Z7446,(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),Z5145,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z5890,Z2136,Z2136⟩,⟨(R u127 Z3162 127),Z6623,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4542,Z7590,(R Z510 u90 90)⟩,⟨Z1397,(R (R Z5288 u20 20) u112 112),Z1397,Z1397⟩,⟨Z2354,(R Z6103 u82 82),Z2354,Z2354⟩,⟨Z3318,Z6891,Z3318,Z3318⟩⟩,⟨⟨Z712,(R (R Z4840 u38 38) u102 102),Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5529 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3546,(R Z7088 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7130,(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z4888,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5571 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2713 49),Z6260,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3797,(R (R Z7269 u82 82) u116 116),(R u1 Z200 1)⟩,⟨Z1004,(R Z5039 u76 76),Z1004,Z1004⟩,⟨Z2019,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2019,Z2019⟩,⟨(R u49 Z2932 49),Z6500,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z386,Z4170,(R Z7505 u88 88),Z386⟩,⟨Z1273,(R Z5189 u112 112),Z1273,Z1273⟩,⟨(R u122 Z2182 122),Z5991,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3216 122),Z6695,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z579,(R Z4718 u112 112),(R Z7682 u116 116),Z579⟩,⟨Z1480,(R Z5423 u90 90),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3380,(R Z6952 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R Z7170 u116 116),(R u1 Z42 1)⟩,⟨(R u15 Z759 15),(R (R (R Z4923 u20 20) u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,(R (R Z5619 u38 38) u102 102),Z1791,Z1791⟩,⟨(R Z2775 u22 22),Z6328,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z249,Z3861,(R (R Z7317 u88 88) u116 116),Z249⟩,⟨(R u86 Z1057 86),(R Z5070 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u100 Z2063 100),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6548,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4250 u20 20),(R Z7527 u88 88),(R u1 Z426 1)⟩,⟨Z1302,(R (R (R (R Z5226 u20 20) u38 38) u90 90) u102 102),Z1302,Z1302⟩,⟨(R u44 Z2249 44),Z6032,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3249 127),Z6744,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4764 u112 112),Z7752,(R u79 Z648 79)⟩,⟨Z1506,Z5463,Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z6164,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z7038 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R (R Z7203 u82 82) u88 88),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R Z5676 u38 38) u102 102) u112 112),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6375 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,(R Z3982 u20 20),(R Z7399 u88 88),Z300⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5114 u90 90),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2113,(R Z5847 u112 112),Z2113,Z2113⟩,⟨(R u124 (R u122 Z3110 122) 124),Z6580,(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩⟩,⟨⟨Z476,Z4470,(R Z7553 u88 88),Z476⟩,⟨Z1369,(R Z5261 u20 20),Z1369,Z1369⟩,⟨Z2331,Z6068,Z2331,Z2331⟩,⟨(R u63 Z3267 63),(R Z6804 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z695,Z4806,Z695,Z695⟩,⟨(R u86 Z1541 86),(R Z5509 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2542 49),(R Z6199 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3501,Z7071,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z152,Z3756,(R Z7231 u82 82),Z152⟩,⟨(R Z940 u20 20),(R Z5005 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u102 102),(R (R Z5724 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2880,Z6423,Z2880,Z2880⟩⟩,⟨⟨Z353,(R (R Z4066 u76 76) u90 90),Z7461,Z353⟩,⟨Z1191,(R (R Z5159 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2141,Z5954,Z2141,Z2141⟩,⟨(R u127 Z3166 127),Z6638,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4594 u38 38) u102 102),(R Z7609 u116 116),(R u15 Z517 15)⟩,⟨Z1425,(R (R Z5294 u20 20) u112 112),Z1425,Z1425⟩,⟨Z2361,Z6108,Z2361,Z2361⟩,⟨Z3323,(R (R Z6903 u82 82) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z716,Z4853,Z716,Z716⟩,⟨Z1629,(R Z5536 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6227 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,(R Z7093 u88 88),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34607 ok34607)

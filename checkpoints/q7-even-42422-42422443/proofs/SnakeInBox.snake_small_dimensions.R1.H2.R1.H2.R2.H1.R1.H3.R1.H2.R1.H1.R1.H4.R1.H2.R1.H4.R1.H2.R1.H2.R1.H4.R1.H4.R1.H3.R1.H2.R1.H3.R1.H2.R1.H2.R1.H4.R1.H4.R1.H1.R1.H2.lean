import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s35670 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 909834881834975274) (lf 90117)) (node (lf 30239724216359) (lf 1134986279256391696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810629) (lf 9150485882748046737466) (lf 1810629) (lf 1810629)) (node (lf 16443662547) (lf 828737101985300488) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 3539315) (lf 8117450199120411656248) (lf 1138699)) (node (lf 1089973376486105234) (lf 7379508363183486566428) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804116066455) (lf 122607492284428) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554777) (lf 909808493555515404) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3556941829) (lf 107214866432040) (lf 8560199085085080240196) (lf 3556941829)) (node (lf 16711622837) (lf 927841584031383592) (lf 16711622837) (lf 16711622837)) (node (lf 1925349) (lf 122608700391466) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 828743699055067156) (lf 1056879) (lf 1056879))) (node (node (lf 15944730714125) (lf 900825483422728227) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369576645) (lf 9298086850338686091310) (lf 15369576645) (lf 15369576645)) (node (lf 1117024664621465800) (lf 1099000917779185732) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490065) (lf 1044953870738718740) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3457359) (lf 134154915053610) (lf 1597587)) (node (lf 57728185999399) (lf 7084369458605781860368) (lf 57728185999399) (lf 57728185999399)) (node (lf 1974479) (lf 9150512907644345892928) (lf 1974479) (lf 1974479)) (node (lf 8121131109) (lf 7231952413996934955016) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 3539325) (lf 990910677626093624) (lf 1171471)) (node (lf 11363716799950764785684) (lf 7600896313666168111132) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12765561280206010400794) (lf 1004393986301149204) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9445854497302812229816) (lf 97860561813516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1499287) (lf 136352529055784) (lf 9003056050843736145988) (lf 1499287)) (node (lf 1126004372998078618) (lf 1080969471201902632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443580645) (lf 891817741525762098) (lf 16443580645) (lf 16443580645)) (node (lf 2023647) (lf 972875385979420692) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084564) (lf 1116999922857476160) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466154191170060422) (lf 7896071253637961613364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639371844329750628) (lf 1099000918718709842) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211559) (lf 828753594928267302) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 7748515314347014651954) (lf 1543577607)) (node (lf 16040452263) (lf 9150449830861283524624) (lf 16040452263) (lf 16040452263)) (node (lf 120410953375891) (lf 9150666034429723279432) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 74774038937608) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187857) (lf 878297594512916496) (lf 107759387836476) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 8855364982673246896156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 118760074805268) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 891820483057057804) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416360585) (lf 864790088998453300) (lf 9003056054142271029322) (lf 12416360585)) (node (lf 532543) (lf 1117024657037197352) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 122610043519032) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 909808493555843092) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 981902379597906006) (lf 1564833) (lf 1564833)) (node (lf 15638012103) (lf 9150566944242804670516) (lf 15638012103) (lf 15638012103)) (node (lf 16175194287) (lf 1099005867393450088) (lf 16175194287) (lf 16175194287)) (node (lf 3522863) (lf 8560172046994641551398) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1098997068280528946) (lf 1122313)) (node (lf 63225610002451) (lf 927827290380107804) (lf 63225610002451) (lf 63225610002451)) (node (lf 1531287651155066948) (lf 891817738707189768) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 16577880247) (lf 8560235080896750436360) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 864776894657355804) (lf 14496399420) (lf 5570453523)) (node (lf 66524279136309) (lf 1080959575597105192) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 14496399372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 878307492667850806) (lf 9003056064037875679324) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 8855274920576303972398) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 14966161468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 7748524305053594992660) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 7084252365015470014480) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 8043681236124437119030) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 6789068426640514777096) (lf 1974511) (lf 1974511)) (node (lf 3522875) (lf 828760191729549354) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 90119) (lf 3211591) (lf 1044942872669356074) (lf 90119)) (node (lf 88858040197222780681601030) (lf 7379481334988652527632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 43435743043599) (lf 9150666026733141884986) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 909801896485928968) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885902347) (lf 3252619) (lf 972886383511781432) (lf 2885902347)) (node (lf 31339638579221) (lf 8855247889082935050268) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 107764957872140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775325369) (lf 1044916484389896204) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99516339626131) (lf 109955994943523) (lf 8117513256112264724548) (lf 99516339626131)) (node (lf 33539064487979) (lf 1135007169977434152) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 14497079338) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 909808493555695636) (lf 974959) (lf 974959))) (node (node (lf 51129505521677) (lf 927847081589628992) (lf 51129505521677) (lf 51129505521677)) (node (lf 56630687948871) (lf 6863008549512073887796) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742763) (lf 1044943978019749958) (lf 7315742763) (lf 7315742763)) (node (lf 3227925) (lf 990873289130475540) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 7231952437086679138354) (lf 1409359877)) (node (lf 1333122668064743432) (lf 9150404794865009737744) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1974417) (lf 9150548936441364922432) (lf 1974417) (lf 1974417)) (node (lf 112434676557187077582389300) (lf 972878683709046792) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301739535) (lf 3473791) (lf 8560280143281303289912) (lf 5301739535)) (node (lf 134702591025331) (lf 7379562406379015110684) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139091) (lf 1004400583371014164) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 101159096745996) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 878301994572759086) (lf 990910678565617734) (lf 12282159239)) (node (lf 68723839311931) (lf 963880277192015912) (lf 68723839311931) (lf 68723839311931)) (node (lf 2007269) (lf 1004423675128807474) (lf 2007269) (lf 2007269)) (node (lf 9445859000902036996286) (lf 9002812830075578630164) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 927851487487967304) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 9298023803242437673012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 14496399423) (lf 1957999) (lf 1957999)) (node (lf 3424553) (lf 9002839861568947552294) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 882803390747803698) (lf 4764917767)) (node (lf 1974447) (lf 9298059812248247402512) (lf 1974447) (lf 1974447)) (node (lf 1089990970752647314) (lf 9298276025712291807322) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147495) (lf 972885280778911752) (lf 8121147495) (lf 8121147495))) (node (node (lf 1224996691971784716) (lf 878307490117713936) (lf 1044943972181000252) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 9150566931048665137180) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 1044957719029415956) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 990899676335603724) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563942537) (lf 900827139937992756) (lf 1098997070428012626) (lf 14563942537)) (node (lf 1581247) (lf 7379508373079091216430) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 1099000916973879352) (lf 16577781959) (lf 16577781959)) (node (lf 17249018049) (lf 1044916484390223892) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564827) (lf 1080983770423492698) (lf 1564827) (lf 1564827)) (node (lf 128106595147913) (lf 9298276004821570879540) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 747672307484426248) (lf 16040911023) (lf 16040911023)) (node (lf 3326259) (lf 8560181054193896308774) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40134925950981) (lf 3260781) (lf 882806686598266936) (lf 40134925950981)) (node (lf 92487031301390908245950482) (lf 1116978477548240924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 1004423672310235144) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 118756383490056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 1098999263142838332) (lf 12013707411)) (node (lf 35737953542185) (lf 837768490630152232) (lf 35737953542185) (lf 35737953542185)) (node (lf 23623073824) (lf 1004423674323501094) (lf 23623073824) (lf 23623073824)) (node (lf 114852675792889672121417788) (lf 1098999263142838284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 981891933365026870) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 7600923345159537033262) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 891820491177246788) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211529) (lf 891794097328144404) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 9150287701274697891856) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 9150512902146787754038) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 7748299118475156291592) (lf 1990771) (lf 1990771)) (node (lf 3326269) (lf 101159096746026) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1044943972181000234) (lf 1106053)) (node (lf 127005875364007) (lf 7084360451406527102992) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 7896107289032050409536) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 6789203534629336137736) (lf 2007157) (lf 2007157))) (node (node (lf 111061010333835) (lf 3506553) (lf 972888582535069752) (lf 111061010333835)) (node (lf 64324987412501) (lf 7084369465202851627036) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885015) (lf 14967046156) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 91263491948556) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99516339626117) (lf 113262784528424) (lf 990910678431400004) (lf 99516339626117)) (node (lf 32439015923739) (lf 963872580610506792) (lf 32439015923739) (lf 32439015923739)) (node (lf 1089999768121016514) (lf 12818677802) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105583) (lf 81371108556820) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 981890277923356707) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 9297978767246163886132) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266859) (lf 122609103372362) (lf 8255266859) (lf 8255266859)) (node (lf 3391773) (lf 1098959680724369428) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 9002839868166017318962) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 8043618164838932889616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7718232147) (lf 9298140903429819285568) (lf 7718232147) (lf 7718232147)) (node (lf 139104933028069) (lf 9002839845076273135624) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 107214061027363) (lf 9003056044246666379320) (lf 9731956875)) (node (lf 12416622741) (lf 8855301932278463594524) (lf 12416622741) (lf 12416622741)) (node (lf 120410684874907) (lf 105013293056020) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332443) (lf 990893079265738764) (lf 8255332443) (lf 8255332443))) (node (node (lf 12416376981) (lf 963877534318641198) (lf 8560280150977884684358) (lf 12416376981)) (node (lf 35738221977629) (lf 1135017065582231592) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986815079) (lf 1098983324385181746) (lf 7986815079) (lf 7986815079)) (node (lf 1056893) (lf 7748461254658811691028) (lf 1056893) (lf 1056893))) (node (node (lf 221207) (lf 1135017065582231587) (lf 221207) (lf 221207)) (node (lf 1477220814650114056) (lf 9150485879449511854132) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584210991) (lf 134154915668084) (lf 7584210991) (lf 7584210991)) (node (lf 3260715) (lf 990883183661121574) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 8560181060790966075442) (lf 11208302727)) (node (lf 1974465) (lf 9298239956233342550032) (lf 1974465) (lf 1974465)) (node (lf 6241804309) (lf 1004384089891045384) (lf 6241804309) (lf 6241804309)) (node (lf 7986896951) (lf 9002893888271801679880) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187977) (lf 1116999919636250640) (lf 1098989367538040892) (lf 1187977)) (node (lf 7010591510958326464662) (lf 9298275991627431346204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761885) (lf 1098959680724000788) (lf 761885) (lf 761885)) (node (lf 2072701) (lf 118760543928332) (lf 2072701) (lf 2072701))) (node (node (lf 972865490509791368) (lf 1080962874132037667) (lf 9003056058540317540434) (lf 972865490509791368)) (node (lf 1581121) (lf 6863008546213539004462) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 108864469516348) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 1117024662070427760) (lf 1826967) (lf 1826967)) (node (lf 128107668906181) (lf 8855274924974350483510) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856946281) (lf 882780298318807048) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359031) (lf 990910676418134054) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 990893079265771576) (lf 79791760605864921497911300)) (node (lf 100617462112403) (lf 7084333436405832597532) (lf 100617462112403) (lf 100617462112403)) (node (lf 1540278906820018198) (lf 1098983321566609416) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 66528306077753) (lf 1044909887589253128) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 1135014318951071772) (lf 7453376426261984362564) (lf 12013756563)) (node (lf 106115288719541) (lf 963869282075574312) (lf 106115288719541) (lf 106115288719541)) (node (lf 876645) (lf 1098983323579875366) (lf 876645) (lf 876645)) (node (lf 1153060609606975708) (lf 6567788569145960087572) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698127515) (lf 878307492936286266) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 9150449847353957941294) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 1004418178778546244) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178765) (lf 909808495837659156) (lf 3178765) (lf 3178765))) (node (node (lf 12953329809) (lf 819734300642836496) (lf 12953329809) (lf 12953329809)) (node (lf 15772377291) (lf 7379562422871689527354) (lf 15772377291) (lf 15772377291)) (node (lf 7986896979) (lf 9002677715489687502856) (lf 7986896979) (lf 7986896979)) (node (lf 3440961) (lf 1044936275599491114) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1098993765584617514) (lf 1138823)) (node (lf 126455515504774) (lf 8855247882485865283600) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893165199) (lf 9298059838636526469184) (lf 13893165199) (lf 13893165199)) (node (lf 7852679221) (lf 7748434226463977652232) (lf 7852679221) (lf 7852679221))) (node (node (lf 1206973497100812292) (lf 3244411) (lf 8117513249515194957880) (lf 1206973497100812292)) (node (lf 64325524299797) (lf 9150404801462079504412) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 14966161420) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956054201) (lf 1044926379994693644) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838659603) (lf 131948912074792) (lf 8560280149878373056580) (lf 5838659603)) (node (lf 94905178124557991190806554) (lf 900825483422728232) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047258181) (lf 105015306321970) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 7231925398996240449556) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 1080969471201927232) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 9150422829054728552500) (lf 118211393151111) (lf 118211393151111)) (node (lf 137454927306954) (lf 1004423677276291154) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408159) (lf 6789203551122010554406) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1220741) (lf 3391835) (lf 1044932977064640562) (lf 1220741)) (node (lf 11142328850567594852366) (lf 7600923328666862616592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7718199315) (lf 9150512912042392404040) (lf 7718199315) (lf 7718199315)) (node (lf 1135043461982863588) (lf 945830694041911304) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 119859854393379) (lf 945863679390810172) (lf 11745222791)) (node (lf 1499191) (lf 8043681221830785957916) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 1004411578487455764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 14496006156) (lf 8255135803) (lf 8255135803))) (node (node (lf 14564139159) (lf 1135014320159031342) (lf 972892981789605962) (lf 14564139159)) (node (lf 11658630518499585720348) (lf 1080981565829988392) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7986798631) (lf 882810542673657912) (lf 7986798631) (lf 7986798631)) (node (lf 8658034753) (lf 828743702544842772) (lf 8658034753) (lf 8658034753))) (node (node (lf 10551816850932691550222) (lf 981897981551394894) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 119310502125765) (lf 9298086853637220974644) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449731119) (lf 122610311331932) (lf 7449731119) (lf 7449731119)) (node (lf 3408175) (lf 7305793449980110340134) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 8117513246216660074546) (lf 11208417415)) (node (lf 1466419) (lf 819740897712603164) (lf 1466419) (lf 1466419)) (node (lf 7852499013) (lf 105012487749640) (lf 7852499013) (lf 7852499013)) (node (lf 16712130791) (lf 9002902895471056437256) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 107212853018652) (lf 115455969345596) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 864786790262095912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 860285396503117862) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558125) (lf 118761349333004) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 972878685320413320) (lf 1135006070465789987) (lf 127557845221480) (lf 972878685320413320)) (node (lf 11806208975238779568160) (lf 9297978763947629002798) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66527500754985) (lf 127550328660028) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 8560172037099036901396) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 6420169578360718196752) (lf 1318945) (lf 1318945)) (node (lf 14564270217) (lf 7600923349557583544374) (lf 14564270217) (lf 14564270217)) (node (lf 1657395039200723052) (lf 1044909887320064008) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3522871) (lf 8560280133385698639910) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9731907717) (lf 3506545) (lf 7305793459875714990136) (lf 9731907717)) (node (lf 102816619585683) (lf 9150368772665060474908) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415315) (lf 105014500835340) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872496543863466164280) (lf 801722100888010764) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 107214463729704) (lf 891820485607211076) (lf 1220629)) (node (lf 136902151184567) (lf 1135006070465789992) (lf 136902151184567) (lf 136902151184567)) (node (lf 942147) (lf 4228349994) (lf 942147) (lf 942147)) (node (lf 139105000128732) (lf 972868788909555732) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 9298059828740921819182) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 1044957722250641476) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326221) (lf 8560235087493820203028) (lf 3326221) (lf 3326221))) (node (node (lf 1482885) (lf 963849490866176016) (lf 1482885) (lf 1482885)) (node (lf 8634058124478159274122) (lf 9150449853951027707962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 972868788104249352) (lf 7718199347) (lf 7718199347)) (node (lf 3547567) (lf 14496006186) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 945863679390810154) (lf 155653)) (node (lf 56628003282983) (lf 6641611572038928285712) (lf 56628003282983) (lf 56628003282983)) (node (lf 14765605060) (lf 9298059835337991585850) (lf 14765605060) (lf 14765605060)) (node (lf 16443662515) (lf 74770817564680) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812045835) (lf 3178869) (lf 8560172056890246201400) (lf 1812045835)) (node (lf 1089973376620322962) (lf 7600869292068403839004) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798002144061571270) (lf 105015708942348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554745) (lf 945837291111350284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182836931262867980292) (lf 105557411561507) (lf 909834884116725828) (lf 10182836931262867980292)) (node (lf 16711688377) (lf 981884780365135912) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 108864469516330) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 81367887331348) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025421) (lf 900825483422752832) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026930679425286276) (lf 9150566940944269787182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117024664621449416) (lf 1004418178912763974) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522833) (lf 118757188796436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 873778601320824964) (lf 3490127) (lf 1098999263142838314) (lf 873778601320824964)) (node (lf 57727112241161) (lf 7379517363785671557136) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695889) (lf 9298086860234290741312) (lf 1695889) (lf 1695889)) (node (lf 8121131061) (lf 7305739390291907379208) (lf 8121131061) (lf 8121131061))) (node (node (lf 1140973579) (lf 3359103) (lf 1044953873154637880) (lf 1140973579)) (node (lf 11363716799950966136852) (lf 8855274910680699322396) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12765696388745191374874) (lf 105013292908564) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9187586568371679461560) (lf 882803388063301644) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1761431) (lf 138546787147816) (lf 1098986069003436100) (lf 1761431)) (node (lf 137451705688218) (lf 1116998268757737512) (lf 137451705688218) (lf 137451705688218)) (node (lf 15638241477) (lf 1004418177570586674) (lf 15638241477) (lf 15638241477)) (node (lf 2023615) (lf 8117369114535909539860) (lf 2023615) (lf 2023615))) (node (node (lf 120957017759898) (lf 1135012667535654947) (lf 120957017759898) (lf 120957017759898)) (node (lf 8486466157489704943750) (lf 8043645206227906461748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868458) (lf 120960776134748) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227943) (lf 7231952430489609371686) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 972885283597484082) (lf 2617319431)) (node (lf 1071961176664227982) (lf 9298023783451228373008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970954113218) (lf 9298239987019668127816) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982748852) (lf 1098953083654209544) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9346855575561) (lf 878301992559493136) (lf 1098986069003108412) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 9150512887853136592924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761947) (lf 122610043224084) (lf 761947) (lf 761947)) (node (lf 16980598971) (lf 909834881834975244) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563844233) (lf 878307492533633076) (lf 990910679370924114) (lf 14563844233)) (node (lf 516155) (lf 1135039055815114792) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1044940129259290680) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 945837291111677972) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 13490512009) (lf 9298140896832749518900) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 134153237332076) (lf 16040943823) (lf 16040943823)) (node (lf 3162419) (lf 882796793678037030) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541129293831) (lf 3178861) (lf 9003001997752602951730) (lf 22541129293831)) (node (lf 63225878437907) (lf 963856087935942684) (lf 63225878437907) (lf 63225878437907)) (node (lf 1531287651155066900) (lf 1004413776705437704) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16577781975) (lf 9002956938666584981512) (lf 16577781975) (lf 16577781975))) (node (node (lf 82814444134824463330082835) (lf 878307490923020316) (lf 134154915053628) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 1116988373152940072) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 1004411579695415334) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 134154915053580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 900827140072210486) (lf 1098999263142969436) (lf 3959644179)) (node (lf 12953526433) (lf 9150422825756193669166) (lf 12953526433) (lf 12953526433)) (node (lf 62129453998121) (lf 134148203733052) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326211) (lf 972886381095862292) (lf 3326211) (lf 3326211))) (node (node (lf 270353) (lf 7379400270195359711248) (lf 270353) (lf 270353)) (node (lf 58829979639883) (lf 8855337975369133785142) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952553) (lf 666607515668217864) (lf 17248952553) (lf 17248952553)) (node (lf 3178813) (lf 882803388063301674) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 107759387836458) (lf 155655)) (node (lf 88859811084653856798556166) (lf 8043564121643404345360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1504245711217672206) (lf 9298239979323086733370) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16846315699) (lf 118756382949384) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 3375481) (lf 8560181064089500958776) (lf 5033517067)) (node (lf 64325255864371) (lf 9150395794262824747036) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 122608700391436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 81371108376588) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312389) (lf 109955995164712) (lf 8560235113882099269700) (lf 10537312389)) (node (lf 67624059232307) (lf 864793387331960872) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892547) (lf 120959097602090) (lf 1892547) (lf 1892547)) (node (lf 14093889000144529899582) (lf 118757188255764) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 33537050976269) (lf 927848738507571264) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 7084369478396991160372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960523) (lf 122608834936902) (lf 7449960523) (lf 7449960523)) (node (lf 3277077) (lf 9003001981259928535060) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 7748461271151486107698) (lf 4630585349)) (node (lf 58827831894059) (lf 9297978747454954586128) (lf 58827831894059) (lf 58827831894059)) (node (lf 131955221397648) (lf 9298122889031309770816) (lf 131955221397648) (lf 131955221397648)) (node (lf 139104933028083) (lf 8117396129536604045320) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723147) (lf 3506559) (lf 990893080339775544) (lf 5301723147)) (node (lf 12148170901) (lf 7600923335263932383260) (lf 12148170901) (lf 12148170901)) (node (lf 121510733439131) (lf 860288693830090772) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 882806686598234124) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 1044953874094161990) (lf 14429642887)) (node (lf 33539064504349) (lf 981894675969933352) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876165) (lf 1044940128856637490) (lf 1876165) (lf 1876165)) (node (lf 2105473) (lf 828743699323617300) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 981894683016511560) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 7896107282434980642868) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211051) (lf 14497079404) (lf 7584211051) (lf 7584211051)) (node (lf 3162411) (lf 882796790993616934) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 9002893911361545863218) (lf 4765048839)) (node (lf 12953444497) (lf 8855419019271705673744) (lf 12953444497) (lf 12953444497)) (node (lf 8929206034056095482002) (lf 9298276037806919712880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 8117450172732132589576) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784712) (lf 927848735286345744) (lf 1098987168514752572) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 81371108728852) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 1044942872669356044) (lf 16846250171) (lf 16846250171))) (node (node (lf 14564139169) (lf 927848737702264884) (lf 8560280157574954451026) (lf 14564139169)) (node (lf 1564859) (lf 8855247898978539700270) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 107756703440956) (lf 16577781927) (lf 16577781927)) (node (lf 17248952513) (lf 81371108704276) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 1117012567442522202) (lf 1826971) (lf 1826971)) (node (lf 14564270277) (lf 7084387493895012302902) (lf 14564270277) (lf 14564270277)) (node (lf 16040714415) (lf 801715503818178568) (lf 16040714415) (lf 16040714415)) (node (lf 3375413) (lf 9002902911963730853926) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 891813885987225656) (lf 40134926016521)) (node (lf 92487031319405306755432466) (lf 1134992876326158364) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 47834326425623) (lf 1044940126038065160) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1098997065461956616) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 981891931620196380) (lf 127550597431356) (lf 14161191059)) (node (lf 66524816023605) (lf 864790088797028392) (lf 66524816023605) (lf 66524816023605)) (node (lf 193522637176864) (lf 1044940128051331110) (lf 193522637176864) (lf 193522637176864)) (node (lf 114852675792886373586534460) (lf 127550597431308) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361555) (lf 1080971125167358006) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 1004411581708681284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227913) (lf 9002902902068126203924) (lf 3227913) (lf 3227913))) (node (node (lf 12953329821) (lf 9297861653864642740240) (lf 12953329821) (lf 12953329821)) (node (lf 14698537163) (lf 9150666024534118629430) (lf 14698537163) (lf 14698537163)) (node (lf 7986913395) (lf 8117233999950018412552) (lf 7986913395) (lf 7986913395)) (node (lf 3350935) (lf 882806686598234154) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1044946171204288554) (lf 1138821)) (node (lf 127005875298439) (lf 7379508356586416799760) (lf 127005875298439) (lf 127005875298439)) (node (lf 16040714443) (lf 8043681241621995257920) (lf 16040714443) (lf 16040714443)) (node (lf 8121131123) (lf 801715504489578504) (lf 8121131123) (lf 8121131123))) (node (node (lf 15944059559947) (lf 3539321) (lf 8560199078488010473528) (lf 15944059559947)) (node (lf 33538930286613) (lf 7379517370382741323804) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885001) (lf 122610311200780) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 882796790993436684) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 810733704834072708) (lf 117660831105064) (lf 1044953873959944260) (lf 810733704834072708)) (node (lf 67623924949035) (lf 1080966172666970152) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 134153237332010) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 1098959680723828756) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 981890277923381312) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 113812943986823) (lf 7084387492795500675124) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 1099000918181838922) (lf 7181262891) (lf 7181262891)) (node (lf 3473693) (lf 828753594659717158) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 882803388063383602) (lf 10000343173)) (node (lf 1433647) (lf 9150422809263519252496) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 9150666030031676768320) (lf 5839151123) (lf 5839151123)) (node (lf 139104933028021) (lf 882780298319200264) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956871) (lf 107214866432035) (lf 1098979471933669432) (lf 9731956871)) (node (lf 16443187381) (lf 9150449837458353291292) (lf 16443187381) (lf 16443187381)) (node (lf 138003407855771) (lf 122605479100436) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 1044936275599491084) (lf 8255332411) (lf 8255332411))) (node (node (lf 14563860629) (lf 981891932828155950) (lf 1044943972449714246) (lf 14563860629)) (node (lf 68723839311925) (lf 1080977167783411752) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274567) (lf 1099000916571226162) (lf 7047274567) (lf 7047274567)) (node (lf 8658067521) (lf 972878684514353172) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 1135017065582231619) (lf 221199) (lf 221199)) (node (lf 1477237857281687560) (lf 9298059832039456702516) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449960527) (lf 134155385634932) (lf 7449960527) (lf 7449960527)) (node (lf 3309867) (lf 1044926379994873894) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3260771) (lf 9002902918560800620594) (lf 13355786375)) (node (lf 1974417) (lf 9298275985030361579536) (lf 1974417) (lf 1974417)) (node (lf 7852417093) (lf 105012487602184) (lf 7852417093) (lf 7852417093)) (node (lf 7986798647) (lf 972886380290555912) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 1135014318145765392) (lf 118761349333052) (lf 1204243)) (node (lf 9076653869361651925158) (lf 810743593928343592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 1098983322371915796) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084845) (lf 1044943972181000204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972878685320429716) (lf 1080962874132160564) (lf 1044956074325377116) (lf 972878685320429716)) (node (lf 35738222010401) (lf 7084369475098456277038) (lf 35738222010401) (lf 35738222010401)) (node (lf 66528037642343) (lf 122609640030268) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195139) (lf 7748515297854340235284) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 1135039060579942512) (lf 1564815) (lf 1564815)) (node (lf 119310502109321) (lf 9150422830154240180278) (lf 119310502109321) (lf 119310502109321)) (node (lf 70926084186217) (lf 891787497707765768) (lf 70926084186217) (lf 70926084186217)) (node (lf 3424567) (lf 1044953871946678310) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205152082650513412) (lf 3441009) (lf 1044936275599523896) (lf 9740205152082650513412)) (node (lf 133602945179827) (lf 7379481341585722294300) (lf 133602945179827) (lf 133602945179827)) (node (lf 1540295949585891350) (lf 1099000913752653832) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 13872528070710259515496) (lf 9003056017858387312648) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161240211) (lf 107214061027368) (lf 7748524331441874059332) (lf 14161240211)) (node (lf 12416639157) (lf 981883680853491752) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 1099000915765919782) (lf 942181) (lf 942181)) (node (lf 140754468946164) (lf 747678906030800916) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12550627475) (lf 900827140340645946) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 122610043617348) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244301) (lf 9002920916466635718676) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 837748699420753936) (lf 319523) (lf 319523)) (node (lf 14698504331) (lf 7600923351756606799930) (lf 14698504331) (lf 14698504331)) (node (lf 7986896947) (lf 747672307753074696) (lf 7986896947) (lf 7986896947)) (node (lf 3473729) (lf 101162317971498) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 120960775323690) (lf 1204359)) (node (lf 126456052375686) (lf 9150395787665754980368) (lf 126456052375686) (lf 126456052375686)) (node (lf 16040714383) (lf 7896134310629814681664) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867109) (lf 8560090965708674318344) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1206980094371930122) (lf 3375485) (lf 8560235107285029503032) (lf 1206980094371930122)) (node (lf 11363464596172608782356) (lf 9297978754052024352796) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51133398278171) (lf 134153237331980) (lf 51133398278171) (lf 51133398278171)) (node (lf 136904835801273) (lf 107756703268876) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5838921751) (lf 131954482479144) (lf 990899677409542212) (lf 5838921751)) (node (lf 138001260109979) (lf 927847081589604392) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 122607492366386) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 7305712375291212873748) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 1080971125838446656) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489772093634) (lf 9297996781644673400884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 1044957723190165586) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 801731997163995174) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 1098976173398392882) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 7896071233846752313360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 9298122893429356281928) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298276040563618513076) (lf 118756383096840) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892706439) (lf 136352529055779) (lf 118760409694268) (lf 13892706439)) (node (lf 31339772796967) (lf 8855337961075482624028) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 1004413777510744084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114248065300118170422165562) (lf 127550328635404) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10805747849) (lf 878301994975412276) (lf 990910678834053194) (lf 10805747849)) (node (lf 11658900734477227950108) (lf 1135024762163740712) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6912794663) (lf 1004410481391730744) (lf 6912794663) (lf 6912794663)) (node (lf 1056881) (lf 9002839851673342902292) (lf 1056881) (lf 1056881))) (node (node (lf 1319067) (lf 1080977173353726030) (lf 1319067) (lf 1319067)) (node (lf 128106595147973) (lf 9150548929844295155764) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 1099000919389798492) (lf 16175194347) (lf 16175194347)) (node (lf 3440943) (lf 7748515307749944885286) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 9002956961756329164850) (lf 13355901063)) (node (lf 32439284441139) (lf 837755296490520604) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241689621) (lf 122604673794056) (lf 6241689621) (lf 6241689621)) (node (lf 16712130775) (lf 9002920909869565952008) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422740499) (lf 878297595318222876) (lf 1098993765584617532) (lf 3422740499)) (node (lf 1515577) (lf 900815587817930792) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 860288695038050342) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558077) (lf 1098993765584617484) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1269787) (lf 1135006070465912884) (lf 1099005866923688040) (lf 1269787)) (node (lf 11806492703664705601592) (lf 7084387489496965791790) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642341) (lf 127556167467068) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260675) (lf 882786898073387028) (lf 3260675) (lf 3260675))) (node (node (lf 2214830097) (lf 6641530507245635469328) (lf 2214830097) (lf 2214830097)) (node (lf 15638012041) (lf 8855301946572114755638) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723048) (lf 1098953083653816328) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359035) (lf 1044926380263669798) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490004101) (lf 3539313) (lf 7453367412465659838520) (lf 13490004101)) (node (lf 837769598330101906) (lf 9297942725255005323292) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 119311441748119) (lf 12818137100) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417144) (lf 828743699054886924) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 29139004465171) (lf 100059182333987) (lf 9002902928456405270596) (lf 29139004465171)) (node (lf 16711622839) (lf 837769590141796392) (lf 16711622839) (lf 16711622839)) (node (lf 942115) (lf 12818284586) (lf 942115) (lf 942115)) (node (lf 140754468896988) (lf 8117315071340380995604) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 7896134300734210031662) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 107764958199876) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 945837292856688660) (lf 3375377) (lf 3375377))) (node (node (lf 1876149) (lf 981863889644093456) (lf 1876149) (lf 1876149)) (node (lf 1663173) (lf 9298023806540972556346) (lf 1663173) (lf 1663173)) (node (lf 111830139851395719213236274) (lf 8117315064743311228936) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3178821) (lf 127550328635434) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 118760409694250) (lf 286725)) (node (lf 30239724199943) (lf 6715398548333900709904) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 882780298319052808) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 3277173) (lf 882806689282687032) (lf 2885787659)) (node (lf 1482805) (lf 7896017197248293535772) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 12818284556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456473) (lf 118757188075532) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537312403) (lf 105557613084712) (lf 9002920942854914785348) (lf 10537312403)) (node (lf 1116998273120780468) (lf 1080963973643681832) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876163) (lf 111063492804650) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 882786895388819476) (lf 1007727) (lf 1007727))) (node (node (lf 18143888187405) (lf 900827140743299136) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 9150666020136072118318) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 122610043633734) (lf 8255283307) (lf 8255283307)) (node (lf 3391763) (lf 1098997066267262996) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1089541) (lf 3539279) (lf 1099005860212703274) (lf 1089541)) (node (lf 57728185999369) (lf 7896026197850478526480) (lf 57728185999369) (lf 57728185999369)) (node (lf 1974473) (lf 8043744292016778559552) (lf 1974473) (lf 1974473)) (node (lf 8389566565) (lf 7453313342881852227592) (lf 8389566565) (lf 8389566565))) (node (node (lf 1140973575) (lf 3383707) (lf 118759604715576) (lf 1140973575)) (node (lf 12416622771) (lf 9150422815860589019164) (lf 12416622771) (lf 12416622771)) (node (lf 12765696388745191309338) (lf 122605478952980) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445854497302006923448) (lf 1044932977064558604) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12282159251) (lf 138551552344104) (lf 972892981521170502) (lf 12282159251)) (node (lf 35738222026805) (lf 1135012667535654952) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908965) (lf 118760075051058) (lf 1908965) (lf 1908965)) (node (lf 1958111) (lf 8560090972305744085012) (lf 1958111) (lf 1958111))) (node (node (lf 120956816408724) (lf 1135012667535679552) (lf 120956816408724) (lf 120956816408724)) (node (lf 1646665) (lf 8855301945472603127860) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517284) (lf 122610312216668) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309863) (lf 972878685722312742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 8117450195821876772914) (lf 4764803079)) (node (lf 1581231) (lf 8855337954478412857360) (lf 1581231) (lf 1581231)) (node (lf 981902380672499858) (lf 9298276015816687157320) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 18143082815497) (lf 864770297587589136) (lf 909835981346619452) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 9298086840443081441308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 1004423673115541524) (lf 8389369947) (lf 8389369947)) (node (lf 16846315739) (lf 945863679390810124) (lf 16846315739) (lf 16846315739))) (node (node (lf 14564139157) (lf 900818886352863267) (lf 1044953874899468370) (lf 14564139157)) (node (lf 516151) (lf 1135043453861691432) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 105015709368376) (lf 16040911047) (lf 16040911047)) (node (lf 17249050817) (lf 118757188403220) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 128107668906183) (lf 9150666023434607001652) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943791) (lf 134155384815724) (lf 16040943791) (lf 16040943791)) (node (lf 3227955) (lf 9002893904764476096550) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133315338247) (lf 3195245) (lf 9003056040948131495986) (lf 40133315338247)) (node (lf 92484965266054652776169490) (lf 981870486713860124) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1531287651154952212) (lf 945860934235734024) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 16577781943) (lf 990910674404868104) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 900827138327379996) (lf 1044956066809086012) (lf 10134659219)) (node (lf 66524816023607) (lf 1135002771930857512) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 1044956066809085964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107127827) (lf 927848737836482614) (lf 1099005860212736104) (lf 6107127827)) (node (lf 17248559289) (lf 9297996778346138517550) (lf 17248559289) (lf 17248559289)) (node (lf 66527500509225) (lf 134153237332028) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 8117459186528457113620) (lf 3350935) (lf 3350935))) (node (node (lf 532513) (lf 7895909104260166680592) (lf 532513) (lf 532513)) (node (lf 50033081278475) (lf 9150485880549023481910) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974505) (lf 7231790284410349322248) (lf 1974505) (lf 1974505)) (node (lf 3277117) (lf 945853783786012714) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 1098986069003108394) (lf 155659)) (node (lf 88859811120682653817520134) (lf 9150368766067990708240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1504262753983479822) (lf 9298276008120105762874) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16309182643) (lf 990866690986557448) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 3424633) (lf 891813888537444408) (lf 13624270987)) (node (lf 33538661834773) (lf 9297969746852769595420) (lf 33538661834773) (lf 33538661834773)) (node (lf 136903762043081) (lf 122609640030220) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283609) (lf 1098959680723648524) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12147990677) (lf 109964249595944) (lf 945863681135755332) (lf 12147990677)) (node (lf 33539064422427) (lf 900822184887795752) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990891) (lf 122610311200810) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 990873288056324116) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 963875879145439267) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 8855256909476329340980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960491) (lf 1099000917913403462) (lf 7449960491) (lf 7449960491)) (node (lf 3326229) (lf 1044916484659019796) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 972878686527619122) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 7084387473004291375120) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 8855419045659984740416) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 8560117987306438590472) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301723143) (lf 3539327) (lf 9003002001051137835064) (lf 5301723143)) (node (lf 16443154611) (lf 7896071240443822080028) (lf 16443154611) (lf 16443154611)) (node (lf 121510733373595) (lf 1004403881905946644) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 891813885987192844) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 900827139535339566) (lf 118760544239686) (lf 14429905047)) (node (lf 68723570860085) (lf 1080973869248479272) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 105015306715186) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 7231952420594004721684) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 1080973874818842696) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 8043681235024925491252) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 14967046252) (lf 7584211047) (lf 7584211047)) (node (lf 3195179) (lf 891803990382575654) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 7453376416366379712562) (lf 9597689991)) (node (lf 16174669969) (lf 9150566924451595370512) (lf 16174669969) (lf 16174669969)) (node (lf 6241804357) (lf 105012487356424) (lf 6241804357) (lf 6241804357)) (node (lf 8121147447) (lf 8560172030501967134728) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971768328) (lf 963877532305375248) (lf 945866977925742652) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 9150666010240467468316) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 105013293449236) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 107759387836428) (lf 16846119099) (lf 16846119099))) (node (node (lf 14564139145) (lf 963877534721294388) (lf 9003002015344788996178) (lf 14564139145)) (node (lf 1564855) (lf 9150395804158429397038) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 107764957872188) (lf 15503777959) (lf 15503777959)) (node (lf 1157563659344281792) (lf 1098959680723976212) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1237135) (lf 1135026965952036954) (lf 1237135) (lf 1237135)) (node (lf 15638012101) (lf 7379535399074901999670) (lf 15638012101) (lf 15638012101)) (node (lf 8855513644349823500462) (lf 828737101985054728) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391797) (lf 9002920926362240368678) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061023700435124228) (lf 3342701) (lf 945857082320977976) (lf 9740061023700435124228)) (node (lf 92487031319406406267060242) (lf 6641611578635998052380) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 65426781003799) (lf 105012488142856) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393833) (lf 8560280116893024223240) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 1080971123422527516) (lf 1099005860212703292) (lf 12013723795)) (node (lf 66524279119913) (lf 900818886352863272) (lf 66524279119913) (lf 66524279119913)) (node (lf 193522637176864) (lf 105014501408806) (lf 193522637176864) (lf 193522637176864)) (node (lf 139105067245789) (lf 1099005860212703244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 1116999922186387510) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 8043645202929371578414) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 1004413780731969604) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293449) (lf 972888580119150612) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 783705503087001616) (lf 1319057) (lf 1319057)) (node (lf 15772278987) (lf 9298239977124063477814) (lf 15772278987) (lf 15772278987)) (node (lf 7852679251) (lf 8559955857719852957704) (lf 7852679251) (lf 7852679251)) (node (lf 3375425) (lf 909828284765110314) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1098989367538040874) (lf 1204357)) (node (lf 100067236438150) (lf 7896017190651223769104) (lf 100067236438150) (lf 100067236438150)) (node (lf 13893197967) (lf 8855337980866691924032) (lf 13893197967) (lf 13893197967)) (node (lf 8389566579) (lf 7231925392399170682888) (lf 8389566579) (lf 8389566579))) (node (node (lf 15944059559941) (lf 3187075) (lf 9002920936257845018680) (lf 15944059559941)) (node (lf 64325524332597) (lf 7600878299267658596380) (lf 64325524332597) (lf 64325524332597)) (node (lf 136354006221000) (lf 127556167467020) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641107641) (lf 891803990382395404) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237015) (lf 119859854393384) (lf 118760410021956) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1116994970222805032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 860288695843356722) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 6789203541226405904404) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 981891934036115520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023060679) (lf 7379535397975390371892) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 118761350226002) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 91263491981350) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3490135) (lf 118759201669170) (lf 1122437)) (node (lf 25841409253391) (lf 9297996761853464100880) (lf 25841409253391) (lf 25841409253391)) (node (lf 7718264915) (lf 9298239982621621616704) (lf 7718264915) (lf 7718264915)) (node (lf 136905641205941) (lf 891787497708158984) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222795) (lf 109964249595939) (lf 891820483057057852) (lf 11745222795)) (node (lf 16443154581) (lf 9298023790048298139676) (lf 16443154581) (lf 16443154581)) (node (lf 138003407790235) (lf 882810540257738772) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255266907) (lf 1098979471933243404) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416376969) (lf 1080971124630487086) (lf 9003056051943247773766) (lf 12416376969)) (node (lf 68723839311901) (lf 1117005965339246632) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 105015708975160) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 8117396136133673811988) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 1135017070347386952) (lf 188431) (lf 188431)) (node (lf 1477237857281671176) (lf 8855364995867386429492) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449927759) (lf 1044956072647655516) (lf 7449927759) (lf 7449927759)) (node (lf 3326251) (lf 91266713354278) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 8560199075189475590194) (lf 11208351879)) (node (lf 16174817425) (lf 783712100156768284) (lf 16174817425) (lf 16174817425)) (node (lf 5570600981) (lf 860285394489851912) (lf 5570600981) (lf 5570600981)) (node (lf 7986667575) (lf 8117459179931387346952) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 85764591607836) (lf 990907372917112892) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 819750793317302312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 1099000914557960212) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084797) (lf 1044946171204288524) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 972878684649324680) (lf 1080971125033140276) (lf 120960775454812) (lf 972878684649324680)) (node (lf 70922862567481) (lf 7379517380278345973806) (lf 70922862567481) (lf 70922862567481)) (node (lf 62129454243881) (lf 14497079356) (lf 62129454243881) (lf 62129454243881)) (node (lf 3219847) (lf 972885281584218132) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 1135043458626453624) (lf 1826959) (lf 1826959)) (node (lf 128106595131529) (lf 9297996782744185028662) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380161132323242088) (lf 118756382703624) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473719) (lf 118758396756006) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9731907719) (lf 3457393) (lf 101162318004280) (lf 9731907719)) (node (lf 102816485367955) (lf 7600842270470639566876) (lf 102816485367955) (lf 102816485367955)) (node (lf 1540295949585793046) (lf 105013292728332) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 113643749955258445950943288) (lf 1098953083654602760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 98959536488483) (lf 972886384317087812) (lf 14161436819)) (node (lf 136901614297269) (lf 1080962874132037672) (lf 136901614297269) (lf 136901614297269)) (node (lf 876647) (lf 105015306240042) (lf 876647) (lf 876647)) (node (lf 1153060609606975708) (lf 7231871355800711905300) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 927848738104918074) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 8855337970971087274030) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 1004423676336767044) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260685) (lf 972892978165727252) (lf 3260685) (lf 3260685))) (node (node (lf 352291) (lf 864770297587630096) (lf 352291) (lf 352291)) (node (lf 15772246155) (lf 7896071256936496496698) (lf 15772246155) (lf 15772246155)) (node (lf 8255332435) (lf 6567788562548890320904) (lf 8255332435) (lf 8255332435)) (node (lf 3506497) (lf 1098979471933243434) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 127557845188650) (lf 1597575)) (node (lf 1035927981531652230) (lf 9297969740255699828752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092016033906830) (lf 8043708263219759530048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389599349) (lf 9002812823478508863496) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206980094170578948) (lf 3391869) (lf 945857084065988664) (lf 1206980094170578948)) (node (lf 11363716799950966136882) (lf 7084387479601361141788) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398212635) (lf 134155384815628) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360920) (lf 127550328487948) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1237139) (lf 136347495235619) (lf 9003002007648207601732) (lf 1237139)) (node (lf 104466155454618) (lf 963875879145439272) (lf 104466155454618) (lf 104466155454618)) (node (lf 7315693637) (lf 882810542271004722) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 7453286327881157722132) (lf 2056383) (lf 2056383))) (node (node (lf 87971467575444) (lf 1116998268757737507) (lf 87971467575444) (lf 87971467575444)) (node (lf 7896134315035445444742) (lf 7379562419573154644020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 122609640243282) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522847) (lf 8560090982201348735014) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3318163) (lf 7305793456577180106802) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 8043645186436697161744) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 63227757748243) (lf 8855419050058031251528) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863540) (lf 990866690986704904) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13892968591) (lf 138551552344099) (lf 990899676335603772) (lf 13892968591)) (node (lf 31339772698647) (lf 9150485866255372320796) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 945860935041040404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 7248248844) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458901) (lf 878304193998700596) (lf 1044953874362597450) (lf 12416458901)) (node (lf 11658900736126696718364) (lf 1080983764853276712) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040927463) (lf 1004418177973239864) (lf 16040927463) (lf 16040927463)) (node (lf 8657969217) (lf 882786895388966932) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319063) (lf 1117005970372755534) (lf 1319063) (lf 1319063)) (node (lf 110514274869385) (lf 9298122882434240004148) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 127556167499880) (lf 16175194343) (lf 16175194343)) (node (lf 3457327) (lf 972885282792177702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 990910677223440434) (lf 13356032135)) (node (lf 63225878454323) (lf 864776894657396764) (lf 63225878454323) (lf 63225878454323)) (node (lf 7852498965) (lf 882810539452432392) (lf 7852498965) (lf 7852498965)) (node (lf 16712130743) (lf 972892977360420872) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 878301993364799516) (lf 120960775323708) (lf 5570224147)) (node (lf 35737953558581) (lf 927837185984806952) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 105014501015590) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 120960775323660) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378259) (lf 1135014320561684532) (lf 134154915053676) (lf 1946378259)) (node (lf 96718788228421268288241696) (lf 7379535394676855488558) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454227497) (lf 7248273468) (lf 62129454227497) (lf 62129454227497)) (node (lf 3285391) (lf 9002893894868871446548) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 6715317483540607893520) (lf 4362346525) (lf 4362346525)) (node (lf 128107668906121) (lf 9150449851752004452406) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657395039200706664) (lf 666607514460258312) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3391803) (lf 9003056034351061729318) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13490069641) (lf 3424627) (lf 7748515317645549535288) (lf 13490069641)) (node (lf 1089973376620331187) (lf 6862999529118679597084) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 135804250415303) (lf 14965620748) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710125199416) (lf 81367887151116) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1946329107) (lf 107214597963816) (lf 7748542345840383574084) (lf 1946329107)) (node (lf 12953526453) (lf 864791188308672552) (lf 12953526453) (lf 12953526453)) (node (lf 106994141370981130044981282) (lf 14965768234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 9002758786880050085908) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 1116999922454822970) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4899512325) (lf 8043708253324154880046) (lf 4899512325) (lf 4899512325)) (node (lf 1080992019110461640) (lf 122608700719172) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440913) (lf 9002956945263654748180) (lf 3440913) (lf 3440913))) (node (node (lf 15302295684) (lf 1080943082922639376) (lf 15302295684) (lf 15302295684)) (node (lf 1810635) (lf 7600959380553625829434) (lf 1810635) (lf 1810635)) (node (lf 16577896691) (lf 747672312182259720) (lf 16577896691) (lf 16577896691)) (node (lf 3195205) (lf 134148203708458) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 990899676335603754) (lf 548869)) (node (lf 56628540203047) (lf 7084333429808762830864) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 9298140900131284402234) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 891787497708011528) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 3342709) (lf 9002893914660080746552) (lf 5033271307)) (node (lf 33538930286643) (lf 8043591149838238384156) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571222) (lf 14965768204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456441) (lf 990873288056143884) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147925139) (lf 107215269134376) (lf 972892981386952772) (lf 12147925139)) (node (lf 1531963) (lf 1116992771199516712) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 122609640030250) (lf 1925351) (lf 1925351)) (node (lf 1007679) (lf 891794094777778196) (lf 1007679) (lf 1007679))) (node (node (lf 33537319477261) (lf 927847081589604387) (lf 33537319477261) (lf 33537319477261)) (node (lf 47834058006599) (lf 9298276001523035996206) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 1004423676470984774) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 8560280123490093989908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3391829) (lf 828760191998033970) (lf 872488965)) (node (lf 1333122667058085896) (lf 8043600150440423374864) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1646737) (lf 8855401031261475225664) (lf 1646737) (lf 1646737)) (node (lf 8389566517) (lf 7748461248061741924360) (lf 8389566517) (lf 8389566517))) (node (node (lf 3154255887) (lf 3408255) (lf 1098997068683182136) (lf 3154255887)) (node (lf 101716973740181) (lf 9297996768450533867548) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439179) (lf 860285395295158292) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854496202495295672) (lf 1098976173398310924) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14429642899) (lf 878300895061114926) (lf 9002956972751445442630) (lf 14429642899)) (node (lf 35738222026781) (lf 927851479636181032) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 990896933328093234) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 801722104780570644) (lf 1958079) (lf 1958079))) (node (node (lf 120957017759892) (lf 1135014321366990912) (lf 120957017759892) (lf 120957017759892)) (node (lf 57729259987013) (lf 9150449850652492824628) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868452) (lf 127558315868264) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326247) (lf 828753598149492774) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 8560172053591711318066) (lf 2617434119)) (node (lf 1433745) (lf 9150485859658302554128) (lf 1433745) (lf 1433745)) (node (lf 1089988771729391762) (lf 9150666044325327929434) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147507) (lf 7748515291257270468616) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224988445433233416) (lf 864770297789153296) (lf 118760543928380) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 8855401011470265925660) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1044940126843371540) (lf 6241869853) (lf 6241869853)) (node (lf 16846315707) (lf 118760409694220) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458889) (lf 900818886352986164) (lf 118761349546066) (lf 12416458889)) (node (lf 516143) (lf 7084360467899201519662) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1098983324787834936) (lf 16040911015) (lf 16040911015)) (node (lf 17249018097) (lf 990873288056471572) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 119310502125705) (lf 9298239976024551850036) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 666607512983797768) (lf 16040911055) (lf 16040911055)) (node (lf 3277107) (lf 972886382303821862) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293829) (lf 3244397) (lf 1098976173398786098) (lf 22541129293829)) (node (lf 92487031319406406334308386) (lf 1080949679992406044) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 1004418174752014344) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1044953869933412360) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 927848736091652124) (lf 120953527566396) (lf 10403094675)) (node (lf 66524279136297) (lf 819754091852234792) (lf 66524279136297) (lf 66524279136297)) (node (lf 23623368796) (lf 122610043371558) (lf 23623368796) (lf 23623368796)) (node (lf 114852675792889672658288700) (lf 120953527566348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127819) (lf 963877534855512118) (lf 6107127819) (lf 6107127819)) (node (lf 1153027620231119008) (lf 7379562416274619760686) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807751488355205487820872) (lf 134155384815676) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178761) (lf 8560181044298291658772) (lf 3178761) (lf 3178761))) (node (node (lf 1319069) (lf 8855139796094808195088) (lf 1319069) (lf 1319069)) (node (lf 12175328513094792527882) (lf 9298059833138968330294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105585) (lf 7305577260705321746440) (lf 2105585) (lf 2105585)) (node (lf 3309885) (lf 1098976173398310954) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 990900775847247914) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 6715425569931664982032) (lf 100617059360903) (lf 100617059360903)) (node (lf 1504262753983447054) (lf 7600959383852160712768) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9224480056519836713138) (lf 1044909887320309768) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 3449251) (lf 9002902921859335503928) (lf 13624369291)) (node (lf 64325524299827) (lf 6863008536317934354460) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564384969) (lf 14497079308) (lf 14564384969) (lf 14564384969)) (node (lf 141303956283577) (lf 828753594659684364) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12147925125) (lf 113254932701224) (lf 9002956971651933814852) (lf 12147925125)) (node (lf 67624059232299) (lf 927843783054671912) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990851) (lf 127556167467050) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 1044916484390076436) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 963877535526600768) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 9150404814656219037748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266891) (lf 1004418179181199434) (lf 8255266891) (lf 8255266891)) (node (lf 3375389) (lf 9003056024455457079316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 8560118010396182773810) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 7379535378184181071888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107619411) (lf 9150566950839874437184) (lf 6107619411) (lf 6107619411)) (node (lf 139104664576181) (lf 828737105475076104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 13086556195) (lf 1044936275868319800) (lf 5301985295)) (node (lf 134702322573461) (lf 8043645193033766928412) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 81368088805396) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 118759604289548) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659209) (lf 927848737299611694) (lf 1098997069622706246) (lf 10134659209)) (node (lf 68723570860061) (lf 1117002666804314152) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 122607492759602) (lf 7449944167) (lf 7449944167)) (node (lf 8658067569) (lf 7305739396888977145876) (lf 8658067569) (lf 8658067569))) (node (node (lf 516129) (lf 1117002671837872200) (lf 516129) (lf 516129)) (node (lf 1477237857281687620) (lf 8855337974269622157364) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584211023) (lf 134154915053631) (lf 7584211023) (lf 7584211023)) (node (lf 3244331) (lf 118758396362790) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 7748524321546269409330) (lf 10134560903)) (node (lf 1581201) (lf 9150666003643397701648) (lf 1581201) (lf 1581201)) (node (lf 7852499027) (lf 860268901815189512) (lf 7852499027) (lf 7852499027)) (node (lf 7986896983) (lf 882780301003620360) (lf 7986896983) (lf 7986896983))) (node (node (lf 1187983) (lf 981891930814890000) (lf 1044946171204288572) (lf 1187983)) (node (lf 135802102669479) (lf 9298239962830412316700) (lf 135802102669479) (lf 135802102669479)) (node (lf 1024093) (lf 122605479493652) (lf 1024093) (lf 1024093)) (node (lf 9298289549712696230074) (lf 1098986069003108364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302433935496) (lf 981891933230809140) (lf 1044950569519480914) (lf 828750302433935496)) (node (lf 1564847) (lf 9297969756748374245422) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 122608700391484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 1117024657037197347) (lf 1564823) (lf 1564823)) (node (lf 13490495625) (lf 7600896327959819272246) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 74770817318920) (lf 1974385) (lf 1974385)) (node (lf 3424565) (lf 9002956955159259398182) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 118759604322360) (lf 9740205138888510980100)) (node (lf 102816619602099) (lf 6862972507520915324956) (lf 102816619602099) (lf 102816619602099)) (node (lf 1540295949585891398) (lf 122604674187272) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 70926621122665) (lf 9003001974662858768392) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161207443) (lf 1116999920441557020) (lf 134148204101692) (lf 14161207443)) (node (lf 66524816023593) (lf 927840484519739432) (lf 66524816023593) (lf 66524816023593)) (node (lf 23623368736) (lf 122606687453222) (lf 23623368736) (lf 23623368736)) (node (lf 141304224719069) (lf 134148204101644) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 8855301942174068244526) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 945863686705791044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 8560199058696801173524) (lf 3326217) (lf 3326217))) (node (node (lf 1581217) (lf 810727101253877776) (lf 1581217) (lf 1581217)) (node (lf 13893197963) (lf 9298276005921082507318) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 666607518889443336) (lf 7852679219) (lf 7852679219)) (node (lf 3408193) (lf 118759604289578) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 990907372917112874) (lf 1597573)) (node (lf 126456052433063) (lf 8043591143241168617488) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040714439) (lf 9150485886046581620800) (lf 16040714439) (lf 16040714439)) (node (lf 68727329415221) (lf 7305712368694143107080) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 972892980581646392) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 8855256896282189807644) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 12818677772) (lf 1794139) (lf 1794139)) (node (lf 141303956185305) (lf 990883183660941324) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3691175955) (lf 131948911853603) (lf 1098997069488488516) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 1135009369000722472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 1004403883919212594) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 801722101559345172) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 1080969471201902627) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 8855274923874838855732) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 122610043732050) (lf 16846250187) (lf 16846250187)) (node (lf 3359007) (lf 1044926379994726438) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 990889780730888242) (lf 13221568645)) (node (lf 61026049810471) (lf 7379562399781945344016) (lf 61026049810471) (lf 61026049810471)) (node (lf 6107586579) (lf 9298276011418640646208) (lf 6107586579) (lf 6107586579)) (node (lf 139104664461493) (lf 909801896486076424) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706443) (lf 117660831105059) (lf 909834881834975292) (lf 13892706443)) (node (lf 1098979476296319124) (lf 7896107269240841109532) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675210) (lf 1004410478975811604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 107756703416332) (lf 8255266875) (lf 8255266875))) (node (node (lf 14563860617) (lf 1116999921649516590) (lf 1098987168515063878) (lf 14563860617)) (node (lf 68723570810909) (lf 1135020364117164072) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986798663) (lf 122607895019576) (lf 7986798663) (lf 7986798663)) (node (lf 1056889) (lf 8560117993903508357140) (lf 1056889) (lf 1056889))) (node (node (lf 516119) (lf 963883583041880142) (lf 516119) (lf 516119)) (node (lf 13490512069) (lf 9150512901047276126260) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 1044957723861254236) (lf 7449927727) (lf 7449927727)) (node (lf 3359023) (lf 1098969576328626214) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 9002920932959310135346) (lf 13355835527)) (node (lf 131954281660560) (lf 810733698323644444) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852417045) (lf 860288693024784392) (lf 7852417045) (lf 7852417045)) (node (lf 16712130803) (lf 891787500258377736) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 85766403588124) (lf 1044950569250865212) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 837765192095219752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 105014500868134) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 1098989367538040844) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 972878685320429704) (lf 1116999922052169780) (lf 1098999269853921372) (lf 972878685320429704)) (node (lf 70922862567457) (lf 7600878309163263246382) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500755017) (lf 120952453587004) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227907) (lf 8117450179329202356244) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 702640709391581200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638143177) (lf 7379562420672666271798) (lf 15638143177) (lf 15638143177)) (node (lf 1657386792662171752) (lf 990866690986311688) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3506487) (lf 1098997067475222566) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13490004103) (lf 3482023) (lf 1098979471933276216) (lf 13490004103)) (node (lf 133603213615283) (lf 8855220867485170778140) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748167) (lf 122605478772748) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259515448) (lf 81366679191564) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7748434236364146507923) (lf 98960543219752) (lf 8117459212916736180292) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 1116991671687872552) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 105015708942378) (lf 942187) (lf 942187)) (node (lf 140754468946140) (lf 7748380189865518874644) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12550627467) (lf 963877535123947578) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 9150485876150976970798) (lf 1663171) (lf 1663171)) (node (lf 132506789388489) (lf 1044942878508122180) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293453) (lf 8117513229723985657876) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 900799095143464976) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 8855301948771138011194) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332403) (lf 747672308961034248) (lf 8255332403) (lf 8255332403)) (node (lf 3522881) (lf 111055640952874) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 14496399402) (lf 1204363)) (node (lf 31338833174537) (lf 6863008529720864587792) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695945) (lf 8855365002464456196160) (lf 1695945) (lf 1695945)) (node (lf 68727597867061) (lf 828737102253850632) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1206980094371930116) (lf 3416479) (lf 9002956965054864048184) (lf 1206980094371930116)) (node (lf 93091568025198314593337364) (lf 7379535384781250838556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388745191374922) (lf 860278798225293332) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445854497302812360888) (lf 134148203560972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237127) (lf 136347495456808) (lf 1044942872938086468) (lf 1237127)) (node (lf 137451705688242) (lf 981890277923356712) (lf 137451705688242) (lf 137451705688242)) (node (lf 7852564549) (lf 1004410480989077554) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 7748434233061047418900) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 1116998268757762112) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486430125394151096454) (lf 7600923348458071916596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 1098993770618060882) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162407) (lf 9002812839971183280166) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3375457) (lf 7453367409167124955186) (lf 1105927)) (node (lf 11745419407) (lf 8855301925681393827856) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 9298140907827865796680) (lf 63228026183699) (lf 63228026183699)) (node (lf 1117027414004498612) (lf 1044909887320457224) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7600842263877932630150) (lf 878287698908119056) (lf 1044942872669356092) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 9298059818845317169180) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 1004418175557320724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 134148203708428) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563942549) (lf 864790088797028387) (lf 1098997069891141706) (lf 14563942549)) (node (lf 1564735) (lf 1117012562409111592) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 118760075100216) (lf 16577798375) (lf 16577798375)) (node (lf 1056833) (lf 891794094777925652) (lf 1056833) (lf 1056833))) (node (node (lf 1319055) (lf 1135020368882270286) (lf 1319055) (lf 1319055)) (node (lf 14564270279) (lf 8855419039062914973748) (lf 14564270279) (lf 14564270279)) (node (lf 16175194319) (lf 1099005865245966440) (lf 16175194319) (lf 16175194319)) (node (lf 3506479) (lf 8117450189224807006246) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 1044953872751984690) (lf 7305658333200028598407)) (node (lf 63225878470707) (lf 900805692213231644) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852302357) (lf 1004410478170505224) (lf 7852302357) (lf 7852302357)) (node (lf 16577880279) (lf 8117513223126915891208) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422773267) (lf 878304192388087836) (lf 127557845188668) (lf 3422773267)) (node (lf 31339772813353) (lf 981880382318559272) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553297944732) (lf 882810541465698342) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329366077) (lf 127557845188620) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 878304194132918326) (lf 1044956067077619804) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 7600896323561772761134) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642313) (lf 12818677820) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 7453376399873705295892) (lf 3293443) (lf 3293443))) (node (node (lf 270365) (lf 6862891436130552741904) (lf 270365) (lf 270365)) (node (lf 8560262138234951729288) (lf 9298023804341949300790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194345) (lf 6567707497755597504520) (lf 16175194345) (lf 16175194345)) (node (lf 3440955) (lf 1098969576329019430) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900799099506311300) (lf 3506547) (lf 972885284000137272) (lf 900799099506311300)) (node (lf 1089971177462849682) (lf 7084360458003596869660) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804116164807) (lf 105015306240012) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 882786895388639244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3557007381) (lf 102258474024995) (lf 972888583340376132) (lf 3557007381)) (node (lf 136902151184565) (lf 900819985864507432) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892581) (lf 107764957872170) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 801722100888190996) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 1135014320964337722) (lf 1286173) (lf 1286173)) (node (lf 11953940559313576148996) (lf 9150512897748741242926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 1098986074036666436) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457297) (lf 990910675210174484) (lf 3457297) (lf 3457297))) (node (node (lf 1368103) (lf 1116971880478474256) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 8855337977568157040698) (lf 14832722117) (lf 14832722117)) (node (lf 16846332147) (lf 9002758780282980319240) (lf 16846332147) (lf 16846332147)) (node (lf 3227973) (lf 891820483057057834) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p35670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142c00e821a86430d2c1905279837607140a752778b12021427e822f10ae1ed63f587b4a4eb070c0e8814e8343079c0e281a0a4e703ac224527182ee0c8a937c051043549b627084e3088549ae2a585470e5109a60fb8268a4d3079c0a7526786f203ac223526588aa4352931c6c3064149862c481f5112d475e3a191d686cf1d141b3525f86f2111a92ec533008a15b4039925b90be1db641e876ca4b307b40ab525782420b5a92ac543042d46e61a481ef06cd1ede8dc87b68a73029c11d42bf8a7217cc15f84fd041a1d9442b432386960c8a929c34b0d860c8a928c16f0345493e396861f0dcd49069209248a49b14642b6524b8b921714288524983ea0214118524787be105c1d15243a486444c1d590f4a48b45ec1ef5243875a0ea48955241a3621dc291fc7170e1a1a9291ec72f0dcd48ee0918486a34b0dbc2c991a5246948e60dd81c502a148de1a585ff0c060c7a91ac1f5011608c2401c83d100548ce0dd81c502ad48c6295803d03f9476e294863aa2cf178c2ef87288f1b1fac3c64e5f9cbe39bc2298e4a8d9f141c28486ce908f1cfc19381dd02d20d0c41f8841108e229444f88490fb61e443fa91db032a459c12c80f905b60ada8bfc54d22fd1ebe07f81948eff1d1437b465183c61cec2d88347014e0c1c41f8845114a21dc3cb87b711461dfc43a922f0476032406585d90bb614d40218085004e162428a82310f661ebc41e88890ebe21443d1800f09fa083408b865103721c2c0ad86a9064548be2d88347014e08e21aec73306b948b639d84eca4570ad40ac47c78a361f1a914d2070e821ca2913c08b045d1f0e44a87c2a44b0ac40acc03903f905560aa81bd02b1488e07a844a85870d14161522180560dfc037921f8ed21ff28f2c34123c94876015837ea4370dd402b80bd074548661a0873b23da47f490bc7ed242b22943db521389da064c908c841241f227c3c8520d83de482e0918156a3c319348f052098e7616bc20785db23722072903c6bf0d7a1442902c34906cd480e36084db0ded48060b084a4a3ff16c42ed51fd8b62080411d51fb83ca479427691f78fea47be4248846a3db0d1417191e583ca0d828f0c345040216c411d81b50589477e09081ef05ee055a8edc6b902d20c528ecc34b0d96475e2dd8728a3ab13841a586cd0e513cce30680f504fd069e2fe85110cb218fa0d2c1a50376069a44bc4fd23ee169240ac53b00960e323b4c8970ed113e627c91e08eb3011403944f9a14a14a485391d709f238a440a875921220dbc295907f075a144c852858723d51a9e36187288d471a9c38786a2902b00ac8ed47598eb20fec83f47598a52429c22f845908a63ccc850909701d647523a8c6dd0b4913e68ed8529214e47b427c83fd212113e68ec8529214e1d642f6909709f213dc040801f0a26141428191e523de1fec3a8881507d2125c22451d58a0a140c22991de8eb342948ec80810a2614ac83f836b23ca47bc3fd87ff0ea21d6442687731fde3abc0fa8589005e026427e80c10a6647541e19088a3df0dac8f7837ea3f313f48fbc863112a21328fac5870b4147668ec8505006a008c295907f0a52429c22f8f3308a603ac84b51f38b1216828f8c1e702a547668ec852b20fe47be0178eaea3b347647f751ed88b242828ecc52b20fe42942c4805321120e9c1b68529214e144c8ec51eb86fe16948f4c7ff10cf222443351db8a5641fa3d5d1db0f5547961d291e4a3cf199c09682d4a3cb478400c8013075a38a48f1c0d100fd478629290a2a3bf425c2538448a3bb20548edc8950ff5475600c80130a4a428c295907f23b60eb48ea51dba14a1624295907f06d614a485391d986fe1ffc3ac88670b4a475e36f906ea3ab01fc71451d38032004c03f51d1827604bc0eb51cf8cce04b424351cd83be06e42758797114a20fa3c5c86f0f151a2e40a88950ee119fe33f868b0e51472e36084baa3931a1434b8728859b150c16685a780b2086a2d1c5a709e2168a8e3c13d0262075a8e2c5870b49470e7a682b31e554706365831ea37f001400191be81cb039c07281d6a3671204334479fa3661e7a37dc4e50b96107237cc6f90e1a1bea8bcc2af22f146fe2f78268a37b0484179814e8f4f149429491208ecb1d943d3480d907a20328ced19d0f5546ee38585db114646e64528870a36f225440a51b58a5207f2403c751100d46ce44a8858a36322543d551af803e044a8d6c12303ad46ae2c48587200146a6299838a90b701742a682b904351d563aa885a8f8f1b7c2d2475d8eba1f1a404c7551011469e1b98382a34b0f9c8d1c7610f6546862d2919f902a467644a88628f43225c3d0519b8bca15f240cc0e902251d863b08818a3331e8444b87aca32f1cd433b519586e60efc1c15193912a1e7a8c8c7c5231f22243d7518d81d6044a8c5c0cd231321148c3c8770efd4616093812b0045049609481250045460e08f811d0045460605380caa2ff017410d435f86820d7a8bec2a70c8703a413f463d8c86140c31e4b07a2fa0bac16e82e9160d45f68be8bdd05be2c8a8bec2e105da2bf28bdc3a1083e0e8a8bcc0e922ef180c13f5175837a07140d1517383ce04840ab51718e261c441ba8377083945be0df81c7034545b622c844d213d394e1d383ad1ca545ae38a870d02de0c828b4c05500b2075a8b3c1e506b9) (ReplayFast.packedGroup 6 0x4cae03580caa65315341d0532782c21334992c6ad09494c8e2689280a6430fac25e531183be4c4298fc4cf25014c4e989840ca63b0fbc04845dd8e3e12222ebc5dd0e02175a98dcbb100d6032c0548421176d4bde213842325ee2ec298cc7810fe94c5e39f835ea62b00d40fe531387c2100a988d2d9261f48440cb530da3de1efa985c15502420c12984c0a908194c1e43a85daa60b16bc1c3840ea6071d3c3fd5301806a488297fd2ef09dd4bf61c383b2a5f747ec03f52f982c21ab495352f7976e4bd62b192f38b5e176a978c4eb25df47bc43c52ed903a1dea975c56323fd4ba62dc823aa5cf150c937478381961e0c2ed52e58d5a128a971c1cd02ad4b8627586e925bf21fc42052afa5b24a0e8c480caa4ef0dfc92ec8030f21495e3da8796a44f00e4910c52503f94876429883ea42705c45e051fb809a013c0eb51ed8ebe1e428c5d18b25b121ee0dc88548f071e0c43d51eb872212228f0c0a90195475e39884d309d546a63f0884aa34b03d43068280a303004400d8112a2f71b9c28d86e88ca30d2c32848ad86ee4a0a455c1f524ed211e263884691530dac8f548a78c964aba452c34d24ad0afe0f982be91470eac92e489f83be484a44ec36b2441226617391e0912b1cdc27547518a361d42447c34123f5222635f91d6910b022c8d24539868e14e218fc34f063d0d761a0835c91030dac90e48778b26489a424c36d235120f639f91ec84cb07dc132436186820d8211cc347047108c60fa8230845f07d4117483b83c246021c6c36d07190b161a282c4841b07cc106420b83e6082a104c1f3041108ee1a3823a87cf0dbc1f342c1868a0b0211ec347047908b60fa822c84db07dc136426b83ee09aa133c1f704cd0d6e1a0835a86b30d041ac47f986ea45ea1bfc36b06fd0e2e1b6838a871f0db41c747858ff21e123fbc7f90fed1f863fc87e08fb31fe43ec47c18ff21f023c1c7f90f0506e642481b89057212441548239092208a3f5c84910751e064248780801f1fac00747e98fd61fa23bcc7eb0ef11dbe3f5876e8f931fac3e4475f907a1d7a3bbc83d0eed21d643b8874904321dc410481390ee204a3dec8770f79214644788509053223c41447cf911e1f3a418c88f10612046447881081c7227c071487f913e227241cc89f1071209e44f88268fbb227c3ee47cd913e1f32429c8a510a51d8e4528762906f229441b482d914a20b240ec8a510391f6e45287da8fa322943e8486f90de22123f2c86f0fc91aee44486ba902f222440b477391121dca3cdc8950f351d3e44a874e8e1722a4385487d915a1c2a42bc8a70e152156455870a90a7228c38546bb91321aea2fdc8810bf5214643e85fa909f21fc2fd44fd90a613f2426c85109f91e7642784fc8f37213427e479790ae13f23c8c85509f906e63cd81b88f0b1e740dc47638f2e06e2071c78501c5003e3b1800e8ebf1d7c007475b8eb6003a3abc757001d1d4e3a9800e8e9f1d3c00744ed83be13b4420889f0f22057c0ca889d0d5e1b9c41f88a50fb60a4418a52dd88220fe218cc34306310c561a18314862f0d0c18b43e986de0fa295ec1e525794a8e1a592a287070dcc1c151cb89c2472a1b3c34906cd48ee271923aa4c70d2c931527386f249ca96dc2fd23714b660f1922ca3cb1cfc8f252358b2648d2911c60d244520561b68814a3830d2c8e047a78a561e9a121c34f04851076272841c896f138425b43f986ee0fe2169c34d05a50b5e1a682d685b30d3416c444386f2110a96bc34b063d0c761a5831c88970de4225444586f211121d0c3750741122e271848a8913138c244448789c6121a168c34d05a10b561a682d487470dd41d1439f86ea0e7a1cdc37507350e761ba839c88930de4224448389c6120a242c4e3090912fe27084be8977138425d44b989c212e225ec4e109794b0e1ba92c2a5ab0bec95f52b7891e4ada936c37924d948ae294922aa39f138c8e751e7869a479a969c66717754b468bf821b0a860f7a3ccc79903713be677c8fd68f53223c3d44835909220d23e9c88f0fa54b3e0b7819ca59b085410b92cb802213fc0fe4fc59dee3f12964c055016a0862963c54b0a861a7a962c05100ba0f7a961c05d0a9a0e8a05ac0b9016a008a960c50b003a086295fc34d0cba048416a52bd8e7e13aa95dc32725713eee7dd845708a63d527ddcf7508be441a223c379088d3be67de845f1df13bde95d8ef708be3eea95dc45708a63bd295cc4d125554ade0918394a56b077419392b382be0652884c45722114ac622f845722154abe39b92a9085e20dc41c88a5113e20fc41784eb035611ca956c1df109606543cac7f90f294aae0f29280a55305a435c92a7885e128a952c1ed029d4a8e361831e870700dc1c152a189c6125294fc5430afd4a762de85bb0a214a6e1a6812105a14a6639b84eb0ce64a5e421888d911e223294ac1df09a213aa949cc27085e30b2946d28d25234a440c781911b8d4a466f5818b1bad4a3e2a1857aa51b378c6e7818d1c7944767c5911d08aa4532945c70f0e2e1bc2223c60d088d4a260b6819c9f9f1d0c379439589c6198c1ca84889f8b3bf47e784551f894a1e66a8da108aa3602942cf4d21b61154861444781ea111a941c3df08220e8a940c73f09d647dc1af527f82c210bc250527d93420c9c4be4e979df63a5c0c58fb0a4f7)) (q (ReplayFast.packedGroup 6 0x5006301827c97370c9c5cd53ff973202729fec08501394fee18493f98b1249229f7ca7f14fa0ca454653ed875614cc022838ca49b0e9c299924c99bf11dc93343d38a4e0e0e1e9838297134fb41a5834d27d2336466f93ef171233741848cd6a7ef4fd418243d587aa148c1c153f38bca095a9f6d3f7039e070466f922b0a5207f401a814f19d7073c0e093ec99bf48c466f93f319e233ac22f8c9ea7ef4fcc1a68349035e0c1466d82e505ce2baa675ccf1069a0d2401c81fd0a4a33ac9fa81af060a19c466d53f58e2a1c8c9f8d3f10d3d4fce38a834d0e460d249f48cd927de33c4148828b193e336c91283050a4a4fc60a2869ca7df4fa466c81cf03820d341a4922b0a52327c0fe8289006a336c18293ed8d2a05429f5c03523694fa61a5834d04fa09ec28193e7802a07f29f2c34d069e4f8e0288214a7c316c42ec53df86861abc42953dd837e071c0ce53dba7b62e741948b94a7b70cb41998bf0a7b32a045d9832f17294db6305936ca7af193412d82e105811ba635786e8a6e3192c33951d78aa24e241ef4833815e4dc2416c12302a1208626286ad0e62077c8eb833725bd10360f180a9081a13ba380c0a9106620b4410883f081e1c049e6539182f61b3425d416b8e624e42058c0b10166008a03cc16d02d601e403a8022a6334c641b053d582be1abc18a53d38cca0b629e8c731098a13aa9e7c73f27992ede0f18bb6a79b078c27753cb8caa046c16253c989a6065a2eac843108a223443a867b0e1217529e3c125004609c416a53c58b5e1762987d30f09d54f0e0c781911d094bce2b092f2a78304b424553bf8c9619da9dec16b03394eee07980ef03ad4ee62b183b2a76f0f6c2c053b585fa053a9d9c6ad099248f29d8c34b02de075a9d7c16f06454eb60b883f109794c7605b931ca717046c9c55379a6f20dfa98bc1e5262d4eae35c933aa69b135c9a652d382de498a2c1c85325a516062c084ff0b054dd639781e3099e4dd29adc5b1014e1e3c3c99215230e21d49ad53a983b61cec2689374a74f0fe420153a58152076c8eb93a3a31203229d0c04304194e7e0ef91d6a73b4d74328440d881a4e6e4108844a7330b443308280a72f03a413d5395825a12229c9c12309114e4627592dfa5be1b9a3ecc7d910f94e3e05480a716fd4e361bc837709714e2e32a82c2a69f0fcc0bc84bc903f4d3c40f538980c2032a976d2ed019522864508194a70f010c29a91ec89db134c2765385824647aa9c1c25905a94e060b084a2a6ff103c206853326c60fa29bec16306294dee04c8779100905763af87b281f703ec0ae53798ada4dde3aa87fca6df0d2c9b75365806647ec0115355a1c63d1422f90baa6434b7c27552f78d824c82904c5010a1a18fa5e4c5210c7d2f160f381a2977720e44204bb7815203225d8c5290c7d2e9e091848a8453014401141af845210a40d74b8f8a4a15fa5a6c75d0eb52bde0af9354849705ac0b68022835f2f149b281ad035e07945d3822908462edc2d7842717621cec1258b4d15ee158c97b920910e20e1c90a8bbb23fa08ec0918b8f03fe0bdc5e45355865e4d529b2cbc504521cec57b92ff25ed4c6e0b881a2a5a721c42ec4a1b8ac601ac3c1488f82de494a114ca1b111e09245a680a715ee09445d381e3084a108498d8bb1176e1df43bd918700d616e43d49215103a1fcc29c840f23ca20f41108387171e4b4c1144bc98cce0b5a545c5270c7d223e4478bc91516255e26e8956a63f1c3c38b86f6a42716945ccc77910d9255e0d2922b0df1223e5e2873b1436078c5459213048a2e9c447931f06522e640f39250911f09145d38af7069e2a2c50d81e312ae1304447928105b60b8c1948b8f1732079c090816f063a06740749365064602d438d81d6a4272f1450d8b4d04ae1cec0f181eb24262bdc9bad35d25b14dce32f8728a6e316e4206536f8d8e0c849b6c6070e514dae2dc8238a5bb4b7420153698fea47bc27753638ec21e429b0c02f01394d5e3658322a4271304262921303454cc607c8152a6470cd49984bc1908620441d945b7865e16da545ca8b15ee286c0ed936317922f042f3931b26ae461c42284e89783286c57b93631792255c5e2873b26c22e9c12b9323064e2e6492981bb038a071c0bd817302ee2f04263888f05b60b8c5c793650046083c16b93678e3e090a9b2c0350072053a9b0cbc514362bdc268873b03b613ac9ae9360a6c7076c39891d7108a461c98d8bc526b24d745d39361848a2d329afc73109d54d764228875230e20fc90a80a70b624d6e8ff85390446032a9acc33526854d5e26084c70dee1b045e053239436076c99153558d5e0c5a9a9c527234d46b627191ac9027204c422535182160414011534f906211d29a6c6c102e24c829a5d2ff0bb121963aa8864a69346242775347839a053a9a2c0af081d4d0e0ee84d325014d0636684be82bb05740ca533f870e194e32a811b08e916de357815f0686134c39881df107e21043ed920f10fe0c5c18a8195032e1ba4373917b010a16242f780d70b42218c8d887c30f3608bc13486530b6e214a99ec12105a94c262d793089143483c3cc47958f2a228298dc42526354cee0b484a4a67306fc0e681508453089c11481ff05b60b8c4528b8ea66f150c99ac05104314cce2a18218a6631ccc1af532f82e212f2996c5af0819) (q (ReplayFast.packedGroup 6 0x369e2938da7070651f4a3fd2750d2a0f2c950547d8a4e00eca3dc3cb234d51e627184e500a60ef41ce54778c060a02056c6d109bd02ae05580ad0e9d51d627184e128a951ce38d87130ded51ae3018640a6d702bc9b54d798386072c0d14cc99af251ac664945d1b36114c9158dc0878f0f1ca29547183be51bea3184eaa8db03642f691eca8d7117c22a8dc128b2366aa34c7730ed5519e39e85af03c24c1e9838360a8cb1cec96c9463a5de176aa30c7730ead517e39e835aa60f4c1c3f9545d89c61384a2b545b88be115464e8c8d28b31804936545781d61112a2ac3792445514e029839ca8a31b340bd8322a6530174994544f899e187444a92970ced51363a386a48d4f1d0c353544ba6ee15aaa24c69b0afd12660438498a88f09ac8c893f88beb17d42fc8314a88b15041cf54438a12086aa20c405286d50fe0438098a87b052c09c81d6a87705c425f543983ce0672a1bc087284d50d629983ab008a0e2aa13c58707cd508636186f2a80f14d49d054058a660eac2b654018e2e1c3c9f4c6370de54f0633393c0a7cb021c2c391a107cd496e0bb831ca433003413552178b1216926cfc6950c7d224e3fb8892980f301c2638aa69b1309ac3e487969adf1ce41b04d0b8a02143431c4cd38e9e1e1a65eccd31a6a336c65e8d6f08ae32d265ec45f08a632f2669cd311a6a336c6858cd308aa367a698c34b069a34c26bbc2a527d134d61a5834d05564e5a698c603055a09f2685c25928020ab46bf4d058a12140c2bf4cd78b1216941979234893312641f44c75874e0dfa62ec3ab0eb13136038925b0ad52ff604383e697131624687425fa80a2e245fe825f192a4f940138c6a84bf2e249f28bfd18ba14ac12f8029004e31d49128c83044a320c68294050e3a1c54391922b0de6326c34f8c850dbe19c45a2425f97fa3174295837b1a0a00945c48c4d005a313ca0c81fd04be48ac62a82850b1231c42f78c590612335a682cbfd17124f946824c5d98ba00ac0138c8898bb31740178c4c9a0b325c0138c6c999b14cc2b54bfd999a2ff412fccff06960d3c5c4834d042e33ec63d941919ea07dca038d0306da5014687852d0e3a1c540e081c91a22145420083fb1a161bdc0d18d0503221b8c2c38aa71536097c44b4bfd97124f94a038bfd1a6234d46b4cc5d075635a269acb89074a0d3c1a6821709fe085400891a69a4f4fec68cc7b30eee4ff25fec1f517120d3c1a682170a5a085401f9419280e34c469385cf04a610942108d1917fa0c246af8d51190a14542c4836d010a16846bb886297fb0d2c1a6834f069228bc5868bf1179a2d745fe85b90a72485c41e4d198e3a1c540e081c91a31349e5c494190e3a1c540e081c9069e0d2412b80c1084e108c69a8d891a33347463f8d191a5a100437b81a31a4e36d60c886e3157d36260fa834f17120d3410b852d042a00fca0383091abe354464285150b120db404294170ee235de3a782630f3534d61a5834d069e0d245868bf1179a2d745ff8bfd015e4862698d4051aee32545c49419280a34ac6de8d5b27f61ecc3bb840127fa06446da4ccda80a2e24a03837b27ca33346c48c6b0752508444094190ff6343c6958dbd1ab632548d893fa999b2e249f29407069a0d3c1a4851918c20dfc4028779042a085c01f84ff1a62173c12b80c11a6a505c6269435199934d628c837f100a1de463d8c5319f6027ca1a818b19ee48946514d3197120d3c1a68215007e1464a0393e518c20dfc3ff88671a62314c6888cfb286a168c67b86df284e344a698c34f17120d3410b852d280e4f94630851906fe1ff43aa85670ad64b34a0c87fb236233341128d3118da31349fd8c58999b2e241a7834d042e13fca0c837f0ff646c4a1b9439199a489468a8d3527f63512666cccd19624fec653543998ea4894641543783ea2e241a7834d042a00fca0c837f100a1de41b5943701ae003c0428c83284e117c64d543798fe34640c593fca86b20143b7822500e550ce300925ea8630c2467f542f901a1e42a16c611056d50ae2c99257246934c616d81cf038219c4a118d30a82308940159410a82b00aca0a54298f560dfa630c3a7075a3182a10d4211aee14746de5427869a0d3c15992cca84b073c0e09423856a053aa10d3e5039e07041a6834f0a32145c6bf92cd24560acc0a7541f81c21d3aa0ec2251145506e253844299d733ac18253f7869a0d249fb541986960d341a7821500360a0c2848216a8030d2c1a68d7f28023472a0bc08501315056a08837ea82701143b38072a8232014a07c76f00e550362c4879aa80b50145c4540b8b260f9aa04c8090ea5501e1a6834f0a9a017410e5405869a0d3c92a540380a60e82678c08b0b260fa2676c08701393376300863899b70d2c1a68cd981ea18341414cd78002000c118919104d5327e43885da98f31f0443e4b89a806327c63c8b890e3a0d2c38a81c1039233b466e819d19ae062ca03940519b60acc1528cf10de6336436f8309154d501e66e8ced17121c741a5871506922a741848cd9055a33c437986df1569501666e8b890e3a0d2c38a940705c6296c184832919b25014535540799ba2e2438e834b0e2a0d3454783090652336454d9405855a1bcaa01cb890e3a0d2c38a834d06920ad415882ab19e2336c66c8cdd19da1bcc66b86df06122f5458b82e317f5) (ReplayFast.packedGroup 6 0x13840ea8ce11ae20de4911844524da0b5400d944283ab03e40e884e30e42138422f928719e60de4911926d24ea0b54284926e81ef08a4a4480f9031207540e881cb0e4251646b88ce50a32116c1d38d9918de362c01a80511b2203dc16a927b00460ff40484c6fa8b2116c6cc8d970a5200c427084e50566367c0fe850d002636741fc945b1b1e31bc1bf4229a91203e40e181cb08aa115c06c8ce11b0235cc29482291b160acc34a8d9f03fa14243018d4f0022086468f828d1916067412481af0316295c2b08a889b3f14a41598d9e845336449f58d4f1a3e0a142fc8d01191608a46be5489a912140c936852708025232a44c40101f25224a45947f291b5234a47cdbb08ae3662a46c45d08a23682a45d48909c61384a478444a9135224a2c8da508ba36caa44cda508a2365aa06c6f309bd339e00f83f8831315446038ce7281a0622673cce728f714ac01e947aa90b0acc0fe547383a2070c0a851958a5600f48ca418989c613940c45469858e0c129bbc3b70855462e1ec815299c70acc9f543d3850a48c21dcc551180e14cc29a9473292a14b4673918b28d20ee467183d3290a115c9bb5485a462138c27084450036520e179821a8773138c27283b9073551e61599230a8e714cc8c5946901f214d4a3f8ce6a31714cc29a918b281b117c22a949528b24dda9f8c7ff10ce167a1e9c551180e07440e183d326614dde27184e519ca4b0c6c1518b8aa2301a1e9c551180e0f4c6c5c0f924e90f4e6c594750a660f1c6c1814307a6527a6c8c529055a4c521e9c5330a6a115422b946907a652526c5cd8b03a21c8416a85330a6a14b493a83c724de338a6c5c5511a0f03e46034c99a3261d9a643ccbf28aa32a263ec3a71ae5301e603800518fa31da640c1e3231531f69158c9d28ba323420084531915318e0fa85152819301e38d87130dee00146038c9319321b8c6434c0798c6001401c871b0386072c2708c93064631f40d18c87180e0c246408ccf81d20aac1408ca58a0607f2631c00518ed31460c8809c800b00146648ccf1a0e362c652851507fe32dc0178c5118c60dfa6c5ccc9199e341c0028ca5198a362c2c48515005e3144a4188a89a0f333c00283fd1a0d318e2c48085005e318a683c3fb1b223434680945d089a341a6e2d37706fd36461fd8cc928ba37146c8922b1b01364666483fb28ba3714a3c85890a2a0dac0178d9127e217a4a39844d1b4151ce29482b528e61902a3cccc90a6a14cc9159494a7e300bc1b5858903ea213444b877309aa4ff26c8c1f50072332427084e5291236ec29482b528e619042f4850d109a0fe43b9801f1b2137166e28459291537162c481f50a2a35c4a348d7506e21b742f688969b5b14a49124ccf999e00126c8d3fd02fe044a667cccf28ba36746c883ff1b7248ac2278dc49b23333c6be945d1b3a48ac2298dc49b170fec65b4c5198a20e9c65c4d2f900a1de4a0b4cef8a560e0a637c587010e318e2708c62800f0eb44404005a90a5234637945d0802001c91580051b1e114c6c94005a90a52346378587010e51742008007000a332428a84e127e2318e40287ff0ef2219c04e85a502fe02b2003ccc90a2a35b4a348d7106de48ac6c085ed000d08a61849446800f353c0038d00821314d402182230415001e36f9260800b00940178027000a35b40848c62800b00bc6378587000e0014664851528ba1004a348d71245636042f688970dbe353a084c52b06e65174392871b03aa1c4c0e5872109c251e491581fd05561bcc30780910b32137c28881090452153a637d4a518de00bc9188d7c98df362c6378cef1b225294043836f294e1fec4028779007236b406980e90e9e07dc69754a7a94a517401c922b03fa48c428993f11af936b6089817f0139362e0a18dac99df138c27280450086362c9618ceea94b0ad4a50c71b0e261384379810d09bd50461d6941090cb21942b553f18e261c849f8837f29420e9495054a383ca1cfc1b091f7257952866b98db308a6365aa46d485197652342008cb7005e332428c83a706fe333c04387ff10ce1384a50817f09be1b448e254a1996e00bc6648519074e52761bf88050ef20272a46d485293a523221fc74f087e1e6aa4ed485197632e466481c30396138428c802f18a20dfc667949d0da2067426f549d8ffe219c28c91c498a3138c27283a5075a0e740298c50a91b100465b5485a90a52346628cd5293a116465b549f89c6139429a853319424b0c65c549d99aa330ca4e844f197d527627184e124da1114281948f802a51eaa46d485291e100ca46945d1b66113c6cb549b8186031443d43c789c613941e354998152078c9a4d349019551a627184e50a6a14cc0c4cce1258635aa04bc189018a51a404b54978a120e6a673c4e309ca339c9618d84a92b138c2728cf325863632a49c0e90501523ea42948ea9230344215548f88063694a46c7130e420f2c95081450d3d522e2298d98a913138c27285350a6633a667492c31b0d52169159484a90f4bbc2ec5485a8b2331465f844d196e330ca3fc3d328fd520e3718cb2a9030c2491a547d8c0603a41578280a8d351a40384dc18f0a212c2744db7809614ec1c54da78eae205ca1b4d9ba52e19ea664ccc9080251f46cd8da71b82113c6db547da8ba074427181c309c2111493680150a06469c1e783cb02a1)))) (q (q (ReplayFast.packedGroup 6 0x46a69cf91a915ed570e1928c0cab83570419483351549570656883271819532e19194cb25ad0a7e3e7829eab7f1cdca67926cab7b569c52155bb838a07340489182a97752ec0d88314ab731874267816aab6f130420155b58652287aad9c8930cf156c65218337142156be8d293c0ab5b012c10655a186665682ad3d5a713c20cbc5164395872a1442ad5c32b065a2ad24efc331064a277aad4c333065a2fe23eac7bd0fa9569e194833513bd56962628aaeab47079427755a1865a2fdaacfc87f0dc9567638c956f27d24a72acdc7370c96366a9c2c48f270903d607a8448ab3338c41d49086ab2f0434934551784de545c19055958e6252e2aa8c6232aa1564e0f194ecab235644199833513b556464f583311439563e1cc805e944b192c512558d8726017aac5c32d153d56261d38cccab0f422485183a720fd56161958bf8ab070cac5f8532189a64c82409c813076530161938c04ab030ca454f557f8a8a0e8aabecba117264aa45d15569aad22e945fb832b156155ee2638c2e816702cc02f5579866e30daabbd0df21760eb471d55758a8a0e6a2e6c4ff0b9955ce1469030aae330d4558832f17ed1fbe83b8f2b0522409a3e6cab5098e30c214dc29b0f9a1fbaab7c62f1f9d2a9e192833106662a9a7e3c5351f8d491e923854507bd173628085ccaadb0cc41998ad0aad70cc41928aa4aad355a45448327172d55a619883251545559e1988333159d44c689883a9223155960088013017d558e02b839ea487192c1c3924308e9558612d938aaabf4bbca83555d891e4e4aaa9d1832aa6008aa8bc1c505a9213642694a6a39b131c0b091cca793134ca8b93c8aab7078ca74555990e619e2aaac3872aaa13baaabc53d0af955569cd9344aaa7041c0a7553f85e654faaa8c88d0cf154ae267952aa9ff0baca7f554f8a1214342e6479589aa1e52927c72d03be493a3d7c15f06561ebaaa6c16f2a9709bc1905549a52e19e2927c33709a6187c92784eaaa8f1c6438886f290af20e442b45c78a7a15ea2e1c5c70b855516396861d0ced550e26f8402aa83157c172809eaa7f09cc99e467d8d7205a425146798cfa1bfc33c553d82e21122a9dc2e7013d54e60b8819eaa6f1874373553583be2782a99c4d70979543631380ff08c5538639b94e0a49f210c420888d10fe19dc381924e89071224a868482aa63497c25f552f988a188c5d9481f815e046c40f47958dce1e540ca552d8c4e06ba990d3210dd1207e1c38655103d54ae19994d8aa533f247e055278a5614a4891552582e2136425e532f89b64cbaa30d4610139548e39b84eeaa43007c00d80beaa3f09bc8f3551d825a0b62a8dc4d109d1546608d8472a55b4ab42755517a42213aaa8ac7371681544e1a286550fb24f2aa88c731099e13aa40fc81f081d543e269833529b1543609384489ec73d547b183a71f011da613792628ea71da43a9550b897a12dc0ba925eaa131cec27755078e76139a921c1b5081d394e9218e52aa0b46c492455038dc61b7c85655018da6214aa7fc33129b153f60bd8173089153ee09682d6a26739c488f83a922650b163e882c4a62747bc41184e709de13040d6931286bb077419a835ca9f34eec22454f78d3616029f4c7190e224fa2276c73109d953d61738bdaa9e72c841728b04a9e342bc71783ad210953be1818580a9db1cdc6cd54eb80ba08623cfc79f0ad553a6326944e9ca7399c7298e489cb3396473983a71ca1539e3139162a9cb3d64a588f8ea9c71cb430f8676a9af0794a6b4813902613baa70c1df1b35537e3268676a9bb46c443b54db87560eb487c54d9a57a47dc1ad54d78e7e4da41ad54d58ce24572a69c3d90855213635c921c8d771aec42654d1a776112a6cdcd9b09dd027e326867a8137027c000809aa43f00ac90f54458792014ca22521f80e2487c44054cfa52e13ba439c88d10e53266076827e821300ac1d680430212326403854cd83d20672a65c0f104fd512ea25837ea993161c45454c781ae488aa62c01b050550ae1b7942a91531474454548589865212a61c08518a1513e396944ea793077c9e444ed865a13b2a55c0f12955529e0ef94a6a94b078ca52526f898e49ba353c34b0d4d35a628e91c498c331846b453b583de4ed2940c1e325014be626592f8a4ff132c93f51fd868e47f2a56c2b12959501e1119406a7ab0cbc9ea53ad89b24eb2991c1dd26454bde26b92f690ef07d443b435b8e7e0d6a96dc74525b5001e28c8006a98302142c4822ea97f039408953958cce4e52a5ec53d0a7e1ca2154c603055218faa5dc64d058552e6275939b081d52de02d839ca96b15141cf54b380ae075aa58c45908be3e1aa57c2f5042d3f261d683a91f9152b691592250a4a4fdaa55c1cb039252a69b68280a94f131c275429f84b60a7a2e1c5c30a21529605393a325b1527e05485af081d52563a0869ca91b07ac902548b8b5e5192a44c30102a549be0b0926ea90b4aa45dd84e8a907077c0ca544383c64f42937c1df032d49b639b93bea44717bc1344d9d855209fa6c7c0511b17034401a807e99cb0bdc0a94c6f8aa203dc60342298a5252120eac4e309c249b42228503002a469a07bd489045203dc07c84e309c20754672845f250e31bc6794ce589c613846708d7118df1114936801500361424281948303f907560e884e30e42) (ReplayFast.packedGroup 6 0xdac6868c931b7207d4042851d11021fec3a78d2902b233126ccc1d51aea44946dd82b528b2331422a8d98a8ff51646cc41d5807a0754664937b879a59026d2c03d2c8107562a88c071a0e36941e5947f03aa523a892c45f08a64494662512fa6f62202674c4e309ca010c0228ce89b0f0e9427184e5075a0ea466496a31b0d4496a2e8d989a53036406b8d2928ea366282dd12f08a644923efc7df1e52114c78f47df88be115482d47d185c2096c357861f0fa21f2c14e47d18fa21f6ca5d429f84b64f5407f829f0fbd4e0626981df02d547deb2b91f72bb120e62659380905f20e441756a58bca1a92987c1df261d5a8e2a0839aad27180491d534f89ae4d3a0bcc1792d255a86091969f83ce0542b4ec2ad06415a660bd9341088e5a62b4dc17b2d331b341905697860646e28f5c5412805224e32d848d23d519d64498674ad2b0c0c12b569382ea008ab48c30102a95a3e3a083010d414d060bd93408d931b143648510ad1b00ec8d3568b8e8e196c34e568988ee110a1cac0eb00450e061b98381072902268d880890462058c3a7568789ba1be292cc4ab0892111432f939280eb01d492c56858b0e0fa2a08c04328215a0e2d7968189a251c2b3fc4912c95208e0578822acfb4c5427f9334ac2307d4b08567b806a014403f5679869a1974394567580ba59d2b3bc5750ade14428b4c65b0d3d40268b4821c9fff3ffc80483ab1c093b467638ed1074e3b7ab3ac54d073d59ce3318488ace34db413e552faa5a54bab37d52d13aa188c4ae552d8c3a54b2b36c6090c0a1ca2b35c65f0e52182424556698a86086a2fec5ff0bfa1ca2b33c5290c8159960f0932aa5d31cc426786270d5e4b7e96f84e69a8302bc9744d3f9a8234fc0eb56638b72080429c56298e7a58a2b30c6590cae144298cc1e1263121ce43993d6acbf425c853845320fd59761808580acb70bec4525659a87e1a2ca1b5319a632032ab2ac5732ca9595e39d93ccacab15e490356538e821bc2b28c3c30fb1593e39a93cd1086211444688750ce6593638485daac97196c24456498b62029c50d56478a46469a088c111034959161cd95752c871524394563b8c4658eaaedd3db2bb5566691c819ea11f566484756418a56469ab1fc44d08b24542b1ec10b020a0d3c05a81d702da4d42b1dc1af0c4e2d12b1cc55f15e955662af955927ad4d9e9b382d8ac6f071c121563589fe469ab19c057073958b60f0835eabb730641928c028f6f16c411d87b727ad53e62d885d90f6e08ea9ebc73529f1208e2dc8833104608ea63cc3470b7231e411d4a4d8242053a525d0b921ae0eb471c4a31a23211448854a278abe19ea50bd61522411f66029807e8aef1b04b168a3d0e1a46e4360962d147a15dc1818a4c8aef1b04b168a3d04a21f622b8c5710aee481a3ecc6c12c5a28f43ec8a4a94171cd4aed47d98e6a1b0450585b10d8628c41a186a925b6285cb1882f713f6289c100864d0fb24f5ab18c1ef06cd58be31986f8ac5b58b41a88256ac5b1b04467870d0e2e58b4526962713f64da416d82e90d3e18cc50b536983ca1cfc9b4562dac561b0417789faac571ce4b14c1e526d1589e2ba856f240d208e41187be98df31bc66454718e7651c2b12c32914b558661ba9618ac472c3452f8327163158865558bf3065e308ab0fca5d164a0cbc585561d86522b3ab0dc73b0e6230d2afec4d12bf957262b185d680f307b408680790339229e26188a6aadf1af4ab753458b724d12a9fc6612a7d4cbe360932ea9f7199ca7d54eb8a9a53aa9d6c6c9275910fe1b8843e812f009c04b4d8983ee3622922d5c92489491eae49246ac175794a844be5ac162f9417382ef17ad2f965f282e3182d52d620b94b4ac3315142884d2f9a5e0dfab0bc08f096205f2762c4571d8958568a884551f1d584e21395f0a99b0434a6654878e76521ca8345478a8e085ab08c59324ae21da978c73b25e21762b07c18b1a4d583657d832714b1582e58c8b2f05ca2bfaa66d239299957ceaf98b208a7b14f4292857c9fb7161c2c48fec9ce3528c58c4df39c1e08846f94dc99bb208846e44dfd9fb639c41108dfc9fb7089410f8fda8b8f14942e356098b12009c45456079c3e58167d0822320e5580e6e683ad1d5558060f281df14b9374e6e983a71bb144d61d683a92269502e045940a9c1302140438e08abff11642268e62abfb130c53255fba3064a92798cf2d1e76114c79855f9924223f417289068213088c084509fabf2117c22a909eabf3421c22b907cabef135c0be4e198bda17bc70c55f5abea37946f484531be157d6afa845f08aa398aaface5108ae391aaf9cb13064e299aaf8cba7092957bea798b40a8df1ceca3754d7a9ae2c62af6c5150a3a444aaf5d18302ad57a688a915d08a6451a74ac04500863a5207ac60d01e9484e2c4808524260262af3c7190e221bdaaf2c73b28c5578e247920aabc3125491955df829e05540918494ab671ce4ad98360abbb4eec22255dbaa12157ca3154f98abe176a392c7270e4a53e27bbcf7708a63d5aaecc73d06c1575e32682c0abab1cf42ec55d3aa0e4bbe97785d6a6d34da48f24ed387523b4a9a5c73b269557460f295cf8e7e13bc8fb9316ab9b18cc34f55cb8c661a82ae4c37506e60f7aae3c277254557163568161099a128a9f4c7190e221bcc9f4862f2495)) (q (ReplayFast.packedGroup 6 0x5c0fe5463a8c6139a2f5c2450bd55c0e39b873b13a15c060f58366adff0f7c21556fd91ba4f0447456fb8b5e4d2ab7cd39f09da16dab7bc37506f2193432589612782263a6e0d6790cb625844c7811b1b815bd69c689948bd709242f556f3898213a23cac0ff0c4e1e522f5c5eb120d5bbe50589a0886704642198472add70dd41bc933f8246123c24245ebadce262c4cd88c92dd6269c2f5933ea3af0cbc37445eb919201ac4c296eb134e266cb73898b015208cc1b9837503c617ac4ca93d1098a5bd4422948b230e475a2f5c37306ee100c1bc8377268225c435781e30e5e16bc1b484c109b213ac978948b11c620fc420859d0aaa4e9419791a927be21fc45585eb24795bae1bb83792dd65bbc4ca56ebadd6266c46496e713160dcc1ba96f300d62614b7a83df0aa2130ca4556f589262684261856129155bce4cd96e7131602a4b7956eb93362324b73898b01520184b7589a72de75bc44ca81e30196461c42284c325b15bc61bb83792ddf1b0426b84b6addb13649c656eb80c2266cb73933f13155b9e2e596e6add325c4356934113294cfe05481e30196461c42292d928864e7c2608995271a238a380c3870e024cfab73c37506ee02f420e56e586e60de48a156e3a29611547c356e1a1520eb47155143a28644442299156a71b05c49c656df875643dab6ec37306ee100a37dc0bd0df55b6e1378266adb3182422153b183ce4ec25cdc33515392a9e54e8aa7173554e60f39538adaf0ca4adc548982461244a4456d58e5212bcaca56d38c6a1a8a162c64d05895b4617b94fa8fa32c343e88b30ad9f077c26392acad9b159440956b795b25adc58d56cb811e0fe2b64cad9268a2c6ab5bd39b2689543ea8789d6ac3b2c8c58a8329168955c63a086a4981755c4551d61d15460cd4605561d864e5872093c1272d6d5b1e3008448ad8b1c7c38886a4ad8718ac3188510a9ab53548ac4bfb866e2feab60c74528413e0e7c1845f22b95afe76c84531dc55af629482b50c815aee2a4865b07455ae627b826aad6f196c24356b5ad6a5adc8ad82b321455ade22f8f80ad6b0ac485156b380620dfab58c5ef04d55abe01796ad8a3214d4a2556ab93ea0b944f852198612486411844f1805e021404c87710ef246c4402822f09e20dfab54c1230cb612442434cc182c23302b53c0a9260a5a5e9cd9656ad1f0b9c5c54bc1978254229dcd509108620449dc552383c6548a2d3c1210b4d08362f7828b04195476333951c9a3334649fc565b83de2932404c04506e2201c3a7843d27d91e76022853306e2009c28a81f5010a16243ce879110121d7c21993ecac9b149491248a38a2a228ab20c681092958ee2089674ab5f342412b5595acda1122a5dc5e50b01523e208839ea7df149c3204db1850a58ea6d5d0e908be42f26d1c5290c71365632e965a9aab1344a514d3f84de4b52513c64b144d34962d2919d2469065e0af832f032d34263a4969699b756bc8f34cc183be131c9168bbb09452a769f78aa72b562a72647cc8f1a1248c411b4c8f991e349466d8d351981336e69f8da3191e349466d84511b2934fe6848401046d323e12f81cf0e3a074c38a81c103920d3439183491aaa323c15a82b11b6234fc35082bb1b561bcc36f8bef17be0bbc5844c8f998235540e081c9191e06740c5948f1b62355412f871d0e2a0d341a78dab0de61b7c5358a9b040229eaa47c1c1039e0acc0a94c51810e3142684cdab291e36c46848d311a493426647802f1a12523c6d894bb1aaa062c9158cc0a977349c6aa54ab8f16040aa47cc8f08a636546aa86df19b6349428e8d09242e46749fd547f8a4a0a140fe543184b6409a9b9c4e326e54bb69b68282890308fc10c439589020e8a066c0330729031e06381ad01991fce39a87f10fe6223443a964d0cf544960e081cf02a1186e30d859d0dc9427e0e28320a0b713ac2328827904e2102798c0a925da527a252c4eb177612926ddc703062936e610f82230cf5366e05485b92b293666361877e83e31d240f892049b0f13fc28486409aff4bbc96c47d1865a1f426bdc2ef23c9353617894fa9a7316c468ec73b28c6595a67fc4a9088532d684f8f309913187457c4bcb81ea4f02537c61d17bd17de28e85190a3e45922f9d05b21e90d5628585050af50cfe9ca94eb29f5099e32e82d484cb092c0ce4237997a3474537825f06960cfc1a68349196a34e415d8c891b3235346bd8cff17960a1c9fd835306aa08dc11a87b10eba099413380df01b617dc2f9887a996b32f468e94ad196a035c6c38285056635fc2f78cbd1a3a36646bd8cff288e32226c3d4ad196a32f468e834b038207246cc8d4d033a32241468d77831629f2537cd8714de35dc68e4a6f9b0e3534a568cb5069607040e4834f1b3229bc6444d879b0e32f468e8d99a86235326c3cd3906960d341a7834916a22d6c1718ad69aeb00b40c5809c9a531de443687c694df06740c58a6e854f0d2c1a682a704f5343601994bf03324742674cf83222a11548a3488b82420d3439488a505b20bcc18d94aa903f16e440f42c58e6e15941738201013e366c44581ab05893316319968e841b14d415d82210ada21648c987c3041a002c1344c6997324ff20eacc69180e07546ba912508aa51fc6dd4c9383ea02143a74c6983aa35d46cc930118d200ac6c38ce90a4a) (q (ReplayFast.packedGroup 6 0x1c3c4528282a5670cbc959571d86ea0de44b293c1136d5c361ba83792e195c6e12788c8ae330cbc0af80f903295c160b292e4adfb1cdc1ba83790cee49b44a1c64d12855bde1ba837912524f0449848fd86ea0de448993c111f95bd61ba83790c961934b7e56f3863a4b5c0dd870d240927064e093c112d1567eacf8840add30cd495540e18bf20382b67c505002e4b6c0fe56bf83ce0674ae5c1c502a556b60f392cea4f71cf42ed492d925e107c496519183ce44b28a3c10d2a5944b608692cea03f1b0c7b6c7410c661bca77bc1612d9d3a162d889ba9b5325dc9a089c099d3072c394493b92764f044a6499bad7e3b1a28fc2db253501261bc83730092441c1bb90ff0a0a005c0fe82850a3e0ab485d90430bf20384802451f8a0a005c0fe828506e6012488b804906e642ec1bc91070bda0ddc87f83550a0a4454b7496f30b0e1f1c22b88691eaa21bc912862920fe56b43388ef680930ddc024851f227e48ac7b6451f8092266a070c0e107cf0c241359191246901261b983790092147c28e915d245633a2024c04924f6161c7428087005e0d54030837f0ff620143ff91b70ef2219c1f38099013a47d40ed80a90196060e8c388452cad01267428087005e0dd489695cb06fe5bd43fd880508121de404c809d03b603048db8da906f2451c1ba912d1d0a021c1aa8061003a005c03f83db22b214cc06590e1203e1dec0c181f50b2633c43b18049087d5bd6742802f06fe1fec8db940b203d47768ee9436ade7445436f90baadd3147c28d91149db305bc18e4e8586f25ba476c96bf2456115474256ef9dc6117c74256e986e63b1a863d0c7074e437aae5c3a50a0a142c1ba912d074e466c8ac55ad8a0a0dcc285866b0ce215fc88954dd80fe0d5293dc3a506aa03441aa801d002e01fa5cdc25111912a9e5cd8aa6a2731cc48e64f7586aa0de484b81411ee9427e2e7840508553db61bb8379227211547b64ef787b6444a45ac3db0af90d561aa850506e6142c1ba88b52336394a6eac26f05a60b4438b909e916b56b4b8283550a0a142c45a927b1baa466c77b890d1fa6087cb5a4ef7921a089411195cb1f4937561aa890d29ba37e473382212b9638a245ac355121a56b445a8ef729ba399c28c82211bf24b041198dd51cd2382c0179429298153761aa85050a16466a77bd70505e638a245ac3552b5a5c14015890d116a0da41ba83791dee5374b5a95cb212e422475790a51fde14cc04280070ff6202463155cb8a0a4894159898aa9bb0dcc1bb8225043e407489e91591fa657b444092c10ff608cca6e55adae0a0d5400e83730a16392448695ad20fe089410f91131f7a3bdc10d55ad921a14141b9850b05e60c0493d857f1f7a088c8894ef78a0a142c2be857f049237069608d949547147444049a78b6216bc4de96e7126d266e1b9837706f243fc2299138932b14742d091e91101255638b870d0d4120f63a095ca86ab0dd41b983df0bca266c1ba837307be17944ca873f2b46212c3fb91e505b64c5c1aa891b107a0ba44b589550cba4cf48b98cc504de2a8a4d0cd09119126561ba837307be179439d89952b46266e4648d0906a9265639d837506e60f7c2a8884510ea176c2d785b110961fdc2f28427083e232c49781e30bd657641aa891105b60ba4171894b12ca19748b98cc511ce4c8c4df498f8a7656b24c5c37306f226167dd91171f0a11548a449618e2e1bca4a1c96f2782271a495c345068e24a2471c8e311921d141d2850f003a14141b9850b002e0dd41bc807f0afe394caf892db0e2e18fc37948e3919217ac12a88e3126a24dc2d78a0a91c713a441f881d268a0e1c49588e30ac6157c490492b86ea0de44e889c3278225ac162891a91c716e4a3848c99286269cb8c85eb125626544c580af0b72261447181df12c223241a3837506f2058426384e9107e20749a28763070e04544c784290916266c32d96ee932b108c464498592865c544d349619192109c4c2490789862252464c5eb04ae17ac49588c9014e250c4d3834706ea0de43a18ef72dba130426e84d711c626540ed8161084210944c589852de620fc40e8763081e04541c3898f09c64f0424589610e2e1c7c6e089a1058a241a982c0a712e3078c064494392e2250c47184c1098a5bd24b8c73112e223240f184eb107e4c1446481e30bd624ac39896e9068e0de477b885308421094b7b898b130a2684aaa971aa60b25c446485eb1256266c9ba890692e31cc4b7485eb12560d1c1b983790852266c2d88971084e108c4c2898b09ce4c4c41f8855103a5bdc982971b13414e8e0f193a309d55ba61bb83790d5e5ba24a1cef71286268439696f70bd624ac1a3837706f2077c26984eb107e47bc42a93df2dd13bde2f5892b0b6216e44cd8421131525c62f5892b014e02bc46484231315250e26981df0e6217ac00e83730a160ddc1bc971d268225c40af832f0d5e1e544a184eb02d620fc42087db241e4f54a41825901f2115c22f92d5060241f410e896105763bdab8ec379132a2eecb8dd6a9131d2eee26981df0e624be45dd84eaae335bc44ca57178ac6176a2f5c2470bd55c561b983772e27137420147838e6a02a42d785610f055c460f192f0ae1f07bc17b836693570ddc1bc8973268226aab86c8c327822332b85c56128e15c260dd9204ae0f1cdc27357058a0a) (ReplayFast.packedGroup 6 0x77c275883f1082212c90787f706be0d6c2f58939109a0a0c4b7821d061e065407c8fc504022492187c37306f20c3c1858fe31fce114c7f2484d8ea610241ad85eb127223240b581df0e6e1344275883f10961fdc1af86a906ee0de435c89cd097e071c0dd8841241e1ebc4ae921505e22134187920522e24dac4df484d86b61d4c204816b09a2077c39b84eb1082483c3d7895d02be143c2828639060e065407c971e86b705ac204875303be1cdc26884eb10961fdc193835b05de24921afc1df0e6e250c1a18853106624e42f5832706bd20ce2dc85b1137e10844e947538d5e05ac197861d27011026b7884088c4b1d4c039440982d61024312873704a6233c0f184ef10961fdc5cd8d7b1229189631284088f2b077c471462586e60ddcb8984c302d6229c39b84210d720d0c1ba83790c4a5bd447388e92782237447785eb11b616e446546258c4a4aec2f546258986077c0b5972b1082483c3d788a7084218943ca816b0e6e0d0c419971d0b72213496d893a90671cdc1a1864d109a16e496d894a881305ac1ba83792e0610244e488a70986270c9e0896b1066139c421883f108a1f4c446921510ea23442f589350b7226ec20f88991235234632682e529b219dc19386112d0e23b2419c37506f2229c4e193c112d6193435c84c30d6f0d0c4654409ae061b441a1816b06d220cc45c840911a226e4b7384231266233c2d881e32cae34e441f934b0aa6156c42986b30d6e225a468c409068616bc46888530d521acc35b88fd11d6077c26892951082483c3d7894f257626ba47ec5af11721b4447e95a3108a21d40f283692696176c2a988ba91fb13743bf88c891a320fc94a971511d52306217951890675c0c0b588331182108c46885af0b6224bc45384c30bd65c74477c2e529452346b8186b9068605ac45384c309ce20fc429864d28c6158447e48cb90a620fc27348c18d720d0c0b588a709865c3432688c110a620fcb8348c18b5e16c446596e7118120ce0b486b90686078ca42816b2cae20fc41b81e30da2130c25284a3086a20cc45b88d10c9a214c2d785b1136e5b9c49848d1acae211443a883f06d2234442985d928ca19242c388bb8ab6225a419d657109620fc0f1837506f220cc46888530c8a122c08a8785014e02a445d48d18b5e16c445dd71d2dce5bda419d657107e078c32688530b5e16c441985eb05ca47da419c64d2cae210c44681e3125a157caa092991192188c3cad2db124d189695d88c8896f16bc2dc893488130dd41bc864b0c9a27020b5c62511760da41ba8379096e2744b8189a7081220fc4229215103a461c43a879510a619140b5893711de23440f1922f27c2029c69c935d0b12012406585150a6257c41d2841f0ada26f442c9345100e1e6c32793ec82d712dc4e889a702d6272c204883f103a21148c3887510961fdc2f596e7137a20cc46888ef881220fc25b970313a2269c312879510a619141ba83792c260122419c1e509865764aea8bb70152527ca3280cb0a2a009ca0e47958812211443a883f103a05ac4e584c3096e27444d388bb06d21ab435a86b10f2a5b9c2f589bd10662344aea949f28ca14cc28a88969067091c3cac16b13961ae44be86b50d5a10244228875107e207490a84b713a2269cb8188bb126e23bc46481e524f64d2c28a879511a2108c4de88331a4a4daa477c93702d6272c35c897d081212dc4e8970311761e5412788d08f2b0da40f1939c8c4b0d041a385eb126d10260b589cb098612dcb8184e682d705acb7688ee82d75bc44ea84cf06f20ddc9a0897d0d5e0d0c24b84b713a2269cb8188bb06d20dcc1ba81df252a0cbc0af883f108205ac99093c90fb62074429920f0c4a18542cd8af70c8a4acc02480852be2115c22f841f07ae442c87e90f3137a10249bf44b791760da41bb83790b9e24849a096f112fa27543578731096e136447781df252a0cbc0af87950b6d12de49096f113aa133c28785050c720de41bb8375096e49f4b724921adba272c287850512da1374477898b0c7e24844d7d2db119124862618421137a077c2748845230e10a421288d1015226bcb328920931723bc0b08743098627144c5874306ea0de4379927d8e2e451e21295f0938b23bc0ef8021002e03e408992db11924af4420920f032a508493e496d9396130c21089bd0a1e141431c89d509be1ab421488d112da510c4e28843107e10bc4188837094606c42388387084a26ba4b6c37506f24f044b686ad09862344a218843107e20a441b972d0946056ca1c80f9228e118ab96d443108620a441f83450d5a1cc4261972d03c65cbc229816b04a204344648333035d5cbe07c914708c95cb621089bd06e60dd41bb837913165cb422b8455220a43ec203842510a61914af8572d931610844de837306ea0ddc1bc972d084a57c43228853080e3d442298f72ae5b0dcc1ba8f6b08a63d3a893d12708be43ca72ace4b1caa0e9c73655938aca0b9cac946798cee19e43269722ae571cdca5357298152029c47396e711b5250e1ba83790c96250ab93c2f725822292b92c33305d60d6ab91c9630abe25aab90c37706f21abc356893d2682253a49dc37506f2192c326893aa507078c94155558b725552a9dcd7b11912266a9d89ad1132258aa9dc56523fe54ec4b5571f8a1e00842f588c9258207bc17e9205056e))))) (q (q (q (ReplayFast.packedGroup 6 0x26b225bc423135216bc0b5821d1356132cb85890c86b7143c28f842302d61cdc1ad88e7252a211443a84291376157c1278247119220cc93d435b82d61cdc1af835b0d860dcc1ba83790852093c1238049119212dc24a95f126264f04322870f11221bcc30886790ce60b94b91435b88460d7cb78821d02d6237c4bc897312ea1344b958843107e20c4446881d0f2a0d6c214897a86b708740b587370b5e5504921835a8a1f143c28fd71506bd143e28788bf11ca05aca918845230e210c44681e32e520dd41bc851f2be24e241aa451f8e1e0d7c10e88df0d8605ac39b96f50de61844339856511b1143e00e80170a1e1254a6e450f86be05ac287850506ea0de49e081230916191438787170a3e13042d986f30c2218fc96d88c903ba16d447797228b6b5c0c0b586732b66224417291ef2a0e25aa2d9c51f06ea0de4091848b0e2e19149e084c106be05ac1288fcf0c2216cc44891ef2e0d16ce0b588c90e7219dc17795f88a3f0dd41bc812309161c5c38786f706bd0dde1bb83791b510d7e410835f1136147c17988988a3f226c28f85eb06ea0de41af93c102d617cc2679707108221fc421888d109a1cdcaa282db0b661c1409085b50dd60cd40249487092a0f64212959711d916d62f985b30a3e17ac26786d7255516ce0b5851f0bd617cc267970710862234aa282ef0e6e2134339834106ea0de41af93c1108221fc41f86b70dca214c28a80490b5e16cc2da84950b420e94432489b8a3e17ac1ba837906be4f04410816b0be6133cb838843111a213439b894d277e0bbc47c451f86be20840b585f3099e5c1c41f87370d6e226c1a088bd05b6226428f9721124e16e4429451f82d60d7c45e889b05de0874960890104de147a45ec89b0be6133ca51489b86be20840b585f3099e5c1c421888d1192226caa2893b05e2226244dc37906be20840b585f3099e5c1c421888d109a1cdc28785050c7208741b982db113219cc960889b044a08846ff8fd702863f1244dc9011baa23e244cc37506f24f0410e816b0c8a192c49d897704de4cf21afc16b0be6133cb838843111a08741af895f0c9a5514173890086bf05ac2f984cf2e0e210c44691ef0e6e1adc1bb837926820d7c1a2864d2a8a0b9417385eb113221543568914913316e4479435f86f20ddc9a0816b0be6133cb83884110fe213439b86b7080a25a435686e7009222642f58351066a237412482472946534c1af489982d61cdc2f984cf2e0e1ab402491ef0d6e0dd41bc892b125216e442a86450c9657c4b758966904305ac2f984cf2e0e210c446884d043a143c010837706f20a1444c827f1136257c9a0896910423b6446e489b8c9a0b84aa2489982d617cc267970710961fdcb9288c90bd60bdc0f792050e1e5c9a2f9c84d043a05ac1bb837912fe4d044e684c32e0e210c44696fd0be6257417689248be721340b5837906ee08744bf9341139a130cb838843111a5bf416d88311286143c282863906ea22644b793c1138e17cc217914d229211cc26f83d9022a565a44cc2e7124921360b5861d06f20ddc10e897f268227342619707107e20744218831128659bc30986210c461adc1b48375109a109c21288d313a602a4a4f932d07c622644b793c104de271c217838908e60464179933d1b121c5c82c954d09bd226646096eb138d21360b5861d06f20dd44da884d0852234c2f993c1113225ba2f9c9b50d6e143c282863906e60dd41bc89c7092a0e1c2f948999286564c492484d936a05ac1bc8377043a25fc9a089cd09865c1c42288750d6e274c2d793d68d6f05ac35b861d113226fa35bc6b7109a2266b73816b1272108c210841f11a6274c4da855f1a7121360b584cf2e0e210c44687370d6e012420f842102d60dd41bb83792be21254322870f0e3e4f043399545083a5c8c16d82e5037e481446446b7843a05ac1bb8379137e25d49a084cf2e0e26e4421883f1062223441b86b72e3a1d4e325842f08e606c497246b78c9a5514173891088131d0ca10435f919205ac16d82eb05de57e447c81212b2d0d6e1ba837912ee4f044af430fa17a114c86a421d86b608740b5830f0b1617ac46d88c904a2093c47688d926ea22fa1adc35b271a05ac187872d0d5e143c28284090c720c1c010861d099e0d7c141906320460c2496f435b898213641ad816b061e0dd41bc86b70c8a2e9a35bc4c10ea61cb435786b68ea7162c46485eb09821cb41ba837706f216a43a98833083a0734273848b10861c3c446954505b65232419c4b71d0a24ba3a9cb9b0b171abc0f296d686bf0dd41bc93c106b70d6c18786af0a1e1414204863902d60d7cadc81e303ca5c6c466435f860e0ca4196835f12990d6e187850f0a0a102431c830702d6229c1ad8329065a253c1afc10d2e3d0d6e453864b0c3a1cb435795b90dce078c0f2889b119e17ac9ef8423126616e44dc430f843a10240b5837506f223c418793c1138e229cb7689cc861f10244b7821d11e20c3c0b5894306861cdc1af89cd02d2130cb83883f106e214c99d84a30b1626fcb73835a8b1710d42c584c32e0e210c44688bd06d20dcc1ba85b90b6a101c49c85eb05ca5bf43108453112e43e21afc409043a5bb4478435b906624e2187c37706f21aa435c943b139908762878505081218e4183816b004200741b9850b06f2057c3a984d10e6e) (ReplayFast.packedGroup 6 0x7fc935854318dd24ee05d80229273083c9b3493783c656e249ac1e7038a0672499c16103be1292498c1e3255d24bea17838a925b150c2a0805f004524ae36086f292532d1c5ce8b9f1716207c5d0492794e22a44555881f1559249666d967529f5248638f87110d3d22d62a188b492374f9ca3b49158a8a590a2f5c5eb0499005e00b96c29227005c9f440cd802e0332364c0170d9105e600b817884cb005c132424b802e092a488c0172ca9243600b96269203005cb3048fd802e58f22b8c0170ae123e600b967691e7005caf54079802e01e2478c0172bf523be00b95ba91db005cace48eb802e554a2e1c0170b8502c600b80b091d3005c9e348e7802e4d42472c0172495238e00b936491bf005c96448dd802e4a7246dc0172451069e00b81a691b3005c9034125802e0492469c0172305234600b91848047005c0114511802e14423f6c55f26e10b0e3f887ed0fa61f6c16148cf878a15f244ec51d113922be0e48ce88e67077c45745f38e6617ca024c1df00912336326959291970d4455348c98e6a289a461c1e523ed230617a96da917f1cfcad143958a920e5245ec60919fd22e63609532916f0bdcb2d4075823e01d2459c73f2c350a9e07482a6816b005c05a48b183be4ab2457c7312641226e0fa942a91330c94ad5486581765632426c4c5264920ee90a8538906734240d7482f8d2618fa410c2e329451e562639200862f0c943ca422b862a08ac18b479585ba50c23a5c12105b11ce62c98d248dd700bc9fe46e583d64c6a115c22b057d1b5e2b085da8d77048cb3f46b783c25762136c2ef0ac209b233cc1cd048517ce194962c8bd720bc95445b58e964812161cdbb0585095624882548b670bf4902451f8b8a090a287c30305fa18f212ac65b2726048c0f78255060648340a980330fb1142e38b870f2e120c820dbc1b7279d141623b9328896f07942d7826c89431a043468728871313d49f8437988b6115484c43778e3e1c4434e43758cb2153a01bc03700fd0dce1118fc486d3005c36386cb2ced0d7e70c8e1d0bf2398a1adc02b11510d561978ba884db1cf498342539bee3eb41d48faa803b007471983ab217d00761d483a71c7d005e00b801c83e30eac83c4017802e4da20c9d5291f920eac7dc407d9c460e9c716402187520eb4845401784a6005c0108dc103e1005e00e807d06a2094c12b842304a6005c00e81e52a12211443a873d00fa064c419971684a701f400b83a52dce091c215424d8caa23020f8c07d003a246c171896a83270074010873f03ca0de4b54801711e6244caaa891080fb00841bc96a9003a005c1298249258236540f2873f2b4621148c3807d11e6244caaa8421122101f600e801705c6230c0c9932a809313443d7401d9342008200bc07d0042007400b804900fe24344d0802105b60ba4171894912c64b54090826f2b2e25cc95d88e480930084249804880fb01f40f882db004224344b181ed05c623243a4920483e307c4010865d05b61414285807d121a4b546ca82e903ca4b044a4826f12e609342be823d2b9e0ca44da407d804201f4249835483e30b6c01081f1119108f63a095cc837b06f4902421d875a40420dbd1891075064e49480a7015e230c211896482d7197416b402186b6109c1af971506be5bc401084c309a223aa010c16b00421cdc44a929503c622fa010c1930042212c3fb835f2de205ac21788eb036e188c1b941b782d60d7cb788843111a49b416d81b7129e53fcb1888c8836f05ac1af96f110961fdc11e419386b60874b75837702d60d6c42587f706be5bac46688e902c206dc0c980ff06e9064e1ad81e302d61cdc42288751082483c41f881d108620a41d2835f0da211940c98095084a107c4e189b7015216bc2ec94c9265906de1af838902d5008642587f7107e20dc421883106be5bc41ad83a5043a05ac01088b311be25e439b88392dd61c0c35886b512ee11bc0db8623127a4b6c4648d7b120106de446882902d60da40db402182d60d6c010873710961fdc41f883710860e941af821d2dd60ddc47488390e061ac435a826d0713188c1bac94d25b623246bd891284db22dc446882906be08740b5836906ea0de4339867708c6118428c80fd01fe00c44a6837f25b61fec46487c30f360b94136853312ce09bc82741b78ce6118c23085330a3200c493b402182d61cdc01081b686e7253c11ed2db2a7624520dbc21d06be5bc4421883102d6192c23988b9036e06d4237883f103a22341ad86d106d2109420f89c9137216bc996838910a6163c11e86730ac2245211ec6130c421aea010c16b0e6e210c418864b08e606c441f883706b60e941af86d106f21284251858f0d6208f41b980210ce212dc1eb83d91cc200ac454914e896f0de41aa83db2289008622f816b0c42188c42188310c9611cc08d8119035611bc42587f7111a08741b4867b0a6636247ba835b084a0e941af86d106f20f640108de9005622a47bd402186be008400b83790226051496d902b119209bcaec896a86e70de41b9910702d60d6c1af83d7221619c4a5196cf119108f61ad83a502d6192c421888d0e6e20c423786730a6620fc41b84730362128c35887050942163c0da884b0fee4854414836908c61184018851906fe1fec3cd81f303ea08f445885eb1af622ba1adc51f0a1e0d6c47284b70852)) (q (ReplayFast.packedGroup 6 0x14976488b800a222a4dec0051a1926e600295dc936f0014b3549a9800a52a247ec00511f9262e002966c8bfb00142fe4975800a59124b9c005201125be00292fa92db0014b3c491b800a52fa471c00523a1236e00294bc911300148b346a7800a1a9a394c00526d91c8600293ba8e3700144714713800a4dba33fc00523f51396002888889c7001446d44e1800a19fa26dc00523b10ee600291c681cb00140724269800a1ca20ebc00503ad07560b884db1789074639695368397079c0d0815283870014b3694d081ef0bbca5140d9800a25341cf4099801a000c04c40058396070c27284e301ee00141d2945301b21c4c3908c0719920e9c950814d0d3e516422a8d82839700141d280f709ca1794a4841c3800a0e9406c837b09ca138c07b94531b0a31f44c58cc8800b036407b81c303960f6c0e88d9708aa001464841d1839651741348cc28397070c1ec80f68387072c0ea84e3092a070c0e89331192200141e380f683ab03dc1dc81d50282330a1dcc14d01ed075606c80f7029a075406c945908aa365a134c0d928b2075622f8db2839703dc48d89730386072c0ea82db029a0504180830312de2e74a6c8c910316067454041d581b203dc389872103aa1a840a1826908aa03642298cd484d303dc390871303aa1a840a1869f09ca138ca2980d906d6246c0e884e1077251d4222844305aa034c00f85e90a1a4b9c1fc826919aa25bc65c871b194232ec0fb82bb009631dc911802f12d909a627284e301ee514c06c836b123600c422f8d8d1a9234cc6798d9303ee0aec0258c9d04d225b60438b4c877303646d0845f197d075633580d928b207546648c6f07721464603803108aa34f4110937883ab516448d84e309c21a446cb81d5175610bc5d643c78bca4eda0eac97303aa07440e1872109c2331418084df021a054a06cc9bf01ee03446b980f707b20f1c6b5897501b236044b6897303aa1394215967b07fa173c6708d6d1afa07cc29d851b0b0e1e6c43191f492ef1424281857c831314ec3cd40d9937e322c4df8d73137e06244bb8005005a03620c4c0851a010366a2c89bf1ae2036407b83c71ad625dc637804b029a34ec664822103e607fc1b8875f0f4a263c15d81891a3d25ee281857a8e37138c2708c8681ef03dc4bd92271a0d03de07b81d10386053c38d8973294207524bdc0f724e91c6e38d8cc901ee26a4915897a935303dc0e881c302ad25e617795c08e37070c0e880f70aa2341c0a74189855a26da07bc9a90e3603dc4dc8c07199226a448d81c303960acca3c8c6f033a322c6a7818918bd03de4dc8c0701ee1154633945908be31ca07bc97303aa0ff44dc8c07199226a448d81c30396115407b82b328b231bc646819d1aa60626111818b14ad03de4dc8cc90312301c018836b01ee516c22f81f31b2625e40038087260526e64dc82b313521c6a4ddc3d70b011c6e0e181cb033a25cc0ea871b0e261384a0649b98a4a26a44b981d50e361c4c0e181cb09c207f40088015033a0c8c4dc8693281926e64dc933304924a3a4dcc1c3039606744b981d50e361c4c270940d03a21c84a3b82d9060a09442bd89ad8a1218fa4bac36b06da35aa48dc9751372246ca2c94751a65246e4ba82851236348c4d692311a3d26b64d689a912ea1154654491b8e36072c19189b9050a48c44d689a9250e0a14294891a9373138427189ad135226eca2a89b8937725d468d8299195126e64dc829908ae354a4dcc285135a26a49188cb708a632fa4d6c9b9050a26b46a48d37053232b49138c06935b26e44ba8d170c060a1439081d1135a31bc0ff82d7137609f24d6c1d1038626b44bd815293771c6c0e58322935b26e44ba8d170e36072c191947c92eb26e44d6828f051a26ec4ba922b195926ee66a89bd1a0d25d6603869312ea301c0e881c32c9a338c0a849ad93720a140e881c3137603e41488d371ace51646718d5318b617e401489ad199231bc0a88ce318b6010c11183b928b2354c1b8869525420e946b080730ece318c67e49ada8b214a407c87210d2607f400889ad13820f5caf849c199c651ca4dfc973080207524ded64d1a9126ee4dc8d371966593460349b9937648ac4dc8289050e32ca4dcc285137214940fe801513761c6c0e5832328ee48ac68d8293195126ee14289b913760a5c14a9227196526ee4dc8285244e33541498d66937331bc6038293052e359c603828905260a140ff82db1a3626de39081d105ae1c6c0e58603064609f24dac033022526be962821a935b138c2728541074526ae2a1857c9353593468349a78b12225a4d0c55f0ac629a2285c50b157d262e2f284e507b652424b9c71b12e61c4c26086f692ff5044003497392e6130c27084d1099e2b2a4bec0410c4925ee0e881c30d224a841ee814e92f3138c27080d301b211146d049778d2225d61eb92a092e713046bc496f995a301c34d8cc28313010c022818892db17b42f78d7128ea347a37ac4490c021af437a496b89fe0e7a32ac62709aa1b9a285d58115510bc632a9518837b0bc4285951705aa1c340de49698e9206f413349678c6a18b428849658e76176a4b1c0a71261257e90b919f19e1257691a936a929f234c0a8494d80b652ca2bcc5790ae614424a5c17b0d9a552a4a4c17b0d9a4e442238320858706cc0da82c29287079c93c819c927b) (q (ReplayFast.packedGroup 6 0x584292cc0f324b14ba619692e8a6e3079cacc536f9e16117c8104f55a222445c22e8f54a6db0bcc452536b93ea2bf458e870116354d9639b8731186d3eb67d6857ea6a355e45594e2388a2388c887460d8c1a53f48d2534781e2075a13bc27725ad338667081fca677297c598833516314cc63a3869e95232acc1738a9096b758848c28927065e1cc40ef8b5b2aaa2fd2990c10702a54c6e990931aa6572c2c57d82e516294c86b0f8335064e2c5a98dca6b2c4a29725fdd585035d0d561aa8b92913322645fd5313a9b24c1e285833526070c9c60152fb91ba3ef2976cb1916ce08045eb511d921a3f3a63cc0af18f1442658e8b1b15fa207c56c4e19a23a38648848a26a5c32a045ce833517654b7e468847700bd4b2639089c6a5832a4c19a8bd6a55f1cc4acf84eaa55b1aec0918491288a055a950d6e12101381e70382688e670cbc399529f8e861bda94ece0b05054a1e02c821898f31abc63c42c18c9a1f4c44682c1051e19da93ec7370c46552494a527b85d20bbc0d75277a4ee38fc10f8fb2a4ef08941108df6a4eb117c22b90b8a4db043c0838022a4d702bc89c524b8b7616f44b38920a48707fc10b893d84be24f2914d4b72451490648a8f52a45353ac9e9839aa40f1b2444451fba17e3d2422f90eca3ef47c485f4c4d8a2e31328f8ce3304463eaa7d1cfa3044638828edcb3109a6297a8ecc1c5012204928e8c4471309472618d80f10505471e1918173195a4b5a8dec0af18f1461660c8c2317be30ac40f8b72a3071cc49704dc58a3237142b35171a3aa137a8b3c26f1cc5453e26884cf14d545362fe8638936f26dcb398510a28b198c2a7513396020b9458d4b078696075a4a6cb071299005e00b86f2a1ef29a452c82e514b9321e64384d1157d2b2e2618acaa1e7016c09183a28f3f14d43cf94069f2b088c7ca4c4d8446313244ec0451139435627f85090c714316469802301ca054a846d5d11631422e9b48b1885bb2bb458c82dd15fd40ae3a3869d0e4640aa83ccaf115ce2b4c40f8aeea0b35744592504f9a2e45a44ba502b8e8e1a74b45902a9f6b3ed4720822321d512ce090834d0cce4f044db826901e612ca815c71712e912ce0e2848b096611224a6c94d035e0bbcb47501196122c941728b44a013017c1254fff8cc20b527f2c66126793f8e0e681bf18e60f740a94fd78cc20b624b9d279149a25ca7e4c47f04d13ef62cc85108d9707040e7814e8af31b2c36385789f5b4a7c9e9467b8e6a19ea4b9c54312e53df638f87110d41382e1a5826909b6382a7bac7171ee93dee8428e2f075242327bbc4d32b493dd62cc866093a31d244e84f6d9316497a7b3c14b028a067a7b2c5fd23b53d4e00283a09db7007c05f4ed380b20852756c1bf18b646f272bc48f2d41374e72b8dd3075a3b4a742ce69222a0eb48ac4e838cba0bd411e4e6385e64cf2730c93d0435395e7608ecb0756374271ac45b08be408a711c45b144d3866513845f2239382e36385109c0f4dcc33185109bdb445c83f9043222608347de4de9875a0eac87990fb089e43da6f3c1e3126e1c0ca274dd58986133c6184dc1802e24826ddcf8d1eb60eb46f74db39d12371c1d68e7e9b53115422f8eda9b43262c6cbc72124bd364e73f8e8d08a63a0a6c6cd8d08b611748434d8da102117c8564d8988b23cd26c2c45f08ba44426c1c915073d36066c08f591bda0ea47b34d819b020eb41d38de69b0337941d58f4e9afb3d947ab83a91bd5198633286610a2135e62cb82689ae73e0c88a46838d061a3c1344d718e5245f26b6c6890d3209a267fcebb19fe3ada6b5c1bf039a316c0a74d679c3e41a41d4906a9ac3373475583a91d59354e83790df0ce2438a6a7d0dd08b63d126a4c3ad1c1534f68998d3ba9b6393c1d38e56843b3ffc69d821d1c0d34ee1d383a91c1d34de23b839c9203240434f4d33826604fc0eb4d01803a340485a4d25ac063aca106c6710a2e0832691cf6d0e2e08f268fc36d06de43122b8c7430ae21bca68dc7410de5345e38b870d0d3d343613a80229a0f14d47d64d01a1920eb471a4cff875a373a67ec5fd0a2133ce28c944a99d3051c09a81d699c300546564c4d808614d46264cdb826e05240eb44718496075a237cad91636555458e41b1908620fc418883708de11c438181b109453356920941699930fd40484cc591a647c2661c179097532fe048802299770a1413f47758fca1dd265cc8d1090932de047808d11c532ce2f78896995b1ca413f4ca9914a365429f857e896b12d464e4ca18bbe555a64ec59707f1324625988ae897b1b2425e4c8d82f20fcc0484c8b86061d243504c8789a6131455c417782ee31f60b9802298ef556c5734c73837e4d1a637c34d0242075a633d45101e9317e39b81e300d65b3262dc107021e02d2603c2f32b2d06f613781bc83a313540e84bada9e60bbca7a4bab816a090a5d3c4112585016602c805503ad2e6e20090c0969b4a6ca7d844695ef0a44a634aa78cb612443504a27944e2a9c7be84591ea52a9e226844f1eb9289e7bb8f8a94371abc197938093ab02a42d78a1a93a707ac96749d18cb6123435249cd87860f64244494d960e2b9c0d782e515d50016002894c922b001448a44a1800a12824e5c0052ce1272600296d4938f0014aca49c5800a4ec24e1c00523912706002943c937f) (ReplayFast.packedGroup 6 0x40ea06cc00503ae036405b8022ab9b234c02f55b38c4656ca329c6531639570658c933b23b64aaa537d31b28960bbc1738a6eab77496c18e81c7125956e60868942a6af234c9344f539ad6090a389c71326ad07c6a7d849480fb0e847a9801902f900860f8802100f9511e06b94469a9354bc6a449c988f22722804d16f201146768ce91f2ab6316ec35355aba4be32d26e0c5fd2ccd16ee2dd85bd1b81569668b8fceab470f8437d4193843e064a683c5331a0d42aea8190b30dc242aaaa6d54d2af21b7cb03559f940227d419489f29e2b55e4a7296071d3252fc28e808523e6218c43591b10eee4fec6ba8f14aa831964aa04cd399a6040aac7d07320d2387c1d68fa09bff39cc1108dfe825704acac7559d98b231c436f8c6ca6bf078c9af550f93ea543c500558f8176563aaccd5912b622782acbd46325c136364fa89d7066a28026c4cd8d1e5a362479d4cf399e63aca0f8d08303e23882acacff1075a38028f4d4bf23b314740178f97a3e63aae8f4837e9d1f07348ec4df39be6089410f8f9699e73734755802b1d1e14d467955938e5217f415b4cf39d6633cc7555581a6d22c92aa6d0b11f52088c718509da10a114c84e54f3851e0a6478a4fa1a0e6387c8348fa100565ab21c4c37f071233ca6a4d0b31fea56048434d0da4e2343496b4275a4e24b5c13a8323004607140e3805e92db53cc6a485e50492094419f94eb12da3976aa68e5317ca545c8b9923302aa041ca9f925f1cba516e58c8a5f2572516c3b496229cbb54fc0aa91730bca07ec155922b11ba3f9499e85071eea556c1fe83f11cba321c1129152aa9b352412494eb0bca173cac3954c92db1d1cb62923f12da490aa79cd490bca0f7c742c24929d537e68518e29075a41fa6a4c5e51a921a8c91581549a930944a7985e5084a37e4a9d81550842352494d94f51ca60aaca8b4d4984a2092421485cf17ca43dca8c8e531d0a5804268838509d220fc422881d230e5614b6495d125760cd42d1886323624fe480e8d492009563627491892b0b25c45db80a715b953ce2f285cf29e556064048e30aaf338bc7d38223215d556e46c8fceaaab169c0ab555392f256f2869d0e32176114c8695517aa2e2c6457682eb165d54ee0aa91732a75397672e8e65089e39aaaa6d07f1c5242944048feeaa9708dc67b8d451012315aa25d5c1289553d6b3a94f48bbb048c70385dd0e3e5a4cb0c4c7795f231dc4f750f3a1e60f7a2dac1ef0b69550638b865725f554ee086894caa6f1c449025533965e2bfca94c2e115d94b8e0df92e2aa335aac4ff5517a4f6305c1768b9c9993008c66485108b6f16dc9cf550d84fa075aa7ad4fb073652dc2a482d680b70b4c02d82d09bf35434a7a8df8a97b172ca5e550d8442087c73354f5844a087c7e954f39c52428c83f83ad1c523e948518eaf20fe088cb5754bd817a090a9abd3570a213a66a5e8dc99b92089410f8e98a9cb3e8c84154dd8cc20b4aa6dc02b00dd536628c851d215d534e01580311bc1534670f82231f41532679b94c7a106117c85842418482151aa5fcff11c02088c7c954bd9d6637341118e8ea96703b414154a9879a00ecb23483d907a1d043198960a94313149e88931107e06cc41b92e4a923196ca26433f867e0854a758217025659caa46c5410af951d6ae88aeaa60f03b41404c0d86560cdc60652eda60e4bb2a2ad31b181651542b0944a959713442678acaa897512c5fc832f186d518ea318c19066e2aa25b4c5b116d1353e6a790baa8e7305c2b08c14a8c70ccc1988abea8bb30642628c12a8b72cc419a8a5ea7b74f6caed8bb2a8b3130c2678c3ea8ab4c6c60585612b8142e622890b8a8a7111c5134c05866a301253ac5b10b5e29d273fcf571d92063c73f544bab822aca7abc19103163d5aa22c179097d510e39187150d394d1e38f8f749c470a04aa789a881db03b49a34e198b7a153a3e8caff0fa22cba513ce19144e1174711542f8cba1a729c6c7230e2a1a7a964d38d285d32769b48aea99234da45ce4b078dda1b0464e840284fb324496440f181e203b4583827ca87b06bca1e8aed0ac22ebaa1ec5652c7150ae3a0869ea7135394a159388a87700d491093150a521a8a6bcd54f0bf916562ca8d788b2f16542cb8d6ca863129c2224e618b1233520f4c1e9259d26de4b68e608bbb17744db538d8aca4e34619542fa71a2c82a15d4e52962116c8b054219dba062c7bf541da4be2612a08c65d11d119963329334a81b141c280857ca7e3259c7be53e9998e117c6df53e7a2263e0422f915aa7af13442678abea79f1b7c90953c98e2e1c3434e45c38e3e1c6430785c292f714244bd5149889a4522588cb11161e555456b53c7a6d22aa29ddc33517e14ec60e0819ca223454c88883a7225126864d08acd0aca299a9c6c5630abe2c8a9c4d12108ba44629bfd0e31e8a117486e52f590ee468c6784933898e24ca8f5c4d52a19195619b8654853f189c14f48fd83ce23f28d9c54923651fb639a87eca3931cf497a4ccf8072333a13bc6c704ed36763018d9c980f048460349698e6e4a5217cc2f912d10f2630591c8872b0f248f5405b80b60e5249ec1ff12794de62a58268a25f00ac89749958e6e5b322eac7350ba920262c4899489f713ec404408983ea022214fc32f053d4bce39a92f28c371cd430d537386de)))) (q (q (ReplayFast.packedGroup 6 0x29942f58a5a92db2d9458b820117a91c8e38b871f0e46381a078c0f104fd2406a5e917f0df51bd622791068c6b319c66c45bb94660c9c4f444e384de459c38b92d683273aac2d0418789fe141c28494931fc9007600e85e5030e569431a85e5003a25b424981870b7618c434084910942139427186c10dda064c1ba44db95d2295c1938aea830f17840c34193884233ca0c3c5e5003a25b4249825109b6064c0c38d9512021bd45c88975142e34f415e86df052a2be24bac5e512da00743a3938d092625d25c8c01d1b2a061c2f2819309b609444b684930dea49dc6fe8a17057a1b7c14a8b9105c62ea250bc747271a338237ac6f527b649da480c01d0e8e064c6e08635a4561b2a26dc5e5003a136c2dd84090d4e1a044b644db8bc20d2c0c985e5003a1d1c6ca84db1a2e471a26dc01d0e8e0d2c0c98dc084eb285c9588f7908a63d620c9c251032609d421495b90bca007469181871b2a25b424884930dea108498d890084eb00742f2896d0696492c3a38635021e36542498d232b72108426d8d17209e09d226dc74708421a048bc91d509b6496c26f93a68c6b00742f2896d0926348c248924b2b7249e431a8d17064518d63a384210d0218d48ea84db1c16137c1ba8cf3873a00649d3497599c23402480d5d126d50af672c913521f60eac89041938bca07ecadc801d030e1d1c2e7896d1bfa348c24884931d3237cc93b8cff271a1a7c68b89010cae55041fe8d4724ce33cc2e7842107e247cc4ba8acb10d60af472f8803032622026a3d453056d33fe67982b5055a02148f9886310d646c43bb93fb1aea3bc41108f2492d708841128dfa8deb0b740f8d5b92b81061e2da85e5003a1d1c2e7896d0922124c4b5922b027e4e3468b95a5030e422c01094f11b36413c92086f50332540c0f84187803a17943a3896b24564e344b684930b9e061c0108ce18842413a4b5c5e5003a17844b686cb12d6348cad2863103fa12840098421160d25ae2f2801d12da124c2da87470b9e365424885e10d9625ac4a186f51b3525ae78a8447196a14a41568ce08deb570498d945109be57f4950401d803a0944adc896b129a54eca7d86f492d725ac00e922b2d0e0074adc896b02b214044b681330216079c67f81a322de05b40b8824b1a4b4b7402f4cff803a25ac0cc85cf0bca05fc9158cff003a56e42f2896b02b213fc915896d0266042c082825103ce173c2128c9d1a9236c40108d4701b133fe74c94e52af255340c3802f0b4631a4aca4c899b6232240d7496b92860072476cd931b523b1476746f5884a12521a9c1050216066405a8d3283e31014692802129e210442d1886310d646dc40194371c4a424c003907a803b179400e8d8d03e209442108353080625b43a18249074a10a437b931f0df21c7436086bf160e2294b65801f011a0d7c699928d0dea57c41c288ed12d606447ab83ad2dc525ae1af84d11ee923b61af8cff12d6063c6d943538e861b442e78d2529e24a842d1886b0eee1bdc6cd86f9160e064491580811aea0274a698f2c83e336344b683a503e20d4a23ed22b12550d7e54890f686a700742f2896d1b1a09441d2849507fa0d7c4a6956f11da0d4c8a281fb11b24bea1a9c5e5003a09446c6896d074a12541af894d085223b421084c104921b441c2847d0d4e25ac7ba83530b9e37f45488df30b46077c43184e9236220fca6093f9103a0c9c9a28bd905ce30827bad2772a325744b008ad916362c8c05385b90e6e52e21a9d0f726560d4c95d96b709d125ae74c8cff2a320d4cac6435f92da008423e84771a4a53c42e786d10b4621ac4018f751b360084210896d074a178435395cf06be1bb465a918112d605627bac2371a86001c62b435f8b9e1b44a7885a310c646c4010896d074a07ec7ba86ed11b214b465a8ccf06be3fac9fd902886bf0daca6c959524c24fec1af83ad205d3dd67e794252b9d366eb03958e86a7077c1a981e313c136362da8d8d084a25b40f88be49b1b36342da8425211536362f2801d1d32539401786d10b9e55e4a6c837f0ffe219c2d14a9195220bbc1718a98932b27fc4f882e113dd0af6725821f1f7d061e74c957923d2539200ec5e504a23dd40c38995084209241d2896d0852007498d8d8d28a207c487b9011273e0cd441f8ad916362bf458f9215068e029c6a082bd227100761d290591a020074a7a951921ee5804ae884d315b2366c58d49958bca09441248f75030e265421485cf1bfa49dc6f98589084233cc8f9886323624924183944b2aa625e439b806b29325882679c51d0a2a393410f8fc0932b17941d28dc91ba610a421094f52311061e2f28f7504a2173c67994f1030e563c98d94512a860ff495081910dc629aa0c3c021070a5394a5f9607005e14742c491f310c621ac8d887772492505c9fe830700d6061c4ca944a9eeb179412885cf1f42178421295c117ca545c6fe929b114a07ec155826f1eea49dc6f9850b07fa39fc4049290a29b4c8c58d4fa18bca09442e78cf32a96179c2f084252b823e849e3946303224b84a5181fb18324534aa64cf39d3233caac2ca4309a62782679cd2519e5462680890f72a3256148c4939e9fef16242c38ff6ab9f1d0c7e7826908fa59027d0d6071f41402680481a28d731ae449954cf8e6e533c14bc7370ce50a26144829705163c5a144cf4d0512) (ReplayFast.packedGroup 6 0x2aa2b0cc4d111614e469c883fd097d585e88f916508be3e32b09d6831635584621495dd23f557de95195f68e471c8c24554d788520304680889d2b9a535ab03c29121d9580e17b88a50e1e4812ac1c5f72b06448428d911eab07145428b9122a9c332449b494d0a5db4bb47ad54d1ab062aa28e0d1c104ed05ce0b992370c754bb614c9122a4d7157ca7050f382aa489c0ac84ff21e5461693b94d097af3404ae88bd7230a303c5b38c1315520d149354d6584be0d2c9768d64a20311648764fb1a1ca38f41118fb0a027404c9f2802f220157fe02e854d084e108c1cf55fb8852109c2118403281a5b2aabad329048652f4aba4f959f2a380aafccecb1d12117c776489d9a022272884d109211557ae84595dda6d24b22aedcd011cc20c1c1aa5013acb2404c28e9100a0274f949099012abab08746808d3d1cc2575418383090a3a14541409046913b43ac85f8e3f113a4322730cdd31b0200b473055d99a7a0af428d95d49cc308746e98e611a79575669e8dd324260872ae7d3471cc557369b49472ab7b4b2419889a08fe7157c3f955bb983e2dbc5ed881f184d44269b4910884ef09dc2885473a59251ca83cd07915d9569e86f8e3b04463eba9e3d3c719e555eeabd8ab2aa031744a804a258c9a2892ad2d2ab15d55656861903305223cf2ac6ca292b1a28327bbca3d098a290a3e6cf770f99563610089fe9fab078cac64d659aca117c6584dc79cd23f54111915899ff00bc6e34cad83ce33fa5becb7d19593e6e77982911f35563e14782991de13a466e782231d210dceafa837304e943c61b5836d21e11146228907ca6f301dc4a750fb892618f263ec70f21f5084e10988e88d9f0c7492d8c7c8a8f085c2a386cf26f10c660af8318a99b48e4a1c50379e8e40dc8744e0b84d2153c3644dfb9c1637ea62dc1bf039a316c0a9541187b605524b9d33712e501e603c94cc86a70d3c1a952eb85ea5042670c73b25d51c0e2f28ce0896b023c25a422b8e0608aa9cec73b27394c4e1a89312a5bf004496f492f86da24ba160c2e10581413e9c6904e92e71b2c4b940178e82005aac5c5ab0b5a1e6a950c4c7167d3126950850324cd19e66248ad1098a2b22139c2730cc20b5c4728678aaf332d413a82211f89554ea9d8191031e39eaaa6d5f5044a09d2aa5c24b0345312626984c71891550e0ed96faaa773cac838818d1d510c6e074831a8c8745b4843431b8c860c6c13d55359d1e0b52225c489089522be2e580bd115d5436247923aaa0701ec03b8022a9e3250c1ec96be8e471c3c39154bf83c6284272fc1e32a6937066e08e5e8fdf38c471084531c4d0a2614487eea927354c0d75453816a095a879d0f302ad510e17782e7144150964778156a83300e448d53d981da09ea51ad5bd2b4e28d419389ea953b2a740d7521ba4364b0c1215145a2fe1bec8a252a1a8ae05c494845bb8b762902914d2a10609471e1a694430609431e86390ba958f11748e34ac194ee2a5c563881f158111ee23d84792a19385e0f195be96fb0d2c13d4b7b874e385a5afd51d24512d5e86190cb0752390a2f5cb5716be2df42f58b7aa78f09ec3058322a777015c05f53a7ab9a008a978c70525e14dae0c681911e9140d681a90e31f0a0a348304c0d981a2b441968aa4a6a32d142698a6899ff33fc9b85035a6a20a641489034a6a33c841478f44a60f110c4c25037852240da7e0c7370ced3b6e8c0891b1db6044a7dfc98b1f8108b6184822c97bf3efc60c4bd597aa2f7c1938a9aa6070a149ed52e182f6137a958cd790c7d2e565ca8b9d064e2a02932d26521793efe7df8aa8864b0c9452d52a18cc21d2a948d26728ae142425e524188b611648e151e986aa182451351c788b23cf28c4cf4d08b6430a8becaa92b062e728a5c60906a90b2e20c83de85930b2416588af85b222bc0eb4e07a7b2381cac58abe9c0f0cdc1958c028a17142c70393bb060e0cbc2854b81982a310c19a8aba94eb16bc2d8962114ea0cd45c05149870a527a54ed56d26a12266622833715790d561aa8a9d119622628a2d4eb042a151c02a841c86ab232c1aa8a9ca287085492a92c4a27316a4a435135863a0714add51198b622152887c7370e621cec625493b816e24ea54fc325153d05ce951925302e63672885c1e32df5441e07689bea1f71c442a7474b8e960c1287bd5f11ca5424e2d885af15b941ee5d78b4914264dd45d94feb82a2066e0cd819903ad3f26a8e8c67239d3f0693984a91f923aaa54cca9917de0cbc5e94fbf8e662fc265fd10f220a412c070900c87270e4c20c8411197d0c6e30593ae85b3075c18d9306824b049416c4fa18d825b627bac18b1dc93c56a5e82569d8b2eac12b4eab9316499a705d63f1c15396637a91429c17442c22791209c0f4c0c60c4dfba2c24464229914a861f0c3c8744dc1abfe391c2278e509b67240412b46f59b66116437a4db3a292445a6d8c4c3099e2f0a6d5d6a9239e0c12304d45101ea4b5c18e860929f936a66d58f469b3715842eb4d938ac247fa6c6c1710971352613b831d11ca58da2eac5610ba92d96a0c8b649a8f1b0c4e5427da9d6085c76985470a9607140e3827d091533fe0d1816d11cd33ce8be827f023a0542633cc6701e933861eb94f698cf51448d24b9183c64d725b2c2171da60f2449e4a1781e6585a4baca5914c6)) (q (ReplayFast.packedGroup 6 0x1d34034943902e207b49678c07048e151c809842708520b6c17e806929ae1254a1c816d27ba07b40fc826525be09d2392c06908020692332c24f00d2069426e8427092a50e40f693bd27ba10a4182874d048e01a4211816f02e207b42148e232a3a57fc25993c12a9e1c92320c93502a1073e08e932080eb0b44332933c80d303440f68075039e01a40ab94ad224901d6068807488df1a8cab8864080eb249c237806900ea07b44948155021e055c90592e3245623cc4778c8d07fa26e472c492988de01a497181ed28320552237c46f124f109c6d248f1ab2e498c423489d922a0e82365c60d01fe50f223dd51d27a60e8a237c0d1084e1b2c214965d05fa0c0403481ed03f20acc15282b108de20b40a8801f24b623bc9aa847b2862261223dc6f908f51b2e0f686cb019e5062423cb950fdf53441988a9e8d9701a40f6815102424ce41278305105a109c21486cb12ee1a4c6cb89848d9701a40f68151023e20b42138429247204741278121048e3b4c18293c708460e7418e82db01821b2c34782291af2004c0129667160e1b4437b95d509820ff473887ef113a3ed47fb88a923e11fbea51917c8d974f2468d835526a911be158894e80d3109c034437da54229a213ed2970cf502ce15d8afa80d3033c068827d03da01a4059834d149a4b54129c0390556246a08ad31b1a0102ce03484911b4a091c12780d10846033c13e8429022a04cc01c922b11e215444bb940d2d464954913852524ce14440598107055624b489a8c8d08de094c1be850b2c5e130436594a305c62f845498bcd108e22fa365d4e1181d094e127824701a210a4060825312521b44b1784c107fa1b2c3f795bb124e5a0c5b494708fdf22fc171884510ea1fbc67091c90bd51fbe56092bb17a1094e5ab82531ace087c71c84531c651b2e7bd8fdb0fdd11be365846f2c5e588caf996010e7613045888975064e584a478c115245600e407c806909223694123824f01a2108c067827d03da10a49c68d171a66246c68d815b05564b5c36588f10a16586c7e18e130e5e135445848f1884610a44948d012bfe0e6c284926711e124a65ad8c0b117e158c53a95e491e349dcb2246cba63611be237908c86fb586c7e195d12d06303a08ac06909223694123824f01a2108c067827d03da10a406092a524f21b2c08a811f296e3b4c49481f911e223bc64683fd2c5e0df4348869721090df65eb8cd506fa3586565896a99ab4c6c99d83071cc124a6123827d24f207b43658ed30846124495294b7023a093c2148cd51ac215444bb86910d2e03c418e892906aa55a437c892b0e761304273884510ea25942d791ff0bd535866b08dc924ee3594acb9253172a0ba4a684d65885203046c095db005a1b443a096551af257526b0d0792c3e0b7266ac27d24f207b43658ed309224a94a5b811d08520304884837d12ee1a44ad54929851224a21bec02129ca3a64a6994d906fe20143bc941701363c040c58fe880d3369421180cf04fa07b424a806929ea2f2c63793c102f6285c255840280d3093c068827d03da577c07c84290b02369421180cf0182358415a82ab21362f941af84d103be13a4420884b241e1fdc6b2922900d20df4b3a8d3d057a227436f95d886fb37246fe8df32c4e162466a92b3242501a61be80691c9948a65f294730aca158c1718bea9acb57bc6b292bb26464cac9519010a13710a42c080c1213657348418eb3216242bc8398ff1005e17dc9e7509b892a160484580212bba11dcb1b4d65a592584a6b0c581230225346b095cd0072350c48d4d61892a160484580212bba11dc1cf9083135a426a494d5d1125111beb00963f2ba21cec237427d9b4a0534067824704fa0c0c180869505f61a6434d84910272051416d81ed0182108c88492cd23f635840eb871d046e1bccaed8d649ac307b42148d6106e547ee1ce92cb0735423e008963484fb09f4809c247049e0acc1148d9f0a5226b4008850d0c0608649144fd9810e5a12306c9a114be2af42b08aba84fb3694127827d085216040a282db019e270411b94d727d111eea2a938884fb36940a282db049e09f4152860d0852160423d8275287a5734ade908a88f716048fd95cd211658fcb1492c884fb071c0a681ed048e093c24a84231b4a072409c814505b610a47ec82f303f2423c809874d25c211dc23d954f0e4a05e413e80b2a5c310a42c0827528aa4b8451350138852160406086d10df213041fe94d704ea11dcb2a95f92c2e589c80994a329c32aa4b418c14a9af5734af5508f885216048fd95cd2c22422a7ecc4290b020b6c06083052a3a53ac9e094d70c120d54a7086d12ca935860e481c71fb11fbe8478d611ef6146c2d2886b0eee1fbc0139213287e3fb2b2cc295050e412ab2acd811ba600b4aec4bcb9796479ab23cd791b3d3f663908fd8a173116c85c5645a0da41dc2299068ac8701740115641a8a25b0426f563f96424ae453355f7abee1be2b1ec5272d1958e684083791e6958de84d9082a10b053c3658a27023a3f627e1d5d11829384eae88c18841b4124891911f1f8608348424df79bee390c70f820d1c2558b67d590c32066083483456278bee145428d9120a13742c4229909aac4b53ec6ca84949fb3365caa78f6c92d725ac736821f1fb126b627f89acac3f36041498d00a7231b349c8561baba2) (q (ReplayFast.packedGroup 6 0x67c05d80b711ce56b205fc19f092602fc0b781e7228a4b5463782791276042c967419f892605bc1a581e700d210ac3a395ad02860514082810d021634cc6c3801d11be223c0cf4d87880249420cfcd87258d02fe0b7834b03ce01a41fd83fd1ece067c0a18105021634cc05a893b011a02fc215805500393f9e1f593409fa702c47ad42c98e520b227e3c17908913ed62c491f923e51986a0086609f3f17947bdc52513553a9e004803f045e08cc10c42cf8e2e1c3c49e82ce9d1f27bc57a94a515a5398621784c303624af270ec6330f8a348a666c73700d64d224dbd23f2d8a26da0e6c1bf039a054a63ace8f268e0b5a5d3c543043200442929221295e4a3a278c3bf2ce900de1e7803685eb0eac666426785ea099a1e0cea720762e9c70e84f101820f049809065006a48c498a90672096144c0178f7b1f691e861bf8de90ffd13c61e08ba71c3a4c0483280351cc240c43d0822124623e7c825967d00a208cc8f18fe7074a13c23d0c3c1174e38749809065006a48c498a904b0a2600bc7e391e30f42014c3fe8c7520a53f1e1e09231209600bc5d38e1d20ce4c54289903b074a3ed67e9837e8f431d543d083c12462412c9809065006a398481891e300a2014c7cf9053074e263ca94924c974f3f9c013903b20ce3f1c825851d1bd21ffc003837f20ca14942f28ff687832e9c1e0904b079641825d3d00907830f048298ea71f6a387401390670a3a0ea444087ff1fd640ea551c52529190f067da8e1d1cc240c45518f9f07822e9c832897f201336948254ba783f60f042a0919a87833ed470e8e6120622a8c7cf83b70782412c4bf906495473ed470e8ea720ce398402e917f0a9a479c1d1840526520e945d383b720ae412c8ee8aa29fef0e941d4857d0a82414a7e9cfeb0ffd3ed673082b702864182794c4251b4939867308e1d1f6a3ca47e990652462412c1d49053078a41827e9cf291f6a398470e83ad1fa53ca67da8fd320ce3ca4b2690650a2a398470e802b11021ffc81d8ea71fd737a47f34f299e5240ea7e9d23120953ca679490671d4e062c7e9904b0a3a126c0428fe69fa748c47dacfb520963f1ea3d90609f870e946d24fb585623ca481d8ea70316419c7308e1d20c23ed41d683a920ca0f148294fb58a3a3ca424d808708b6415c1fe9062878b14942a083c528913dee1d283a70fb2414a730c14d20c1388e10a82f32cf937a6042918f0ee637a242ec08510b2217c42e91b10eee37a643393f9013a0cbc90b4dc98b12161c80a4d799cd6445c1d6915a9acf359c19b833515d5359e52b833314b935969fd83090f621f9419d4cff86fe220467f4d47806200bc74641a784d2128490481a69a8753ccab98f3a99fb10441ef4cd58d7e1662652d36916152f8600e825697af079c4dc49618e1e25825e6c1c92761120e2419306871f201c1c74bc987b225ba5cac9ad0a5233f25bfc52313552da637c86f7135a14a446c4b5f927634ca378cd170de12d6e043849a85531a541544b57a7fa2e6490b48f991f24f22588c5af0b622dfa578d25f1cb10b2616480f09583034454fc0350fb129d60b092a694971584b2749758c3a593a488c73b25fe4bca441c73b2a291f164888d1a8efb1624118459f9d9e1b7c75b449b805e527212ac51b0f8a1d743e1886709fa220c2cf85530c5106de4f781e315ce01843be8ad3014e06dc065849b15d6461c57888452a4654240d7825515e91df612489ef03c62b9c0308af50e765424a4c884315de20c43be86fb07d62bcc1228c9d129a1aec1268af08efb45fca5e449b82360d140f180cb0efa1dec8c388310ec62114178815b09d2544421684c109362be48e58af2929f15041e0948e925b1874aa4951081df497c93380ef02a524a62f289ba924f13740d2407f802a006c03f4925809a02fa03cc0791f8e44aa167c2cf042d1d362278a4a8e4b37046f48dfa8ca7194c57e4699a9462c82332c56318951816a758b5e8a77390c86183ad21d911fe2d895588847108c9e1942088473d1475c818d21b907a638494ec819f1d04aa38d471a3502c60c58ecc80f314cc29d8fd280db11fc2a486050cd101a6034922b016101a603c80b100d2050c647406980d202c4085810d244201a4058810d00f2097c1a6834927ee4fd44a68c571a86088c03c825f18ae010c034817f0182320c013806d0ed61dcc04d40b180f20724a1c806880f303440f48069016201e406781eda44e0552067c1e9016207b406780690846075c0a88feb02e252a4afd40b1819e10a40f484270b0201a434d894302160414a5481331a6602c40b895fa8c8325ec5e4442380d204c449a41e981a2249c0f442dd85ba422a0f4c423245607a2211c42300d207a4085810d03da033c320917324161a8c127894d2cbe3294933464180d2042c08281ed026202c40eb8171244a140c9398e58884701a40f4810b021a109c08281450846033c3208133138a249424880b10852093c4a694d7210642c422c90a88c8301a40f4810b020a04cc0588423021a109c24a80cf138a47ec034810b03da4024034810d048e333c96a92cc816302c40cd41e980d207b432086650922109c03481ed03d2091c1278943034a50e49ee82db05f61a6434a81711372108c26e84012212151c1b9466580d207b4320842703da577c03484290cca0bf40d2872509ba) (ReplayFast.packedGroup 6 0x4e721c4c51507111d964e48f6c832714740c9473d80323232305c349238d0b6630582d88e5b1ab4262849e8e17136437246ffa9ea4e52359c3450e5a1934385464383ce552a30cc03b2319181e3e88aec8bf3112484b45939a02423224ecd67164a2be41988a6a890f554ca9d8eb103163cd21c5c487090a15241cf42ffada6469a105c2ff04ad032639b873f182d025e7c2838b041637c40648f5d1f22147404b8f13093a3bf42c98f8f0a4a15f474685411ed60ea42fc8f4c8b27010c28e83ad09e3088ca0a449d841637c40648f5d012e0e2c7bd8f8f000e1fec8db81ff093a3dac2c984f0893b03247ae8f910a3a0ea444087ff10ce1fec40391b10b120dac299943527da318c3278e8d093a530492485d318f2485a1c5c20b1be203247ae8f910a3a0dac1d283d7077e22047c78f6b0ff61ffc29980452362201c433838d0716181c1118e8d1e26202463194c10ba6193c8de86ab242d181e7c880c91eba17ee28e94148beb318c04486ab10f517c6022941480130eb428c80088b271014208940b1ee5032606482f5879a3692064c0c9041637c2064cf911f1e3a34064806105ea3dac8ca815485eb3d341d58f85079610047c581a50df236d2064c02705b648c406491c31e264fec3d9877707f63dcc2008c511f15002690f8009225d025e7898f91041637c404b8f5d0b9e20241d685f4812f3c4c7468f910bca3e3c28a8593041637c42e780271e9a0fec7b9809710ba3a1417a8f6a8b2717d47c8820b1be2173c11282230a2a3cec77e8e851d1a3c4c7b583ab0b263d742f8919d27f117d62f28f8e8be303241848f4c8b8701448f1420b84163e3c7c885151e9a3c4c74685f50be2170c2fccd470f4117d61ec8f848be300d48f180531ed6082c7c783a70b8736947ae45939e2612766a38f968417082c1ea8f5c8417179406893b71f0a082cad7426187b62b02105c3db0bca4edc4bb80d100fe0dec248925f072a10ac37d811787fa289a071c3fd0df5025e77e82230a6a161c043809727421e943d187770ec2219c200809d2d0a164c2d240979f863bf42e1809708023e2a04bc0871f863bf411180430a6a334404b80e310da47143718f4c81c7021cb42849d0b0e1264a1b836f03e61d943bc800f0416027408b80af099a1e6444b826101c5170e1118043281e206a2c9c4cd1f1515b6022940927d915ae35684c5230513ce99494bd2c6655d2235c8d10e45113e8078e0d0752401a21ec5c3083910ee0fb941e85a74b0c169443189fe08621abc3570c8642b21abc3572132114c8404357a2da113c83e430d8c0e0c72131c5c519a909764b08354845f4d1c99e41a78e1e1c5c38f81a6835701a412b4163a15641dc83886dd20e903269189479054a0f02037c25d075601142798593011614cc1a186b304c6058c1ab80c9035608bc3d987b10f5a20343b687e50eaa4fb408c864f109e215436d866f0ace1cf419e80fd01c601bc0ed8798835706ac2b6843083571f5c3b3880723264fb49c594070861032612e8357106a032440381aa819320d412e83570b26022c064822f0f6620340d5d3ed0232193c23940c98ee21d9c3f5878104ba0d5c1d58045061a06ac08c806f27da03244058c51102e19f4678430d90b21fec3f187671056058c13186b306860eac02284f30a6606e4186875900de088c29c81e10f820cf430a85fb0dfe191c2b394f911021b8c230435782c61acc1a183ab008a13cc045853309f6037421e85f10ece1f8c42c93ed101e1ed443b856d086206e418691bd06ae0cf4396872f0acd10c63df8d40861b0d0c2fa425d87560114279808b0a6607d41b6875f001e1d3c3d9885f101e1d9c91a887727da0d0c359864f0ad61dec3e5856d237a35043e0825d06120c342b3866f086217ea186c36d011607d4022875f0f6648d4184830d10ee35043df87bb001e203c9f6864f0d6646f43a7876710361f9c1d585930e5e1cf421d84310c32214221dc7eb0d660d0c022833d087611ac2fac1b903b601ba21dc83907d109761b6808b03ea01143af87b310ee13cc6a087b90fba1efc3f5800f101e4fb432792350d6646f440d885f075614cc2fc85670ba609740af85f51ecd09761b6808b03ea01143af885f09e6501411287b3246a09741b681f5011601143a7800f101e4fb42338787103617a42c98103087643649338f4a88774fb421d83e88bf30db404581f5008a1d7c3d988771a821efc3f587bb001e203c9f6864f246a1acc8de874f0ece0eac337806f06da022c0fa80450ebe20c432787b3246a1acc3a78771001e206c62e85f908e606ac06493fd1ecf20e46784c5d8c9e1acc218885084bb097430c829c8adb088c62e456b875614cc90a88531a82088c2b687350ad5361e359826326f9274e26c81a48c0f0d2c0dd81c702de50621b4c0692d290c860f384932512067e0f39439277a540c91c40b7ab5a0da405b819f0262042c082816f138a02d430392d306421b1cb5e93c88d0f47d404393fe8c0f0bec1818141021a079c0348cf322f2181c34e874704ad0da60cf8131138a042c08280b506060d2c034868704ae0da4444419f821a067c13cc16f06360c720cfc10b020a02dc0b781e71b2a45cc63780b5266e48fc9d740bf9b4a007205dd10d2246115c7ad40b7833e02fca5e819f084205bc1a58069016e34cc4e98256816f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340008dbb1bde0acc7c682a5050a025c28b8f5b004e0dfc04b85171eb63c440428f4b1e4e0c2466587fb100a1ff48d887c301321dbc3aa822d2d6213d42c8858d0466002c06d80df008e095c2e7856729b619bc336949a808f3d2c7938f1106121fec8d892351ee220143f48351067206441fe8f888007000c15880010566025c1528f270bde00347c685171e2200d40238f690a663d2c184889b07f63dc2001c14d00020acc1588002801b0c04a5d800105620acc38183cd00073e0c7ad400185660ac404b82850a36003436f8001000601bc1bd80af005e116413585a310d621a4401886f06fe18a41d2866b061614942bf8d050a7e1504166814d07fa35f2185c2b30562025c037800d0dbe09ac2d1886b10061164000830b029a0ff4a5880071bd50c2e15982b1012e01bc22c830b000109ae15982b1012e01bc22c800104d60c2e1fe8f7e84d70c2c135806f05660ac404b800d0dbe1164000814d077e0ff420896750df252c46f58efb075a088c598430b84d601bc15982b1012e0a1400686df000602bc017837b0a3605346c088a906fe162440288010ede21bc3148f071e1e37742b0875884d7173c15982b1012e01bc142800d0dbe000c057802f08b20dec000851b0a4a09ac1bf880110de18a4335897b0af614fc2a089bb059b025c7dd8f7f094e120a135c3a52cb902be037800105660ac404b83fd08b23a1a037c2b100de0a141598097001a0a9473c82bf1ced01be00083fb056202bc7ac82a51e3201bc00180010566025c00686df0a3605346f2826b1e9e0db42998f0503ee162492b93fa84d70ff420883bf2cea069437c8f571dea088c53540af8e0601be03782b105663d541fe800080df0fec000400385660ac404b82a50bde000400183fb1e31000e27b82b30562025c28d800d0dbe0a942f78e790b4a21ac40185ed1e3e17a4000802f08b20dfc7918f2100de506a000c2b30562025c00686df0a360a94001800109ee17a42f785ed0b4a39e478e8f191e3e218c4358087005e46dc40183e906fe125c2218f2100df11dc0a68f1b0752377a000c0032b6e0ac400682b3012e0a941428001015e3c72000c001056200341598097054a0a140a68f21057e3c2a000c2b100060acc04b851b001a1b7c2c385a510d6200c15280011e32377c0038f210e063c92000c2850a361b7c2c385a510d221bc314866b10d6200c1b781f7057e225c29686df0a363c140008cff04d60e945c7400385660ac404b800d0dbe146c142800300de0afc16685871bba39dc01385a510d61ddc62884011e190b3614282b30562025c0068003015f0afc784406f85660ac404b80030bde07dc01e800d0a360a94142804707aa01bc7408f6f1e123d7c2c493fb06da14cc92b406f8bde07dc36f851b06de161c15f889704d614cc783400385620a940068e791e3a0acc04b851b0dbe161c2d2886b0eee000c43191b127ca0dbc14282db1dfe1ce4a6082330b7202bc13582cd1de21e8ca758ddf1e36009c299806f18c50b36006830705620a9473c82b3012e146c36f85a510c646c4a60886d0fd20a1420081a50df23c8c0c8833d14d60d4410082f317a9000e1ea8ddf004e31442008f2280033bfc7848f0506d617bc0fb86df0a36161c6b48255112e218c434852f0a6246dc437862908a619bc2ac85530aae0e240008003237e0fa4b5883450616215c33e42bf8dbe146c2c4921710c602668d887c3013109ae7928f6f1e1e082e18487388313116404b40998bde4862006c2b1001a05347a24071879e3692023c053077a478a006c2b11cfa0acc04b82a51e2e17bc0fb851b1e0616240068f3d008e030404c85892362530411981891e9201c477985350f360dbc1fd8f4083130f342f2820b2975011e158800d1e7a39f478180850b12378c01382b3012e0a9478b85ef03ee146c0238f4904d646c4a608233057e3bcc0c48f3f077636920c4c36d03110afe8d8852b056232c41528f170a860b34753837124aa2e9ca7582cf266652bc7a18fad0bc6177c444801b07a2262c364844a84d7162404cc8630ea20262023cfc3004e17bc0fb851b008e3bcc0388771282d01c68d894c1046653ac79f836d0a66318a023c589004e010c29a822300e21d9c3cd836d12160edc79f400d856239f47818de30566025c1528f1708b200341898311010a146c657826b008e44ba135c3ad04d5011e06280c3010a146c1b58589004e17bc0fb88811152126c0c987fb0db20654ac591b10f1e530490a876310a64d6c29c8047057d09ae7a487031e8902662008f46801b0ac473e8de30566025c1528f170bde32bc28d828506f61164006800719fe3d249aa83a9078a3cfa006c7fb100a1f0c3bc826b001a036c04c80df26c2030c06288a08fc709d4b4496b48fbb37bc73a845f1c9d1f46849934a8f97340415e87c1853236023ddcbe3037a2ffa3dcc5b104751b5e39a86d685430a8c15082db27051ec694594948373236437b4181810a14741b58589030a060401388a903262204897872f0ff6030c8d894c10b62176c43c81b901aa01046494209a33208221f3c29901ae17bc1f3443b854a4692153c2a71ae10dc61b8843a8f5b14748fa47a58a325622265c4cb14e912060f7960285b31c7416c403781a200da02ac05509011e8e0288e228f330dbc878478183ca01a472f476d83c6) (ReplayFast.packedGroup 6 0x4135833900520a940c58ecb1d4a0614775406f81320e24158806f01560f2c2008422815700a40c786df0002062c28b82a505620a1473f8ea303ee17bc1fe8ec306de161c1de82550a6a14cc57b8e9310b63b02037c099031e01bc00080ab061642f475b8029054a40cc2f7800101ae07dc0378e330a2e0e241fe90b706de161c04393871f5615643cb853321760efc85a418f8002063c5cd8001031e0ac42008fd2813300a41c4800105660ac404c80ab084e109420f83cb07f6100437c81a522aa1b7c5628acf13d602a40c8808b2275061628d86df07fe3b541058e9c81570e2415982b109e90266014838904d601bc00082a505660a14ac1830b013240cc86090bf217a07dc06b85ef21760ff41df90b71a3e42d42c380aa81330004037830b056609acac1802907120a9414280991d463b2c76483fd1d9a3b1c2f780d703ee3b0c1df836f0b0e3b04055c533295613f204cc00100de0c2c1c482a505660ac414280990fba446c82481f701ae0ff4881836f010e44541df90f9008a334a04cc0010052022c159826b2b0601bc18586df16ae0a9429883fd2001022e2c380870f8e2e646ba402980de000415282b3013200a48618ecf03160eda014c00108b600041f38029054a0acc1e0808b1dd2458c1e884f721d1022e14282b3000209ac15283c103ee035c1f380992b060e241d296b3100a1fec8db91b106d600a40458d6321de3afc1fe90d1010e50dc3a79685090602ac020804502c206143c28825268a53047fe408b850a0acc000826b054a0f0406b83e70132560c1c483a52d661fec8d883fd08963bbc76b808b1d3d112e1d296b3100a00a40c5848281330acc04c83890796457204cc0010566112c2978401013114be159844b00023afc0c6840121d1112e15983890562112c27ac3cb08024dfa225c44b00020f9c01482a505660f04200852e88970acc1c4800107ce0a941e080d704d60a14371802907960fec8ad913f0a2a112c8e243e785660e241d2826b00de00047218e7507ce39441e58e6a87cf39cc28a96b3100a1de422d8e6f07fa376c1f38e5b010e4d82253cda5217d022e184808b0ef9101e1d682232d59063e203818f03163b9a203cebd031a439a1dec1f7112d0e26135806f00020a941598da52b060e241de830b080e129c2ab818b217a40cc86090c3217e0ff40fb80d70bde42dc1b780870b0e4e1c7d5855910361e5ca1b8533080a13d22acc0d703ee1f240078af7008a0ae48bf90b48aaf36941c483bd1d9200046d283bd056609acac182a5050a0ff47678ecd1d963a8c761859f03ee17bc1b7858704aa2bdc15c88970a6a14cc74985591d81129e719818b1ba1101e15982a5000201bc1358da507120ef41db958305620a1425390c12236447c727904907fa035c7669103010e120c4078861110e44542ab86d50db6101a2acd1452ce9101e14282db01761874203847706021252203c36f03ee393c87c8d3b008a5014299838d1092101c3ad82232a261d749114557a22a17bc22b8629221a19ac24a846708ee4fb487c44a7854a36941c483bd094e14c682290bd1d92349c80344a785660a94000806f04d636941de83b72b060a141fe84a7216e40cc85f8eb706de161c0fb80d70bde120c40d8797286e14d429984051f5613d6b3a90b4894f0ff415982a5000201bc6d283bd076e129c751903f010e161c694809c894f0acc152800100de36941de83b7050a0ff406b91ab0f8e112e241886c876f0f0486191231ca200a41db8ece877b0a14159800100de09ac1c483bd054a0f0406b8da5089613d401884a721d214be77484f79a4e408a253c28505660004037826b07120ef415283c101ae369422584f500620ff427b8eed094e376a27bc001054a0acc1e080d703ee00c41b5826b2b0601bc15884f71cb6021c9b0849b2bea1dc46bc82bd236e1d3c23b9437007e10141ce44f780020a9415983c101ae00c4135958300de0ac416d84f721a2349c80a44f780620a140438483100a206c4408455000e50dcb428d79057a454420284970fc611dca4b44f58062459473a84a7800e2014241c78d0205112e22590ef03163bba225c3c101ae07dc018836b2b060f441fe83e70a763afc72190d12d66021c3fd8805001e46dc0218045286e3edc86584052ce90f9e0c58ed71dda376c00387fb0ffe46c44338cd71d3d0f4604c90e8877b117c0004389856636940378001054a0e2422d830b08ba0f048618ecf22460ede693900c87130acc6d2800105620b6c0c783892482430a1c4c45d00010dc687291610dbe457a19dc30920490ce619c818f031a3aea19ccf7521c90c2e016830a86272b141948aa081b7036c75c43119c7639ac36f8e68861700a40188dd0859b49d4942426b8bca0c0403782b105fa01a4292928f0b8e26ec99c822d8486095a0f5c1eb0339064639d93a281b73b8c36f8ee080df0ac4000814d00e2036c15982a507fa01ba06fc0690fb249644b740db85620acc000814d00e202be7aa8d8508b6455a04cc18f03163ba2037d35500de00c422f8f832dde4dbcb0783c080df410c88b90ff07ce4012023c3a50fb2431a005d31b00d628d2001c233042d00061588003000237bc74580271e960a9479382b3012e0a140058f110612011c2008f88808f1b840c894c30eea0cea005c00105623a2c03482b10006)) (q (ReplayFast.packedGroup 6 0x1cec92f8a270982139c4218845102221d497e8ce11472281c1ddc3eb0df50ede00485750ade481a196cb31165a0edc03489f703c60cb458684cf077648b2196c3bd00d227dc0f183b71662443ca888b2f108221fc41f921523de1abc4fb81e3165a0f141e8923d255e0cb42e88aed27be192c3268b2915fe35340ff82450a722b6a1e8c4c1098a1b9459543c58d5e2cb43368109048a2b6a1dec06913ee0edc5978b2d1662443c30691db273e20fc420887f07762c341a186af065e1ba4373866d2a010eee4858909048a1db456d43b984b2184407c8190876f2c645978b3126b218341db858b16190ede0f383b71ce244b4a8b43b7899e2cc21c6c4d303be4e7c90881968313116c0c443898012553c4c5438380262c1a1a7c013235d0d36019881886970024457897286930434b5f42b38dbe0af2158c5c527e1084e2a5821285530a941e082991e32377c1d68f24854b0a34147809685070024082810b03322d7a135d47325922c620f4ca0b0abe07a2132c2590c220642130c62f0c6e144212fc00903ce11c212ac3830d4508ee004806902922f2211bc17d046b0fac20e420983ce0992101c6011b3d074e00483b88323000415b404b80024c52006c04b001a3cf41e58f44809700346d28f3c801b00346f18069009659ec1ec8f4482331474a148876809700346f18f4b0a3a3bcc02582611cfa3cfc017811903a60dfa08cc00d1bc6012c292803500d20e9403f8ca11e8a2eac49485e52b5d012e0068de3006a01a47a4804b074a0e9c0c8404b9e9239f4034800d1bc600d4b288f3f1e961474017837f0ffe219c40287790ff6201c7798535195e012c1c68f03236200bc29a851d06d616248f994c10dd6505c6318c93242e17442e9823503b6193c08c85f483a71fec4038db7080a01a41ed85e50855070628e837e801b0dec030800d074a0ea41d68f3f1e8a3d241e28f9f003a0702006cf4b0a3a39f444087ff10ce20143bc87fb236e201c0158caf001a3d042c38087286e50fc3d68d6907d2126c05485af018a1cbc26681610d5a06543c78793103a20dc3b1885310ea527c972846d27da176a006cf4b0a3a39f444087ff10ce20143bc87fb100e46c401583e1001a3bcc78194c123e6505c90b8233014e16c4411872f29d608ec79f9215286a327a006cf4b0a3a39f444087ff10ce1fec40391b106d632bc0f981d31e92082410f8f2b001a488478180110b1253048f993f9242e253c10185b10d5e1cbc79f879b2376193c40a4209808617ec7a541d380863d2c28e84f08393148c2a083bb0af907061d283ad07523d245518f3e83231f6479f4109868e4462004c1091b4a00220c7c0930e9d06161b780871b4d04261a7834900d203062128256816719347e0400b84125302004c185046e0dac12f81f3001604240048d5b1b7a31ac28e802b008634c464a8d0f1a5602146938de902fe062c3ab8cc701a600e415a8112801304240058237069a0d242948d31001200049128cea8013064412f80b318ae074c06080088167097c4bf8c5318b202cc62a41098016061411b922b1a62338c08440b3861202ca084c1091a1e32546ad8dbd198e34ac017960e821307040e4819d006a14640c8802f031e09540848d5e84ab097c1a5834904aa329c6968d15031608845ab86d12635095618480b31a8a583c65540b384be0d2c1a682210165064612f834b069a321463f8c7b19060aec184822115f5063e12f834d19f633d46518cf70576062c1108a588017002c65e87150e3a1bcc12f834b069a0d3c6428c7f192e326c63d86df061225b2005c185046e17dc38a871d0de6097c1a5834d0692002c0c78dbd1abe06449c68d450442253498d810d17990646000814d0c15063e01a818f1a1e2e246df8d5b0f8e218c22f91b1198e4fec69a8d2a831f00bc1a78349021233ec68986df01a2095c2e785a310d6200c1bf83a5074e1f64681410981a2162412f8535005e0dac0f9834b069a0d3c1a482570b9e16847da819310c617a41d283a7236201fc3ec8190801708dc01781850bee1c5438e86f306d6097c0f98109031e002c6358c5318e2567429a858908be22a444b8c4f191e31842f485ed19be3192005c02f06960d240e98d0f171236fc6ad86df16ae22a40bf800a83a700bc12f81ff0e4e074c1a484070b9e08b20c7c5f70e2a1c74379825f06960d246de8c6d1abe34441d68223010a4c6c0bf849a821300bc2fb825f0182063c12a8dbd1b8604241d68c4d0b621164a434255805e097c0048d0f1b7e4f3c6ad400984460022118c069045906461418d5127f634820c7c02f18a631b4ace851d242506161a7834900d24fca0b9c6ed0dde24f2058c8db0d4902ae23b94328133296c53288a714c501be0009230805301bc01495ad000201bc0558099209102ae05590c120160c24014817f00de3d6c06b8ecd010a00b4081878723621f0cb5c8230805301bc7ad900b2182000401480ab02e6412418480b114f905ce014806f000202668d280bb00020262055c06f1eb64304000828d25da412404cc229002a51da014c06f00020264891952727d608a491b801500520bec31d925325460aa491c402982e6367434a8028813301bc3088609017501be0a29114805348e418e400180de000422f802880df00a4000845d04d6000404c806f067202ac20090be8157) (q (ReplayFast.packedGroup 6 0x1a400384e509324562272c60d065a077c2728c45148e13e4269935e89cb158427244f9948e31049ae8b76893301a424c8a47188234e45bb449980d2139424c89f71492278c173832f1446459c51744e598862cb455d832f05ce1eea24ccd392c9e1b7c5bc44519a1258c418d85b51a1258c4034849900d2114224cce07142625144a38bb315022ebc9cf876d048a2d22228c4510c3e0cdc4f1860d2c9e2aea228cb3105da001a18dc899035d0a1e6849631021a54bc31e828721c50a56091880b09110a1e0f792050e1e042c14a810d063634242da81ef240a1c3c0858295021a58c431e952f00d245ac1e08607048a41ec1438006862f2bb458c8aff062e2c321f3c2ab244d0cee0758601101905ce0b990d4852b477c2e188a482ef01dc03d817683931c3c38b871f275e11b20c6c33b21d9034e14a8293012d001e0c680071c52034c1ed80d081a742940038e290e4e3abc0e4907f2b0e034a0c6c0071c5201c42f2818d1d5d072600380711c51034e28e802f01a5063683f802f214614640038e290e4e4294ac380d39fde1e84837402b80fe26d2003d0a51d5e009c00390a300c206340698fef20de20d483f400780c2154485280071d5e009c7f7906f039248c491582ad0dc6583c8164007a0fe429428a802b000e1ffc7578fef1bd241ba0e4ce29214e428c7578517004e10041fd90a12122429436e91c510d61ddc628906e81a7063471484f90bca07248448045079a0fec5bf858112ee15f4757840121223e9429f8027214242942c381f301a6429c4aa86a10dba594c3a49369183106367e183e681a7021c1b7963d0dc6063404e8771236e1d3c1f4849901a6125c2fc43e7874a38a483f83a907ce1f2484443e789f20ea41d69089291a428a1bcd63906f211421ddc3bb085506860d09268831f13941f3402d805a03f40c7438b88320e2a079c0f32a79217688784ee90935464a21884890b74a4425c4857800248822a3c4fd02e2151a427c49124bd21264ff8a4105c628a236dc035027619bc2b342098db60822068c0d10a4a00d4424483998d247ca371c6e31072100479648399cf600bc41c8de110a2213c79b485181a200d429285e507b6212645a9557276e01fc6848ec4907300bc1bd80611092214479b85250bca15f42a08f2f075220e2428c02f109f213c41c46e39cf62144796802f1e72147437148519e720bd479b85151cf601c46f080270dc739ec79a8f2b090e1b8c5ab8f00909f0eb41d38de10e4e3cba424c3a51e5a534c41ccf391e5639ec78088358a3a1e82416c64510a515262a088ce85a7479c1d1854905a520ae88e89612855209637686ef04d1208e0f181e8903307bc091830311264ab44e84817a9462baa40ac1bb2b95203e0f7812119c9203601c82b52d7a255c08940e381c610aa405c0690246482c91d815300a6474c06647fdaabe25923f5c57b13091f9e10792ea8d3f1a7c68b87e58cba490a3f1c8dd25390e76248839c8fbb178413447c99d0a00723e1c04d08391eb61b5836d21e91e4e806900308ae3c123c7d6c72be1136e03489ee864b136c1928a5d06562c2a192c33106490e6e20b839a8f1b0014b5d4787826223f23bac10b04bd1dbe56391888ecb3d5405781891efd1d762b0927c87170e2c1ce475ba7b63b64acb475983de20b2348c69112511d5601a84448ea30e4499f47398cce4e122bfc8bd0c510f9e1f3857e8e531a2c676447981a21f6222ec45d0b8a49cc23c84a904d11c9e02983c31b151c86a1b919f0f59070601781c08e3b0914966422b8b62029c2cd859d294a24c496c8027107e48543ed922f0f7234649fe804327be1dc4044822a8e3701ec03b88e719891c56985969e8dd3004400c93788dcb403472880271a4d1b86a1c816d033d1b6e085812f04bd1b5608694cc8d2f00141ce46858ac21b5c384867a8a9f187c85841b9a63e153c0dc431582be0c5206fc609142d002600480de816300240584683801233a233fc0092965069e00481a68cdf002465b466d80122e52327c00917ad18ee00489b6819f0024067462980122272164c0090591182e00492b08bfb0024b2342538012094a2fdc009283117d600493d88bdb002494345dd8012382a2a3c0090a8d17160048eaa8b7300247df419b8012066a2d1c0091db5167e00491068b2f00243b2407d801201f206cc00901b1165600495928b2300242ee40ed801203b22c6c0090b2d15ee0048d968aeb00242ca4567801243122acc0091ec9155e0048d328a97002466d45318012360a297c0090d05148e0048d6c89fb00247694059801201620e1c00903850016004800489ef002448a44a18012128227ac009139513c600489c689cb00244e144e180122702266c009137d120e00489bc88e300244dc446d801226a222ec0091315112e00485fc888b00244b744278012246a203c00923590ffe00488e287cf002446d43d580121ca21e8c0090e410f16004871a877b002433f43b7801213921cac00909c1039600480e484d3002413441d78012075a1c3c0091b410d2e0a68061146e0f5403f8143029204dc49486970d0a1a44248839514760edc51e8445085e0d2c2108a39070e449c7b0434b898610bc51b8a3f12ee541c421883f036220c441b8387049a4aa451c8a21145a365496a88c106950ede51d89f50aa228dc1db8a3f12ee) (ReplayFast.packedGroup 6 0x2760a28143021604340fe84ff2462079c034819906a617b45f0400580be124c082810b021a07f4281884f1a1205140a184ff2456489c91880f103ce59149ed83570042066414180050b01017e085810d03fa13fc91580f1199e489c918810503ce01a402f8d0925aa1a8c16d8141013a071c05a893b00aa095c3a3968b0d3a1e3472983df0eb6569c884409d821a489c915805f0d4604c408581fd0a0648c40e9819b01e6396202fc10b021a07f4281922b246204140f3805f013a05bc93380d90906396206cc06901b105be04e805f021604340fe8503020a079c034816f01b302d406c825682df04bc08583ff04be03cc029848481b301a40e384250889027602f812f028204340f38245240a0674b3e870f0e3602044e683a5021604340fe8503244e48ac918958301e2333c0bf92671336126c6f6405f821604340f3816f00be055c0ce84990ca1017e086816f048a477c96681e704a20d4408581fd09fe489c91592312b0601a40788ccf020a03e40bf813106ca017c12588e70eea32b4040808d12761734b7f85b901b20e940e48c89013a126c4cd409d805246ac8fb86df0f8e21ac43687770fd20cf41478ea3013a009c70a41c9ab0608ac0e480291d9e1b9486141c989363b8a02fc10d244e48c4082810b00d2017c49d80572dfd017e00c8131021604340fe85012462074c0cd827900bd05be0788ccf020a042c08681c9016a05bc098830512721e1a0b7c10b021a07f427f922b01e2333c913923103ce055c905811f11de05bc45683a08393042c08681fd09fe48c40f3806904ae0724aaa801c8393042c08681fd0a0213fc91580f1199e489c918810503ce0c140b781c9033205b413cc17125b9072609885ed03a624ec002847a82df394c1ef952f0eb6438a078c105021604340f3806902de02dc07881c905b605140a081d3127609e41829231244e07f4915916f09fe140c26085ed1f92499c12b85cf12ae109434b8e530b6a54bcaf483112042202488b4279821a072417b827883930724078c16f020a042c08681e7016a4ebc18e8c6f0d8e03c20e4c16f020a042c08681e703fa0c3427f8279039217b4452485fa732229242dc20f114912f642d92b7097920d65d28329172d20360f281e3148117de2fb849a857f0a3c15f47d980d210ac141841108051f26a6a80068f5f1cfc9b2465983c63332057c0f9015d02c632c80b08f43034c6a1473d80261cf21cdc54507351d5e292928e8afb10a42be4755959a27a496c883f106e2a949d58ac88de342e4932466fad0e57da328d23121e515b61b6856c8ba705ec9c8439d8ba654021bec1e329410dd63a086f080eb048403a431f873a0dd2132c2651f0e3d642268f7884cb28c422d96e284a7500c994801c84570f049cb809682ef08ac0bb9351168a29a41298b15063e0df45a08265049e27fa132c6af02be0cbc39884ed25b206bc458883f04ca21021bec251063f2c8c115817726a22d14b748a6884a708ac0bb9351168a29a412996e91645094e1298ae3045605dc9a8891f123a093c4ff866f04a22d02129c177045609143aa41778f4201a43288b230eae08ac3d7945106fa528c5348883167e529c422918705b6494c0e381c503761b0c18f89ff03be05dc129814e82ef01840bb91e1166a363ca5e47af8ca21e840d5465180d227fc3ab86c30f422d0448f891d048a2b8c32892d909821dfa3abc22b14d2134458a87a1168201a44ff92d910961fdc3ab8b23064e4c5a3abc22b14d2077c2688b150f422d0403489ff25b2210490787af0ead1e861158a6909a21e823ddc17724651e8612887a116451d5e96d81ae845705fc48f891d12ae2d1439887bb16821f24127824513fe2b8c0f18347014e16c43858b3f098a4f44a52893128de5c4441f8651004e14541159215106e2c5491787b902d219f40428de900861d8c06e87568f93255c5a28b230f9206bc19987c28f9301a44ff8b2312ae2d142679281232258723ddc2511646255c5a284cf0f761f0e26792aa8f771e845a2835106660cd4b0e81af232229a23d0c73f085227fc0f192ab09d6528c42282db230e108459a91e100c2255c5348327162a1024915927924a51d565348b23168a4d44b7442658fb621fc07c93d504ca48f2393c25928591bd639a8d928d4307bcaef468d835e305c1988abc8cdf194496c45f9aaca168a2e1c5e501a115be32c856f1c3116fe337926c8b6b528c60c4581873e12341d1457d8b8216fca9042c18582210a29fc5090a0608647eb4517a68e54d2228d6c506e90f1622593ee86931a343778cdc850f4dec351406d8e3e01b420e419d83de0a1c40a819d07890a1e2da8069085607bc902871108a2055c019828709f2478a143c1ef240a1c3c68485b50b020a1c034842b2c620fec20883fd07d64e4c1e28349222218f4a2b86f488a316d4034842b08a2126624c88d288a311441e244f980a61f0a272c03500720552228c10b2d7d0a1e22882872d7d0f161e28155007207bc1e281570b6a01a4479842b09330fbc47743c583de481468485b50b021144388963100d2474c03f84e500660f143ec81c700d210ac20e83fd07d60fec24c44e580d207bc40a875489332b2c88844518b6a3424b18806908a2001c2c090df065a08841128faf2cf638ea228c1ef240a1c3c68485b508a21cacb1882450b02)))) (q (q (ReplayFast.packedGroup 6 0x203a011cd09005207bc01a802302860534b1892050e1e2294070809700a633bc767818b07b20344306912080a7025c01a805306f6351c0c4818d020a23b40578ee8831b115471a80af2031041604b818b0a3a02146938d1909360f0418383a513423364068961481c301c48619285031243a4057c4df095608ea011c02903de008c037814105ee4d540a08097000200d442b806f015e26140048f330c120e941e0828d01c240341298ece81c35bbc9b7818b0209008e0f78023006a07f42819231033a00a4122824f01c2063440a81cd02a6101c08e941c831b01dc36d84150bf10386011819d03de093c1228029006a23bc0a9841f0b45008e0f792050e1e22940ce80770e1a093c122803503f6073c68680e1025e16fc15583c1031a0f3c388870d0b3200d40118081074a014c1e185150aa20f040fb8dc90e1a1c3c63e84890f3214442f4860f28ae125c10587910ec2063cb428ed6831f07dc3cd87fb031e0704806420b8a6a14cc7e5418f83ee1e6c3cb87fb0f6a07049fd90c2831b0e9402983cf07b637248588fdd1dda40948769141031a560c89082bb041600bc0c98b51143e4dd457d40e183de07340ce8815080e0adc1e791d080a709e4070824b1b1e3f7c0c7916522ba053485982210286025c01a91e300a644dc77790ef03160a0c1d38da522450a0e034803523c601346c78b2d14be069401484c1227208b213cc24b1b1e3f7c0c7916522ba053485982210286025c01a91e300a644dc9189123074e43bc1498aec81c3173c1258d8f1fbe063c8b2915d029a42cc1108143012e00d48f18053226e0384a9383a700625ab2070d15d029a092c01a91e300a644dc0c78d8f04f2178407042798b9e3f7c8b290b304420ae463a898f07f6464c89188590f490386777915d0286025c01a90ef0316053412882b70496478c026854b02920f247e78279259e038213cc24b1b1e3f7c0c7916522ba05348598221006a478c029913726760d7c1d382552245063e01a824b1b1e457442b93010a4a050c8f18ca902920ef465080d1056e178c1e4818e84db075c1e88fc68497092c0a1915c8497092c1bd83d91ae5094e1848d7684970f3c891422b8d4605da106c48f088d03a60748005022507ae35d88190606202a0e4c7410c662a9a0d1c9612709067e3d0828883370bbc2b0826d06c21c2433a4199966e4534530416f87fa5a6200bc3b70d861a9c2de801682db00144a1410da6563292085c2f311d1040e0d795a9035e570c61b40f3ab4220d2078c23f29d503862f3859e81b34efc94b88948117022c00280d905fa00a49f5805f034a137487d402981b20bf491882f705b6022c1d2800503ce4a24684835102fe06949ee84d907fa1374967819f0bea0534247864f07ae560c07080f1035e03cc47695830206003404b8029005e0dfc24d8805010e1fa47b886df067900a60148de51eb23d4401385610d0d040e18580d702061e243c58773100233b4b5990fd08ae4412079c8ed078204343ef8457208103c6079810b01e20a6473c810d9e322d6c78e40f181e6042c0788ea082170a94148800c81e70f041528ebf01e30034aca84550936021c86640e1800a01a40bb8c8918ee025c1e082a52b2a115486d40d98116030600294f08117079c04592050e2201a4002894304a210ac0d283fd09f2362a045c9570182053412894ef05ee0bf40028d09034a18f400281e7259e4f742fa83fd206a18f4a1e915b22b23e0489e8edf0116437a060c2f7000a079c9678365048a069426e854700be342424a82fd0c7a4f742fa81eb04a253bc0bf9231018250f413a80f308ee17a4afc80d91e4a0f0422f904681b318f406c809722ca40940c6944681b306bca97861d1a0234f46b2821c818318f4060809d813a025c006828f1e49030631e80c1078254bc64486230c4e1992060c2a5001a0a4429d8fb71c86088c303409d813a40e414c83c0813b0a34b03405f800a533202bcc491b1900169159687018213640f3805f01820274128810b021a07f427f8353033217b403482830266066c2608005028a050c2819227245648c4ac180f1199e05fc939805711ce0204046842b074a0efc07080d91d2a0114021849b1f710386ac180e080af0304085810d03fa140c93981e700be051404e92050e1e094427f8353033217b403482830266066c260800502861404913922b2462560c0788ccf02fe00fc00c805707f257c41d280d901c305b46fb81a302de38847228e151c0a391cb2c80e08347373474c8e8f1bb60a2c6e5416f9c12126a0b6ce4d1c1e3764082c0850bed0366918958301b2041464494150f4d0416ac18e99004e0414042849b041a47dc6939046820b37cc7f840d981b2322474c8223044a3e8c24d80851f25036606c94152186421cb2c8cbe81b3088c1128fa88183017c0a281330286042c08681fd0a0203c4667923103ce45bc0d1864302da05c406092050e1e4cf438e8d248183042c08681fd0a06079c0d180f30c86001402f8145026648ac0788ccf246204141ab8069129a217c8f3820f01821252002c05f028a050c085810d03fa140c91580f1199e489c91881051a124b544278493000a02746e08dfb044a036418b830f0e9a14ea06cc05f1a120274082810b021a07f4281884f246248ac078922702860514248849309fe4f6c39282530fb1) (ReplayFast.packedGroup 6 0x54fc1088511041e07e475683ed045e0aac93c8270874f01a40c6842a859f363c5f28069031a0b6c452871f00fe00d405a822c850f28dca7d81ff181e35043df91ef2a4506365f282db2a2e0634a7d82871b1e301a143c2cf17ca545c16d818d2a3e15a41ea8327074e0bbc846418d831a01840648429059e0a1c2e09499084230e22e0c18d00c2032421482cf050e0bbca4c8421164d06361678be50242545c16d83092bc20634177945a831b0e9c0c68769188915a658682ef18010f5652f82ef15790b3e58c80c90842303c2148a3703c613bca4c883f043e0b3690a82c79a820a2e1248b66846f08dc2a5428793ee0bbc523418d831a4d0c55e41a1800a0682140c0052a71040672a9131075a5b7a01dc037027a04fc0809231056a00dc09f813d079a1a8a01bc06f1b4a124c01d81550dd200da01dcda5079a0a0401d8da50182124c35182b5084d0a066d28493079e4b8a080d63d00760a1a070c495000d033e3268854817701a4a1b909f23e9025e0808251130a053416d8a270982025c40b870306e5025e140828b059a3f141288985029a57d42e782752b060dcc05d8535012e15a43a388592326501c15c80cf0296127496780e085171c0c4c242818b8a0b32080c2cd04a2261414585c5130a17040d780bb0e0609d205dc985029a19ac04b82490aa20dcc1678e85228d025e12882db144e130440b817704a20c1415c898502960534afa85cf0c46025c07f81010b9a0f041638fc5059a23b414082752b061e7c1d680bb10721e4a140c8570bc6177c00a83d505920a049ee84090939173615292848b830bec2e045c5854a1f7c24c45c184924b32145c24928d21d1c0a5828a859b0b3400645bd8bca53da2dcc07f109d16d624994108b4700bc697459f8c3a4eca2ccd2f1255d165e0e088811b99162e07c87268b030ad4ac1457d8abe158c0bb44fb8b0e14cc1b685150f3601141b691b70e9e13ecb8296848af3071c05a84fc8a931b2466140d781ae05722a3ccf12346520229fc2d51ffe099c98f8d0a8a4324848b485c482bb02140ae94c08a1b4c249cd92d884e308441388cc88673137c1fe944480a30ce47c34033805601a401991e300a24b6c286807f2a8e3b12286c069006600ac03f91e300a218dc31792db00d2095c4728baa8a0301fc22291d302f912ee4a68305000d1266aca82a5093112be5a58201171912661e082991e31122e38984cc89071b049a74431876e1a44915885102a90f465f482e318410ef6260863919ba17fc25d8aca876f0ef40008693076e0c140908229002218f43a183d10a1a180c22585c10a7d0f462908001105d0ef6348964d00024fac99c8693076e1484034928f0b8e08b21dbc0010d26094432043a98dde18f21bcc3790dc507760f081dd13cd0e862d783a0874f305c60092bb15790e8639a85da87331a44003427995e239640758764848f091c13c4395921a0e521c5d1a50e950d762bc923e80fb006c03e4353800a1b82190c12311250c461ec81ce8613001493442a18dfa1c142ed4293aa5e025a148c0050c310a365078a191426276c326926a85170b1c5b2428993ae134c50042838b2e12bc673427ba5b221148c381e323c20894a4542799a361be44aa80e30a4a1522129c3252b49093e0029370841301dc03d82088497001472b423ba302109c08980eb0715082e0f7942483d707ac5bd8e1a83d70ea41d69050839f0014b5f41c98a520ab4a3540e181c213d2024c04914ce079c00281cf164207ac5a181c902ee162c9678b12839307ac5a1804914ce02dc58981c9167a01a44fe81e303ce0014a4292e91672522457a41eb8092255c53341cf8092022c53341c98092299c0b7c17109b22f12024c06913fa246448b81db039e05dc0b78b1309a22254420920f009216dc0f58af482df073c0bb816f15ea188c07f81c9167201a44fe81db1106134444a94ff01b2210c4208b2105c220a443f8b0508c65c3c216842f16862cf4105865482df072459c823b16862eec59e816f129108ee96d81cf09a2138caf7869884174d0438283e107d6103459941eb96864b6c95d8b20839f3424590823b039e2bd403489fd03b6072459c84d109d2210c4188d3f160a09341788b3d085a174a0e7c4d11a12082a0e4c06913fa076c26881cf1686072457a81eb02ee220c44a862329fe210c590888d0e8a07bcb879205160a0b6ca6f41eb83922bd4248865b049607bc0f5424b89a2082e5908331255507260e78b4325b62c8426892bd10961fdc10581c9049657bc8f2424b839e2d0c96d8b2109c608ee95d8b1284174b6c59084d1257a212c3fb82db23c9073e0e78af5273e212c3fb820b05b60bf41ae8b20841701a44fe81cf122e076c48c939f0b6e2c4c4229187107e207457a81232a3e2c14105842d2d5205dca7495ef03de4814387870d09160e14122927115c2029c9a280cb166601841cc926d2769082e9cf883f106e5714a288b3c839f048c0e781772d5210b49cf882723d5073e31380ff066e134403489fd03b6379c44a82e110862c143e786670541072e00281ca831f00140d2418d982e0cd455e4189a56a484495e41058b5e1cec20640e184f615f42fa40d1800a5a7a057d2e70c75014e002832080570014034802a805301d49f14023848a008c0288d8f0f464cd4b3e843127c6141c7f282ab07b2)) (q (ReplayFast.packedGroup 6 0x7840348c0f0f020a040648c1705760a1c14542bb83c22aa494a883f242a210c4468c17163230443258db9058d0a560f08aa90842303c3c0828116320bec17980c9182e2e741248b67252a20fc90a8d41044649f2140c069146e47842108c0e802f005c423426f8e8e5a9211ec12104dd07869b481e106a20b6c0c689570bca197411e95b1108e57420f0c1e1024208ac16d826f826e0c220f0c1e106a2063412ad3d72945078611580690e7e06549ac835103c2570412a82e925aa2a04137850b2ba1078616d81e084ab0d44ae082e3152508aea5184c104565164a514195832a2922115c28127ad0656598819506a24da416d82e905c62ecc5f38d3f2ba2142c0f0c13702d906560f08351031a0d843fa91ef279906060c08d09032907d60f784910cb60a520cac1810ad230520c0cc41032a2aec0c08c1509a2355495d94ff17ca2ffc2718bae830331040ca8abb030207d45d792db1886187450d8bff037a09520facc4103020bb40244181830207d4b188c4283eb310430e81951576077ca27924f143653a43228baf17fe459c5f1419598820604034800503ce2914aef81e304560654b8081f5188653a45f1422b988208ac12acbe305ce0122115c181000a079caef81f58302079c00281210bbe054a0cad369182906060c082db00d20bf41808a45182a31040f08d6f0fea47bc0ca8969157506560348a4503c235bc3fa91ef000a54440fa418183022aec5d782db00d229140f181951a120bdc6208be30c4653a43268c431f821d14448920323de241c61e419583022aec00282db182a47943fa91ef032a07d64938c42832b01a452281e32a2106065d78181066230540348a4503b60cac5ff824516ea0cdc6218d9909825b0402481950d2a05340a28c41116e1cdc5f184eb04020b020cacbaf03020cc460a836306562ffc19b8c432d820654301806905ee45dc03f8cf2832b2ebc0c0833718860cac9518bfe83032ebc07f817f001a05146d280392456044c07ec0eb21a5031626f8d60807f0c8c18e82ad1a2d00c627d8770801f115471c82031c75002e0059073001e051486f400f807e38fc75d8ffb001641cc000803121ca003c85f90eb1ab2003412a90ed0452004403283a52aee340434a94b507510196042851d0302126a01fc00b20e600049f58141070e43b2018c00f217e4404018800d001636b483940318456003e188800ba1be031485f800b001a0654005800d018a42fc75d83fd219e021c875803101761de4676943f01fa3aec87580c5217e002c0068d591ff6003c1d283d9030238fa007cebb21d6002c00680c5217e00c41b58d5903ea003c01f8d8b1c7e01940c040bb8a3a201440d886d03820e9405d422b88b642fa0cac45b21c90316a3d807100160b6c0aa4089874a58ec680400b87a238fc16d922b21da0f2400583a5011208ac1e583bf217e17c4864408980160e9491590ed07920f4471f8ebb004e43ac07c8ffb010a162415d90bf06d611640e088090b46126c45487fb018a018c36c91b1011206549ad94c085770f2c86f400b894e0f44875800b24ee3aec7fd858903ea48ac87683c91c7e35641b5837b08a6435c3048ccf2072437c2f78505219234040e0880906b61fecac586d90da61e6c29b91ba801748ac87683c907a238fc21490bf0016432468085f080170b6c915822b085242fc876800b0a06337c22990d6801742fc16d922b07a238fc0348ebb21da00e487581fd055640e422c90e507fa3fec28b917f1f66007402182bb009227c469c800a885314acb464387870e00321e8c14321bd0e1e03883868793146c875438788be42fa188c06f20e508ae6a9822a84ab117c00641b78242462a0b5c3d105ce0bbc5ec4137862217940e7811784a2363c214806104922a7c08b85291b2236949f5929b026e1d1c2b786bb1a46492c4b38681084247042ba85dd080613040b5825526d206dc5108a37147628e440f8a0684ab06dc12a8387144228dc51d881f14710e1e95582e32b6a28aa12aca0505c6281a0dbc1e309d221148c391e10196029c2f5416b8b8a176c39f8731164904de08b85e70bc204dc29487170896125431c8663253e0ff497d4137889614a42148a9f1b1e3864134851111b2342a08bc2511b1e045c91893150a0604dc0a19625085201fc4a6827f0dc6067c0d781b719221594a634137885201fc0a181370e8e05ac49085b916fa067cabc81b6822f00d48f1804d08522a7c0a1814903f60f243a386bb12424cc412a8387022e55021e4cda503f6050c15b8035029210a42228a9f00fe363c2ef83c91f9e133470c85e70bc216543f144cd885201fc128814302920184387871f099a4b3ca2884f1084255e40bb8737196a2124808835f03b65444a4c819990961fdc0cc45e388520634424835f03b61ebca4c83d1199a0bbc17380a716a5177e6c796248bb7139c422884b230e1fdc2ed45c5ab3e17122edc1e30196029c5728ad90be62b5a2e6c94d2b0d171695589f487530ea42e0d2090cd915a61a88569175e170455d80b712ae4c0c3e18c428b830cc495c456986a215a455d95d1064e2e0480f8bfe8ad302dc4ab8bff18860ca4ae8429f85be0a7a1eacb9d00d228dc60c8de728c64c0c00295ac83a31abc0e842af855e18dc29f43a78b5a22aa167c3a70b962f941678ead05b601a40c6822d03f6) (q (ReplayFast.packedGroup 6 0x1a60348f14832b01a40ca41dd80d207722fbc06927750a36034828c851301a414445f380d220322f8c0690ea917b603485f88bd701a4a9040e380d2038a1ddc06907750d2e034834a8bc701a49bb45df80d23b122eec0691249176e0348f768ba701a451245cd80d256322e2c069297d16ee03485ba8b8701a46d945b980d2543a2cac069132915fe03488488aef01a4ac2457580d256622b8c069146915be03485768ad301a44ef454380d2564229bc0692ac910ae034842a8a4301a4463450580d22312280c069143913ee0348a1089f301a450944cd80d2283a258c0691429129e03489f8891701a44f6448580d227c2240c06913ad117603489f488a301a450f444d80d228ca222c069145910a603489f287db01a44ec43e980d2280a1eac069140d0f460348a38879301a451b43ab80d229221c3c06913ed0d860348a08869301a451f433b80d22862188c069148d0bfe0348a0c85a301a44ed42cd80d22802163c06914550b060348a52857701a4510429580d2278213fc06913cd09de03489dc84df01a44f4425780d2278a120c069145108de0348a4e845b01a4528414980d228ea08bc0691481037e03489e4815701a44f5408980d2290a03fc06913f5013e0348a3c809b002c112800e808f10c43524009808e00d40fe850300d201fc6c791e3009a0024240827f011600ac0a6825123a62a7c0a492052de61c4411b842a801300d402381fd0a0648c49f591e3009a01a403f8851005605340048d8f022e08b438f8921114a253413f819f287a5322023c02b10a2053408b824100560524034803500fe474c8f18a9f10a205340048d8f085654dc0268149029a13e41f683fd240a069463e823703f609da015c03523c601340158683008e07f4281923127d6013c034807f23a62a7c0048d8f011202ac17b8303011610aca0e84891972037c0364089806a478c015804703fa140c91893eb009e01a403f8a9f00120224b25941c81130944034807f060a4e54a0e402b806a011c0fe850324624fac98091e3009e01a403f8a9f0012363ca1d819d2d7e090412b80890056258416b4257833a205400b827f033e23c4a4942419b1e066603480aa808f01a46c78001033a011c055cf150855011e0048001102a0674b5f80ab1b1e06646c8929b1b4a21440008069153e00d4023818d000d011e03480472b0e3b441af818b1ec506660048001102a36942f085e7000216540c8803523c6013c034807f153e07ec0cc93952ce6122a0ccc06900fe5072055c5c3000220f40348a9f006a478c0268d8f2da60bfc91f96c50d461144b4e822d12ce18b497d83f107fa2b2c888850b1a9d02269808069153e48c42e6402b8d4601a40239587093a2a7493d82ed0aca1f245d486df22b5002601581430282067409d800500d200d46c782b5055607ec6d291e3088a0134044822d04ae1c7c38c8d4911ca140430784b10012100a044c851049205046c78069025e0aac1688a9f1b4a0ad40448143033a001401a80610d4602ac424835f03b610843d784d109d652642f181988157050c0a0819d02760014097958701c24f5c24286090012142c8384089800a00d41378d8f00d20ad40fd8a9f0066556c2f289611c31003e0078e3328f638ea007c0891c760b04044845f001e390a044ce3b02da02241208295001614641bd8dcf0576003422f84551c8638e4294834901560ff472096b31c6e021c05642bb8072463471c84532456390a120ce3d0482390c22d844d001a0cec71c424188b238f2044c08905560ab415d408983f607e40b68e1f052a002c03482cd1c720c4471b8361056a03ac721867108b238f412080891a4634243a384df28a612ac2ab40899b9e021c70f802f052a002c28c817724ee02242be82c706fd090670f82950016390c338852108ba05dc38f92771cc609021b0cdcf062238dc04382cd1c720a54005851906f600340c8845b1c7a0d2405582c72d650c461b0800d08b60c421b0c2b51c861164188c3fd1c790b3622984551c860ad400642c7815a3902074c03901d102ae1d28d01015611dc00d857e815b161c3fd87ff236e219c1f48d69092e02b2074c2ab01d10aee15d800c858305140064295852a489c00692311c6610c415dc45f1c850a56000852500d2179414a8e3b07ae24a46508d091ea6095a14ac5e50a4a26ac1eb8e3a83270dac92e81c0811301a472080891e523904044800b03260fec71b41939b9e390428a91f510c646dca1b840508560f2c71d40899c06373c2c4800b1c66146401791f30326218c1d280891a0246dc71b94412ce90a2e3a3944d247e09243f24287884a10244b0874312560a2c00e8e85049255bc1288287032249ccaf8833f1cb90a1e07a828721ee005a145c28b003a150c21885252ab50a2e21885711b490a1ea62821485031084a7a426fa302478a0f5c2e905d605da0f0c251060903260f59047207a0eac70a401781920b6c0f085cf047a094458c898113062aa43c0818d0cba4b54a8d826f107e21142488837230e30442238281044a005c60c96f925f22fc42e98c12802f19742f28e83002e002a064c1e1019209440028287124e3062143c0c904a2078411e82f305f6305c36883d4819309440f08aa90f0203248c388452a3503260f087811552108460780c91b2a07fc26884e9059a20fa064c421052a) (ReplayFast.packedGroup 6 0x3aa48ec907488df02940654137838604da0cacc190e7e0652234c623054a0f0222dc49d2b490f761d695f48343070c0d0430983860c221c0d3ad07010e6e254864285a70b4c8bf439987ba237c2838fe486f302ec1bac00907b2001a05dc0bb1c4251ec00340bb9c5e0dec6e68e210a3a38041ba8e31073202ec22a845b000e389c71583790b2e0e94010847701c222f41cd84a086f300bc28e87ff1bd2003a05dce211b9a380428e83790ee2218c375921709aa11a471587b507fa02ec71243798dc60dd47188dcd1c0202148d8837888d31b8c1ba8e311c02373404283798efa0c1ca3e8e1127f6003a1bace0106f20dd4371437988be38821bac0e91c220afc00741f5903207d2157c2af0df10be602182f18b12021401380730c4a1d9c3b591b10f3637a46c3877c83b711a427d82f914fe076c1ba8395174a16bc054893f12821cec268850d29720bc45d483790b0e11bc1e684010796454c2998515112e17a40be8a8b0df111be1ba84fb072a2e9417c8a7f09a214341bc858705e22ea41f085af03b602a439d94b9127e2504201948b09ae14cc28a8ba3112e1ac421a8cc086f30be453f84fb072a2e94aa1837485e30dd427d8395174a0be453f84d10a1a0f840ed873b09d620fc2d780a9297211bc5d08bbb174614bc1bc82f08a5f0be453f8ba117762e8c26884fb072a2e941ba81db0e7613ac41f87db0a1a0f8412c844727aa4d045c942f185f229fc26884fb072a2e940ed873b09d6210c418846f17420bc45c58bbb1746210443f92d5035e0744b4d8b9288df13ec1ca8ba506ea0be453f86d109a2076c39d84eb1086223441485af015252e41c291ef08d20e9449f86bb091e4e4c99f81af2a5a18f46d78645085a11848ae88550ce616742cd8ee30d56154c0c94469872a2e945ce837509f60be453f81db08d22e7417c8a7f06ea0e545d2817d035e157cb41446997521cbc4ea8aea86f310b4234934127be2e4a1bacb9f08de107c1ca8ba5173a05f45d482f914fe0dd41bc939f168e20fc37d883707760f849938ba288df2e7c23784fb05f229fc0ed8b9d0a5e06bc1ca8ba514161c1417c8a7f017a172c1ca8ba5173a1cd41ba83bb083a2e8c1f089328a5f06bc1ca8ba509f62d1c2d882f914fe076c505427d9a3a5424384827c872b14bc5d484fb0b8a0be453f8425173a4e7c422918708422e7c1ca91e08a5f14bc2128b9c8a5f13ec0be81af08422e7c054865915d511be20f8b9e85f311bc17c8353173911be17c8b9d0b8a124c24781af17421cdc32584ef108620fc446883708de0b6caa28ba903aa14bc2618ba28a5f00140f381d5259e55f2237c2f9173a0f640b642f989f60be41cac06b15d50be617c84fb0b8a2e942e480a7168e0e940028aeb27720e1407181a485f3108417c8b9e870705f40d74375974a2bac2b1837486f313ec39d85c52c922baa1bac4fb174a0e1439d85c515d601ac40942f985f2526427d42f98e6e1cc40d7817d1751091e2fc884a837300f41ba419988560fec37d417d807a05f40cc882b1c3a348c684824703550666180817d82fa00f43e28961092652520bec03d0df2346c200817d09223e840cc882b028a025a0ccc03d1a3605f468486f92a8e06ac0cc8d1705f610ac1fe80bd228a08c20ccc03d0d36091a0bec03d1a361afc35e93c911f23dec6848198807b10c4318863303fa14bc01e8039002a18ac3a086f70d8211241328013072a1a541bc89570d8605f431995e708da18c41c1846f08062c1c208841f03720be42f6804d0b2517b6ab488f10ac60c9217cc2f90e390e56237852f0c66255c3a086f70d86353c2018b070822107c7298d09108d0e0e297862b0c621d0446e83950bda108437b923f00de0e0c1144603851600722f6c633246218ac31888dd084212843198b07002607f2237c46f07b20022237c43119c618cc297862b0c624c7c237452f9a1214ba0a4c149009d14be31586310a5e2374301452f8c661bb429784a10c6213940fe45798eda13aa26ec74109ae1bda259c1e72bbd036639b80d8837f06fc2f641d1865e07421eec1bf0af107d618181f487330edc1cc431f89260c7a139c27329b90d2e1ee834a861b03a41864499800a4d5a161c2c3093212cc1eb86d489670f6c161449985860f6c161800509320f5c38a44998586124c1ed805e8587070ca7b885100bd00ae1d282c3000a00aca664471874a172c21542c3800a249c0c782c3074a070c17d842b07fa170a161c3a50e0611c41d2800103860b6c0f3800511664b3c0d293db02061304b1582c309ce03cc421855f03d21ff444685c50e12538a238c1c305b64da4135800a858730d4411808884b7096c16141c3831e00140f381c306021004a1c93dd02e2002491c849108e21a5404b41c38002063c00284dd09b218f424c943927ba10040f380050bce178404b81e10966070a24cc009000a50e40c79239092a11dc200818f09ba001431e809685530aa424c800b075a003a321c5e70fb9033e1a280ce893f0f8424f4183830625c2320cd09092918ee0f79279029e4c744694149885e05221abcd8924ce0d5a31bc76f1b5118b6577910b09b5186610881aa8c1f157cae945c9a506595a093c89f03664e8a075c0eb024d0ac62e482b0808f1d24023460391ca06aa2ffd2cd246200722fcc347014e1e120dcd5e70371))))) (q (q (q (ReplayFast.packedGroup 6 0xe7e00b853c8737005c2e34395802e302a1c5c0172ad10d2600b8bac8677005c949430b802e10aa184c01715110c1e00b8b8c85bb005c5cb42d9802e302215ec01716dd0ace00b8b4a855f005c5da42a9802e307a145c01706910a1e00b833a84ff005c13f4283802e2ac2140c01717b509d600b8c3284a7005c5fb4251802e30b2124c017170908de00b8236845b005c116423d802e2f42115c01716c1087600b8bc68433005c53b4215802e2a5a109c017139d07c600b8c4683c3005c5f541d3802e265a0e1c017133106e600b89508357005c4a941a7802e309a0d0c0171599065600b8c34831b005c5f64159802e312a0a5c017177d04de00b81aa825b1b7c0054129ad821d1417b84f4822b124c0aa4033802e540c019411191b23ef2070cc0d035d02fe29492370c7202c60be852901620ab495140b1a46e18fa04bc4150bd500fe18086a2802f109400b401d847e049200dd45724e6197caae40178bca002400b80b10036369400e824903f2085400c84990162006c01f8da5012e007400b8249042e05cc143825122fe137ca2880bf17ca142c23b40bf80420af45378d00812f002404b8017016200fc1288249031a04dc1af84d1017e45fc10b8215211e040204bc0b1007e038400b8249001236942f085e7084202c4201801d2c76085c10a833f248613fc283801100320a0c235401781620444b128e85012e002400b8da50041044604b80b1007e038421086fe812f002408a803f04a2108405894f5031a025c0888115007e125409080b100360abc0aa41158222108405894f50cce190c3608bca822302c411e8009022a00fc088812904a2063401f80978802025a094c11101620a04058866717960e6c9e041118012044208ac0b1050104460888acb1b4a02c400d801d08060fcc1f8953f03f207ec1098510822302c4140803f04a206346d281008193177434140b18002006a04bc4951ca50236afe845a803717949188009012e005c00d808d004a00e40588d3d1ba634046c0818b019209441aa821d060e3462064c935061102c62f3808d002210841cf809723f604b4b3a847b29ea0e1400d80172462002401f824909ee14dc16c82510612052c0589576811b179c04640b1893a2a7462f8574811b092404b8421011a006409480b123f659d42fb94f50cce3f2427085e1111502c600d8097002e48c4004803f1ca6340424a82510612452c9e0408d83fa13fc8da8097002e1084918800904320e7c00e8e53057a340416d82f7028a1f04046401b812e005c2109231001200fc12880c912c2102408881fd09fe0924058801b04320e7c00e838b21ed02c606481110e86092420495472d0e025c00b84212462002423681130c0a02c2088c0c90df2130420487431256551cb438251012e005c9188009007e005401c84f108da0aa40d782530aca09d2064c743012e005c2109231001200fc29491b50022004c00a8b07253e14c426b8e53034e1e3a04bc03f03c2002412485fe807f094401f8115038600fa046d369072900fe2f2808d00121084b3a85cf02fa092401f9231259a005c69e821d1a02374c2c4808506aa0c1c9fc87b323621ddc4318d750b4236042898158807f1794124817d0e8e023400484212cea00040fc869f26a648ac1569279007e02c42858096816334f410e8d011ba63604064830b2c1d025e0be808d0bca1d1c00b81952c36092434f92430c221aa49c0408d8bca178404680b1022200240d09231003a0b6c34a8523192205f40a293d70922518c04b88bd1f61068600481a0811b002404681a1800202fa046c009016204442f285e10e8e48c400e868902fa02340dc81a1001d06e68b88354811b17940888009246202c400e86950e8e1784291817d0d121084201858d096a02320d0d1f7075a002a046d2310806002400e81a106aa15d48ea806b07f22b2c00c808d0202392c7368d3703a60f720d0c53b23ee11647d840b18bca02c400486030e8e17840d080010a5d06860be85e50d4600043a3869d0cae02c400484212056394c16d942f2792560c0d081110cd6173cacb82492996002c9218f9509aa3a4468391f10b4602546e241a18012179426081b9016217842108747034259d4815801d089606e40009666837300f43d841a18bca02c472993d6816301bc2f285e107f61d1c351923f0896149c05892fa826f04dc0d041119b4a044208ac13702d904460be8111060200242f28249022217842108747003a59d4145869f094256e4ae0914f0202137c3668114822300240dc824902224afc2ff41b9801217943a3824902fa044400e81c90d3d04460be81b90222179416d81f11ca6340434a82b32b0106e621091fb0bca1244b459491007a07c40e1849d001255da088c00902221794210822b03720074b3a8d3d002e0b720dcc22b0bca178420081b902221d1c0d0849d20b251d41e2914f29cd08ae16d817d0bc256040888c9d03e210843a381c305f61e0424e85b904562c6c52e8afd0ad61c042768b1f163a329432d91d484570b6c9b441f185b605f41158b1882230c0400485e502fa157c0888da51a7a07c484541118bca1d1c2109675209e00749a984010221157e00484210abe59d405f455f8bca05f4ae080091b4a34f20f8c2db03e114be22585c102fa599a27dcedf028a3a2226ad313155111de83485cf1fd2) (ReplayFast.packedGroup 6 0x338c0258071003e048499e934707fa14fa00fc01b086201c41ec803519c60ad40e6804b00ee20543678079048a58c40f780290ace481420380910e1a006c03882b507b2338c40a81cf00ee007c3358529006a0f0c63e83f50a2218041fe83bd1986108c01f809880f3007c3358061069215fc057841f00f102be39a949880f319ac0774071a7d6006a025cd910035007e00d8d91003d00fe7e8822122a5007e00d8035003e338c1ec922b039a01dc0e7963103de34242b3803f0e7a19e201fc04b003648ac1ec8ce3102a00d40e6801f00ee07bc2b3809107c234240bb81cf048a00a4b7984310a5200fc28486010a92135474b822100a1012e00f801b19c607bc91583d9102a00d40e680770ace0244b1881cf07e6137a01fc01b19c6007c68496311b45008e0d0826f04f62b0a00fc01b006a46d42948ce3003e4b54a9f933d0a2e18e41fe931e803f006c91583d919c6073c038801f25ce26bc011835f02e6108a011c01b24560f64671881500e2450c18e823300ee073c0be80c1015e1cac03883d900c20e9420f80231ff23ae485d90e129821eac0e040238ae25264b1082e3180a2a5200fc3d9003600d4671922b039a46d400f8137056208c200fc01b19c60f640e78035245607348da81770a5204dc21882311a92244ca25800b04423eba00dc01b00e200d41ec8765130a4d54304803f0096000427f850300ee0d4c09a814704da071c02a80970046110c2248fc9003e12ec12284df03460322011c01b07b201c49aa89850c1200fc00080350096140c1a9809709fe01dc09a814704da015421d8023003e110403c82f704ba049204bc66b02fa0d5203cc3d9130a1d9425481c7097619a412283650192106c134402380e2012c27f80551df200d44c2850310ae4f9c304843b00024d54a0e80b51f9204dc1b4802306ca24ac64480e10ac211a4257403f80360f6401f807126aa01841bc80d3130a18d40c8930128764f9c0d783ab129900fe1ec835300ee006c01a81cd00e226143049355007e07ec633853b267900fe4078137130a2d3440a81fd056e54fc138401b828204ec002807701d201c401a83d900360d3c98a84272876033427f8055253601e404b8245007d025e2138097022501e607481412536001401a811301ce01dc1a780cd07b250ec09d807100f258c4902870d0abe12fc26f407987b200fe4a6965e8037050403b80e907b207ec2df95cf00f204dc62d801b1efa00fcb348230803701dc01a814107b201e409b8c5b07fe05e42df80e903f6573c21086cf000a01c4030840309820f0c00d90d301b61cdcb2f857f293203be0b5913281b705dc2dd965f02d609ec13a82e303c101e603b926d010216fc1ec80e903f6573c01a86cf028204ec097800500e201841d282452c62008c68485b300521c3c386855f0982137c39e8179097e0f0c1ed89cd014203bc3cc85e900f2002c6a98eb92c5a341c0178dc5126217347d74079ab060a1406d87c90dbe001c03c867124c2407206dd5831bda084c568849b01b5084e29a821305b216dc0ac45358a7a24c429a455f80e2100a1aac3551a12038229ecb8712c60b0229dc70f12c246e41aa4535865e11321d5c6710045096e191867e849f4c6c00541cb82aa043c4794153846604da023c047157e4f5c29a8c3f02a6384cacb850b0a76252c5f341539a12157a023c55f008e124461d83ab03c602dc601948502de30fa023c3ab02a601840c081cb12c62de4023853d17cd072e9eb824f0982072a127c15300c2011c5f3855f03021cec1d582db06060c049eb8c19176602dc8f2931918064f6c12d415382a6130412793d682a7011c5f3855f1a1214ea023c55f0cba048417d8153008e30649eb92ab2b2e459c285404785f619740238c8a85f30be43dc455f87560604622952310961fdc39d81e316624d746bd856b16f114d61d58181136626c4020855f16f1010639d94a7108a21d48c3883f0fb648544258161098e078c2d880a70bf21ee4917930512c64d749f09465008214d428a82f08abf058426381810e760eac0f18b310b1a157c252458d83021ceca53884510ea26cc4d887050d6a1ac415085d90a2a155444b455f83023304216855f1662060439d94a710961fdcb548c451af615ae1228c188abf0f8427986fb061514f6122853b9662208460c415383ce00140a9435d96022bbc2718b0e818305f4060914f0a762c94060835d255514ee06086d10a7614f41aec35d263514f6ae88a5c8a7703043c080490cd64d6422e85270a63107c58d4527a73e211443a918709a61cbc2d780a9274a522ca5c91e1278a0254451435d8f760d74191452395d64d6452b45138afa0122058c7ad00f200f4294863f0bd21b44058922b08e2371caf69261203a13c47854471961a297c1958aec802f005c23844f1802e1b2a270c0170c31066600b81988303005c0c04069802e01a20eec01703b912be00b84ae851b005c1464049802e012226ac0170be103ce00b80f28047005c01144b5802e2172071c01701c50eee00b83ba86d3005c1b44389802e0e22196c0170659128600b87568463005c1184499802e178a23bc0170bbd11b600b888288b7005c3054459802e17f2215c01729ad109600b860c84d7005c1354421802e170a204c01728790fe600b897687e3005cab343dd802e25ea1e2c0171165)) (q (ReplayFast.packedGroup 6 0x2c6c1908b19075a05ae58c845d02ee05f4592804903c605ac35d84912d520e1421684cf2a222f044218551102220a40b983b102e2118a0b9c6110c4e1a8c180804082d72c6422e817702fa2c94024873b163a4f34b5385c9108620fc58d81b3014e20c441b8ad902d60e149948d950ca505c61bd845d02fa2c9402481e30d765aa41c2842d1e620df458d8b1f08be0fac20184d9095612a452e8a1b06462c2a0a5c14b0d7605da0b5c6fb07760f844268b1e8297052c58c845d0cd600d4a5d96571a7220fc56c8837017a1bec1dd83e10332038c58f816b0986454c9d5854b02862c2c9c482650c0253f20b5c4c31cd9052e58c845d00c21aeca5d826b1a722b641dd819901c62c7c2618100828f09440d3948504a504ee0df85fa826b0f2c201412f80a237f2092c001000d00d6335803481c3067c07040f7a97a0c2a070c1910081037686a8d0b1fca086a06dc3eb061503369cf884110fe483c41f87db09a61abc19784ed27aa4acc91e83b9008103260bd925281670b8405940b58c965512048d23f08622552046c6af011a065c8eb91a922f6192432388aa811b1f6c39d81970d5e4f548eb93df065e46a430d923d0bde0e9a020c041016a076c04894a305b601440b64041808202d40ed809101b60b44940808d14da0794916884b0fee1adc064817d151a20fc41b809728a2182454396a914ae2a1413d8e61085e2a0c1c295a30e59032693d8a56816b0234020808b048a29b2048c0410982133c26180b5019a024205ac4c3099e010406d81db016a0b445468a872ba2230c36084dd28a249ec19240b581b6255c2808db1016a0f841f5810517710236020808d0982130c0a980c9019b1dfc3608957150d03260a9808d099e0104048ca8d0e1636c2046c233026e0104046808b05a1023606d873b03c64b649ae808b14ad01062688041035e023468481df01b648b40bf81db25564d640be857512b625643b688ca811b077c06d84d1245a212c3fb808d012247940ed4091808220ca046c1df01b61344916884b0fee0244064824503b603340ed8041035e077c06d84d1245a212c3fb883f106e05fc9409323012e0c9ca2886091786137cb548bbd011a49fc217827b110a405a066d3230a0103260208382812301040d7817d169e01040d79359012101e6031846e8083077c06d84d1245a211443a804109b603dc37a807903b5010606d84d1013e0104064855b0c42593a04fc5530b5a51c2020c1df01b613449168041013e23dc47a884110fe05fc0e8852315d209143b68ad28193077c06d84d1245a010404f88f711ea19ac4228875230e20fc41b881d01ba593c20480e1019a16944318807236e03240ef8105293e47845db8fd927da03bc26540cd819a036a070c0db0e7616ac07085d881bb134430986711afe51c42d58896813f0b6c42587f7108a21d406d8d7b0ac2366c36b81db2c9e16b42d5861d0c26188404f88972c62256204fd63112b501060ef80db09a248b4422887510862234020868509b5010606d81df04fa156c2a9856101ba027c36881e90cd61344916884510ea210c446873b11ea23dc20480410c22465c38486470bb2225c070c587020a0322020c8f711ea1d1406d892b15e601041228ad2813f036c0ef80e104fa158457c80db03be038413e856101ba027c268922d107e4854a2786450e122b9c09082f705ae07fc122853915a5038606d81df03d2037404f8501099a13e430e82f7003656fc0f795e3096103766aa81da813f037406d81df09a248b4421888d01e6193441f921509b623d447b80e10da258c404f82db048a107c33d80b30c5a2b4c2a9855b0c26269c91740f38c9a0b9c07940e181ba2be412280e081e7158433d40ef8b0a1ab4358889681c3193415c866b03be036c268922d108221fca2781d105ce16545748ad311ea23dc3b6409f82fe03840ed864d0cd6077c06d84d1245a210c446809f0c3a1024a67409f83de036c39d80ef013e0b6c173836715f103be335840881c30ae406d82e511860a3206ec1db05ca355206dc0e1035e036c0ed82870092091415980a70cb2037410e963105ee0c1c0779663055e107c0c040ef81b6076c07081af01160c243df91ef12d1037607081af00920a1c06d81db048a0acc05386590302022c184873703c606e40d584d3273e5be49d1883f108a212c16e80950126485441b91870196018ca28814b02c24c9cae285f901ba1d7c20f87b312ba0aba070c09101b7036c0d788bf10961fdc6bd804881b7036c95584cf02fa087206dc35102fa087419a80f3016e0c22069c42f0361033620f862c8193107c57740b589b205c405a81a4807b00f449540b589720a4420140af8b5e1b5c3c18871043e20ea04cc8731191024668481da80fb006c05d4079848a0fa2038cd092975014600d80088097105cabf403f801613c400640358aca144a019c4f700fa18a2014c2750be61cec0148c3702de2acc9cf84d3107e21043ed920f10fe51445fc944b09da1abc18a92b3035e0ee43734029822e09d40148ab3269a4cbc61083e1020900a608b82750052135c241803502ea1be4268803f2a0600cc13594bb00a100fe00081c50376508a01ac2750e76076c01a815b02f62fec07f9618806b09d408b802991724bdc1f08c2109a2143200fc5610a9d006e00f801b19c60dd200fc01b0a52) (q (ReplayFast.packedGroup 6 0x2f405a8bdd00da0934614406da70a1d44036842d093d02d60148c2f02421ce461492a909962fe44e28ab2811b023405a84cf09a2130c044829503aa013a05ac077014a0f442d780090ac21ff2052c41f003d023603b8009003e078c2b0965712223474b2788450b5616b430e86210c2621d46cd807b112e107c4c3407b883e262203bc01f011a0a0c05280050496048c03d807727ba097a052c08d05060a2c0f180a5111e07540a340a584ea069c325808d05060a2c0f1801f032a513c00281e705b60d240db8a4c811b002400f82750e6e029405a8349011a0a2ca918845230e078c14591e1083e0aa2046c0b5034e192c046804109a20a2c0f182252532184430e819509c6034437c40b5834e192c046804109a20a2ca918843111a1f4c0f180d9016a18440ca86f9018636e49e5828109c6034626b814681870a2ca918843111a02d40ca883100fa0bcc140824d09ae0942052c009003e09d439b808d008213441459523107e20dc40e87db091e029416d834929f6547c19f91e70e724e548e78253046609641548385085a19f4054840b081e1c1497a8318814b007c2478124811b134414595231086223441481e305da03fc31195bf08c619dc0d3842d0c8a543200fc0a5003e0234020800904d60bb4a9195511085029660b826b003e023400481e304ea1cec4ea806b014a079c00294bb124e4b3c081800a814b00a461782750e762674559957b0149023600f826b001202343c080c304ea00a44ce8c1715661cec4ea8c2f2af601ac052c931190251c46bf80a5012a1c146608933086e0612061c08d0f02007c13580c3030209f469c82cf16cd030e00f80090e6e023462f88cd070a030c140828301a20af406ac0a70cb1034618584e307761bec129825107c21ae2061d4bb0012317c1c2806b06161e0413585c91416593c05085a90c22107406d83fd0df21f340288e6c811b007c0f1826b013e0b6c015818104fa305a00fc26b0792045c00f808d0056027e02895b8811b0a2c1e480090f025424421883f108221144468837241e21fc43a80f319c20aec1ea84e3011a030ca6786110df2135c260809f009d030e3848a0a811b111414a828b0e76148404485770ae2023204fd53f09c611149d583e104c619849b6821103f6144200fc11707920a2ca5d800900820bb404f811700820bb41e4828b0056001449380890c7a007a04fc78103d1015ea288252808b5144222403da8a22fca004c009098213440c78a5c8013011452e895708ba012400483e10a1a027a004cb25008a2974024845d25b220fc41b88431062002401e8057163e030c9ee820904961d4c58e40c3808a001452e4057808a297400480c309b2549409a91750806015c3628380818701144e98a5c813f2c6c20f8008808b012422e80c303c6002401e873502fe011498d8325013e2c7c360841f09ae2c6c98f86f9015216bc28694b90c5e0f841c2955d2a15027e0228b0b0092117496c883f106e4eac33e80c3065e211443a8009007a1cd44818905013e107c58d9683086a4f141f188ba808b012422e803d013e514458f92d9108a21d44818905008a1c1435686b10d6a0a8445d9710808b012422e803d013e514458f890325b2211443a918703c600241d287351266330420f8b1b015216bca5c83a1176e47841f283e3008a156c04a843f2825030e024845d03c600241d2803d0e6a240c4828137046603445859451163e035496c883f1082483c0a58a5d1dee058493780950126014400780c30e0e35746ab8cf91266100408c8d4a8297012422e80d525b2210443f80d11616514458f803d111e167c59240d581a22c2ca288b1f098e131452e888f164903460a58a5d09a2012401e873508ba052c52e815f0686078c00483a51206241496c88b1262220fc42280950126461c06880c381861d8c06a897c8297052c4ab8b24829700f422e86af126d002601e866b08ba0124135964f00120104311803c8013012401e8b1908ba078c0a581e905b600240b6414b94ba05c458e8049007a19ac1358b1902d62c9422e8d3915b2548c41f883710862044185814b070a0e5c20883af04c6134413081fb0df2144426b95c7163e2c2c33e84532c9d05c6024803d0cd609ac58c816b164a117469c8ad92a46210c446883103c6119cacd87ed05b6184437c80e312c20e1499488a50ca505ae024803d0cd609ac4ba845c81a34784298403d82ee117401e8b1902fa2c940688b1d02d601840b88a5d09a6012439d93cd1082483c41f87db108620a4b538b1b03c62eec58f817500820c04a288b0b27aa4acc2c58a1a82eb13b48f58b0b085a3f9a0b8c17d164a00acadc80b700824ba4585403d81a22c740bb845d0092124c06082db05f60c0457e8041007a297405b8b0b2ac21f5c8f79656807b14c40688b1d02ee124c06082fb15fa046c1a2804908ba078c39d80a90a4e2c943a0803d239a2c7a068c1772d5210b435d83850922048c22e804903c6595c41f8841103a20dc907949f16360c840b5817d00c22c940688a5d229e571458f817125665144585417182ee124407c817502e2189c0b9804110a25a420bac45d009220a4421965682e305dcb54842d09221174024846102e2595ca458d1d10822c6c382887f064248f40b5806100be5a446b3417182ee1aec1c2845d0092595c41f881d293e) (ReplayFast.packedGroup 6 0x5a4222831d0c1203a40e488ec80bf4c940d9932d083e0f4201bc02f004a007c02f80a1041200da02fc5c900c200da022c03119d900de249805e805f009401683c5003e0a2c0f1841f0552526403080b70496051a012c02d1baa00940bf802d078a00242738843108a20444189187006e094402789911326158c0f1806b13aa01e4036960b0b924ee41da87090b5a028c017936128c21dc4219838e806f0f14273884510ea20fc41b88431022009400f800900c606a40ec81e3006e0a2c04480450ac63384992806107aa0f841d98403070a038a031c3c509ce211443a9187004a05fc00f800900c601b4145808919c20f5403b8061008901de004828b0ac64ee41c280e31bae3b741a58ee480db01ac0634063878a139c4229187107e20dc42188110012018c145819500d61ab48f080cb055202840d980a7094a128c15e83e10b9610741c283b10e42114c9574063878a139c4228875107e20dc00485632b92582c2d7803d0a421414044809b00a61dc48db958b286e10d4396403d8ac6582c2d585af09ce211443a82a11086204403585c9076a06cc05184a526c21a2c5fe402582fe00b41e2801f00120f240c089811306078c023945d1826595c356935d16ce0c2c202803d00c6166c01283c90302595c41f883703c6060c0d992e5085a02dcb548bf1290a3042012c4052cae21148c3807926ba01b425283e117fa1bec40d87b50ef25304676802500ce11e470684011c0901b60d9816702ca1724033946080c700240c083c92cae211443a8053061610140f1934b0b3216ac2d6806300da446ca3d915480db260c4c083fd0802440c30a936317f9018e76684011dcd014e2ae859d0bad00f61e481812cae211443a803d0a3214742eb403d87920604b2b883f106e1ab40f1817f007a060c64081b30146220425292e50ff6115400291b7284e3a2a01ec49b0106021c252402d801200b401e805302de01ac0f183c5030213bc9ae8841241e20fc3ed8047130626040318067155201b4a288bf080db134c39992b323524f5406b838c80a700f40168061078a007c004828b01120f242b180450f020a542bb84ef2c16210c42085b11022483c1ea83bb28a20e1422283af1436117c9594045805602dcadc844525d2010201ec045007a014c14a40018002010201ec045007a014c141818301520232022c03d008a065404481830152107c6114045807a01149d284d3083e05fc1e28077274606cc987403d807a04da02bc3c5032a02245b98b912cad00f61e28053005a00f40138497083e015c141806d1555015e03d81d30386015c0ca407b80a600f4049841f005a1e040138497078a002403d8c230b5e1034b7d8d1d0b0e3f642ae91a080f7107c1e2878109de211443a884110fe483c0168009007a018c00f849300c2134c0038d1d0542522c2d68987131201dc9c080a50b5645ec03d8040814b5144b48971917e501ee07d861723d9001e00f849300c200242a88225000e0c0417d8041066e01ec8bf95a680f748c41ef403d8f02002414582950aee107c1e885af2df600f4a38406d83c616bc20696fb0e523f62029c053003d00b6016807b00da05bc1e29499011b107c555406d826e0f1403d949903c600b400484ef108a461c06580a102de2aa41418aab2772172c1c2806c80f700b40b78294805b0f1400481df005a0a2c044939f108a21d403d83c90ac6204c670838507760f5203dc02d008b02249cf884510ea0a2c0ef8009026e107c1e885af2df6259401ec28b0aaa02242ce82330a4201148d48a1b014a0e32016c3c52932077c00484ef108a461c06580a7005a06546118b7307d6107c37d8047070a158c409402d83be007c004802d078a526403d84d309de21148c380c7012a032c05181b5036601e443a8843106205fc20f82a9130e01dc458808d2c1635fc15087090b5616b42ce938128da11cc60d848d08be00f41ed83cd1c9102362a8803c80ef5144b10403da932107c2498173143600f2016c1df078a13bc42291870196029c0d980c7001201e4420920f1086204403b802d011a158c1d882bd070a0eea046c1810aba15544c1817f28a22fc45ef91a9014a286a016c4d3012a05fc004836b0a3202342b1898106fe1fec016948328a2142a046c1d300af5be402b407789a6007c1e281df09de21148c380cb014e002403c949900ee0c2c26981df09de21148c380cb0146029c0da80a1018e210c4148831046a0e1440981812c1635fc38485ab0b5a11d4608808d030216744c184d32d5251442168bf108c246a4052c615115502360c0859d1306260404a81c103261fec016874f0c2a10e423140778b52519415485cb057901b611a830a805305f400fc0770e76007c004808d005226744cf81170be630bc26192d9107e4d7440e883716e201b42ae8555014a048405a8c29255210bc5fc81b1070a030c61080bd0df627141f0927f1565030e21784c325b221148c3807910ea20fc41b873b23c22edc28693c500ce021c07784cb09460594a3040b5822e123c39c939522923082052c00900ee007c04685f30e76045c0148c2f09864b649ae8b7100da15542ae884510ea20fc40e88431062267c4ce8bdd068a09346148123091e029461085af293e0e1424493c501de20b2036c117005230bc26192d9108a21d441f8837108620c4a4582a11842)))) (q (q (ReplayFast.packedGroup 6 0x91a02ac3d7006101161cf8f9f048500c60028045026e00bc018800902fa137c18580bd07d652f439e890100721f9a029c00726364aaa022c031001207d43204031806201c4260802f000a4b6c6848245030201141c383610622095c2b085b12d0101160238181007a05dc9ba8b76807b011c0c0803d0ac20cb201ecd7f025a593a018c4c1005e04dc003803102fa0b3ca5140318982001426f94510a164aaa017c045007a00148c08031005e15142a6854100a6106418f4053892a0e5c1854045877e00c201ec13f000a17ea018c041000a04fc0188493083e04ec1228035800e07ac9b44031806204fc0a28005230200e407485fb0d9e08fc02a8187259900c6018803501ee04da01acd09001100c60749227006a05140a18005253604dcb188d092de6381c0188606806b489c0a18145048a4a6c0028039006a0c7492d81c701ce4e9a01ac0410fde0c5c018d185001500be20c9562805b0e948588eb51fea42cc28a808509360f2c8434025856a0102004c009005e001c01282ef2c550096017802d0f02002401a8049004a00c4384960a806300d43c094ce804b00bc003802d0012009401e804103d600c201ec025074a0124017802d001200d4a5d803d00164c6ca2895fd008a1b7c3074045800e4044b15403d804a0e94004802f005a00d4a5d84e3049d009630883a5009200bc0038137005a1e0400480352976009417582e500821be400584c1257a282c41f87050b5e20dc0228a61007a2962022c00705d601041728137064e0d7401e960d120203241f08795160500f6aa3896105b6229442d84e12a7e07e40fd810b0a220fdc0884025804a35ba018c04900a60102017c04508da00c40168009006a0e94a5d802f06ca0bdc17e803d00be0184308805680c3010404e95472d8213d202fc3a529760024016804508da00d4005802f05ee0bf401e804106ca051402f8611051e551c153905e80bf002401680450062015e024803503d2593c0ef8480805f0024022802d005d014e0f4861f03be29aa022c051008a0104018802d001200d493e824500a6086406a827e80a707a40d681e307da16c416287b7013209dc0ff96d101bd0116018802d001200d41d294bb25b60bf48578e2d00d60914005804501560fb413f86df08fd01160ef81e9125a08b2018c3a505b60674004803105da0104022810f020e4b6c02882db03de0e94099849500a60aac8f34053805a0e94a5d8245009f0c2c49d81d7009e085c8a285070a1245fc27f80db07de49cc235404f825605e40624045801200c4176804100a20b6c1d281f90c760c2a01ec049006a00f41448d392c9e4f3401b86dd25dd00f602480352e0e1ff430788430e1216c44468297025a00de1228ae480630b6c0168009005f58c40248035229e091401782cd1a722b92017c0350c3a01243fe964f0b62122a016c08b074a00140158051096500a6a25945109c619e4a518a9105c60cd45f7401f8ade1dfa004c177001204dc00f857d005200b40178177003e15f4a3881df09d21c142d485b1162220fc17f883700d600dc2e483850142107411a83e124022e0a017c01f09a200b61378d3914f100a6004808b026d007e1248237014e01ac0f180cb230e211425a84e90e8a130437b86c103e2131c4ab81a0801305dc00f8245000e4da493d82e32ba200240f081a109c60c9c16c401f874a00a400f824501ee05dc00382e324f600240ff80070afa05dca8495d110861ea4016824109c616ea016c06b044d00a612285f2803f4da4122801e804b01243f981768013001c0f5804105b6027a003c029005e0f140128781005a1f34275883f103a007c0048007032a26944d18ab500ae30c40188c2b2d521aec07a838525aa527c8bf94bd184500c6422918700f221d441f8837099649fc06982a10d62163c2ae85550ac6030c4974007804a00b426f83c50f021f342758845230e002400f802f00f221d4421883100620944557899113264d745b68007007a104435d8c25083e304c0cc806d2b92158c04a94710e1210cc0ae8051089d00f601680250f020f1400487cd09d600bc128935d16da1bec1c28037083e304a01bc06b2771001e0168025155e094401783c50f021f340048c1d13aa5264a458007182500c601783c5004a1e0401687cd09d6211443a9187107e20dc40e801f001200c414188e1007a0f8401b8aab176e52649e2948b293e0f940338044807b1cb4216842f2d522ab201bc78109d60a0c9ae8a71108a461c37d838501a62ab41c88aa9007a01b2018c6ad005e0f140128781005a1f342758845230e210443f920f107e20dc40e801f00124c9cae283e1085a5aa419d935d25f2195421b898d16d601040188c1b006e2fd450d8457256500de69f890080632edca4c948b293e0f9404a856c805f0f140128781005a1f34275883f106e007c044804f052a018cae24025804a05fc01683c5001200bc01b85210a0a022402785db09ce210c41f88451052207441b887500a6017c20f83d10b5e0f941f185d912ca155409b823300c200c403b879726e61de404d8e9a80ef10d430a846080630f2c20083cf09323b7473291290136009c0184061806e002400f83c502fe00940178089005a013c2ed84e7107e207441b805f06f60e9420f83d107ca211443a8053093601849728063885a5aa40a4406182b6) (ReplayFast.packedGroup 6 0x453c96c402d83be01242d8802d00921cec2d8834700af0b3414484850c9a015c41f93df10a610a4356945100fd0176024873b002616c404581ef068e0bdc03c8d09037a48140bb870f26da07fca75955d00ba077c03d82cd051210a425388950d5e192c90e407b809216c4016405d809216c402e407985ee017a02ec481005b14e49869656803f58c417b82db02fa11b40bb8745002601242d8808b068e00b4240848503be193400f8057108620fc44688530d521bcc3089196803f1304263801e80af48b4024402dac620bdc16d817d02ee012400980a72d2e015c016836d268a107c4874057809207cc0fb88fb0f721f54aeb402d80924b6c0be81770e8a004c2d8805d005a015cb88405d8092029c0c1402d82fa1d141d2802d00af13045b4402d814e16c496c946512c620fc28a8553242a1f6c00cc2f9245d004e09b8057011607bc00982db06d20bf40048041003200b40a0814500ba018e037813b059617ea02ecb7714e6018c93e402d826e004c016805705b60da417e80410116184403c80ff001a0cac05f805d045500ce28782fd135a00241b281ef01160144114852f017e2da43ac80110e32135c92280330162569a016c13700260bf402082f7005a01ec799903480f701bc4c2402d802601bc02b8013029a006409b82fd00820da4004836505ee07bc045871d06e618d4304809d00c6123c016841f0711018e5bb8561030100b6221925f0af624ac2f5841f00f50066009870300a2004c1b483dd08620bd409b81ef00324ce43ac87ea8033004c09b82fd244d004e09b81ef011658c401682f50862018c68483dd240a1c3404180510396055490680130032499c19c8e58810704dc0168d09125101d621880e11fc649e412d4063805a10c409b81ef00be018c01780e100a2053c64c8d0907b9018e09b802d00c634241e3406383da00b6031802d00ea04dc0f7819d003605540ab92310072194467e88ee80eb04dc684807480f72d545bc8a73053e2d7203ac07b008204dcb18808b00ae002403a407b805e04dcb1881ef00ae0f6487d927901c213f479992312af101d65aa8b7716f229cc16f924e805b014403a81371a120024b18808b00ae07e474c807b276a055463988d30e7a00b4308807909be4a34243896b044a4daa03cc21907da292c53c402d9d3201e405d86e32c0a062c10c8a7b07da29cc53c802d2cae1b7c2ea407ba4560aac0298079825e37cc0268589298246c443187c700ef37fc112821f1fb901d609b81ef1a12002403196310116015c9f1821709fa14249199279006e43540368b7706c24f5c01e406dabc6499c1e58dc11bf608941ab4063826e07bc090805f240a1c3c16a8051055622da02fc05f00a222da02fc02f23be01d4045834c80bb1d745b14057826e022c52a848b03c6012439d84d109d647bc02b8d0925b605dc57280cd0c3a166456b964f0ba206f456a80cf0d5a514456f4057891601240f1873b0116295426884eb10862234414804101fe049c6848095012605dc311964f0166119423185130ab62b541bd837f085a2b6cb87841f15ca18f456e87d1066e0c3c0568104800b015c17a83db07ae16d42b985a7000a489c1f3801904ce4b42002cd0907b60f5c02b8091026e48cc19180c1000a001c0be85b5244e00e420f87e70aa257442b8839500ba12dc13d968305c6133c54d405d980a0c4a02bc43107ae3df468483db25c608c2002c0050b69015682e90dd22ae455415f901a807700ec004403780aa00c40a184c1005e00140a28037007248ac07481fb020e015c05d80530732155c02f84df092e05e425584ad00ba08bc02c8245042e14b4031806d1fea3fcc7f68fe11fe23f6c28a86df06de07dc659406d80da0f042a3909480db0e941e5909d1fb61b7c15f835b2051018e83a800b1d523fa483b902720da41ac2f7879c80bf130496d8059a946001a02bc031092600bc083813f026607ec074922b007200dc0a2800500aa050c026805700b24a6c432805f0982137ca28897900c5016600c84930982590c1cc80590cde137ca2884ab095a25e4117843d00c7001c12292050e56008e031802305ce085413b827b1529018e031832f00ce0b9c0ac82c127522e1a033c18d058e4ea45ac406383be13ac41f921500c60b9c2288b51047a02bc5e7406395322d8c22682d9271e47f202bc031092600bc083813f03f603a401c8037028a00140a184c101f223ac367805707321cf42ab84df011e4b6c117800715220bbc171818917a5015e0178107245600e402b805fa5b6551c23b4057806e00c40a2814300aa37f46f9803901d21b3c09f802f11d60134249848f020e48ac00284df12f2125c0bc83f3000e4c74902870d2a6214242f483a3079616043cc80570dbe0afc4af9261209a14cc82a4057878237fc2a3821f1f99014e05d960500a6088c85890af205e0afc7f840539f4e3e647c982bf1f5100de0188493091e00bc0878145000a015407c80e903f610042c0817708da0e94260841f07fa145c01b92a325b6001c08694a303120d7a01bc4c109be5a640298245006e012484997070ffa521c8f78057091610a42e986af0211015eb8391ef107e01248498fd503c6015c52c80cd15f5015e024859b0aa60d1432680cf27be0e7435588ff0326416a01bcb3b14d62c241668b17006e4a540ef811b02be)) (q (ReplayFast.packedGroup 6 0x49e402e815500de08341e5957880cf01bc223954c803b0074249800f0d4648ac00e800f00a2045202fc3d325a100661198018809f0a14119805e808b08cc02740438466019a009c0450025008e1198022805f0a14017404180860102049c285012d02460098d6b0081023e142849c811b13cc0094087850a0b22042c2850ca1020e14285f480ff0a1487d407b89c6010203cc285244d01be15b804080d334340204063850a54ca030ce630081017611984fc80b75a440204059850a150a02bc2330a6d01569da804080974b6c02040498486004a01fc2ad008100ee1558040806b07ec0204033820e0102015c1f9008100a60878040803f3aa40138ea91fd2002c83a906929821454a14401d803a007c00b8040803f003c01583d902da00740fd81371ad6007c099803701d20ad42ab86f9005224e4ae7808f24d900a6003835f00524ae200fc00f00560f6409b8d6b000e07ec0b6801d24f2007c118851f011209cc1af92b9122600ca00fc02b07b2003c93c81371ad607e40fd816d003a00d4090953f003d00d6003835f25724aec014925326560bbc1718bd28053001c1af833520220bbc014401f841e09c4070801f01b900ae015805107be003c91992e302aa13940e7801d000e005c91580410556041c18e83930106016c118835f2a8e13449558033800e25e498d402b801e01449198155039e48c4155922b0a5610041fd86f9097a2b2c02a401f80f214fa00ed369000d005e0f58006801f014400b805d001d005e00b808b001d005e0008285001e0bdc38e801702fa0d940068245005600bc09c801f003a125401982030a520ea49048459082e1c8a019c2f702fa0a14aa396c100c20a94094847109e201a4778402b801e000414282f70e3a005c0be86d1001a01bc0c08365005603e4915922508fa5b04281927321a611c46e38033084a15841958c00806713ec8898e672c124072015c00f00020a1417b871d002e05f4037800d06c648e499c925300ae007423880332069007e0be8b68803b05f401f4017801e0c0c000800d001e0d8c1b2806f050a007c00e802f0c7a005cb2084f11c0e002a00ec00f0a1e003c000800d00de0a1400e8039061a044c70380fc803b011c16d8759003a4d5200fc047050a007c017850f050a100c18580db082a104c64382c906e240dc19b8424803f0a1431e82850eca100c18584150bf50076142831b066e187c12b8e17156d003e007800d00020b6c0158957000e54ac02340178c7a0a4a007c00d00020a14007802f026204f400b803b1ca600e411d4017801a0b6c00f800f027a0004142834f01f2003400b922b007203a42fd8137060a258400e4017850a565c16d952f05461f3c00387f10091003e00680011b4a00d4004836905f6003c248869509e61f2a007d3391ca6005c0074035801a000416d8007006a05f412a4035800e1e04142842b001656cc346401f82fa0954003400fa2fe08c2006c051001a022c0008285001e003401782db00b20692007c353001b00d41b2804b00020a14249800d0a52091420f845a801b00040258035003e01bc142802f001a003c1068372803f091400f40358002012c249803480af03b49e3404b80ae0d8c0258001050a018a025c0570606015c025800d000201bc1ef836506c60a1499c82f70eb2054437492470592091400f800f0ab2112c8d98824801f027400782a507820a64ac780698446377a007c00f04463e6c7db405785b60164025c001050a012c1b1805700c7091403140578002012c1b2836300de0a1418187590dd2491c5b482850ab21d92025c04b026e0034000813100de01a4915922500720f7c27f805706ee11dc075921a80af03e409b8007050a0b6c182805700f6012412c829a80af04dc16d80850df2579c308805700fd0216003828506660cc4ab683f10a8612742b094bd28ce2b12025c137001a000414293390a3e0214043868f00de08c48da852907be1c6400885910095022619187190461021e308923900020a1431e807f85b6001c3c091e50fe21f3c142931f24a61d2c12c829d071655ac03f8324810b01bc3b2400d80020a140068085010d01662608058810f130416d8058801b00340008285010b0bdc38e400d80de00041428085005e003434a817d010d0036003828500de00bc16d8089040602fc006856911860e2a044c2850df2021e8f48636810b01bc1ef917f23be01bc1ef917f05f601bc1ef92c501e215340008285010a00e409e8426810b01bc1ef8765050a2ec43008dab0ff1020e96282d280ff1cd40cd407ba6ce02e423d4079922620941fe82630cc100f60bb91db007a0e1a006c6f1001901ce1ee800507f10176181800880af071c118404986b2517c0ee4043826e0024167402d848a004a00fc1370033022c1d280130092007c39d805d005a120453588d711aa29640f18d0902ee006452d914f0af1006632681e30b62029c39d83470d5e4f7c35991bb0b0621f43bd87bd0ab6154c3f093050032032a016c01f00ba004c68481df00921cec2d8808b068e05dc02b808b005a077c02485b1074a029c03c84d3273e0334b8894a512c620fc2cd8095008601cc90a87672a0a08e203cc049014e07cc0ef873b0b620e941a3892316121934103820500f220fc42292150fb6214c8c3887504720a8498280cb27c2156c17840798092) (q (ReplayFast.packedGroup 5 0x1400494bb00a2000c0b6800b0176001c0a98da5003e00346aa8424801b42bc759800d1fe10016028800302da002c05d800102fa34240038153000a011c00880911b4a004c00f850b066a514455c84c9294500166848153000e05f4028800302da002c05d8001002a0f4c0078005011e01ac02c40159a12054c0058051000600040488da50026008404684911bf100461e980510176001c0a9834106663aa483a8fe9003e41a42a8807900ca1b8a006c0510176009ca6087b30eee200c0e090830802530c854400b80a2000c000816d001a0f4c00780110012005cb18802d009e002c03182ed113100460be8d09000e054c174808f000a5702007c52508620fe47cf947f00f232a4070801519750036028800302da0004015800d001e52ec0209631033a00b40f792050e1e00f400886a10c8200cc09980448023014445b803b00c1002e026832d0015003e0068051000605b40008d0902fa001c0a980910026570402382e3009a4b0403d850a801b000402880091a12054c6d280030122004c002800702fa05b400782e300220064a2886091596003200ccbd5066a0ca45474011800201440048d0902a63694001809100264b5401d803f00b61244033400f8002014400481531b4a00140be800302da4c6c8a794510c12003626f96a9011a0402002d5771a021244046400380a2003c000807102a616f4b2693390025000600183db000610c4006800100f2000a000c00500060004006802907ae07bcaf1807305ea082c1fe8278801b00040018073000a000400181ef116e48143868074800b000c1ed800300020014250800d00f20e6c0a98c73009100360008003000a12841cd823102a60242000c00d1a12000c1eb8003001a0004a3f83b72c9a0e6c1b28363005a107c02b80872069003600183db0006593400182c300060004a3f8011001a0edc34d82f505f64ce491c805f0112024c9aa400d80060f5c99c84a1073608c2001c051001a000c00d801d03de00bc97180e524660f4c01c808507260f7a001c01b004a0074006801b06a207bc025802d003248143878003114a00ec029804d00ee04bc6f986df0a360afc90b886d0fd20cf402182011f3a08946fa4003803a00340f792050e1e00b400c801b00760184001805d0a1248cc01b806c80370074045801b00460074016800d009e07bc0aa927918e658c40a7807f023a038465d80830d8e0c8a011c051003a00b40068d0903de055493c804b149a015400c920500ba047c395870d006a00ac74c806911a6020403783bd079601f4026863b004501f61d2807d0dc65394b0294d90316126a037c01d001a07bc0168019149a) (ReplayFast.packedGroup 0 0x14004800100a2000c00580072c62067402386a1245600c40b140078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35670 : (runProg 6 (evenMask 217) (s35670,get4 s35670 0) p35670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h48 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35670 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R Z7445 u85 85),(R u1 Z4 1)⟩,⟨Z922,(R Z4783 u84 84),Z922,Z922⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5670,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6781 u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,Z3841,Z7648,Z194⟩,⟨(R Z1286 u81 81),Z5105,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2235,(R Z6052 u70 70),Z2235,Z2235⟩,⟨Z3100,(R Z6893 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u42 Z479 42),(R Z4208 u84 84),Z7745,(R u42 Z479 42)⟩,⟨(R u76 Z1436 76),(R Z5239 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2526 113),(R Z6312 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R Z7070 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z676,Z4513,Z676,Z676⟩,⟨(R u102 Z1750 102),Z5487,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2698 u84 84),Z6568,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3397,(R Z7164 u44 44),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R (R Z7482 u44 44) u85 85),(R u65 Z32 65)⟩,⟨Z979,Z4827,Z979,Z979⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5730,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u42 Z2979 42),Z6819,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z300,Z3879,(R Z7678 u44 44),Z300⟩,⟨(R Z1313 u18 18),Z5130,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2317 u47 47),Z6108,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3120,(R (R Z6960 u70 70) u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4248 u84 84),Z7767,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1496 u94 94),(R Z5265 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2569 113),Z6414,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3258 127),(R Z7102 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4548,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1815,Z5536,Z1815,Z1815⟩,⟨(R (R Z2776 u22 22) u38 38),Z6672,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3500,(R Z7332 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,Z7591,(R u1 Z90 1)⟩,⟨(R u88 Z1162 88),Z4857,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2122,Z5786,Z2122,Z2122⟩,⟨(R Z3016 u106 106),(R (R Z6837 u94 94) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z353,Z3992,(R (R Z7695 u94 94) u118 118),Z353⟩,⟨Z1363,Z5169,Z1363,Z1363⟩,⟨Z2348,(R Z6150 u44 44),Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R Z6992 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4379,Z7816,(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5310 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6476 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),(R Z7120 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4676,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1850 104),Z5579,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2841 127),Z6708,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3543,Z7359,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R Z7626 u44 44),Z141⟩,⟨Z1251,(R Z5065 u84 84),Z1251,Z1251⟩,⟨(R (R u42 Z2157 42) u44 44),Z5994,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u127 Z3057 127),Z6871,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4145,(R (R (R Z7725 u44 44) u94 94) u118 118),(R u1 Z426 1)⟩,⟨Z1398,(R Z5219 u84 84),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4428,Z7850,(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),Z5451,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2665,(R (R Z6528 u94 94) u118 118),Z2665,Z2665⟩,⟨Z3326,Z7139,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),Z4757,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z5612,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6736,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3596,(R Z7411 u85 85),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R Z7450 u85 85),(R u1 Z8 1)⟩,⟨Z938,Z4803,Z938,Z938⟩,⟨Z1990,Z5705,Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R Z6785 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3854,(R Z7655 u44 44),(R u1 Z211 1)⟩,⟨Z1291,Z5112,Z1291,Z1291⟩,⟨Z2240,(R Z6062 u70 70),Z2240,Z2240⟩,⟨Z3107,(R Z6898 u70 70),Z3107,Z3107⟩⟩,⟨⟨Z491,(R Z4213 u84 84),Z7755,Z491⟩,⟨Z1452,(R Z5246 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R (R Z6330 u44 44) u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z7074 u85 85),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z686,Z4523,Z686,Z686⟩,⟨Z1782,Z5509,Z1782,Z1782⟩,⟨(R u49 Z2707 49),Z6590,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3415,(R Z7168 u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7568,(R u1 Z37 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z4836,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5741,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2987,(R Z6824 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z309 15),Z3884,Z7682,(R u15 Z309 15)⟩,⟨Z1318,Z5138,Z1318,Z1318⟩,⟨Z2327,Z6120,Z2327,Z2327⟩,⟨Z3124,(R (R Z6971 u70 70) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),Z4320,(R Z7787 u44 44),(R u79 Z555 79)⟩,⟨Z1504,(R Z5271 u84 84),Z1504,Z1504⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6436,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3263 127),Z7106,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4560,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,Z5541,Z1822,Z1822⟩,⟨Z2806,(R (R Z6681 u44 44) u118 118),Z2806,Z2806⟩,⟨Z3510,Z7342,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R Z7595 u118 118),(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4867,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2134 u106 106),Z5868,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3023 63),(R Z6843 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4008,(R Z7702 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,Z5185,Z1370,Z1370⟩,⟨(R u42 Z2354 42),Z6160,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3164 127),(R Z6997 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4384,(R Z7836 u44 44),(R u76 Z609 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5421,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6492,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3297 127),(R Z7125 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4700,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1854,Z5586,Z1854,Z1854⟩,⟨(R u127 Z2850 127),(R Z6715 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3561,Z7367,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z157,Z3814,(R Z7633 u94 94),Z157⟩,⟨Z1259,(R Z5071 u84 84),Z1259,Z1259⟩,⟨Z2203,Z6016,Z2203,Z2203⟩,⟨Z3068,(R (R Z6876 u44 44) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4168,(R Z7729 u94 94),(R u65 Z440 65)⟩,⟨Z1405,(R Z5223 u84 84),Z1405,Z1405⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6280,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3201,(R Z7033 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),Z4452,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,Z5456,Z1659,Z1659⟩,⟨Z2669,Z6534,Z2669,Z2669⟩,⟨Z3352,(R Z7143 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z786 79),Z4766,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),Z5630,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z6742,Z2912,Z2912⟩,⟨Z3604,(R (R Z7423 u85 85) u94 94),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R Z7458 u85 85),(R u65 Z19 65)⟩,⟨Z961,Z4815,Z961,Z961⟩,⟨(R u104 Z2004 104),Z5711,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,Z6806,Z2965,Z2965⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3863,(R Z7662 u44 44),(R (R Z244 u70 70) u85 85)⟩,⟨Z1298,Z5116,Z1298,Z1298⟩,⟨(R u76 Z2278 76),(R (R Z6084 u44 44) u70 70),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3111,(R (R Z6921 u70 70) u94 94),Z3111,Z3111⟩⟩,⟨⟨Z502,(R Z4224 u84 84),(R Z7759 u44 44),Z502⟩,⟨Z1464,(R Z5252 u84 84),Z1464,Z1464⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6342 u85 85) u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3250 127),(R (R Z7080 u85 85) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,Z4533,Z691,Z691⟩,⟨Z1796,Z5520,Z1796,Z1796⟩,⟨(R u49 Z2718 49),(R Z6624 u118 118),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3452,(R Z7172 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7577,(R u1 Z44 1)⟩,⟨(R Z1048 u22 22),Z4844,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2086 42),Z5746,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3002,Z6828,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),Z3914,Z7686,(R u79 Z328 79)⟩,⟨(R u82 Z1328 82),Z5145,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2339,(R Z6126 u94 94),Z2339,Z2339⟩,⟨(R u63 Z3136 63),(R Z6978 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4348,Z7791,(R u76 Z594 76)⟩,⟨Z1512,(R Z5276 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2596 49),Z6446,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7112,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4585,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5549,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),(R Z6686 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3522,(R Z7349 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,Z7602,(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4902,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2143 42),Z5960,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3031 63),Z6847,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4044,(R Z7711 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1388,Z5192,Z1388,Z1388⟩,⟨(R u48 (R u42 Z2361 42) 48),Z6165,(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨Z3177,(R (R Z7004 u44 44) u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z613 76),Z4409,Z7841,(R u76 Z613 76)⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨Z2647,(R Z6498 u94 94),Z2647,Z2647⟩,⟨Z3318,Z7129,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z4724,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1858,Z5595,Z1858,Z1858⟩,⟨Z2860,(R Z6721 u70 70),Z2860,Z2860⟩,⟨Z3572,(R Z7388 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3826,(R Z7639 u94 94),Z164⟩,⟨Z1264,Z5091,Z1264,Z1264⟩,⟨(R (R Z2211 u44 44) u47 47),Z6026,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3086,(R Z6881 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),Z4188,Z7733,(R u65 Z449 65)⟩,⟨Z1421,(R Z5229 u84 84),Z1421,Z1421⟩,⟨(R u49 Z2510 49),Z6290,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3224 u118 118),Z7055,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4472,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2679,Z6548,Z2679,Z2679⟩,⟨Z3372,(R Z7150 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z792 79),(R Z4771 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),Z5653,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2926 49),Z6747,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3616,(R Z7431 u85 85),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7478 u85 85),(R u65 Z24 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4823,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2010 104),Z5716,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u42 Z2975 42),Z6812,(R u42 Z2975 42),(R u42 Z2975 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3869,Z7674,(R (R Z270 u22 22) u38 38)⟩,⟨Z1307,Z5125,Z1307,Z1307⟩,⟨Z2300,(R (R Z6096 u70 70) u118 118),Z2300,Z2300⟩,⟨Z3116,(R Z6929 u70 70),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z525 15),(R Z4243 u84 84),Z7763,(R u15 Z525 15)⟩,⟨Z1473,(R Z5258 u84 84),Z1473,Z1473⟩,⟨(R u49 Z2544 49),(R Z6406 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),Z7097,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,Z4543,Z704,Z704⟩,⟨Z1809,Z5530,Z1809,Z1809⟩,⟨(R (R Z2750 u85 85) u118 118),Z6660,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3462,Z7320,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3735,(R Z7585 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1153 u24 24),Z4851,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2093 42),Z5766,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R Z3012 u106 106),(R Z6833 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z3954,(R Z7691 u94 94),(R u79 Z343 79)⟩,⟨Z1341,Z5152,Z1341,Z1341⟩,⟨Z2343,Z6136,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R (R (R Z6987 u44 44) u70 70) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4368,(R Z7803 u44 44),(R u76 Z601 76)⟩,⟨(R Z1521 u22 22),(R Z5300 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2609 49),Z6454,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3271 63),(R Z7116 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4632,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1846,Z5565,Z1846,Z1846⟩,⟨(R u63 Z2826 63),(R Z6696 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3538,Z7353,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7619,(R u65 Z128 65)⟩,⟨Z1235,(R Z5060 u84 84),Z1235,Z1235⟩,⟨(R u42 Z2153 42),(R Z5986 u94 94),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3049 127),Z6855,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4124 u84 84),(R (R Z7721 u94 94) u118 118),(R u1 Z415 1)⟩,⟨Z1393,(R Z5211 u84 84),Z1393,Z1393⟩,⟨(R u102 Z2383 102),Z6242,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3188,(R (R Z7022 u44 44) u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u76 Z617 76),Z4417,(R (R Z7846 u44 44) u118 118),(R u76 Z617 76)⟩,⟨(R Z1627 u24 24),Z5442,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2656,(R Z6521 u94 94),Z2656,Z2656⟩,⟨Z3322,Z7134,Z3322,Z3322⟩⟩,⟨⟨Z758,Z4753,Z758,Z758⟩,⟨(R u104 Z1862 104),Z5600,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6728 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3579,Z7392,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3831,Z7643,(R u76 Z178 76)⟩,⟨Z1273,Z5100,Z1273,Z1273⟩,⟨Z2218,(R Z6038 u70 70),Z2218,Z2218⟩,⟨(R Z3095 u44 44),(R Z6888 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z459,(R Z4200 u84 84),(R Z7739 u118 118),Z459⟩,⟨Z1427,(R Z5234 u84 84),Z1427,Z1427⟩,⟨(R u49 Z2521 49),(R (R Z6305 u85 85) u94 94),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7063 u44 44),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4496,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5472,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2687,Z6560,Z2687,Z2687⟩,⟨Z3380,Z7160,Z3380,Z3380⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z4778 u84 84),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1923,Z5661,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6774 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3620,(R (R (R Z7439 u44 44) u85 85) u94 94),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7447 u85 85),(R u1 Z5 1)⟩,⟨Z924,Z4799,Z924,Z924⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5671,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u113 Z2947 113),(R (R Z6782 u85 85) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3842,Z7649,(R u1 Z199 1)⟩,⟨(R Z1287 u81 81),Z5107,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2236,(R Z6054 u70 70),Z2236,Z2236⟩,⟨Z3101,(R Z6895 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z480 u12 12),(R Z4209 u84 84),(R Z7746 u118 118),(R Z480 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5242 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2527 113),(R Z6314 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R (R Z7071 u85 85) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z679,Z4515,Z679,Z679⟩,⟨(R Z1762 u106 106),Z5501,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2699 u84 84),Z6580,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3399,(R (R Z7165 u44 44) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3686,(R Z7485 u85 85),(R (R u65 Z34 65) u81 81)⟩,⟨Z980,Z4828,Z980,Z980⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5731,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u42 Z2981 42),Z6820,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u15 Z302 15),Z3880,(R Z7679 u44 44),(R u15 Z302 15)⟩,⟨(R Z1314 u18 18),Z5135,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2318 u47 47),(R Z6110 u85 85),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3121,(R Z6961 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4251 u84 84),(R Z7768 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5266 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2570 113),Z6428,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3259 127),Z7103,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4549,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1817,Z5537,Z1817,Z1817⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6674 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3501,Z7333,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7592 u44 44),(R u1 Z91 1)⟩,⟨(R Z1181 u85 85),Z4858,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2130 u106 106),Z5787,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3017 u106 106),(R Z6838 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z354,Z4000,(R Z7696 u94 94),Z354⟩,⟨Z1364,Z5170,Z1364,Z1364⟩,⟨(R u48 (R u42 Z2349 42) 48),(R Z6152 u44 44),(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨(R u127 Z3154 127),(R Z6993 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4380,(R Z7833 u44 44),(R u76 Z606 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5311 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6482,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3292 127),(R Z7122 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1851 104),Z5580,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2846 127),(R Z6710 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3553,(R Z7360 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z147,Z3810,Z7629,Z147⟩,⟨Z1254,(R Z5067 u84 84),Z1254,Z1254⟩,⟨(R (R u42 Z2159 42) u44 44),Z6000,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u127 Z3061 127),Z6873,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z429,Z4148,(R (R Z7726 u44 44) u94 94),Z429⟩,⟨Z1399,(R Z5220 u84 84),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6260,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,(R (R Z7030 u44 44) u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),Z4432,(R Z7851 u118 118),(R u15 Z630 15)⟩,⟨(R u88 Z1649 88),Z5452,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2666,(R Z6529 u94 94),Z2666,Z2666⟩,⟨Z3327,(R Z7140 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4758,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1885,Z5614,Z1885,Z1885⟩,⟨(R u88 Z2903 88),(R Z6737 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3598,(R Z7413 u85 85),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R (R Z7451 u85 85) u118 118),(R u1 Z9 1)⟩,⟨Z940,Z4808,Z940,Z940⟩,⟨(R (R Z1999 u40 40) u47 47),Z5706,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2956 113),(R (R Z6788 u44 44) u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,Z7657,(R u1 Z213 1)⟩,⟨Z1292,Z5113,Z1292,Z1292⟩,⟨Z2241,(R Z6064 u70 70),Z2241,Z2241⟩,⟨Z3108,(R (R Z6899 u70 70) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u76 Z496 76),(R Z4215 u84 84),Z7756,(R u76 Z496 76)⟩,⟨Z1454,(R Z5247 u84 84),Z1454,Z1454⟩,⟨(R u113 Z2532 113),(R Z6334 u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7077 u44 44) u85 85),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z688,Z4524,Z688,Z688⟩,⟨Z1788,Z5510,Z1788,Z1788⟩,⟨(R u49 Z2712 49),(R Z6596 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3417,Z7169,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,Z7572,(R u1 Z39 1)⟩,⟨Z1038,Z4837,Z1038,Z1038⟩,⟨(R (R u104 Z2081 104) u112 112),Z5742,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2992,Z6825,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R Z7683 u118 118),(R u15 Z315 15)⟩,⟨(R u82 Z1322 82),Z5140,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2328,Z6122,Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R Z6972 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4328,(R Z7788 u44 44),(R u79 Z556 79)⟩,⟨Z1506,(R Z5272 u84 84),Z1506,Z1506⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6438,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3264,(R Z7107 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),Z4572,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,Z5545,Z1828,Z1828⟩,⟨(R u63 Z2808 63),(R (R Z6682 u44 44) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3517,(R Z7343 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,Z7596,(R u1 Z104 1)⟩,⟨(R u88 Z1216 88),Z4895,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2135,Z5872,Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6844,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4020,(R Z7704 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨(R u42 Z2355 42),(R Z6161 u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3165 127),(R Z6998 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4392,Z7837,(R u76 Z610 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5428,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6493 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3299 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4704,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1855 104),Z5587,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2852 127),(R Z6718 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3563,Z7369,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z160,Z3816,(R Z7634 u94 94),Z160⟩,⟨Z1260,(R Z5072 u84 84),Z1260,Z1260⟩,⟨Z2204,Z6018,Z2204,Z2204⟩,⟨Z3071,(R Z6877 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4172,(R (R Z7730 u94 94) u118 118),(R u65 Z441 65)⟩,⟨Z1407,(R Z5224 u84 84),Z1407,Z1407⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6282,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3203,(R (R Z7034 u70 70) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z645 79),Z4460,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5458,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2670,Z6536,Z2670,Z2670⟩,⟨Z3353,Z7144,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z787 79),Z4767,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1899 102),Z5650,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2914 49),Z6744,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3613,(R Z7424 u85 85),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7465 u85 85),(R u65 Z20 65)⟩,⟨Z963,Z4816,Z963,Z963⟩,⟨(R u104 Z2006 104),Z5712,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u42 Z2968 42),(R Z6807 u94 94),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z249,Z3864,Z7664,Z249⟩,⟨Z1300,Z5117,Z1300,Z1300⟩,⟨(R u76 Z2288 76),(R Z6088 u70 70),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3112,(R Z6922 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R Z510 u106 106),(R Z4232 u84 84),(R Z7760 u44 44),(R Z510 u106 106)⟩,⟨Z1465,(R Z5255 u84 84),Z1465,Z1465⟩,⟨Z2541,(R Z6346 u85 85),Z2541,Z2541⟩,⟨(R u127 Z3251 127),(R Z7081 u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4535,Z693,Z693⟩,⟨Z1798,Z5521,Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z6628,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3455,(R Z7295 u85 85),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R Z7578 u94 94),(R u65 Z63 65)⟩,⟨Z1129,Z4847,Z1129,Z1129⟩,⟨(R u42 Z2087 42),Z5750,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3004,(R Z6829 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z331 79),Z3926,(R Z7687 u118 118),(R u79 Z331 79)⟩,⟨(R u82 Z1329 82),Z5146,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2340,(R Z6128 u94 94),Z2340,Z2340⟩,⟨(R u63 Z3137 63),(R Z6979 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4352,(R Z7794 u118 118),(R u76 Z595 76)⟩,⟨Z1513,(R Z5289 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2597 49),Z6448,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3268 63),(R Z7113 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4587,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5550,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2820 63),(R Z6688 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3524,(R Z7350 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,Z7604,(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4903,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2144 42),(R Z5970 u85 85),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3036 63),(R Z6851 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z406,Z4048,(R (R Z7718 u44 44) u94 94),Z406⟩,⟨Z1389,(R Z5208 u84 84),Z1389,Z1389⟩,⟨(R u48 Z2364 48),Z6166,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3182,(R Z7006 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z614 76),Z4411,(R Z7843 u44 44),(R u76 Z614 76)⟩,⟨Z1618,Z5432,Z1618,Z1618⟩,⟨Z2652,(R Z6512 u94 94),Z2652,Z2652⟩,⟨Z3319,Z7131,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),Z4728,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1859,Z5596,Z1859,Z1859⟩,⟨Z2870,(R Z6722 u70 70),Z2870,Z2870⟩,⟨Z3575,(R Z7389 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3828,(R Z7640 u94 94),(R Z165 u12 12)⟩,⟨Z1265,Z5092,Z1265,Z1265⟩,⟨(R (R Z2212 u44 44) u47 47),Z6028,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3092 u44 44),Z6882,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4196 u84 84),Z7735,(R u65 Z450 65)⟩,⟨(R u76 Z1423 76),(R Z5230 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2511 49),Z6292,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7057 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4476,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5463,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2681,(R Z6552 u44 44),Z2681,Z2681⟩,⟨Z3375,Z7151,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4772 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1906 102),Z5655,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2927 49),(R Z6764 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3617,(R (R Z7432 u85 85) u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R (R Z7479 u44 44) u85 85),(R u65 Z25 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4824,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2013 104),Z5726,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2976,Z6815,Z2976,Z2976⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3873,Z7675,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1309 u18 18),Z5126,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2302,(R Z6098 u70 70),Z2302,Z2302⟩,⟨Z3117,(R (R Z6936 u70 70) u85 85),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z531 15),(R Z4244 u84 84),(R Z7764 u118 118),(R u15 Z531 15)⟩,⟨Z1492,(R Z5260 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z6408 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),Z7098,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,Z4544,Z710,Z710⟩,⟨Z1812,Z5531,Z1812,Z1812⟩,⟨Z2755,Z6664,Z2755,Z2755⟩,⟨Z3465,(R Z7321 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R Z7587 u94 94),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),Z4853,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2095,Z5778,Z2095,Z2095⟩,⟨Z3013,(R (R Z6834 u44 44) u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z344 79),Z3966,(R (R Z7692 u44 44) u94 94),(R u79 Z344 79)⟩,⟨Z1343,Z5154,Z1343,Z1343⟩,⟨Z2344,Z6140,Z2344,Z2344⟩,⟨Z3149,(R (R Z6989 u70 70) u94 94),Z3149,Z3149⟩⟩,⟨⟨(R u76 Z602 76),Z4372,(R Z7808 u44 44),(R u76 Z602 76)⟩,⟨(R Z1525 u22 22),(R Z5302 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2610 49),Z6456,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7117,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4640,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1847,Z5575,Z1847,Z1847⟩,⟨(R u127 Z2834 127),Z6700,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3539,Z7356,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,Z7622,(R u65 Z129 65)⟩,⟨Z1236,(R Z5061 u84 84),Z1236,Z1236⟩,⟨(R u42 Z2154 42),(R Z5988 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3050 127),Z6862,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4132,(R Z7722 u94 94),(R u1 Z420 1)⟩,⟨Z1394,(R Z5212 u84 84),Z1394,Z1394⟩,⟨Z2384,Z6246,Z2384,Z2384⟩,⟨Z3190,(R Z7026 u70 70),Z3190,Z3190⟩⟩,⟨⟨Z618,Z4419,(R Z7847 u44 44),Z618⟩,⟨(R Z1628 u24 24),Z5443,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2658,(R Z6522 u94 94),Z2658,Z2658⟩,⟨Z3323,(R Z7135 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z760 15),Z4754,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1863 104),Z5605,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6730 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3589,(R Z7395 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3832,Z7644,(R u76 Z182 76)⟩,⟨(R Z1282 u81 81),Z5101,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2219,(R (R Z6042 u70 70) u85 85),Z2219,Z2219⟩,⟨(R Z3096 u44 44),(R Z6889 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z465,(R Z4201 u84 84),Z7740,Z465⟩,⟨(R u76 Z1430 76),(R Z5235 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2522 49),(R (R Z6306 u85 85) u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7064,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4504,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z5482,Z1712,Z1712⟩,⟨(R Z2695 u84 84),(R Z6562 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3392,(R Z7161 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z4779 u84 84),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5662,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2935,Z6775,Z2935,Z2935⟩,⟨Z3632,(R (R Z7441 u85 85) u94 94),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R (R Z7448 u44 44) u85 85),(R u1 Z6 1)⟩,⟨Z934,Z4800,Z934,Z934⟩,⟨Z1977,Z5686,Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z6783 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7650 u118 118),(R u1 Z200 1)⟩,⟨Z1288,Z5109,Z1288,Z1288⟩,⟨Z2237,(R (R Z6058 u70 70) u94 94),Z2237,Z2237⟩,⟨Z3105,(R (R Z6896 u44 44) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z486 76),(R Z4211 u84 84),Z7747,(R u76 Z486 76)⟩,⟨(R Z1442 u84 84),(R Z5244 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2528 113),(R Z6318 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R Z7072 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z682,Z4516,Z682,Z682⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R Z6584 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3403,(R Z7166 u44 44),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R Z7487 u85 85),Z35⟩,⟨Z990,Z4832,Z990,Z990⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5738,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u42 Z2982 42),Z6821,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u15 Z305 15),Z3881,(R (R Z7680 u44 44) u118 118),(R u15 Z305 15)⟩,⟨(R u82 Z1316 82),Z5136,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2319 u47 47),(R Z6112 u85 85),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3122,(R Z6968 u70 70),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z550 79),(R Z4252 u84 84),(R Z7782 u44 44),(R u79 Z550 79)⟩,⟨Z1501,(R Z5267 u84 84),Z1501,Z1501⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6430 u44 44),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3260 127),Z7104,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4551,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1818,Z5539,Z1818,Z1818⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6676 u44 44),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3505,(R Z7338 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7593,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4865,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2131 u106 106),Z5788,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z6840,Z3018,Z3018⟩⟩,⟨⟨Z364,Z4005,(R Z7697 u94 94),Z364⟩,⟨Z1366,Z5171,Z1366,Z1366⟩,⟨(R u48 Z2351 48),Z6156,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3162 127),(R Z6995 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4381,(R Z7834 u44 44),(R u76 Z607 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5312 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6486 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3294 127),(R (R Z7123 u44 44) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1852,Z5584,Z1852,Z1852⟩,⟨(R u127 Z2847 127),(R Z6712 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3557,Z7361,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z148,Z3811,Z7631,Z148⟩,⟨Z1256,(R Z5068 u84 84),Z1256,Z1256⟩,⟨(R (R u42 Z2162 42) u44 44),Z6006,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u127 Z3062 127),(R Z6874 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4152,(R Z7727 u94 94),(R u65 Z434 65)⟩,⟨Z1401,(R Z5221 u84 84),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,(R Z7031 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z631 15),Z4440,(R Z7852 u118 118),(R u15 Z631 15)⟩,⟨(R u88 Z1650 88),Z5453,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2667,(R Z6530 u94 94),Z2667,Z2667⟩,⟨Z3328,Z7141,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4762,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1886,Z5615,Z1886,Z1886⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6738,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3602,(R Z7417 u85 85),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7452 u85 85),(R u1 Z12 1)⟩,⟨Z941,Z4811,Z941,Z941⟩,⟨(R (R Z2001 u40 40) u47 47),Z5707,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2958 113),(R Z6789 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7658 u118 118),(R u65 Z233 65)⟩,⟨Z1294,Z5114,Z1294,Z1294⟩,⟨Z2276,(R Z6080 u70 70),Z2276,Z2276⟩,⟨Z3109,(R Z6900 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u76 Z497 76),(R Z4216 u84 84),(R Z7757 u118 118),(R u76 Z497 76)⟩,⟨Z1455,(R Z5248 u84 84),Z1455,Z1455⟩,⟨(R u113 Z2534 113),(R Z6336 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),(R Z7078 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,Z4529,Z689,Z689⟩,⟨Z1789,Z5518,Z1789,Z1789⟩,⟨(R u49 Z2713 49),Z6600,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3420,(R Z7170 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7573 u44 44),(R u1 Z40 1)⟩,⟨(R Z1044 u22 22),Z4838,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨Z2995,Z6826,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z318 15),Z3886,Z7684,(R u15 Z318 15)⟩,⟨(R u82 Z1323 82),Z5142,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2330,Z6124,Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z6973 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4332,(R (R Z7789 u44 44) u118 118),(R u79 Z557 79)⟩,⟨Z1507,(R Z5274 u84 84),Z1507,Z1507⟩,⟨Z2594,(R Z6442 u118 118),Z2594,Z2594⟩,⟨(R u63 Z3265 63),Z7108,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4580,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,Z5546,Z1834,Z1834⟩,⟨(R u63 Z2811 63),(R (R Z6684 u44 44) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3519,(R Z7344 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,Z7597,(R u65 Z115 65)⟩,⟨(R u88 Z1218 88),Z4896,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2141 42),(R Z5954 u70 70),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3025 63),Z6845,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4028,(R Z7706 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,Z5190,Z1375,Z1375⟩,⟨Z2358,(R Z6162 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4400,Z7839,(R u76 Z611 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5429,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6494 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R Z3316 u112 112),(R Z7127 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z751 79),Z4708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1856 104),Z5588,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2855,(R Z6719 u70 70),Z2855,Z2855⟩,⟨Z3564,Z7376,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3817,(R Z7637 u94 94),(R Z162 u12 12)⟩,⟨Z1261,Z5088,Z1261,Z1261⟩,⟨Z2205,(R Z6022 u118 118),Z2205,Z2205⟩,⟨Z3073,Z6878,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),Z4180,(R Z7731 u94 94),(R u65 Z446 65)⟩,⟨Z1409,(R Z5225 u84 84),Z1409,Z1409⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6286 u118 118),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3209,(R Z7035 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),Z4464,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2671,Z6540,Z2671,Z2671⟩,⟨Z3357,(R Z7147 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4769 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1900 102),Z5651,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2920 49),Z6745,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3614,(R Z7426 u85 85),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7467 u85 85),(R u65 Z21 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4820,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2007 104),Z5714,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u42 Z2971 42),Z6808,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z258,Z3866,Z7666,Z258⟩,⟨Z1301,Z5119,Z1301,Z1301⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6090 u70 70),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3113,(R Z6923 u70 70),Z3113,Z3113⟩⟩,⟨⟨Z512,(R Z4236 u84 84),(R (R Z7761 u44 44) u118 118),Z512⟩,⟨Z1470,(R Z5256 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2542 49),Z6402,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),Z7095,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,Z4536,Z694,Z694⟩,⟨Z1799,Z5522,Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R Z6654 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,(R (R Z7296 u85 85) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3722,(R (R Z7583 u44 44) u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1141,Z4848,Z1141,Z1141⟩,⟨(R u42 Z2089 42),Z5751,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3006,(R Z6830 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z340 79),Z3934,(R Z7688 u94 94),(R u79 Z340 79)⟩,⟨(R u82 Z1334 82),Z5147,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2341,Z6130,Z2341,Z2341⟩,⟨(R u63 Z3138 63),(R Z6981 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4360,Z7795,(R u76 Z599 76)⟩,⟨Z1516,(R Z5290 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z6450 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),Z7114,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4588,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5563,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2823 63),Z6690,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3525,(R (R Z7351 u94 94) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7609,(R u65 Z126 65)⟩,⟨(R u88 Z1228 88),(R Z5058 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2145 42),Z5978,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3037 63),Z6852,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4121 u84 84),(R Z7719 u94 94),(R u1 Z408 1)⟩,⟨Z1390,(R Z5209 u84 84),Z1390,Z1390⟩,⟨(R u42 Z2367 42),Z6168,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3184,(R Z7013 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R u76 Z615 76),Z4412,(R (R Z7844 u44 44) u118 118),(R u76 Z615 76)⟩,⟨Z1619,Z5433,Z1619,Z1619⟩,⟨Z2654,(R (R Z6514 u44 44) u94 94),Z2654,Z2654⟩,⟨Z3320,(R Z7132 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),Z4732,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1860,Z5597,Z1860,Z1860⟩,⟨(R Z2880 u40 40),(R (R Z6726 u44 44) u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3577,(R (R Z7390 u44 44) u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3829,(R (R Z7641 u94 94) u118 118),(R u76 Z172 76)⟩,⟨Z1267,Z5094,Z1267,Z1267⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6030 u70 70),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3093,(R Z6883 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),(R Z4197 u84 84),(R Z7736 u44 44),(R u65 Z452 65)⟩,⟨Z1424,(R Z5232 u84 84),Z1424,Z1424⟩,⟨(R u49 Z2514 49),(R Z6298 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3226 u94 94),Z7058,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4484,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5470,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2684,Z6556,Z2684,Z2684⟩,⟨Z3376,(R Z7158 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4773 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1907 102),Z5657,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2929 49),Z6766,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3618,(R Z7433 u85 85),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R (R Z7480 u44 44) u85 85),(R u65 Z27 65)⟩,⟨(R Z969 u81 81),Z4825,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2029,Z5727,Z2029,Z2029⟩,⟨(R u42 Z2977 42),Z6817,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3874,(R Z7676 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1310 u18 18),Z5127,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2304,(R Z6100 u70 70),Z2304,Z2304⟩,⟨Z3118,(R (R Z6943 u70 70) u85 85),Z3118,Z3118⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4245 u84 84),Z7765,(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5262 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2547 49),Z6410,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),Z7099,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4545,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1813,Z5532,Z1813,Z1813⟩,⟨Z2764,(R Z6668 u118 118),Z2764,Z2764⟩,⟨Z3467,Z7329,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3756,Z7588,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1155,Z4854,Z1155,Z1155⟩,⟨Z2099,Z5780,Z2099,Z2099⟩,⟨(R Z3014 u106 106),(R Z6835 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),Z3970,(R Z7693 u94 94),(R u79 Z346 79)⟩,⟨Z1349,Z5155,Z1349,Z1349⟩,⟨Z2345,Z6146,Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4376,(R Z7809 u44 44),(R u76 Z603 76)⟩,⟨(R Z1526 u22 22),(R Z5304 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2621 113),Z6472,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3273 63),(R Z7118 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4644,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1848,Z5576,Z1848,Z1848⟩,⟨(R u127 Z2837 127),(R Z6702 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3540,(R Z7357 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R Z7623 u44 44),(R u65 Z130 65)⟩,⟨Z1242,(R Z5062 u84 84),Z1242,Z1242⟩,⟨(R u42 Z2155 42),Z5990,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3051 127),(R Z6869 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4140,(R (R Z7723 u44 44) u94 94),(R u1 Z421 1)⟩,⟨Z1395,(R Z5214 u84 84),Z1395,Z1395⟩,⟨(R u102 Z2394 102),(R Z6250 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3194,(R (R Z7027 u44 44) u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z619 15),Z4420,(R (R Z7848 u44 44) u118 118),(R u15 Z619 15)⟩,⟨Z1629,Z5444,Z1629,Z1629⟩,⟨Z2660,(R (R Z6525 u94 94) u118 118),Z2660,Z2660⟩,⟨Z3324,Z7136,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),Z4755,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1864,Z5606,Z1864,Z1864⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6733 u85 85),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3591,Z7396,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3837,Z7646,(R u76 Z185 76)⟩,⟨(R Z1283 u81 81),Z5103,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2223,(R (R Z6044 u70 70) u85 85),Z2223,Z2223⟩,⟨(R Z3097 u44 44),(R (R Z6890 u70 70) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4204 u84 84),Z7742,(R u42 Z466 42)⟩,⟨(R u76 Z1432 76),(R Z5236 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2524 49),(R (R Z6308 u85 85) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),Z7067,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4508,Z669,Z669⟩,⟨(R u42 Z1727 42),Z5483,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R Z2696 u84 84),(R Z6564 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3394,Z7162,Z3394,Z3394⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4781 u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5664,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6777 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3633,(R (R Z7443 u85 85) u94 94),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R Z7449 u85 85),(R u1 Z7 1)⟩,⟨Z935,Z4802,Z935,Z935⟩,⟨Z1989,Z5701,Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z6784 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3849,Z7651,(R u1 Z201 1)⟩,⟨Z1289,Z5110,Z1289,Z1289⟩,⟨Z2238,(R (R Z6060 u70 70) u94 94),Z2238,Z2238⟩,⟨Z3106,(R Z6897 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z488 76),(R Z4212 u84 84),(R Z7754 u44 44),(R u76 Z488 76)⟩,⟨Z1447,(R Z5245 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z6328 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3240 63),(R Z7073 u85 85),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z685,Z4521,Z685,Z685⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R u49 Z2706 49),Z6588,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3412,Z7167,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7567 u94 94),(R u1 Z36 1)⟩,⟨(R (R Z993 u18 18) u24 24),Z4833,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5740,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u42 Z2984 42),Z6823,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R Z7681 u44 44),(R u15 Z308 15)⟩,⟨Z1317,Z5137,Z1317,Z1317⟩,⟨Z2326,Z6118,Z2326,Z2326⟩,⟨Z3123,(R Z6970 u70 70),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z551 79),Z4316,Z7786,(R u79 Z551 79)⟩,⟨Z1503,(R Z5269 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2575 113),Z6434,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),(R Z7105 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4552,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1821,Z5540,Z1821,Z1821⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6680 u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3506,(R Z7341 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,Z7594,(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4866,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2133 u106 106),Z5866,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3019 63),Z6842,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4007,(R (R Z7700 u44 44) u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,Z5180,Z1369,Z1369⟩,⟨(R u48 Z2352 48),Z6158,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3163 127),(R (R Z6996 u44 44) u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4383,(R (R Z7835 u44 44) u118 118),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5420,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6490,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3295 127),(R Z7124 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1853,Z5585,Z1853,Z1853⟩,⟨(R u127 Z2849 127),(R Z6713 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3559,(R Z7365 u44 44),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z153,Z3813,(R Z7632 u118 118),Z153⟩,⟨Z1257,(R Z5070 u84 84),Z1257,Z1257⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z6875 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4160,(R (R Z7728 u94 94) u118 118),(R u65 Z437 65)⟩,⟨Z1403,(R Z5222 u84 84),Z1403,Z1403⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6276 u44 44),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3200,(R (R Z7032 u70 70) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z633 15),Z4448,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1655 u94 94),Z5454,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2668,(R Z6532 u94 94),Z2668,Z2668⟩,⟨Z3351,Z7142,Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4765,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1894 u38 38),Z5616,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6739,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3603,(R Z7422 u85 85),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R Z7457 u85 85),(R u1 Z18 1)⟩,⟨Z960,Z4813,Z960,Z960⟩,⟨(R (R Z2002 u40 40) u47 47),Z5709,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2961,(R Z6790 u85 85),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),Z3861,Z7659,(R u65 Z238 65)⟩,⟨Z1295,Z5115,Z1295,Z1295⟩,⟨(R u76 Z2277 76),(R (R Z6082 u44 44) u70 70),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3110,(R Z6920 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z499 76),(R Z4223 u84 84),Z7758,(R u76 Z499 76)⟩,⟨Z1456,(R Z5250 u84 84),Z1456,Z1456⟩,⟨(R u113 Z2537 113),(R Z6338 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),(R Z7079 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,Z4532,Z690,Z690⟩,⟨Z1791,Z5519,Z1791,Z1791⟩,⟨(R u49 Z2717 49),Z6608,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3451,Z7171,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,Z7575,(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),Z4839,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2084 42),Z5745,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2998,(R Z6827 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),(R Z3906 u84 84),(R Z7685 u118 118),(R u15 Z320 15)⟩,⟨Z1324,Z5143,Z1324,Z1324⟩,⟨Z2338,(R Z6125 u94 94),Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R (R Z6977 u44 44) u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4340,(R Z7790 u44 44),(R u76 Z593 76)⟩,⟨Z1510,(R Z5275 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2595 49),(R Z6444 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3266 63),Z7109,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4584,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5548,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),(R Z6685 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3521,(R (R Z7348 u44 44) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,Z7599,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4901,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2142 42),Z5958,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3030 63),(R Z6846 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4032,(R Z7709 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1376,Z5191,Z1376,Z1376⟩,⟨(R u48 (R u42 Z2360 42) 48),(R Z6164 u118 118),(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨Z3175,(R Z7000 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z612 76),Z4404,(R Z7840 u118 118),(R u76 Z612 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5430,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,(R Z6496 u94 94),Z2645,Z2645⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4721,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1857 104),Z5590,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2859,(R (R Z6720 u70 70) u94 94),Z2859,Z2859⟩,⟨Z3566,Z7387,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3823,(R (R Z7638 u44 44) u94 94),(R Z163 u12 12)⟩,⟨Z1262,Z5090,Z1262,Z1262⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6024 u118 118),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3082,Z6880,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R (R Z7732 u94 94) u118 118),(R u65 Z447 65)⟩,⟨Z1412,(R Z5227 u84 84),Z1412,Z1412⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z6288 u118 118),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3215,(R (R Z7036 u70 70) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),Z4468,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5461,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z6546,Z2678,Z2678⟩,⟨Z3359,Z7149,Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4770 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1901 102),Z5652,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2921 49),(R Z6746 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3615,(R (R Z7429 u44 44) u85 85),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7475 u85 85),(R u65 Z23 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z4821,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2009 104),Z5715,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2972,Z6809,Z2972,Z2972⟩⟩,⟨⟨(R Z269 u38 38),Z3868,(R Z7673 u44 44),(R Z269 u38 38)⟩,⟨Z1304,Z5124,Z1304,Z1304⟩,⟨Z2295,(R (R Z6094 u70 70) u118 118),Z2295,Z2295⟩,⟨Z3114,(R Z6928 u70 70),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z524 15),(R Z4241 u84 84),(R Z7762 u44 44),(R u15 Z524 15)⟩,⟨Z1471,(R Z5257 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2543 49),Z6404,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R Z7096 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4541,Z695,Z695⟩,⟨Z1808,Z5529,Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6656 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3460,(R Z7304 u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R Z7584 u94 94),(R u65 Z65 65)⟩,⟨Z1142,Z4849,Z1142,Z1142⟩,⟨(R u42 Z2090 42),Z5752,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3009,(R Z6831 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z341 79),Z3950,(R Z7689 u94 94),(R u79 Z341 79)⟩,⟨(R Z1337 u94 94),Z5151,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2342,Z6132,Z2342,Z2342⟩,⟨(R u63 Z3139 63),(R (R Z6982 u70 70) u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4364,(R Z7796 u118 118),(R u76 Z600 76)⟩,⟨Z1519,(R Z5291 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2608 49),(R Z6452 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7115,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4628,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u104 Z1845 104),Z5564,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2824 63),Z6692,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3536,(R Z7352 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7611,(R u65 Z127 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5059 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2146 42),Z5982,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3045 127),(R Z6854 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4123 u84 84),(R Z7720 u94 94),(R u1 Z414 1)⟩,⟨Z1392,(R Z5210 u84 84),Z1392,Z1392⟩,⟨(R u102 Z2382 102),(R Z6234 u85 85),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3186,(R Z7015 u70 70),Z3186,Z3186⟩⟩,⟨⟨(R u76 Z616 76),Z4416,(R Z7845 u44 44),(R u76 Z616 76)⟩,⟨Z1622,Z5435,Z1622,Z1622⟩,⟨Z2655,(R Z6517 u94 94),Z2655,Z2655⟩,⟨Z3321,Z7133,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),(R Z4751 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1861 104),Z5598,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6727 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3578,(R Z7391 u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3830,(R Z7642 u94 94),(R u76 Z176 76)⟩,⟨Z1268,Z5099,Z1268,Z1268⟩,⟨Z2217,(R Z6032 u70 70),Z2217,Z2217⟩,⟨(R Z3094 u44 44),(R (R Z6886 u70 70) u85 85),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z455,(R Z4199 u84 84),Z7737,Z455⟩,⟨(R u76 Z1426 76),(R Z5233 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2518 49),(R Z6302 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7062,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4492,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5471,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2685,Z6558,Z2685,Z2685⟩,⟨Z3378,Z7159,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4774 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,Z5660,Z1913,Z1913⟩,⟨(R u49 Z2930 49),(R Z6768 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3619,(R (R Z7436 u85 85) u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R (R (R Z7481 u44 44) u85 85) u118 118),(R u65 Z28 65)⟩,⟨Z978,Z4826,Z978,Z978⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5729,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2978,(R Z6818 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3875,Z7677,(R (R Z273 u22 22) u38 38)⟩,⟨Z1311,Z5128,Z1311,Z1311⟩,⟨(R Z2316 u47 47),Z6106,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3119,(R (R Z6945 u70 70) u85 85),Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4247 u84 84),(R Z7766 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5263 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2549 49),Z6412,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),Z7101,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4547,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1814,Z5534,Z1814,Z1814⟩,⟨(R Z2774 u38 38),Z6670,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3498,Z7331,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7589,Z88⟩,⟨(R u88 Z1161 88),Z4856,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,Z5782,Z2102,Z2102⟩,⟨(R Z3015 u106 106),(R Z6836 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z349,Z3980,(R Z7694 u94 94),Z349⟩,⟨Z1356,Z5156,Z1356,Z1356⟩,⟨Z2347,Z6148,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R (R Z6991 u70 70) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4377,(R Z7811 u44 44),(R u76 Z604 76)⟩,⟨Z1553,(R Z5305 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2622 113),(R Z6474 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7119 u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4648,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1849 104),Z5578,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2840 127),Z6706,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3542,Z7358,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3799,(R Z7624 u44 44),Z139⟩,⟨Z1248,(R Z5063 u84 84),Z1248,Z1248⟩,⟨(R u42 Z2156 42),Z5992,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3056 127),Z6870,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4144,(R (R Z7724 u44 44) u94 94),(R u1 Z423 1)⟩,⟨Z1396,(R Z5217 u84 84),Z1396,Z1396⟩,⟨(R (R Z2397 u106 106) u112 112),Z6254,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3195,(R (R Z7028 u44 44) u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4424,(R Z7849 u118 118),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),Z5446,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2664,(R (R Z6526 u94 94) u118 118),Z2664,Z2664⟩,⟨Z3325,Z7137,Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4756,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1868,Z5607,Z1868,Z1868⟩,⟨(R u88 Z2892 88),Z6735,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3593,(R Z7397 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3840,(R Z7647 u44 44),(R Z190 u84 84)⟩,⟨(R Z1285 u81 81),Z5104,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2229,(R Z6050 u70 70),Z2229,Z2229⟩,⟨Z3099,(R Z6891 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u42 Z478 42),(R Z4205 u84 84),(R Z7743 u44 44),(R u42 Z478 42)⟩,⟨Z1433,(R Z5237 u84 84),Z1433,Z1433⟩,⟨(R u113 Z2525 113),(R Z6310 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),(R Z7069 u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨(R Z1735 u38 38),Z5486,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2697 u84 84),Z6566,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3395,(R Z7163 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z917,(R Z4782 u84 84),Z917,Z917⟩,⟨(R u102 Z1955 102),Z5669,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2943 113),Z6778,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3635,(R Z7444 u85 85),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35670 ok35670)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s33659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248821441) (lf 828743700665794580) (lf 57349)) (node (lf 1826971) (lf 1135024766928781398) (lf 891820483728162884) (lf 1826971)) (node (lf 12027664488512300269574) (lf 8265123235300205346880) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564549) (lf 107759388057668) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342520455) (lf 3277117) (lf 909824986230177828) (lf 11342520455)) (node (lf 32438747488267) (lf 9298113855443775946768) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998051014) (lf 860264503768612872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 127556167499880) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 3285391) (lf 9003001991155533185062) (lf 720655664502898824)) (node (lf 16443187349) (lf 9298275991627431346204) (lf 16443187349) (lf 16443187349)) (node (lf 134704470204565) (lf 1004410478975811604) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 8560136001704948105224) (lf 16443662549) (lf 16443662549))) (node (node (lf 828750302433935496) (lf 136352529449080) (lf 9002839868166017318962) (lf 828750302433935496)) (node (lf 1548349) (lf 7822284274044454305838) (lf 1548349) (lf 1548349)) (node (lf 123709890978005) (lf 891817740988891178) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727732084845) (lf 8560117989505461846028) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1204359) (lf 3457297) (lf 7748515297854340235284) (lf 1204359)) (node (lf 12953329821) (lf 7895909104260166680592) (lf 9002956971651933814852) (lf 12953329821)) (node (lf 127556637982856) (lf 8855401038958056620110) (lf 127556637982856) (lf 127556637982856)) (node (lf 15638257831) (lf 1044943972181205062) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3211591) (lf 1044942872669356068) (lf 11476770955)) (node (lf 1540266) (lf 837761900137103388) (lf 1540266) (lf 1540266)) (node (lf 1728595) (lf 945860934235734024) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 7453115184498247565320) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 3375485) (lf 990885382684540970) (lf 12013723795)) (node (lf 101717107957927) (lf 864793394311331898) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120885333) (lf 1098959680724262932) (lf 8120885333) (lf 8120885333)) (node (lf 16712130803) (lf 9002956938666584981512) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 1008901980485607470) (lf 1098976173398786098) (lf 14698111123)) (node (lf 12953559197) (lf 9298122879135705120814) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 120952655151152) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 7748542315054057996300) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 1044916484390387732) (lf 4630683653)) (node (lf 160535408844834) (lf 6862972500923845558288) (lf 1098987168515063878) (lf 160535408844834)) (node (lf 6241787979) (lf 9150548947436481200212) (lf 6241787979) (lf 6241787979)) (node (lf 16712016103) (lf 111057922941002) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171471) (lf 3195219) (lf 127550597431332) (lf 1171471)) (node (lf 1071961176664260774) (lf 9150368772665060474908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 860285394758287372) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 882780298319003656) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 837759150552727568) (lf 103361341259824) (lf 14295408787)) (node (lf 1515703) (lf 1008919577503727694) (lf 1515703) (lf 1515703)) (node (lf 121510733439179) (lf 12818448420) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034745) (lf 76969035464716) (lf 8658034745) (lf 8658034745))) (node (node (lf 121506572230797) (lf 963877535123947578) (lf 909828285167910968) (lf 121506572230797)) (node (lf 1564855) (lf 8043744286519220420662) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 882806686598291512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 81367081975828) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10134560903) (lf 3244337) (lf 93461709930532) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 7896071233846752313360) (lf 120953527566416) (lf 6715398561535624495238)) (node (lf 6241689613) (lf 9150593984532266614870) (lf 6241689613) (lf 6241689613)) (node (lf 16040943787) (lf 990907379560972370) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 3473761) (lf 8560172046994641551398) (lf 1187857)) (node (lf 12282388627) (lf 9150512887853136592924) (lf 12282388627) (lf 12282388627)) (node (lf 6241820693) (lf 1044957718492545036) (lf 6241820693) (lf 6241820693)) (node (lf 9224480056519836713138) (lf 7748434226463977652232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237139) (lf 927831143905607708) (lf 115454224498736) (lf 1237139)) (node (lf 1531963) (lf 1135026964140097626) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 882810541465698342) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 76971183046668) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 1080977171206242382) (lf 7748515319844572790844) (lf 270351)) (node (lf 614467) (lf 9298167921729048674362) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 891820484734795844) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 765693307761541140) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 548869) (lf 3219847) (lf 828743702544842772) (lf 548869)) (node (lf 1564815) (lf 1117012567442522202) (lf 8117477227315245695044) (lf 1564815)) (node (lf 15503843527) (lf 9298167925027583557696) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 1099000917779185732) (lf 15638241477) (lf 15638241477))) (node (node (lf 11342520453) (lf 3440961) (lf 1098976173398310948) (lf 11342520453)) (node (lf 10994736881380117200906) (lf 9150548910053085855760) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 74773166325768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 1099005860212703327) (lf 16175194287) (lf 16175194287))) (node (node (lf 87970662170760) (lf 3506545) (lf 93463857463338) (lf 87970662170760)) (node (lf 134152768077972) (lf 927837192024866862) (lf 134152768077972) (lf 134152768077972)) (node (lf 1098999269653250196) (lf 1004413777510744084) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712114405) (lf 882780299124572168) (lf 16712114405) (lf 16712114405))) (node (node (lf 101165808402568) (lf 837765192095219747) (lf 882803390747803698) (lf 101165808402568)) (node (lf 68723839311901) (lf 9150449847353957941294) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 105015708942384) (lf 121510733455517) (lf 121510733455517)) (node (lf 68726792364093) (lf 846753701128798220) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597579) (lf 3277077) (lf 9002893894868871446548) (lf 1597579)) (node (lf 1843361) (lf 783718703803252752) (lf 9003056050843736145988) (lf 1843361)) (node (lf 1663051) (lf 8855419053356566134862) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1098987168514957382) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3375437) (lf 111056043720740) (lf 11476885643)) (node (lf 1540236) (lf 963862689703706652) (lf 1540236) (lf 1540236)) (node (lf 102157552558725185994768402) (lf 1044940126038065160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 9002641686692668473352) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161436819) (lf 3539325) (lf 97861903990832) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 1116994973444538426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 189122443133012) (lf 4228251684) (lf 189122443133012) (lf 189122443133012)) (node (lf 16577880279) (lf 1044909887589253128) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 1116988373152940067) (lf 9002857885863061717048) (lf 1286173)) (node (lf 139101174472861) (lf 9298167915131978907694) (lf 139101174472861) (lf 139101174472861)) (node (lf 778319) (lf 134153237332016) (lf 778319) (lf 778319)) (node (lf 1153060609204125884) (lf 9002920912068589207564) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 945837292856688660) (lf 13221568645)) (node (lf 1368103) (lf 8264925050528321617936) (lf 111057922818122) (lf 1368103)) (node (lf 7315480645) (lf 9298140914424935563348) (lf 7315480645) (lf 7315480645)) (node (lf 16712016101) (lf 115455096930384) (lf 16712016101) (lf 16712016101))) (node (node (lf 5301739535) (lf 3178841) (lf 891803990382477350) (lf 5301739535)) (node (lf 35737416622097) (lf 7822257242551085383708) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206032956583854226) (lf 882782499154460684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896947) (lf 828737101985349640) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537312389) (lf 954870333050617872) (lf 990899676335603760) (lf 10537312389)) (node (lf 136901614297257) (lf 963886879764824148) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733373595) (lf 115455096930340) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554745) (lf 76971182948364) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121508719763613) (lf 954870336271843392) (lf 9002920936257845018680) (lf 121508719763613)) (node (lf 35737953509409) (lf 8265006138411358617658) (lf 35737953509409) (lf 35737953509409)) (node (lf 876647) (lf 105015709139000) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 1044916484390027284) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 97859890708516) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 9298023783451228373008) (lf 134148204101712) (lf 8486322024707295297670)) (node (lf 12249124504285802479628) (lf 9298276023513268551766) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1126030764498567338) (lf 115461539594322) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 44531361882121) (lf 3162467) (lf 891803991053746214) (lf 44531361882121)) (node (lf 16308920467) (lf 8265096193911231774748) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045637) (lf 1098983321835044876) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415253) (lf 7231952413996934955016) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159251) (lf 1008913529384468508) (lf 134148203872304) (lf 12282159251)) (node (lf 32439015923739) (lf 1117024660258488432) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 105014501179430) (lf 6241869853) (lf 6241869853)) (node (lf 8255135803) (lf 76973062094860) (lf 8255135803) (lf 8255135803))) (node (node (lf 188431) (lf 981901280086278228) (lf 891816085681651772) (lf 188431)) (node (lf 1663171) (lf 8043708263219759530048) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1004413780731969604) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 891794094777827348) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 846758099175309332) (lf 286739)) (node (lf 2214830097) (lf 1117015865977405536) (lf 945863679390908484) (lf 2214830097)) (node (lf 127008023109831) (lf 7896161339924160348238) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 108864469598278) (lf 7449944167) (lf 7449944167))) (node (node (lf 1384585) (lf 3547567) (lf 101162317971492) (lf 1384585)) (node (lf 15772016811) (lf 8855446040869469945872) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192783) (lf 860285394489851912) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 5460866824533992112136) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 3277173) (lf 882798990822244394) (lf 1812111379)) (node (lf 31339772796967) (lf 1116988376374771758) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 945860935041040404) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549845) (lf 891787498379329544) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959660571) (lf 878307492130979886) (lf 909824986633027634) (lf 3959660571)) (node (lf 12953559227) (lf 9150512897748741242926) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218653) (lf 108864469516336) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 882782498147827724) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 872488965) (lf 3391773) (lf 9002902902068126203924) (lf 872488965)) (node (lf 303139) (lf 927833891879370768) (lf 990900775847329862) (lf 303139)) (node (lf 120410416439435) (lf 9150593980134220103758) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860044900) (lf 122609103142986) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 15944059559947) (lf 3408207) (lf 120952453726244) (lf 15944059559947)) (node (lf 25841409253391) (lf 1116985077034582044) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 1098953083654496264) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 6936642379230459625480) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1243008891726479364) (lf 3506559) (lf 882806686598234160) (lf 1243008891726479364)) (node (lf 1515577) (lf 963875884648546368) (lf 1515577) (lf 1515577)) (node (lf 189124053827668) (lf 107764957872164) (lf 189124053827668) (lf 189124053827668)) (node (lf 16577650871) (lf 6789068428839538032652) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 1135002774548742190) (lf 7748515317645549535288) (lf 51131384569877)) (node (lf 16980091037) (lf 7822257256844736544822) (lf 16980091037) (lf 16980091037)) (node (lf 1827023) (lf 1004410480989077554) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 76973062357004) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1105927) (lf 3260711) (lf 1044916484659019796) (lf 1105927)) (node (lf 100617059377319) (lf 7822239221555506102288) (lf 990902975944425546) (lf 100617059377319)) (node (lf 7315480589) (lf 9150666041026793046100) (lf 7315480589) (lf 7315480589)) (node (lf 16175145129) (lf 122610311200848) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745239183) (lf 3342681) (lf 7231925408891845099558) (lf 11745239183)) (node (lf 1369155863667154990) (lf 8265006121918684200988) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5704933445) (lf 909832137485139980) (lf 5704933445) (lf 5704933445)) (node (lf 16846332147) (lf 74772159791112) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408773) (lf 1080953530431176720) (lf 909835981346619440) (lf 14295408773)) (node (lf 16711688377) (lf 1135023665605214292) (lf 16711688377) (lf 16711688377)) (node (lf 8191345281055680184474) (lf 127550328922148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238713) (lf 747674509326467084) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719730829) (lf 1008913531800387648) (lf 101162318168120) (lf 121508719730829)) (node (lf 96718788228421268019740704) (lf 8855364999165921312826) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106994141370981130044981282) (lf 1044936275599810616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 7453232284685629177876) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1122313) (lf 3178809) (lf 108856349163556) (lf 1122313)) (node (lf 128105521160329) (lf 8265069165716397735952) (lf 1098993765584830546) (lf 128105521160329)) (node (lf 61028197556295) (lf 9150666047623862812768) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 1099000918718709842) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44533509529617) (lf 3342691) (lf 945847186716491814) (lf 44533509529617)) (node (lf 12685090995) (lf 8043744272225569259548) (lf 12685090995) (lf 12685090995)) (node (lf 134705007206611) (lf 860280997248581652) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250681428) (lf 8117396129536604045320) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429905047) (lf 105564391104576) (lf 1044956066809086000) (lf 14429905047)) (node (lf 94905178124557991190806554) (lf 8264961095818015064110) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555767837) (lf 1044940128051331110) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 8560090967907697573900) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 1117009268907638868) (lf 1044938474622943292) (lf 1319067)) (node (lf 15369674949) (lf 7896161332227578953792) (lf 15369674949) (lf 15369674949)) (node (lf 1876069) (lf 122608700489796) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 990873288056373268) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 846758101054357524) (lf 1204357)) (node (lf 6509830161) (lf 756690508969115664) (lf 1098986069003206724) (lf 6509830161)) (node (lf 15637995657) (lf 9150539936938691559502) (lf 15637995657) (lf 15637995657)) (node (lf 6912794663) (lf 945864779774967878) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885902347) (lf 3260741) (lf 990895278289027108) (lf 2885902347)) (node (lf 129205167055019) (lf 9298239956233342550032) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223377) (lf 909832137216704520) (lf 6510223377) (lf 6510223377)) (node (lf 62129856946281) (lf 6789032397843495747592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 3449251) (lf 891806190077001770) (lf 10134659219)) (node (lf 65424633258023) (lf 954863187835650102) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 1044916484390510612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 990866690986868744) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 1044932977064804402) (lf 10537361547)) (node (lf 12685107357) (lf 8855392014166615818286) (lf 12685107357) (lf 12685107357)) (node (lf 9298167940976811344028) (lf 5369225264) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 9002893890470824935436) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 909808495837659156) (lf 1409392645)) (node (lf 1368227) (lf 1008898685172187152) (lf 8117513257211776352326) (lf 1368227)) (node (lf 1053955576127045770) (lf 9298276019115222040654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1621361844068098150) (lf 1044946177043005514) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 9731940485) (lf 3211601) (lf 115455969345572) (lf 9731940485)) (node (lf 91277957943850287122137102) (lf 7822203199355556839452) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410819158163) (lf 76972189581324) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175186152) (lf 9002677715489687502856) (lf 16175186152) (lf 16175186152))) (node (node (lf 10182981046450943836164) (lf 107213659176976) (lf 1098979471933243440) (lf 10182981046450943836164)) (node (lf 1405189058732695606) (lf 1116998271979421760) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 51133398212635) (lf 108858027065380) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121131113) (lf 666609716033650700) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 9002893914660080746552) (lf 85837127663781805736280076)) (node (lf 516151) (lf 9298086854736732602422) (lf 516151) (lf 516151)) (node (lf 141302345474209) (lf 990889780932476978) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138689183988937637950) (lf 990868891083964428) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 882796790993436708) (lf 4764803079)) (node (lf 127005875314855) (lf 8264979093723850162192) (lf 990907372917112912) (lf 127005875314855)) (node (lf 7315628113) (lf 8855419057754612645974) (lf 7315628113) (lf 7315628113)) (node (lf 7315742795) (lf 7248535632) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222791) (lf 3490139) (lf 7453367402570055188518) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 7896134290838605381660) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 46734814781461) (lf 990868890211549196) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 74774038839304) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 1135014318145765392) (lf 111056043720752) (lf 14295408773)) (node (lf 12953526441) (lf 1117010366607327318) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 134153237332004) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 828739301008605196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615939724) (lf 954876383787122766) (lf 1044936275868319800) (lf 8117414157133615939724)) (node (lf 1153027620231151776) (lf 8043744288718243676218) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 882808887433527356) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 9002758786880050085908) (lf 2105473) (lf 2105473)))) (node (node (node (lf 145136608681990) (lf 3359035) (lf 120952453464100) (lf 145136608681990)) (node (lf 1044936279962468488) (lf 7896161305839299887120) (lf 1099005860212736104) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 12818571312) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211051) (lf 120953527591004) (lf 7584211051) (lf 7584211051))) (node (node (lf 82209907429036952849072140) (lf 3260777) (lf 1098969576328790054) (lf 82209907429036952849072140)) (node (lf 16443220147) (lf 9298140883638609985564) (lf 16443220147) (lf 16443220147)) (node (lf 134704470319253) (lf 860290892853379092) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028083) (lf 7453331357280361742344) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805747849) (lf 123156577935456) (lf 1099005860212703280) (lf 10805747849)) (node (lf 9224227824150620029098) (lf 8264979110216524578862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 105014769352746) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 7453313345080875483148) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 1008923977362178134) (lf 9002956967253887303740) (lf 1826977)) (node (lf 1630279) (lf 9298113881832055013440) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 990899676537126980) (lf 7047258149) (lf 7047258149)) (node (lf 17249018081) (lf 801722102901522452) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 90117) (lf 9482761497348356702400) (lf 7748461254658811691028) (lf 90117)) (node (lf 1237135) (lf 1008926174237950042) (lf 891820485607211076) (lf 1237135)) (node (lf 12027736546106338197510) (lf 9150566950839874437184) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564517) (lf 122608700719172) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122439) (lf 3350935) (lf 97861903990820) (lf 1122439)) (node (lf 10994520702000933650442) (lf 8043744265628499492880) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 999912930287337614) (lf 630578720997998600) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 127550597431391) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 3375473) (lf 1044926380263669798) (lf 720655664502898824)) (node (lf 16443220117) (lf 819750800967778350) (lf 16443220117) (lf 16443220117)) (node (lf 1098999269653364932) (lf 891817739512496148) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028069) (lf 846751503984590856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970997764232) (lf 138549740404771) (lf 846774591849726002) (lf 87970997764232)) (node (lf 35738222026781) (lf 7896071250339426730030) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 909832139498405930) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 828739304498331660) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335431) (lf 3490065) (lf 8117450179329202356244) (lf 1335431)) (node (lf 15100813469) (lf 8264843985735028801552) (lf 990899677409542212) (lf 15100813469)) (node (lf 127556637982856) (lf 9150548944137946316878) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040911047) (lf 108864469827654) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3260743) (lf 107759387836452) (lf 13624254603)) (node (lf 1392780) (lf 864783497901375516) (lf 1392780) (lf 1392780)) (node (lf 50033618231379) (lf 945830694914506760) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722499121) (lf 630578719991365640) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161207443) (lf 3391869) (lf 1044928579018293290) (lf 14161207443)) (node (lf 101717107859607) (lf 954865386858905658) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967255) (lf 1099000914557960212) (lf 8120967255) (lf 8120967255)) (node (lf 16712130791) (lf 8560280116893024223240) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 1008913530592428078) (lf 7231970454783723536440) (lf 12550627467)) (node (lf 16980123837) (lf 8265123225404600696878) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 127556167467056) (lf 794719) (lf 794719)) (node (lf 9445872513900345000124) (lf 8117477196528920117260) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 81371108868116) (lf 4630814725)) (node (lf 1315106069256880132) (lf 7084333429808762830864) (lf 945866977925791818) (lf 1315106069256880132)) (node (lf 7315529803) (lf 9298122900026426048596) (lf 7315529803) (lf 7315529803)) (node (lf 15638257833) (lf 122609103372362) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973579) (lf 3277139) (lf 1099005860212703268) (lf 1140973579)) (node (lf 1071961176664260750) (lf 9297942725255005323292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 860288693293219852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986913395) (lf 74772159692808) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312403) (lf 864780748316999696) (lf 1098981670956531760) (lf 10537312403)) (node (lf 16711622839) (lf 1080977171541786702) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 6375997476) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121032761) (lf 828739301008506892) (lf 8121032761) (lf 8121032761))) (node (node (lf 121508719730843) (lf 1008908582051905594) (lf 8117477220718175928376) (lf 121508719730843)) (node (lf 1564847) (lf 8265105215404137693238) (lf 1564847) (lf 1564847)) (node (lf 140752589668512) (lf 882810542673657912) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105535) (lf 846758097832935444) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 882798990016725028) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 8265006115321614434320) (lf 1098999263142838352) (lf 8486322024707362447522)) (node (lf 7315431437) (lf 9298167937122211463254) (lf 7315431437) (lf 7315431437)) (node (lf 16846250187) (lf 990907373118521426) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854089) (lf 3490145) (lf 882796793678037030) (lf 26939175854089)) (node (lf 16308953267) (lf 9298086840443081441308) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 105012756578316) (lf 7852433477) (lf 7852433477)) (node (lf 2007157) (lf 8117369107938839773192) (lf 2007157) (lf 2007157))) (node (node (lf 1237127) (lf 927848736091652124) (lf 120952453726256) (lf 1237127)) (node (lf 33539064487979) (lf 1080987067146436704) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 1004410480183771174) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 945832893065068556) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 1135020366734786638) (lf 8117450201319434911804) (lf 778273)) (node (lf 680003) (lf 9298276008120105762874) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1004411581708681284) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 828743699055116308) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 7231970434992514236436) (lf 90119)) (node (lf 1826959) (lf 1080987066810892384) (lf 8560199085085080240196) (lf 1826959)) (node (lf 13893165191) (lf 9150666030031676768320) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 909835989198389318) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122437) (lf 3473729) (lf 882806686598234148) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 9298122862643030704144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223439) (lf 860278797419986952) (lf 6510223439) (lf 6510223439)) (node (lf 16040943823) (lf 134153237332076) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662154376) (lf 3539313) (lf 7231952432688632627242) (lf 87970662154376)) (node (lf 134153036513428) (lf 954858789789138990) (lf 134153036513428) (lf 134153036513428)) (node (lf 1761367) (lf 105013293219860) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 7748515291257270468616) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165808386184) (lf 837765199141748782) (lf 9002893911361545863218) (lf 101165808386184)) (node (lf 1423205656265465914) (lf 9298023799943902789678) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103053766813) (lf 105015977410608) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 7748479264659274694668) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335443) (lf 3293461) (lf 7453376399873705295892) (lf 1335443)) (node (lf 12953329809) (lf 819747500822282256) (lf 1098986069003436100) (lf 12953329809)) (node (lf 6107553867) (lf 9150566958536455831630) (lf 6107553867) (lf 6107553867)) (node (lf 15503777959) (lf 1099000917913403462) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3391821) (lf 1044946171204288548) (lf 13624369291)) (node (lf 1433647) (lf 981877088213221404) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 105012488142856) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991999184944) (lf 666607514057605128) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 990889780730806320) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1135009371954053178) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248956272724) (lf 12818186276) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577880247) (lf 1098953083654602760) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477269) (lf 1116988376039227438) (lf 7305793459875714990136) (lf 33537319477269)) (node (lf 1548445) (lf 9150666020136072118318) (lf 1548445) (lf 1548445)) (node (lf 1843423) (lf 134148203995184) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 945832893065330700) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 9002956945263654748180) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 8855220860888101011472) (lf 8560235117180634153034) (lf 10846928735012479320070)) (node (lf 5033730061) (lf 8855446078252865290324) (lf 5033730061) (lf 5033730061)) (node (lf 15638241449) (lf 122609640030288) (lf 15638241449) (lf 15638241449))) (node (node (lf 5301985295) (lf 3211609) (lf 91264834207782) (lf 5301985295)) (node (lf 62126769446959) (lf 8264979100320919928860) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 1004410478438940684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 882780298319101960) (lf 8255332403) (lf 8255332403))) (node (node (lf 1286293) (lf 963877532305375248) (lf 1044942872669356080) (lf 1286293)) (node (lf 16711622839) (lf 1008922876038611028) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855819) (lf 120959097602084) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 1044912086343516172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 945857082321141816) (lf 103914386137229)) (node (lf 96718788228421268288241712) (lf 8855301948771138011194) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942183) (lf 101161445752888) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 1098959680723779604) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 101158828245028) (lf 11208417415)) (node (lf 101716168335497) (lf 7822347307946563190800) (lf 9003002015344788996178) (lf 101716168335497)) (node (lf 12249124504285802430476) (lf 8855446081551400173658) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 68727060930667) (lf 115455969452114) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44533509398541) (lf 3195235) (lf 891803992932794406) (lf 44533509398541)) (node (lf 133602945163411) (lf 8855392004271011168284) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045589) (lf 1098955282677751820) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 7453313342881852227592) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 95668787241006) (lf 990907372917112880) (lf 14429642899)) (node (lf 67623924949035) (lf 1135039058768003184) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 122606687223846) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 1098955282677366796) (lf 16980599027) (lf 16980599027))) (node (node (lf 778263) (lf 1008922875703066708) (lf 7748542341442337062972) (lf 778263)) (node (lf 1728707) (lf 8265069192104676802624) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 107757508788287) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 909808493555744788) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 7748479269057321205780) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1135030264486920288) (lf 990899676335702084) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 8043735292514105196622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 108858027147334) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3178821) (lf 1098979471933243428) (lf 1138699)) (node (lf 12550758539) (lf 9150593946049359642640) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 882810539452432392) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 630578717038575624) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3309941) (lf 8560172049193664806954) (lf 3422724115)) (node (lf 31339772796951) (lf 1135002774884286510) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 945837291984273428) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 909801896888844296) (lf 16443547861) (lf 16443547861))) (node (node (lf 6107144219) (lf 927837191689322542) (lf 9002920932959310135346) (lf 6107144219)) (node (lf 1548475) (lf 9298086850338686091310) (lf 1548475) (lf 1548475)) (node (lf 139103053717661) (lf 111063492804656) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792886373586534460) (lf 8117450174931155845132) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 909808493958610964) (lf 1409359877)) (node (lf 319523) (lf 954855489643642896) (lf 1044943972181082182) (lf 319523)) (node (lf 129207314768011) (lf 9298167932724164952142) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196226605860044900) (lf 945866985240674378) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1946296333) (lf 3457359) (lf 127550328799268) (lf 1946296333)) (node (lf 61026049810471) (lf 1134999475544096796) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092925651) (lf 860268902083624972) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279994892218925104) (lf 7231790284410349322248) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 101160438923312) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 981890283158061120) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 107758515421220) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 6936642381429482881036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85835946946058649289785356) (lf 878307492667850806) (lf 8117450199120411656248) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 8855274924974350483510) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 891817741525762098) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 1098955282677628940) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 9003056024455457079316) (lf 1006706695)) (node (lf 96218610196615) (lf 7084387473004291375120) (lf 1044946171472969802) (lf 96218610196615)) (node (lf 6241787973) (lf 9298239993616737894484) (lf 6241787973) (lf 6241787973)) (node (lf 16712016041) (lf 127556167467088) (lf 16712016041) (lf 16712016041))) (node (node (lf 13892722831) (lf 3359067) (lf 9002812839971183280166) (lf 13892722831)) (node (lf 1369155862660497424) (lf 8855301932278463594524) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 7852433491) (lf 105012756348940) (lf 7852433491) (lf 7852433491)) (node (lf 16443662547) (lf 945830694041813000) (lf 16443662547) (lf 16443662547))) (node (node (lf 1745045) (lf 1080971122617221136) (lf 108857020432432) (lf 1745045)) (node (lf 1515689) (lf 981902377785966678) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029675162) (lf 12818677796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 747674511205515276) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6936696433977169445004) (lf 1080971125838446656) (lf 1098979471933440056) (lf 6936696433977169445004)) (node (lf 869299194305118368) (lf 9298086856935755857978) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 105015709368376) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 747678907372978196) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1188959098322862084) (lf 3211577) (lf 111055640854564) (lf 1188959098322862084)) (node (lf 101166412513416) (lf 8855364976076177129488) (lf 1044956067077619804) (lf 101166412513416)) (node (lf 100949364644900102929465414) (lf 9298240000213807661152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389533805) (lf 1044956072647655516) (lf 8389533805) (lf 8389533805))) (node (node (lf 82208726765350394861289480) (lf 3178857) (lf 990883183661285414) (lf 82208726765350394861289480)) (node (lf 12416606357) (lf 8265105201110486532124) (lf 12416606357) (lf 12416606357)) (node (lf 121510330785941) (lf 105013292957716) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724918087124272316500) (lf 828737105475076104) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10134659209) (lf 107215269986368) (lf 120953527566384) (lf 10134659209)) (node (lf 103916399648939) (lf 8855256906177794457646) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 1044926379995160614) (lf 8389402717) (lf 8389402717)) (node (lf 16846315739) (lf 9002812825677532119052) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 1135023667417153620) (lf 103361341423676) (lf 1319063)) (node (lf 14295801989) (lf 8265096213702441074752) (lf 14295801989) (lf 14295801989)) (node (lf 7315726437) (lf 945863686705791044) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 1044916484390125588) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 7305793440084505690132) (lf 1335429)) (node (lf 6510092321) (lf 6420169578360718196752) (lf 8117513256112264724548) (lf 6510092321)) (node (lf 15637979273) (lf 9298113889528636407886) (lf 15637979273) (lf 15637979273)) (node (lf 16040927463) (lf 990900782491205702) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3293509) (lf 1044938474622779428) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 9298275985030361579536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965201) (lf 909801897895477256) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946225) (lf 6936606350433440595976) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 3539321) (lf 909820588586516522) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1008906383364194358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 105013293449236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 1044909887320621064) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 981880387217866798) (lf 1098976173398556722) (lf 12550643867)) (node (lf 16980091067) (lf 9150539919346505515054) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 12818448432) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 891789697402585100) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 9002920916466635718676) (lf 2483134469)) (node (lf 1400995) (lf 1080956279210246160) (lf 990900776921169990) (lf 1400995)) (node (lf 1053962173196812426) (lf 8043744303011894837332) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621361844068098148) (lf 1044946171204460618) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 10537279629) (lf 3244369) (lf 1098993765584617508) (lf 10537279629)) (node (lf 96218744414351) (lf 7895990175650529263644) (lf 96218744414351) (lf 96218744414351)) (node (lf 133604958691475) (lf 860278797688422412) (lf 133604958691475) (lf 133604958691475)) (node (lf 17181843694) (lf 74770012209160) (lf 17181843694) (lf 17181843694))) (node (node (lf 1243039678521843716) (lf 783715955024183312) (lf 103359462211632) (lf 1243039678521843716)) (node (lf 171531867521081) (lf 1135012670488936512) (lf 171531867521081) (lf 171531867521081)) (node (lf 104575551798932480008470554) (lf 111063492804644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528306077753) (lf 8559955859918876213260) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663780156267462668) (lf 878307492936286266) (lf 7453376419664914595896) (lf 85837127663780156267462668)) (node (lf 516143) (lf 8265096208204882935862) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 1044940128856637490) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105595) (lf 1044912086612508684) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617434119) (lf 3359023) (lf 91264834125860) (lf 2617434119)) (node (lf 100617059360903) (lf 8855274904083629555728) (lf 1044950569250865232) (lf 100617059360903)) (node (lf 6241787917) (lf 9150566962934502342742) (lf 6241787917) (lf 6241787917)) (node (lf 7315742763) (lf 14966161488) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3318163) (lf 882796791798988838) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 8043708243428550230044) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135158293) (lf 1004423672578670604) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 1098953083654111240) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 107213659275292) (lf 990902974870536240) (lf 1237015)) (node (lf 136902151184553) (lf 1008926174573494362) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555817045) (lf 134148203995172) (lf 53332555817045) (lf 53332555817045)) (node (lf 1121531563521933496) (lf 882782497342357516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414155484147122316) (lf 981897979403911246) (lf 1098979471933669432) (lf 8117414155484147122316)) (node (lf 1153027620231119008) (lf 8265105217603160948794) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 990895278490615868) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 6936741465019331723284) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 145136608681988) (lf 3391803) (lf 127550328537124) (lf 145136608681988)) (node (lf 1044936279962468488) (lf 8265096187314162008080) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 107764958093380) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211047) (lf 122610311331932) (lf 7584211047) (lf 7584211047))) (node (node (lf 82209907429036952849072136) (lf 3309929) (lf 945847188461338662) (lf 82209907429036952849072136)) (node (lf 16443138197) (lf 8855446047466539712540) (lf 16443138197) (lf 16443138197)) (node (lf 134705007206597) (lf 846758100181942292) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114419) (lf 846751502105542664) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416458901) (lf 123158389915744) (lf 134148204101680) (lf 12416458901)) (node (lf 9224227824150620029082) (lf 8855274920576303972398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 860285396771553322) (lf 6241820701) (lf 6241820701)) (node (lf 16846119099) (lf 828739302619283468) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 1080981569252753494) (lf 990895279363031100) (lf 1269911)) (node (lf 56630687948871) (lf 8043744292016778559552) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 1044942878508122180) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 9002812830075578630164) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8117396136133673811988) (lf 155653)) (node (lf 1564823) (lf 1008926176385433690) (lf 9002902928456405270596) (lf 1564823)) (node (lf 12027736550504384708614) (lf 8855446067257749012544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1098986074036666436) (lf 6778560549) (lf 6778560549))) (node (node (lf 11342520455) (lf 3375425) (lf 990889780730806308) (lf 11342520455)) (node (lf 10994736881380318601250) (lf 8265105194513416765456) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998050958) (lf 666607518017028104) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 127558314983528) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724123619464) (lf 3457393) (lf 1098969576329019430) (lf 79724123619464)) (node (lf 103366442500244) (lf 837765199477293102) (lf 103366442500244) (lf 103366442500244)) (node (lf 990909030104334484) (lf 909832138022010900) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028053) (lf 9002857859474782650376) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101165808402580) (lf 138549740404803) (lf 882803388868755506) (lf 101165808402580)) (node (lf 68723839311931) (lf 8265006131814288850990) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890977949) (lf 1098983323848310826) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 9002839847275296391180) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1204363) (lf 3522833) (lf 8560172037099036901396) (lf 1204363)) (node (lf 1319057) (lf 8855139796094808195088) (lf 9003002007648207601732) (lf 1319057)) (node (lf 15570878600) (lf 9298122896727891165262) (lf 15570878600) (lf 15570878600)) (node (lf 16040911015) (lf 108858899685446) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3293511) (lf 1098986069003108388) (lf 11476787339)) (node (lf 12617859212) (lf 927833892684677148) (lf 12617859212) (lf 12617859212)) (node (lf 63227757764691) (lf 990896930509520904) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129454063665) (lf 8559919828922833928200) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 3416479) (lf 93465736773674) (lf 12013756563)) (node (lf 135802102669479) (lf 981886984623177786) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967253) (lf 105014500835364) (lf 8120967253) (lf 8120967253)) (node (lf 16712130775) (lf 990866692060708872) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 1080959579020197934) (lf 846777890384609336) (lf 14698111115)) (node (lf 12953559197) (lf 8855446057362144362542) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 7248535600) (lf 778331) (lf 778331)) (node (lf 1153060609606779068) (lf 8560199054298754662412) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 1098959680724140052) (lf 9463472261)) (node (lf 1315106069256880132) (lf 7822203192758487072784) (lf 990902974870585418) (lf 1315106069256880132)) (node (lf 5436432397) (lf 8265123246295321624660) (lf 5436432397) (lf 5436432397)) (node (lf 136905372803301) (lf 1098989367538212938) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973575) (lf 3293523) (lf 134148204101668) (lf 1140973575)) (node (lf 1071961176664227982) (lf 7822239228152575868956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 846753702135431180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 747672308155727880) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670547) (lf 878307490117713936) (lf 909834881834975280) (lf 117108525670547)) (node (lf 12953526455) (lf 1117005968560816206) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439131) (lf 14965932068) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943288) (lf 882782497342259212) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223348365) (lf 1080966176089964602) (lf 8560199078488010473528) (lf 88521223348365)) (node (lf 1581121) (lf 9298239977124063477814) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 882806688410271800) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 882786895388770324) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 93463857414180) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 8855301925681393827856) (lf 127550597431376) (lf 8486285992611741450374)) (node (lf 7315628045) (lf 9150666042126304673878) (lf 7315628045) (lf 7315628045)) (node (lf 16846250155) (lf 1044950575089516626) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898505) (lf 3514795) (lf 9002893904764476096550) (lf 44531361898505)) (node (lf 12550824083) (lf 7896161312436369653788) (lf 12550824083) (lf 12550824083)) (node (lf 5704818709) (lf 76973062479884) (lf 5704818709) (lf 5704818709)) (node (lf 68727597867123) (lf 9002812823478508863496) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1499287) (lf 954870333855924252) (lf 127550328799280) (lf 1499287)) (node (lf 33539064487963) (lf 1117015864165466208) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398294557) (lf 909832139229970470) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 990868890009862156) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 1135020368882270286) (lf 8560172059089269456956) (lf 221199)) (node (lf 1614019) (lf 7822347334334842257472) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 909834889686761540) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 846758097833033748) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 7305757411287486660628) (lf 155655)) (node (lf 8191210140627507527822) (lf 1080987068958376032) (lf 909834884116725828) (lf 8191210140627507527822)) (node (lf 15503909063) (lf 9298239982621621616704) (lf 15503909063) (lf 15503909063)) (node (lf 134155989721284) (lf 909835982755938374) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 1187977) (lf 3506497) (lf 101160438923300) (lf 1187977)) (node (lf 12550791339) (lf 8265123208911926280208) (lf 12550791339) (lf 12550791339)) (node (lf 7583965263) (lf 860280996443275272) (lf 7583965263) (lf 7583965263)) (node (lf 16040943791) (lf 134148204101727) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 3178869) (lf 846770193803214890) (lf 1204243)) (node (lf 134153036562580) (lf 1008901985317683246) (lf 134153036562580) (lf 134153036562580)) (node (lf 5839151175) (lf 81370236452884) (lf 5839151175) (lf 5839151175)) (node (lf 139104664461525) (lf 882780301003620360) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 837765192699297838) (lf 891810588123512882) (lf 1269787)) (node (lf 1423205656064114716) (lf 7822347324439237607470) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103322218709) (lf 107764957872176) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419772) (lf 8560136003903971360780) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 891794095449096212) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 837761899331797008) (lf 909835981749305414) (lf 15100813457)) (node (lf 7181295691) (lf 9298140911126400680014) (lf 7181295691) (lf 7181295691)) (node (lf 9076870068535266164902) (lf 111063492853834) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3457357) (lf 111057922768932) (lf 13624500363)) (node (lf 26941189349415) (lf 1008898685977493532) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020455122562727954) (lf 74774039224328) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225344864161882050265136) (lf 666607514862911496) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1220629) (lf 3383707) (lf 1098976173398310960) (lf 1220629)) (node (lf 9076653869361651826838) (lf 927847087629516864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 189124053745748) (lf 105015306240036) (lf 189124053745748) (lf 189124053745748)) (node (lf 16577781975) (lf 666609713080860684) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 1116988373153112110) (lf 7453367412465659838520) (lf 33537050976269)) (node (lf 2072765) (lf 9298239972726016966702) (lf 2072765) (lf 2072765)) (node (lf 1827035) (lf 882810542271004722) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 990868890010124300) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 990873289130475540) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 9150368766067990708240) (lf 945866979670638666) (lf 10847144907794593103878)) (node (lf 7315628107) (lf 9150593983432754987092) (lf 7315628107) (lf 7315628107)) (node (lf 16712081641) (lf 120959097602128) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731956875) (lf 3277145) (lf 1044926379994775590) (lf 9731956875)) (node (lf 62125695688721) (lf 9150422815860589019164) (lf 62125695688721) (lf 62125695688721)) (node (lf 1744981) (lf 891817738975625228) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 891787497708060680) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295474325) (lf 1008895936393117712) (lf 107759387836464) (lf 14295474325)) (node (lf 12953526441) (lf 1080980470076670036) (lf 12953526441) (lf 12953526441)) (node (lf 120410684874907) (lf 120952655151140) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 76973061996556) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572181645) (lf 981891934036115520) (lf 990893079265935416) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 9150449853951027707962) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 990896933730746424) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 747678905225494548) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 103358119936036) (lf 13356032135)) (node (lf 128105521160359) (lf 7896134284241535614992) (lf 1044950569519480914) (lf 128105521160359)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 1098993770618060882) (lf 7584194667) (lf 7584194667))) (node (node (lf 26940249612297) (lf 3228003) (lf 909818389563260966) (lf 26940249612297)) (node (lf 133603213598867) (lf 9150539909450900865052) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 105013292859412) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 828737103596027912) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 105564391079971) (lf 115455969345584) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1135043456814514296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321749) (lf 945860936248999974) (lf 6510321749) (lf 6510321749)) (node (lf 16980599019) (lf 7231925394598193938444) (lf 16980599019) (lf 16980599019))) (node (node (lf 778255) (lf 1008922877850550356) (lf 8117477222917199183932) (lf 778255)) (node (lf 1613893) (lf 9150512907644345892928) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 107764957970500) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 81369229557780) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 8117414150532183326740) (lf 1106053)) (node (lf 6509830173) (lf 1117024662070427760) (lf 1044942872669454404) (lf 6509830173)) (node (lf 15637995717) (lf 8265096221399022469198) (lf 15637995717) (lf 15637995717)) (node (lf 7047274567) (lf 122608834707526) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3195205) (lf 882808885621522468) (lf 2885787659)) (node (lf 15772115115) (lf 9298167898639304491024) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 882780300131205128) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 6124949611188743929864) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 3342709) (lf 882798992701292586) (lf 5570207763)) (node (lf 65424767508531) (lf 837769597523804214) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553951430) (lf 990873288258060308) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513108) (lf 8560199052099731406856) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107389979) (lf 954858789453594670) (lf 945853783786258482) (lf 6107389979)) (node (lf 12685107357) (lf 7896161322331974303790) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520916) (lf 111057050353712) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067245789) (lf 8560172032700990390284) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 8117477200926966628372) (lf 2483101701)) (node (lf 352291) (lf 963862688898400272) (lf 108858899562566) (lf 352291)) (node (lf 1053962173398212802) (lf 9150666037728258162766) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1621357445551800420) (lf 990902981514461258) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9731940491) (lf 3490127) (lf 7248412708) (lf 9731940491)) (node (lf 91276186993368266130636814) (lf 6862972507520915324956) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 118211795902611) (lf 666609717040283660) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541480) (lf 666607517010395144) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1243039678521843730) (lf 734172510832263184) (lf 1044936275599491120) (lf 1243039678521843730)) (node (lf 171528109367350) (lf 1008911880922333248) (lf 171528109367350) (lf 171528109367350)) (node (lf 51133398278219) (lf 122608700391460) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 927841589735833654) (lf 8560172056890246201400) (lf 85837127537679366701088780)) (node (lf 532543) (lf 7822284278442500816950) (lf 532543) (lf 532543)) (node (lf 6510321745) (lf 909832140035276850) (lf 6510321745) (lf 6510321745)) (node (lf 974943) (lf 8560235083095773691916) (lf 974943) (lf 974943)))) (node (node (node (lf 1543577607) (lf 3195179) (lf 1098959680724369428) (lf 1543577607)) (node (lf 127005338443943) (lf 7600896307069098344464) (lf 9003056054142271029322) (lf 127005338443943)) (node (lf 7315529797) (lf 9298276022413756923988) (lf 7315529797) (lf 7315529797)) (node (lf 9150666052579048063144) (lf 127550328922192) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3391835) (lf 7231952430489609371686) (lf 11745222795)) (node (lf 1369155863667154960) (lf 9150449837458353291292) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 5704933397) (lf 76972189941772) (lf 5704933397) (lf 5704933397)) (node (lf 16443662515) (lf 990866690986606600) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 1116999919636250640) (lf 990900775847247920) (lf 10537312389)) (node (lf 16711622825) (lf 1008923975550238806) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 7248535588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284712) (lf 7231889365801174908940) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117288054694580748428) (lf 1116999922857476160) (lf 945857084065988664) (lf 8117288054694580748428)) (node (lf 1153027620231151800) (lf 8855392020763685584954) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1098983324787834936) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 7748380189865518874644) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1188959098322862084) (lf 3277113) (lf 5369102372) (lf 1188959098322862084)) (node (lf 127555698237606) (lf 9150512881256066826256) (lf 9003056064037875679324) (lf 127555698237606)) (node (lf 100948774286038799349235726) (lf 9298276037806919712880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788193594314408036) (lf 1044956066809110620) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 82209907356971112272592904) (lf 3211625) (lf 1044926379995037734) (lf 82209907356971112272592904)) (node (lf 16443187379) (lf 8855401011470265925660) (lf 16443187379) (lf 16443187379)) (node (lf 134704470319301) (lf 860285395295158292) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798484) (lf 9002839845076273135624) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12416376981) (lf 116561320149076) (lf 1098999263142838320) (lf 12416376981)) (node (lf 102816351084699) (lf 7084387489496965791790) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 105014501408806) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 7231952416195958210572) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 981902379597906006) (lf 1098981670956695612) (lf 1319055)) (node (lf 15369543813) (lf 8855392024062220468288) (lf 15369543813) (lf 15369543813)) (node (lf 7852597349) (lf 945863680263340100) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 81371108605972) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 7453367392674450538516) (lf 1597573)) (node (lf 1319069) (lf 6862891436130552741904) (lf 8560235113882099269700) (lf 1319069)) (node (lf 15570878660) (lf 8043744299713359953998) (lf 15570878660) (lf 15570878660)) (node (lf 16577798375) (lf 990900776048754758) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3342661) (lf 909834881834975268) (lf 9597722763)) (node (lf 12684976269) (lf 783718704608559132) (lf 12684976269) (lf 12684976269)) (node (lf 62128917192721) (lf 105012487913480) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084186217) (lf 7231754255613330292744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013707411) (lf 3187075) (lf 909820590465564714) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 1080963977402253366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 81371108990996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 74774039101448) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698127515) (lf 1008901980485435427) (lf 9003001997752602951730) (lf 14698127515)) (node (lf 139100906021021) (lf 9298113871936450363438) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763703452) (lf 115461539381296) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 8560181039900245147660) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 945837291111841812) (lf 4630618117)) (node (lf 1466531) (lf 1116985076229275664) (lf 9003002008747719229510) (lf 1466531)) (node (lf 8634058124478159274122) (lf 8265105231896812109908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 1044957722653294666) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537246853) (lf 3342673) (lf 120953527566372) (lf 10537246853)) (node (lf 131403384971431) (lf 8264925057125391384604) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 860280996711710732) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541480) (lf 828737101985251336) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537312403) (lf 878297594512916496) (lf 990895278289027120) (lf 10537312403)) (node (lf 12953526455) (lf 954876381975183438) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 111057050353700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131065) (lf 666609717912698892) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663781805736230924) (lf 927843788759089210) (lf 891813886658396216) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 8855392018564662329398) (lf 1581247) (lf 1581247)) (node (lf 123709958095008) (lf 105015306715186) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105591) (lf 9003056020057410568204) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 1044926379994693668) (lf 4765048839)) (node (lf 127005875364007) (lf 9297996761853464100880) (lf 115455969345616) (lf 127005875364007)) (node (lf 7315529741) (lf 9298140915524447191126) (lf 7315529741) (lf 7315529741)) (node (lf 7181262891) (lf 134148203995216) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892968591) (lf 3375457) (lf 7748515307749944885286) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 8265069172313467502620) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6241820741) (lf 1044940126306500620) (lf 6241820741) (lf 6241820741)) (node (lf 16846315699) (lf 7453286321284087955464) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 783715955829489692) (lf 1044946171204288560) (lf 3691175955)) (node (lf 16711688377) (lf 1080983768611553370) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 860285396503117862) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410315186360) (lf 891789696731316236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615890572) (lf 1008919577168183374) (lf 7305793462074738245692) (lf 8117414157133615890572)) (node (lf 565315) (lf 9150548933142830039098) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1044938474623066172) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 7453250299084138692628) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9731907719) (lf 3506491) (lf 7248150564) (lf 9731907719)) (node (lf 127555698237576) (lf 8855391997673941401616) (lf 127555698237576) (lf 127555698237576)) (node (lf 113813078204559) (lf 120959097626716) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 1098999268176199772) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907429036952849055752) (lf 3342697) (lf 9002956955159259398182) (lf 82209907429036952849055752)) (node (lf 12685090965) (lf 9150593952646429409308) (lf 12685090965) (lf 12685090965)) (node (lf 121510330671253) (lf 882810540257738772) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 7748479262460251439112) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416360585) (lf 131952670957680) (lf 7231952437086679138354) (lf 12416360585)) (node (lf 9224227824150619963546) (lf 9150422825756193669166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 882810541734133802) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 7748461250260765179916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 1080981571400237142) (lf 1044938474891575356) (lf 1269903)) (node (lf 47834057990151) (lf 8265105220901695832128) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 1044942872669577284) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 7231952420594004721684) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 8560117993903508357140) (lf 286725)) (node (lf 1826967) (lf 1080983768276009050) (lf 909834882237677636) (lf 1826967)) (node (lf 14430101703) (lf 9150593972437638709312) (lf 14430101703) (lf 14430101703)) (node (lf 16443580645) (lf 1098986069003329604) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907717) (lf 3408193) (lf 1044932977064558628) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 8855401004873196158992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 105012487553032) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 1099005865245966440) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662170764) (lf 3482023) (lf 882798990016774186) (lf 87970662170764)) (node (lf 134153036562610) (lf 864786797241565230) (lf 134153036562610) (lf 134153036562610)) (node (lf 1098995421161226388) (lf 909808494965243924) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980582645) (lf 7453367386077380771848) (lf 16980582645) (lf 16980582645))) (node (node (lf 101165137297544) (lf 819750800632234030) (lf 8560172053591711318066) (lf 101165137297544)) (node (lf 68723570860061) (lf 8855301942174068244526) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 105015306240048) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329235005) (lf 7305757406889440149516) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1335435) (lf 3178773) (lf 882786898073387028) (lf 1335435)) (node (lf 1581217) (lf 9297861653864642740240) (lf 1044942872938086468) (lf 1581217)) (node (lf 15570862216) (lf 8265123242996786741326) (lf 15570862216) (lf 15570862216)) (node (lf 16577781959) (lf 1098987173548294214) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3342663) (lf 108857020432420) (lf 13624270987)) (node (lf 12617859212) (lf 954855490448949276) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222141603906) (lf 990866691188293640) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926083956785) (lf 630578721870413832) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14161240211) (lf 3506557) (lf 1044928579286925354) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1080966176425508922) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956272724) (lf 105014769303588) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16712130743) (lf 9003001974662858768392) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 1080971124630487086) (lf 8560136028093227171896) (lf 14698373275)) (node (lf 16980123837) (lf 9150593962542034059310) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 14966161456) (lf 778327) (lf 778327)) (node (lf 1139548161054572732) (lf 909804097791148044) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 8117513229723985657876) (lf 10000343173)) (node (lf 1315106069256880132) (lf 7895990169053459496976) (lf 1044946171204337738) (lf 1315106069256880132)) (node (lf 6241738821) (lf 8855419056655101018196) (lf 6241738821) (lf 6241738821)) (node (lf 16175145189) (lf 1099000918181838922) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154255887) (lf 3342675) (lf 882796790993518630) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 8855256896282189807644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 882810539720867852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 747672310303211528) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408787) (lf 927831143100301328) (lf 107757508788272) (lf 14295408787)) (node (lf 12416639145) (lf 1135020367070330958) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 115461539381284) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 909804095509135372) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506840682637) (lf 927848738507571264) (lf 909828287046959160) (lf 121506840682637)) (node (lf 35738222010417) (lf 7822284280641524072506) (lf 35738222010417) (lf 35738222010417)) (node (lf 942181) (lf 1004410481391730744) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 81369229459476) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 93465736462372) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 9150449830861283524624) (lf 1099005860212703312) (lf 8486322021408760414342)) (node (lf 12249052440094292082700) (lf 9298239994716249522262) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 15772246187) (lf 1044950569250971730) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175837705) (lf 3539297) (lf 7453376409769309945894) (lf 26939175837705)) (node (lf 16308986035) (lf 8043735265026314502172) (lf 16308986035) (lf 16308986035)) (node (lf 7852433429) (lf 122604942622732) (lf 7852433429) (lf 7852433429)) (node (lf 66528306159701) (lf 6936804508817045258248) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1761431) (lf 963877533110681628) (lf 7248412720) (lf 1761431)) (node (lf 67624059232307) (lf 1135030262674980960) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389369947) (lf 1004413778718703654) (lf 8389369947) (lf 8389369947)) (node (lf 8255332411) (lf 1044912086343614476) (lf 8255332411) (lf 8255332411))) (node (node (lf 778267) (lf 963886881576763476) (lf 7453376421863937851452) (lf 778267)) (node (lf 1630403) (lf 7896134310629814681664) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 909834883244310596) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 882786895388868628) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 7453331363877431509012) (lf 155659)) (node (lf 1318945) (lf 1117015863829921888) (lf 9002920942854914785348) (lf 1318945)) (node (lf 14430036103) (lf 9298276011418640646208) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 1004413780866187334) (lf 1892455) (lf 1892455))) (node (node (lf 11342585993) (lf 3522881) (lf 1044936275599491108) (lf 11342585993)) (node (lf 11745452171) (lf 8855419019271705673744) (lf 11745452171) (lf 11745452171)) (node (lf 5436465169) (lf 105012487651336) (lf 5436465169) (lf 5436465169)) (node (lf 16040911055) (lf 134155384815724) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 3195253) (lf 7453367404769078444074) (lf 1543675923)) (node (lf 1499191) (lf 1080959579355742254) (lf 1499191) (lf 1499191)) (node (lf 7986667591) (lf 122605479264276) (lf 7986667591) (lf 7986667591)) (node (lf 16980549861) (lf 9002893888271801679880) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946378259) (lf 864786796906020910) (lf 9002902918560800620594) (lf 1946378259)) (node (lf 12953559227) (lf 8043708253324154880046) (lf 12953559227) (lf 12953559227)) (node (lf 123709890928797) (lf 107758515421232) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658288700) (lf 7453367388276404027404) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3375389) (lf 891794097328144404) (lf 1089541)) (node (lf 15101075617) (lf 864783497096069136) (lf 909835983628353606) (lf 15101075617)) (node (lf 129207314800843) (lf 8855446074954330406990) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 111057050402890) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3359055) (lf 115454224498724) (lf 1155085)) (node (lf 61026184060971) (lf 1080956280015552540) (lf 61026184060971) (lf 61026184060971)) (node (lf 102158438020456222074355730) (lf 1098983321566609416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991998988336) (lf 6789068426640514777096) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 46731190509587) (lf 3408255) (lf 846777889042399280) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 954868685393788992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189124053827670) (lf 105015708942372) (lf 189124053827670) (lf 189124053827670)) (node (lf 16577781943) (lf 666609713886167052) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 1116999921649516590) (lf 882806687403638840) (lf 51129237020685)) (node (lf 16980091037) (lf 9298276001523035996206) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 882803389875388466) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 1044912086343876620) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 9003001981259928535060) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 9297942718657935556624) (lf 8560280153176907939914) (lf 10847144912192639614982)) (node (lf 6241738765) (lf 9298167936022699835476) (lf 6241738765) (lf 6241738765)) (node (lf 136905372803241) (lf 120952655151184) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731956871) (lf 3293529) (lf 91266713255974) (lf 9731956871)) (node (lf 62126769446929) (lf 7822284264148849655836) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820755) (lf 891789698409218060) (lf 6241820755) (lf 6241820755)) (node (lf 16577896691) (lf 909801896485978120) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220741) (lf 1008913528579162128) (lf 1098986069003108400) (lf 1220741)) (node (lf 1581241) (lf 1117009267095699540) (lf 1581241) (lf 1581241)) (node (lf 9224371956933029675210) (lf 127556167467044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283577) (lf 7231871351402665394188) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730837) (lf 1008911880586788928) (lf 1044936275599687736) (lf 121508719730837)) (node (lf 96718788228421268288176160) (lf 8265069188806141919290) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 942115) (lf 1044940129259290680) (lf 942115) (lf 942115)) (node (lf 2023647) (lf 7231871355800711905300) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 107756703318052) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 8043708236831480463376) (lf 9003056058540317540434) (lf 128104447402121)) (node (lf 44535523139655) (lf 9298167939321234718810) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389501035) (lf 1098993765584724050) (lf 8389501035) (lf 8389501035))) (node (node (lf 44533509398537) (lf 3309923) (lf 909818391442309158) (lf 44533509398537)) (node (lf 8929061901273685835922) (lf 9298113862040845713436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 860278798225293332) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250681444) (lf 7748461248061741924360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 105564391891008) (lf 1098993765584617520) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 7822239238048180518958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 990896932522786854) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 801717704855011340) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 1080980471888609364) (lf 990895278289190972) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 9298086860234290741312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 107758515519556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 945837291111579668) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 8560136008302017871892) (lf 1138821)) (node (lf 4362346513) (lf 1135039060579942512) (lf 107759387934788) (lf 4362346513)) (node (lf 13356277897) (lf 8855392031758801862734) (lf 13356277897) (lf 13356277897)) (node (lf 7047274535) (lf 945864786217418822) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3227973) (lf 103359462211620) (lf 5033271307)) (node (lf 15771984011) (lf 9150666003643397701648) (lf 15771984011) (lf 15771984011)) (node (lf 7584096337) (lf 891817738707189768) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 630578717843881992) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 3252619) (lf 7453376411968333201450) (lf 5570453523)) (node (lf 30239992635415) (lf 864791195288076342) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 1044940126843371540) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 909801898767892488) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 954870335063883822) (lf 990889780731052082) (lf 10537361555)) (node (lf 16980091067) (lf 8265096203806836424750) (lf 16980091067) (lf 16980091067)) (node (lf 1008927827197329564) (lf 122609103093808) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067049149) (lf 882782500026875916) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 8560199058696801173524) (lf 4630585349)) (node (lf 417827) (lf 981877087407915024) (lf 1098987168514834502) (lf 417827)) (node (lf 981897982089117834) (lf 9298239990318203011150) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1621361843598311524) (lf 1004423676739420234) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10537246859) (lf 3178833) (lf 134148203872292) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 7084333436405832597532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361361107) (lf 105012755988492) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541480) (lf 7748299118475156291592) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1243039678052057092) (lf 92369916657680) (lf 101162317971504) (lf 1243039678052057092)) (node (lf 171531867463734) (lf 1080969474960392256) (lf 171531867463734) (lf 171531867463734)) (node (lf 67626206978123) (lf 108864469516324) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147497) (lf 7453151215494289850380) (lf 8121147497) (lf 8121147497))) (node (node (lf 85837127663781805736280084) (lf 1008906383028650038) (lf 882806689282687032) (lf 85837127663781805736280084)) (node (lf 516155) (lf 7896134305132256542774) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 945860937054306354) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 909407) (lf 8560280119092047478796) (lf 909407) (lf 909407)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 91262686642212) (lf 2617319431)) (node (lf 100616656707719) (lf 7822257235954015617040) (lf 1098989367538319434) (lf 100616656707719)) (node (lf 5436383245) (lf 8265123247394833252438) (lf 5436383245) (lf 5436383245)) (node (lf 1925227) (lf 127558314950736) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3473755) (lf 846767994779959334) (lf 13892706443)) (node (lf 1466419) (lf 7822347314543632957468) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 122604942393356) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1044909887320358920) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 1134996725959720976) (lf 108858899480624) (lf 14295474325)) (node (lf 2039993) (lf 1080981569588297814) (lf 2039993) (lf 2039993)) (node (lf 9224371956382669815962) (lf 14966161444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 8560054939110678544396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414157133615939732) (lf 1135014321366990912) (lf 990893080339775544) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 9298113878533520130106) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 882810542942093372) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 747678909252026388) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 145136138895364) (lf 3309881) (lf 115454224236580) (lf 145136138895364)) (node (lf 127554691580040) (lf 9298086833846011674640) (lf 1098999263142969436) (lf 127554691580040)) (node (lf 100949364644900102929465358) (lf 105012756471820) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 120959097733212) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429028706310520840) (lf 3228009) (lf 91266713518118) (lf 82209907429028706310520840)) (node (lf 12685041813) (lf 8265123215508996046876) (lf 12685041813) (lf 12685041813)) (node (lf 117112149942421) (lf 860288693830090772) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250566740) (lf 7231970428395444469768) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12416376969) (lf 117660831776854) (lf 127550597431344) (lf 12416376969)) (node (lf 7010609527555859234970) (lf 7822257252446690033710) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 1098983323579875366) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 7305739392490930634764) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 1008923975214694486) (lf 8117513251714218213436) (lf 1564833)) (node (lf 1026937276495052932) (lf 9150539929242110165056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 1004418178778546244) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 1098959680723877908) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 882786896194338836) (lf 1138823)) (node (lf 10805813393) (lf 7084252365015470014480) (lf 945863681135755332) (lf 10805813393)) (node (lf 13289160840) (lf 8265105228598277226574) (lf 13289160840) (lf 13289160840)) (node (lf 15638257863) (lf 1044943978019749958) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3162439) (lf 107757508788260) (lf 10403029131)) (node (lf 12617859212) (lf 819747501627588636) (lf 12617859212) (lf 12617859212)) (node (lf 12396716473473078771728) (lf 74773166686216) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 7305541231908302716936) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 3219847) (lf 9002920928561263624234) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 1135007172930797622) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510272597) (lf 1098983322371915796) (lf 6510272597) (lf 6510272597)) (node (lf 7986667575) (lf 1098953083654373384) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 1008901984982138926) (lf 9003056040948131495986) (lf 12550627475)) (node (lf 1581245) (lf 8855401021365870575662) (lf 1581245) (lf 1581245)) (node (lf 1135030266232471708) (lf 120959097602096) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975708) (lf 909804095912099852) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 990873288056635412) (lf 2483200005)) (node (lf 160531180961796) (lf 1134999474738790416) (lf 1044943972449714246) (lf 160531180961796)) (node (lf 5436432453) (lf 8855401042256591503444) (lf 5436432453) (lf 5436432453)) (node (lf 16175145191) (lf 111063493083210) (lf 16175145191) (lf 16175145191))) (node (node (lf 702640716170477700) (lf 3162451) (lf 1098999263142838308) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 8855220867485170778140) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 105012756086796) (lf 120410953375891) (lf 120410953375891)) (node (lf 17181843688) (lf 846751500763168776) (lf 17181843688) (lf 17181843688))) (node (node (lf 1220755) (lf 819744752043212816) (lf 1044938474622779440) (lf 1220755)) (node (lf 12416639145) (lf 981897979739455566) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 122609103093796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034793) (lf 9002677717688710758412) (lf 8658034793) (lf 8658034793))) (node (node (lf 86322065875085) (lf 954870335869190202) (lf 891813888537444408) (lf 86322065875085)) (node (lf 1564859) (lf 9298113876334496874550) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 1098983324385181746) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105583) (lf 1098955282677858316) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 91266713174052) (lf 9597689991)) (node (lf 127005338427527) (lf 7822284257551779889168) (lf 1044956066809086032) (lf 127005338427527)) (node (lf 7315628101) (lf 8855446079352376918102) (lf 7315628101) (lf 7315628101)) (node (lf 16040943819) (lf 134155384815696) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842263877932630150) (lf 3408225) (lf 8117450189224807006246) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 8855364982673246896156) (lf 12550856883) (lf 12550856883)) (node (lf 7852499029) (lf 1044912086343999500) (lf 7852499029) (lf 7852499029)) (node (lf 16309182643) (lf 801715505831755784) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 878307490923020316) (lf 111057922768944) (lf 5838921751)) (node (lf 16711622825) (lf 1117012565630582874) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 860290894061338662) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410180968632) (lf 909804095509233676) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 270363) (lf 1008919579315667022) (lf 882808886426894396) (lf 270363)) (node (lf 581699) (lf 8855446063959214129210) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 891820491177246788) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 765693305882492948) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9731907719) (lf 3522875) (lf 134148203610148) (lf 9731907719)) (node (lf 1400875) (lf 9150539902853831098384) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 12818677855) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 1098999263142862940) (lf 7584210991) (lf 7584210991))) (node (node (lf 88520417976457) (lf 3244397) (lf 990883184735125542) (lf 88520417976457)) (node (lf 16443220153) (lf 9298167905236374257692) (lf 16443220153) (lf 16443220153)) (node (lf 134705007206549) (lf 882786897200971796) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549875) (lf 8117414143935113560072) (lf 16980549875) (lf 16980549875))) (node (node (lf 12416458889) (lf 136350717468792) (lf 828760193340211250) (lf 12416458889)) (node (lf 9224227823600260169882) (lf 9297996778346138517550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 1004410480452206634) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 8117396131735627300876) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 1117010368419266646) (lf 9003056046445689634876) (lf 1564827)) (node (lf 12027736550504854511682) (lf 8855401031261475225664) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315693605) (lf 107764958199876) (lf 7315693605) (lf 7315693605)) (node (lf 17248952513) (lf 7453313349478921994260) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p33659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e829ccc5af0e5a103428d50fd8b5e12149c1872d0a353f667ec90fd09b243929cbd14f1fee13648b7539584520612263c129098d4e4e2bd856d15f94e461f486670bdd4e3e2d582290fe616fa1bdc3bf06f54e360f881fb03014e2e26484c302d6146a9c4d37d270f08740fd81d6a70b047c264538380c6099a9c0c5ad0b5e130a314c6290c4a1f5a9bfc28d06f10b6e11b82daa6fb08740c0537b859a2e229bcc3eb023e131a9bbc77106f54bb63f892eca6eb0fac26353738c2a016431b937180ee4dbe47d881991b620629b6c2390c42098a9b5c3bd044e0e8c1eb437d877e0df29b4c3bf0ee20df29b3c21f0176041a162c3c305894d961de822107a54d8e2fb8636a6c3196c32e920ca6bf0b049adc6910d1a17ba2e1c7fd0b850f6e40083da9f473e8c9ad8f9308923ee29adcfa326b6111c7cb535d8bee0fba9adc44d1f473e9c7d1845f1f1d3b269ad8ec901d23d629adc0eb01de3a629acc7c50f761d7294bc7dd0f1d23b60b385189137113c225922290b707c40fd818290b3236c44d485783e207ec0c4484f822a00fc26d92cb105b4b1409b482b91b620aa410c89d0efb220c416471d8bba177c3be44858c564a5a1b0c5ab01a612120aec3bd100208bc1eb4031893a08643f485a30cfe0eec063836111ba23844968907106e216c4958821120a4d5415c80f901f61abc358827f0c2e015c04a80310cb617cc144885910ae236c48b880d11da213c00985d1049e057438e81ef0f7206343b0837ca6af200411783d8a6ab19fc1dd82cd018e0ada1d4c3a926a71fd41ec53518fc20f329a7c5a30fd212742db534d84560f623d4c0bb016e1ea4033802ca69717ec9a4c03504854d1e429883ea68b4c743f787d6a6870f9c2d885af08254c6e116931aa67f200499f47538e961d4c3eb534189ce04da431c09b050d042e48e8862820b042c0fa8104a67f16ac11785c2a67b089499dc0d302054ce699c86030bfe48aa99cd0a30bf642920c5c18b242e1804934418b8bf617f490c4187830e07cc0c553378252132a18dc3b906354cd640b8894a5df0ed4977530187ce01a406e84129ad70f9c2d893011ad54cce1909296a66300b40b482eb06554cbe0518436a65b06740cc8436a65716bc94e802d032e0832994c885264f24b442d53258b4616dc0da932391be20c64928830a643089c98fc16703114c763b6876b0bdd4c6e068810884cb08e41325319814610e294bc239252d4c5e8b3844922b14c1e98a9217260e481a98ad315089611247d85315a492118c7cf53139e123c742248f12a6230ef41ed530f8c0e1d4432a530d83ca03e2985c76f0b161e92984c1930a7d4c1e22884491f214ae62d880dd25714c16051843aa6070f9c1628485260301b420952ff8ee612dc2a952fd8b164bee1d887a6a5f33c2478e84631d454bde97b921708c23ec297bc45f08ca3e4297acfad24c2118c90952f38b46086c97785b725e32234471c8e511c54bbe10d83d0a5db1a0c3eb52eb8b5a0efc3bd87d683bb1c143d141db83b607c40ee52e98c32017420252e7844a0622972c24325c701d4970c841102f247c40b52df8d121aea96ec77f0b390916118883f04891d7e3b887d68eb71d7c3de875aa5b7201c44952d9846200ec12352d7843a061244bc89711ff245c47f52d58f0a1bd2969c73102e20caa968c17902e60832967c5eb0bae0fda966c4db022a04e2965c603048d4b2639881710a314b1e09c92c5908a20a64808828a5871d1c3a687d6a5831a1c35d52bf8d120b1295ec1f903e614643eb84b30cca17ba95dc5ab0b851afe1f492ba86471884136832300d6099a35cc6b90f7e1afa95dc667015a10e295ac5cb0c6d4a063bc8378823717bc34a86d10fad001e00380052569046608d81190419039607180e525014ae6349848485870f0c16152b78b621a4c2445281806a41d23d4c1bf038a02dc106811925011e9e3d387bb0f514a0611c80bf005a06fc0e29280a56b1b1c16d52b38b621212452c8db1149227e20a9152900f201c44f52a9800e000430b824c915b241c456510f87ca4aa2429c91d10a5230e0b3820c8cb3196c32c910e9017202c46140098012000447ac6150805202640488f4a56318dc2e586ec90cf202c43348a190122282957c7391ed54ab601a80311e914aae3ee86b0909b247c42652a98c1614041fb42bf87860afa953c4151f352156426891f10a942567e2908b05fa4252425c91d10952196432891710ad4a9630b8636a54703f4950c8e1253f241c410529d82d605bc016416982da05a4016529b82c6058401643d9877a0f6294cc76f033a154a94bc06d04cd204e43c892d12410f3e1da83ce902319fc24b87e90b4a031c10c85b711ba2384409881111a62084482853f01f2114435752958f861efc14782c2a52729fc53d852314f14a4626784dd23614a3e35286a323b14a360cc819d08754a2e94591c708c646b2945c451089646da121c2310485269e3e187bb05260df24a9c7c30f76066c1bd493d927a274c4a282cd132124f649e89a70592254a944c2cb059e2902943d2870d461a7c89f5287a2821a948fe493d85960b3c49e52858f861f04941c067250301ac106527f85960b3c526527d809a0fda823c4d109ba411a748d27d1d2200c401a8f2c9d2349f4755803b1d2149f60198039007e3a4a93dc21b0799) (ReplayFast.packedGroup 6 0x6e2a19c62104c950c611192baa85f06742aa542d83ca50ae33e8476a85307f408154278ec614faa12c883124d4cf6046933ca847101c2415421880e121c359c7cd0a351ab635987ad0d59507e10a85b6a83b084ca0dc7eb079d506606483cf01f6505e411888ca82b16449fe54138fda0f3aa08c0d127e9503e3f683cf25e34bc42db540d82ca0612a05c0c908ed502648286b0a80f11547ad540583724c8c2db490b911e242aa01c2292575500611685c0a7ff08b495d53fd8446170229ec1930ec6128c29e53fb8b6e4fe64718908a7ef034414693f58d120b0a9f9c69305854e5e9df9396a7e3202c44c53ef8ec614f29f6c20303114fae3c893e99222237a9f3d34f254203ea1edc3bd07b54f9642c883aa7c70884988406180be018410653e1901a20ea9e6c22726214ece0968180a5471274951934ea71707bc477482581f21abc412890aa6ff1a1c243535f8c024f329aec4070a354d463b18906a683032407d53318d0e1af2992c2c5257e1a4432a53098d120b0243fc87f11cd00c61df8030a57b08ec95e47a980961ea2981c3c3260509163008244a5eb0fac9c552f387824cc2958c5f5256120462ae8810923308e448c52ed87864d7a965c215264949ee01a92e4a4434efc9104d6b80664d02499c60325a924c61da92f2925f4bdc97a45bf8b5616fa496c5a52765226e228889a925700dc9ae49258eda4bb21fbc3e907ed248e1e1937e923f0ed49a8484f8462213a48ec5af1ad5218e32e8862922f1ffc35d49078b4a4c2247ac3df11e9239601f92ca91b7180c12141dd8fde077246cc5f904850b6611b82d8847f08c411f43d1876a0f4215bc3bb056d0a1611a8284851308d4144428b846a0a2a143c235050d16de2d185b687ff0f7c1ff440587be101218ec3b90639093e119824e849b08cc126424b8466092a15cc3bb05710ad61dd82b4863f0ee418f424184620902141c23505050b7611b82dc91230ed493d43cd876a0f321e5c3b5079512ae1f184aa88030f7c200440387be100a253c3e3094d12be1f184ae89530f8c254453b8b4a14ea29fc5a50a7d11de2d48476911f2244447487f912221fa437c89110dd2096448882483df23940f7483391ca20ca45ac8e51169220e47288d89047239441140139106004a424c8831091206e441881a901b236c40648cf91b6233a462c8db1189241648389049167241c459485d920e2172488c9251245235649288d491572494455487b924a21ea475c92d11d5203e496880e91a724b446948af925a22ba43cc92d10f124064808910919b240446648819202220243ac90110e922ee48b88ba90c3245c43048cb923e232a45cc91f117121ce48f887290bf247c42f48e9923a23a2402c91d100922fe48e88be8f7324cc3dc48f1925e1ee2477c9310f7123ae49587b88ba323ac2e848e991d2174241ec8f10ba120ee47785d083df20f40f74837907607ba407c83703dd004e4078012901b20340094805900a004a123c2310bf6091a9efc04f09fa4f5a1b8c3b706e10db61db836c86df0edc1b7453d8b4a14f223ac5a908e911ce2d4847288f316a423c44ad87c612b2823c4e5208d4ec61df93b08b8716ac2e143db845e0f6a9c1c239270549f61f2927c91db16bc476539184764e429bbc3bf26ed4e161f59384a7bb0d3c9b553338c564cca9a7c219269d4bbe3f692eea65b0fa4996532f87d24cba99bc6df266d4c161f49304a7b717fc96c531987d24c62974c3df25d14b3e02692cea5ff16b497f52bf87864afa940c3bf25014a662c5929885830f0c16042c787860b1a244c5b109114f661f4927c8a9f16b42a753d787ca0fda21ec3e9087910de1f48436886b0fa421a44838b62120a240c5b10901121e2d8848686530f04194432d87820cb2197c3c1065d130e1f584c286ff0efc1bf4379877e0de21bbc3bf06ed099e11c826684c708e41314269847209a2265c3eb099513161f584c484c308e4130451d8b5e147228dc5af0a3514662d78518864f0f04193432b87820caa94ac0d525290bbe11e82ee853708ec14d441387ce104a21cc3e9087110ee1f4843a89930fac26445158b5e145228bc5af0a2d0f561de83d487af0ef41eb43d3877a0f4a2abc5ad0aad154e2d685528aa316b42a845558b5a1552946c3e9251916f62d585bc8b7716ac2dd45c18b5617029e3c3e7278d4f0e1a593c2a7030fac9c043a984420ea2964c5af25914b4e1e092d2864708e4191510f809e443a41cc83903dd4f5602083eea1fb20841f7491982ce43f40c1486b923221aa9e9c6890d6d4f461128108a79f066c0e953cd8de6244e1f7885912253f6608993a09fab3f547ec53cb9056244a9e4c22903114f1e036862b08254f1606c80d500590fbe1ee83eea7870f043938165065516fe2c685be934f068c4d353c1a75a1ad29dfc4d309ce138c81044c787d6131a9dec4e709c63f3a7ead3bd1faa13b486e53bd89b6135c7e753bb82ce4e629dcc21307064ede0c881b6a76b085447381b7106b224441a53b3832a1da4251853ca7631dc41bc53af8a4a14845aa53ad8d0a1a0c2f753ab8782059419353a9832e00b29d3c6210ca94e962f78655263a4bb27d4c44908c63ea2910d02909aa48829d1c7bd0f8a1e7a9d0c3dd008204dc41083ee898f1b7c263539f87d60f94283539d833202dc0e9539b8fe2)) (q (ReplayFast.packedGroup 6 0x35d2677c01f017d32ee42482429917322c6b08d6908aa35d2645cd69191633bc3ea87c30fa2443c9ef84fd2b3e35dc2ea8d751ae21ad434f845d088632ec6b293050a8235b43aa84d30e723142acfc60927bd357ea5f82429abb18541ff4c8bab76322cada4d258a824c12645d5bb2b5e3574692803f2b6e211c4158131103256ec26687c30fa2139426a8d611ada56ac30586d3197606b46af82ff0f3a1c543ae841b2b3e322aaddcd5d1a4a00fc41695b6ab7320ac09b55b7aaea3492adac4e71aed56ce39c84e70de556ae30595aaab63211448086eeab5f13846b755ad8da61c52ad5c4fb24f9357608a81131ada3574ad4c3bf0782569e09486df05dd5696304927ca87b02bca1e486591fe19d2001c003000a0a2443282dcab4704dc9e586f2ab434acc209559f80f603a46b4559d807e566e09b92c511b156662e48632ab2f02440c45595807e564e09b92c504854d8e30a9362ab231b3408b84aaab1f090c379958d92022112ac5c60b2b1301249eb55878d8e1bcaac2c6d32709560e0a98184ab030f041e1806304c1541633f9504aaff0edc3b288eaa89b1fac10b82cf28995196a328242aafb08ec11c82c0aaf7130428e55798fee193c35b55778eca1e42a74c02d278a53a2abac03f047d20461668810aae702cc10881b8a8031ff4a00557185860b1414882550bdd55be11481670b821ef428d54f58c5e1a84a7a8422aadb07ec2ab549f8196527aab5d2b3090e10bca1b556982ce060aab3c7bd0f9a1adaab2c22707a5558e03b9561a5c2090aaafc1a70ef6154aaaec7f90eb1556e3fc93fc810f021ca6e5559a82e0f42aabc1910eca0db29b4c39b26d155562ae842b09164912aa9c3a507b1554638f815f0639551e2bf944684570d3c1159546a7d318141f74793a7d21e4aa23c387288d553e0b4802d05c20caaaa6d29d0a35552e2b58565189d552638d831caa8f0e7c1e95545aa8a476439e9278aa8b1ce43a191daaa871d8c9f55541832e074a904cfa3113648242319250aa7f049c091820ca8f32c9c5b59479155d54f62b985750aba2be2a9dc4b10a2954e62588506828f051c0165537a8a2059417b8184aa6b15cc2ba856d15dd54ce1cf83d8a6a70e8c9a9553183360e540e9552f8446163c2de552daa5a2a4c2458a74aa5b12642478c30aa570efc0cd820ca99b036c34394ccaa531eec35d55279832124c53f5525829a060aa8ed51d18e1548e34980dd090d53e60af94f890f721ec4435521811e0422a55c39d2955504e10d9412a8831da4a20551f8ca21ae2a8ec48b1869546ea8d8a93092e2a5aa8dc499093631c2a8cc21726aa1fac993888507a1209610887dd01662092986c211104620cc98655178166084424c94832a2b4a8407c54b5833652d2a89c28d06f9544606c825b058905060a0950f82a200b241bc83701f154362588518a9f71a4ca7d432f857e080c197550b90021702a84c215092e520aa83c7630f21541616686aeaa0753ac0db4afd8ae615fc57e550191662382437c1710a351ee643787b8a7d71f7c9f554ffa78a0b12a7ec3eb07d21542a7dc0dd058953e638f831aa9ef068410654f580e203eaa79c7bb0f7e53c62aa94ef83fa4acaa76d445037153ae419887ca88f06443b29447037153a614782c2a9cf059c9ae54e5876e21e4407836d02b60b5c19554e383fa1552a70c8090ba151ee1c8947aa7e703749f954df8c5e09eaa6ec07f0059536e3e587a4a75316c4243820d08164ea2a3ac22328e952761df949ca9b3011c030802ca9af07f408454d5845a170aa69c40b0905534641881b8a81f086ca0740cd819a041a98bd317228d533e11687f3257553362058486a997101c20e54c991aa237aa63c5d5260953161e794c383725306419888ca97f51941f748258ce62092a5ec1f5257552ee3f892dea8f7520414683d903e207d4a3d54b98f8e5122a5bc7ff269950563f99414a96b0a349b454b384fe51de0c89476a963065c0cc802ca95f059c28d5477870e51da9a9c22b26a520de94f8836a95b235445854ab83364da2a54c7bd0f8a1e92a53cf651eb6111c7af54a588964532a51c7290fad5286215949f8d0211daa4ec77506f61b643eb549b84421ffc1ec54998c6e525e4048840a92b1b1c474547d833651f2a49d49308c2113c8a25493a292112c8ad54918cca0a6aa47c77906f9523610e8188904b031c33f8824a91706441c181b8a9130e243f083cea90f0844a419455870e5152a42c0c7059203e2a41c5770fbe16daa40c28d0f761efc1be81fd289151fe13f935480630b34018547d851a51eea2487c706f951e60c894778eca0dbaa3ac7fd0b81230e2d788c2a8e71f841e794718f2251be4888886a8db052409e802ca8d72004a2d5469896223b2a33c1e528995196424889ca8c71da4215853ea8c30a44334545f82d20cb2a2ec77b0aad516e113945986b24c4205ac0b9016a00b2a2bc5570aaa12c42cf5455832215dc10a88df106202cc0dc5453893a0b3ca07545182ca0caaa05c67d2815513e02580bea89b0f3ca0b80f8a8970344a24c28d0585509633987dd0afe064c3b1842b0f22509429f54478f22511641a8928a887034c0845441832a14faa1fc29b054550f613f82a2a6cf03449b3543b83ea080c0c1543982ca0cb2a1bc4090bdd50d60318264a7d74fac2db530da61a) (q (ReplayFast.packedGroup 6 0x35666a98e691a3620f602188d909b252fa252c3bf07820f0c13485df05de0474012860f0bba56a42528d4719da136402083ef112a202431a86a11a5512961ee82310086236441f8847108235a44038859101211241f78635190219b421c883d11d211b425283fe9a5b35dc6d68db31a5a36f402188d90c2a210440486350d42361a68bcdfb1a9e3a1c6dd80432b520bec7328d1709b2357a648cc91194237ea6a5c0a1053532de0e882a099433a0422a8e529923324465b8c97194233366ff8d8d0d4238441204ca19aee010c6508cab1c4656041358dd311b22104404874326c532860218c97089232046bd8ca10cb635e43508ca59c22090a650c4491902205c36086cd107932060218c97199920f602183c1078620f46508243108e21641f7845f08c613346528e2d190120f60218c9707820f0c03182690bba090c42088090c6a1a846ce845f08c6367c6928cbe902f010c1ee8c97046e205c41e4c979aee0f041e1860f0c2a09a40318c96996f32446bb83c1078634c46438d371ab2354c03186151a5609a435085df0c6a23cc65b84491a7532de1ee82371af6349c32d8cb711d132466bb8c911a96377c69b8e231b23010c6bb8243108e210440c88091c661a846c84e3387820f0c31a860f04d2014403b4d4b9c3e34c46a984491a7618541ef82371af6349c32d8a8f10761b0465bc6cd1a8e0f041e1845f08c6352c65b84f11c5b150405184c9087600842ee8268951f00dc02c8a8e9ad300dc6b44e1f80b2375601a95629b2700d46464d6980b235a26c2c035107e23626bdc3bf078635c633380ad0535333612188411b262024654c6a10c6932467028e2701373564021809a991b205c44e409b80b2558a04bcc8b1aee0efc1e083c3012e174c2f885d50bae1824305826900a2007c010806305360bbc64683f10136389c7438dbf1ab23a2c6c283df0c2a08dc01a865b048620fc40388e9080a1b3428593751cd9026e1df83c105de0f0c14d809b1b6634b46dd8d7b1b7a0f7c30a8231006a196c121883f100e23a420286c51999026e1df83c105de08143e882370d8e146c9ba809b192235c42698e1699231ce41df83c3053618546ea86371a4e23d4479409b8d8e387c6a78e65006a143426981170486026c25548f58c2a0f7c40388e911ea197432d846d087238fa646ccaf1956325c6548c87191a324432d83df0c2a1ce411886c71c37538431b4e11a92e18d2705c65b11d1375630a86371b9f23f46e6c84919a535c670f8d371b66389c01a86c70e721bccac688d8993300549eb4817909223622dac01927ad025e64585b5012e32646b8881687c3044c1f08dc9a79635aa1f0c5f507c136de20285cb095536d62558d839016228a685c5f929322362408c1950ed22042669c03511b132760a98182902f334c1f98d771c22327402c820903ee0f041e184250c4204246a08269006a007c03b80bf102e055c42095751a1535c62da8d772b02106c1358e111ca637246a086150e8635b62fc863719bb23f442482409933322c2da80971aee1f2c3ea820903fe33749ef84f70aa632626b4d2e100ed35862fa873926e533766458cdd0122560266ec20503ee060a64cc4871c9a35942278e2c951f206403b48c58226566a1f0c6c72b65025e6bb83bf0faa08241e083c327ae005400b8019005e013c024804d04c209a42ee85df0c1e190c14d8097090e10e204dc8c5108d025e1df83c105de08143e8809b151e0f8404b8d6119ba326470f8d811a6e36cc2fc82350cba090c28d883f26ea23a43668e1699bb0f841df83c105de08143e88c87191a32a464882310cba17e428d824326ea20fc66e8ca09ac30f841df83c105de08143e88d1719da33c467a85f90462197428d824326ea20fc6888cdd8d9a23a264cc059077e0f041778c991a4e34b411a8113100b201440a8076993301641df83c105de08c464c8807100a101408a8113199b142c9ba8db6993320fcaba45b59aee0efc3ea820907820f0c24385b527ae005400b8019005e013c024804d04c209a42ee85df0c860a6c21c82ef01361114547cd051c16360c64c8d3b1b6a0f7c11a809500b2044c5479574813733746598ccd198233446408cb7197a0f7c11b811300b2026c46c8a8f901a211a2dacd77077e0f041e18d611ad216d46b28a8f1ae24db4310826d04d2007c01084390bca0bbc1844a8f8f9607fc27a84fb0aa516d66b487c303ee35b42e08a8f1ade11046bb8e0b1c7208143ea87c30fa2146c6b885b509ea38cc35e8d930a1a1a9462f4d7787820f0c6bac62b00da09a26b6cd691ac208140fb87d109f613bc28c93c71ada35c63e181f7257635843e88755084a5604047826b2a5a35c43a1873d1d0d35c66e787391ba92a3e5478d6f840a07dc6b6c41b03052a3e1e08a8f090a56042124a8f841207dca908e730f8607dc2e08d610fa22a3c652826b0eba37343a1952c951f39cc0ff87cb0aaa1f0c0fb85c10faa1af46cf80ef0d4a29cc5489555151d35a66b082050f961f0c0fb81ff0fa2443c9ef84f70b82154c28c93c71aca35a47308e1b1c6a14342378c1f092e30846b68c230c9a1d526b6ce7d07820f0c39c8d6d1ce609b49b64d6d9cfa1cf46e64d6988b2110471f4d6587820f0c21a84370bba007c1344d618faa08241e083c3090e102420582689917322c6b78d6908b2) (ReplayFast.packedGroup 6 0x32ca6a3ccbb118d350639c85269a3f16cc2cf4d1b8ede153a682c1ad1a074b1c1214cfd8dda33e6339863099ef1ce43184cf584622392678c6670875324e2f98c9319db525c1214ce987620aa2671d5990ce9331e15182a907260a6a661c595033a167a660c19d0aad32ce190826699571dc43d04c978c2a18da63bc82d27b52ed63e287bd17631c3c3d0488188260194213484d8526068c1bb43b3822e0b741d98242901b213442046c98da60ace2a093848133010c9f4405b9a0a026402d84cd1a9d026602d8d05027233f401f8099048617fc6ff40999b5a33f4089803f099a20b202dcd050132016c15946338c061b1c12182db0767042c41f42b3998e0a746be81391b5a33f40898381012e08cc1e183bd07660acc125863317020bfc70283ab075a23946ff8ab9173a20fc109878302161b22319c29d1afa325c04b42b399fa08140fb84e705650ece10281f70d8e0ace702828185fe0612125c20503ee061202dc0991a0a04e41258cb302723304159811318ee181402183dd09ca016c66182ff0c6633a202dc09704660efc1d983c107860ef41888bb116de2ed41218369055a0ac414083ab075a211c4068ac5177e016c1099489101e2212125cd4f1a82353c44084e50496138c68f424b8c0a010c04b82ff048633dc68d8cf3107e0c4432d82ad10a6212c1258286990f084ca624881853a139467846c985b60b7418883690372530448f46338c0a010c04b8233297e23921c5c11707150e36302804304850e2e36684ac8133341404c8dd719f20a0e02186051956090a04ccd0502720a0c6638cc11966010c3028243107e211c4228843105623fc1828ce30216214c63b80990892321a159cc87050b112467142839a0a04e41418cfd007e36b463d8097060a0c2c1428dff0bfe090c41f8847108a210c4208853021620ac47f8809013235f468185d50bca363438a87350ea237ec30b86328133220408983631aa60262142ccfd0efe37fc01f8c7b0bfe090c41f88451086214c085888111fe02646be81ab9af637942218dec8133044c04b83b306c6196c142828905ba0e2c1c682d90cea0acc15880990d921b2c3f581ab062e4e2a141c0430c0a090c42388590506328467a428380861814121883f0216214c6a784e519da0d8c6a38285050617346acc00f05b9351e6a380969aa70efc1de813107120d4c5904d4f8c0a19ba6a3c2ad19e535062728cf49a770f4448dc88f123534de2e383ee9a5f1f9c1e84d2d8baa179438a4139827234166988d5308aa350241dc84b049904e6ad481390c0a180c6f98e0505f633f401f883b2aea211c415866d89aa04da09cc1390cda3414272866e9a23006401280be9a0b010c121884710b256a468884d107dd092e005824a99db33c46bd8d050892346a41dc10d107504e633695a9198e37cc67e803f027233b412184db022a20b2676c0e1007e381417a82f91b86375c121884310c236346f683c71bfe1a8c16a4139807e56a46f98115077e0f041218847105633b46be80a11a0617941778019017e06a426a81389a4f136c36292d499db56a46f9827f109e381417c82a08cdb19b42f282f719da331c68182a099db0becad48ced0cdd345e15682d09a070efc1e18d4a99db138c2688e6c999b1cec3794cbd85ea09d2657c04311b232ae4238859194313941f74c97855a3632649c6150d3e18d2648c61519171a9431a400386c6000a643ccbd1af63342319c6a10c65320630a8634951f4b84aba48f58da64dd240bc115026d025e6458817012d23a60e682a8907b179414d483b822a0efc1e095a905de1b54736481787820f0c9b6826d04de1d5a03ac03707de4cd403a4757840a07dc0c4409b903601da04bc09701361d5c2fc85f71a611d5e6fd86051a9d026e04b809b19151b9e40486328cdf010c6af466d877e0f04274c11d05dd129616782cd170110b62768fd8848b016403b42378da6047c27c93748137026c6bb82371bbe37ec6988dff0c2a09146498035107a090a122cd771bbe1854ac0826b1b1a370c350873b0482525c3194237813635dc25286c7194208dc69b8e231b2235dc7118449102e320432d8d7b1b0108de65082451aa6010c11b8cab2b0209ac6e982430e7621044049362846f010c30a86c7046e0f7402c8d851b26201c47483ef080613a426b846d085a39dc7348e3f0a823592122cca10d8e09143368c870c2a08dc1ee84491a7635ec693865b151e20ea336c6e30faa1f0c3e883c3077a560413586b71a5634bc3ab86a10e762eac605808f05922a5a252c09b094a353c6dd80432b5219b473244a587ba35dc2528d371b66388c11880432b52385c36284d7048620fc423884510b2240449586f5192e19bc47444a59a5a56a42528d531cd2010c336c4d71abd1296ad4861507ba0efc1e083c3048a351c36284d7094a09a42ee85df05de009408e829b19da349c02082350cb64f941f744a587ba0efc1e083c300a2007c010806305de321c2f2892b0536224c693823511e9091602182310c2a0f741218245108e210442c880907de4d8c31a86e70cda23a204dcd77077e0f046488d171a5a1294010806305de1b547028e27013632ba252cd2d07820f0c134860f094a3334698483d9082202431a86a11b1912961df83c1078609a42ef82ef023a56a46bb8d59094a34dc70b883d1a05)))) (q (q (ReplayFast.packedGroup 6 0x3792b01c2ab04d14a2e9458f831eea11247bc47818f0223aab00c1a7033e1322affc03519a60164971417182e20cb241dc83b107d1836387860c90cb219442152a1a54203d26afc6191abd57f642f8841048557ee10995f98712247aa83c8d5110d077e0c994ed2a0d06f64699462837706ec0ef81bc97631f1c3df8bb0abef15dca419323037957d69e39301057d57ce1b98308abe331445fa833317792c7659b8333163957be51d8a312bdb124451c528fa51e474435091ceabd72d0c2458b62abd301ac13355e7a1463d3422590acabcb572485184571e994f8608993e0aba701b413240d581aa574a539ca7309162a42af1d2670d4249a2af0c6a1242d5776aee95df8d4a1a8c82855dda0861a8482055db8f7e1f343ae4855890a107a126c8550499575eaed86a32bad576e86086a5216957662288476abaf1a8485955d58e7a430a760c0331d81574e05082be8203080c08055d18f7e1f343aa55cf82a60c32ae6c19b06f5034606882beab97238448286a89e8f3d1c84e84511e893d1e23184491e8d572622a845d1e89571e84f84631e91495e915925708963efaae2c11325a932ce2eb85d3064232cc01082eeaae3065c09547a984721ea2981d30126050ece36683b298ef00ec63b54e9aafa53a2a94d35b2ae14e063e39528a5eb4e0497a52f38bd64bcaaccc7292b3133362fa8ccc9a0b00ec68255438abe550a462c03f118954de1a09536904b126c41255c389c656baa45c2192915570601f8242aa9717dc9ea475f877e1d7aa8cc5612a95528616795188197032ca50547d873251f2a31c19528c5521610b9484a8a70864a29453d8aca14f2a70c16d29c1375e2668dd6aaf71ca4abd5557870e555aa5ac39b296952261099488a9070854a4155bf84524c7aadec7f30b7d24ae1ee892a90c708d443148918fda2242ac2c4f92b0956ee069937ea7bb1fd49ee52998b5a4a62adbc6150c2e43a2adac217123e505c07a4df389b637caad9c65b050d56be30083eeab37150421d55998bda17ac94e802d081e146aac9c0d7090521be398886eab03186c30e87d6aaa70884aa955098b12542218dc71b0635558e1468d92aac3028404e82c2aa4f16dca808478aa1312c4a9247938fd219cc3c99508aa4b06742a9550b844616f2a7bc21d2a4907560fd81f303a9538612b832c95d3044c57454c58c2e0932a5fc5b101a60832a53c5a30b4e3182a4cc667015a162c21d54938d1617baa45c2cd018e1274a8a934e92631fb449854678192125433e8478845f08bca8554298daa1c52a04c0ab0a9210ea9f2c7ef0ea94dce2d694f69b0b1fec6c253638e161d6a9a3c67d1c214cde1ab81849baf135427384e51c12375c6fb5311842a06da970c213291510de21b84c49be700fc6f952d58d8e0b6a707ce0f00e54b3673d845d1ca14b1e2869590868b0d140c24d039692148c5a54ae9807e340a573cae715d14a8e60b8c4b092629f2472c00107dd08c611888e5268e218a745c28d26d13a1e2468b409d0b2294423459983a61e842cc4e818c1649f273ed2c51cc932be2fc8cae9cef00fc7344e738b5616c4626808d2a4d19b608a866c9cdb136c3794e698bf233b46454e65807e04da730c03f022a564a72bc1cd0b2d38ce13593829c5b212c40a4e0f9036229a705c0572ac5322e2fc8c8a9ba723cc3184c4189a631026d3c2192545365e11a85f31c1534fe2788dd69a1319ac3184cf780ae49ea227c44f087a14e605782a2889f33842278d091a7e17e401d8d971aae369c29c8e4319ee1f243e08e330f42374c72b4cf78b5616b4716453999c217e46ab884110121a8422885391c1e33dc7234da7908e216426684fd07de37a42288e029b2f365c2288da69aaf00ec46c4d3f9a7e355a71ec46f1c6934fe2288d3e9c5b073c2cb48958dce2252707ce0f09fe118c6e98de89c1f073c2d585ad09fe38b26dec3111ac5359e2798dbc9a1f16ac2d684fb1c7a374a684cd09088a343a227ce61089e116c71845398b5e16c430b86151ace4f1c70745378a7214dc9c54e619c6e114473d4e578896380a726c5ad0b624cba6e9d5ab0b5607e410085ad221e374a71ec79d0b2938d602e8619080537ce3628df32599338672b8e3519c211747424e358b5a16c49978e3d08863a122dac7c90f8216ac2d685950b2e07443d044378bae16d221ac5af0b5a16c421b8435004a17942654e338b5616b42ca443d8b5a16c40568667087938b63ce85989bf70ebc3d047ad8f5a16da6f6c2cf1bd936ee2d785ad1b7537ce9e586f4820716bc2d88df31bf630840818493150d208641081329c4f14a4711c8cb1129385e2498a78841716ac2d785b104162a142458a6c841712642d585af0b62123c60f4103841607e40814ded8fd619f410b84951bda0f42708c7e9093a4d3c9fc86b09bf7082c2d781f90b62124424e810314d937ce10585ab0b5e07e42d88c1f18be12545428103811a040a1e5c7eb079537b6a04888a9bcb558403d4ddf855a09326dec5af0b5a36f26ebc6d32701374e0e985969b7b047c2624dbb87d64cda6d9c57f093602cc10887dd07120b3ca3394c495cf2bbc2af8ae69b271dec0d3837c9b23524ca534d85844e0d749884d81847209d26bdc39726ed35e63fb875c8ebf1fc43af4d778e8618da6b4c1f1285135962fa95b29abf01741264d538c42) (ReplayFast.packedGroup 6 0x46ab40c7c70f7e1e845d8970482375a0408d57058dfe524ab81c191190d5c067c18445238d5bfe0c9856126215bf63f583d0a7f31fac35746ada7f21ab2355c7eb0d555bee30b8d0aadf31fac355890b28355bde1f383e508452f861f383e5083d2b2e5f0838507122b2a5f0cbe107062bfab7ac1290a0d5bce146819b07320df2b6cc76503221e42a22c28d07360a823c8d4450f215af6146839305415a6e15e8272a7270eb43e387bf0f424dec37f935a90ff520c43f947695fb2bf49c98c54ad2f0684b4d4be3892e5472580d4c125c12b36580838507122b32580cb0107062f8ab4ac4b70b3d4c2e1d8930aad0b15cc2db4a69943a29a2b3cc7d50fa6198414d9697014a0832904d6d9059e5af230dc61b0faa1f4c1a982a905460e4c330829b2d2e02949048229041a0594b3c9661812209caa2dc191280b126410c9404a413547cb42861b2d6a1efca2d8a670546198415483932d2a5a5c6b896ab2412166c44d96290c12106cb3093d6a4132a443e394571f47148c530489b9f46482444d846508c24832a02c0b30aea5012b78cf7b01ce3bb27cfc42b1f3d5bbe11d829eaddb017412741df8afe077ab75cd7105455ba60c89572adcf15fc4198191070e55caa59c8792965287650e8a1f070e294ab72c6732aed5736ae69476adc725344e782c9133d21b6174830a90bb217443656e1808a02fab6fc5590b7528761c2838914395b762478c2eadb71a943519278adaf1294b6b8bf4adb35af41648bacadaf0b245cc56c9ad92297ab6ad1cf0e72474ab64ca7d05962912b49c0a1054136061c9837c8c37360430d86b89b03186c1a98d812d0a1efca2d893d2d2602f405b821d25365b24040946d03095b2605e8d81016e4a6c3ea87d32d915a4e30d968501225a4ab69c449248d302e6058a68ada324443c556c9ad924df413d80210f515b3e2ab8596a5434a842db56cd8f8e5a3c9bd93acad974a6c0c456c9816e51b49be56c38596286ab1bc1290991186e3df945b06a6024413982392d0a194449e864b0c361f34b64963728a217bc33096c2ad9309a4b3c8015003e523405f56c7ad720a82b62c12d06115b0e15082f7030d5b061d5814b06195afe1668ab6ad7b30341668b8aa6f70eb45d8527f83e2170208dc7d50f8e1f4c3df87cd075a0a843d0823b0dfe524c330811a9817293c1658a98980b0ab41184a61981629845234a91980a2a42605cc0b059a0b245ff4c05980a0b3cb5f4c0b97060b3c5cf4a91ad7a2a42530ca6105962a1a602cc0505922e92533ca6724fe302c1648baaa4ff49fc9bd4a6794ce2a5ab5fc2cd17095af652482cb14c5299e93f8a66aca71f34b299492ad7754fc28c56b9814202fab5bc01b004e02fab49d69319df0054677561f8f8e1f34b0f56b5875a0aa2b42c08f2d095ace1c982df10995ac613f829ead5f1bfc1718306ad5b0e6415256ab87560aa2b4bc0a92d2d30263f383cc8d2b0f9c34a4bc995a22f241c38c08ad53188c20956a7a3e61a848f856a58896409aaa1c6732a855a6eb4d8556ad4719cc9f54f299e521a943508f1c9e533c6c3518f288d2b0fa434a96a181a6120ab4fc7e50fce3012b4ec48d15b95a6e2aa84b90b3d5a6602c927aa5c700d4971823eacf301acb3c56978cc20a6ab4ac017287d04060f98100ad2709dc13e833f2cf15a4681990430892407ab47c3ad0dfe4e6aaa6d6432a990bae11e85ef05d602d2084c1f302115a3611d82a2ad1705040c156898bfe3792b43c35304f95a161a99676ad070dec14d56818c36189413b55f7842a57da34ac5e10d2959e63ea87c70fa61efcb3c567f8cbe10e2b3ec09f013a0832b3dc499091628c2b3cc62904d159a694d966900594e2610e814b06a64e240eb80890102065c0cc802d047a0c12b3bd3d104064b9aa6bc1f129ad59d616f8d7b03f60caab39c3eb07ca140ab38c9d10916271ab37c1fd06fd598e0f99662ab9b204cabb552181a654821cac39505ce5732b27c5892c9d2cc62918b30865f08ec11c823d065d2206440841cacdb0d441ed566b81225982b34c13f0301599e1a09636accb0cac194816d04c904261018108acc7080c083561b8afa586ab30c3532c89597e0a58186acbb1c1c3ac46958bce1a52b2dc6230841596611c823d065137ee3e387bf1bf523c6abf8765070e24843c7453d8b4e14f43b188d511e1595e30d8654acab555c1c381912a05594e203962ea9271a3ca49565185ce0dea824d04909a2409ab27c4b72a495936047931aac97066c6bd564981220d4cadf564784a601bab22c153030d590e1f583e70a29590611e83eb0dbe17bab1fc1f30d6558f6329875ca6d70d349b5563b86825142b1cc3570eb158de1719450ac6b1efc3e686fb06861d62b19c5750b6d034611d823901a158c616b86e0ac5f12cc28a562d8452170ab15c3850eca1bac3c7562986a6589e048827cac4b037c1065623842a287ab09c51b2c261452b10d463295a032ab0fc55703f61472b0ec7630326586e3c79445a88a06daa17c58b285d586616f92d2a9370e84a4d5605811a5812b0bc57501663eb2b0ac34f27994ed69da85b6aaa31f945b447b987721c7c3dc9550ac2705ac264561184a20cfc13a560f88562d72b06c2df1af5582e2aa854f03424dd2978c7ed25e22242b04c5830aa9581e30a8d0aac0b034c9e84de5806a)) (q (ReplayFast.packedGroup 6 0x388e2d385a309c61ce41f78e230a4d4fc645e845527e15ece2799384af6313cc15953f18be2355402193f108a65ec29f8c4d727e15ec622b843f2f614fc61f793f125c95ec62ea97ad9cf233947208d251cd54b962d285a70d8a129a746c1cd03a233fc6938dd8902f00bc0258cff09b6205a737c6c50b4a169c7374e7f814600b2737c4d3094d381e050802c9a431a8c6c748bd917a5eb47034ceb8a5201644648807080122f645e8d2119d639bc722c5a70b4613542948e291b5722fc4644ceb9b561754746845d08b2110c6758e7f1a4a39126d5cdab19d601349eb84ef25c95ebe04e80a3256535762d485a71ab93a2646685289c5316942d381150951373608f802c9ab71ff42dd4cb18e4a23b247bc059080122f647b8e45117a356a47bc4431d1922f69728dab19d623dc05197ad1c0e013c2d485a3039a567c05f8e8d1d12038434f8417093e32c46e688bc9b57117474648f79c525eb470380a31b5623dc0e692e59cfe11647464dab809e16a42d285a70b8e17142f883ff27ae228c26684f71016129c73748f7af5a381c02780bf01c216a42d192e51962106c7448dab0d4a127c64088bb917623da972d7ad1c0e013c02c92e4af5b115474657ab893e22ec42157a98d9a0b6abd3c7430c755e963fa83d4898b151426484c50e5252ba972c035017e038497257a38aee0e24a2957a18fd216da978c21b25e133c60568cf08c8b08a42de463d8c8a18f42f75283a50609a2bcfc72d0a3553ae0c8947729d655caac7c6032b1d540e0c8950328ed5e768269027088e40e236bc6db0dae1f5abcdc7290fae1b6c28e55fdabfa0b42bccc62104cd204e3ed876528ee204c3c757978da21b3c3eb57958ec6158c3c5568b93f227dc038968a82ab050c0aa93c4af27318c1c28bdaadff0e24b7f57918ffa4b7abc7c7230e4217babc6c6532f170d5413e53e38ff60d449f140fb842e03eabc4c16504521c9c9e1834b030a0becaae5787869650e2bc2c7250ea95e0e3929781880e4d74bbfc203090d5df63268d7881f7556407d56fd859e5bf2bbdc40708494c76320864926391e7e3f7879eaef3101ca91577789ea4f5a03dc7250a3501e603d800100f15dd63fc85baaee75dcc5878a3b05922cdab64d6d72d915dcebb982cf059628a2bb9cb07059a28babb8c7f90b815dbeabe802d278a018c162576d967228f41678b68aed708e416356478102591abb4c217079d5d9eaac80f8aecb00fc1219763a58a04c2bb0c6d309855d7e10b80f5282e0f32a26c49528995d762c987a6aeb71f1c3dd86b6aeb318fc323931caeaf1eec3e28754aeab4a1c89d57538e0e5d461d687a6ae9f08a409dc7f9257504d609d800502695d36743848d14625d245a2574b83ca11da550c3851541188e1f3862297932a8c59d838716412b2e5658bc8ae2b0af4b8a4c0d8fd21f7c606571b89da353aaf5c7112b9d32860198ca09be7180c6f94d278bf6349a412c2cd10490a4e14995eaad3f1814b8d568f8fc65a7ab04c76f2c111dae3b5968ea6d71fd49b5562f8e5258ba2dfc2290b7d570e01b95c28b6b56ac2da57498ff24ffab33c72b2ccd593e3b9964e872b1dd41ca542f8ede50ba0b8c73102e1574e31595d2aaf705acabd54f58d3e53d295ec1f7257914de2d28536ab730454adc4f7988ba110c7bc574782d64dca311c6230bdd4c1e9838fa79f4e115422e84431f1d5d0eba19745ae8a115422e8f74ae8b3dec23191aeae8747448db84571f05009e34983e9004e59faba0c44323595cfe2718d4eae7b11842298f7aae771cf43a19178ae73139c63b573788a611048a25711ae22138c2728ff68173023405c520dab560aa27d3cfa7088a115c9064fa79f2e10fc7d34027804e4d6ab9ac17704194efe83a92219a9e451a825d221277e1394268904aae670904ac686f6ae2b018cb8a57318f8e1f3428e81fb0aa55cbe5bb8b8107062ae2af5c1a31b01404e36290129227180402084ed12261bda743d5eb092e3a1a592c3ad27352c661998b188c4b064c0c88b2484c7189413153fb851a3602355c6ab2df91abe3f493fb0d5d5cb656e8383179d5cae58a8383153d4fe69fc96fcae530b7c9d855cb8fd2572c2db5727ae1a2cda6bdc48d1861242e17a830110b635ea355c90b0d552c6e59a8b1b06662d929fcc90b27f14dee26a84e124d502e608280b9075a2f84b66811b84760a8205cd37b023602e4b92c7c70f7e0eb43d050bba4424efc26890baae4708940c140b98e0e595c38886ff2dee02e2b2dc11509b24e8205cc3ad0542198411d80b927ae596c2f75721861a0c84185571f8c0645eab8ec5f924f13c5e989843f08aa3c5ab8dc5fd0bee4302b8cc5f90bfe18149135717887e43bab8ac62504c93c8685a8f0b889242a275bcf0b1d663adc26b8eb89e173c2c27684d91e413c2e78784db1e151bd636386f4ae2700349d05711a29e139c7f3570f8d8a1bd2b86cb2707062abab85c70f2e152ec63e387bf0f422ec4b85c6ff27595c0e1c19702ae132c745b457078d164c14b505271a4e248ac269921ea4e313442719270a6bf0104276935ea193016402b90c8ac6f1b7cb1b5705807e3acab67c5ff04854c6e2fe93388237547c3df87c702361a3434980d1075a5ad49c987a10f4a02ec98c83eb0e22023c98d94d72d9d1a5622184552289046e047869526f6) (q (ReplayFast.packedGroup 6 0x2d4c537c5a70b4a500c3fe8c5909362a0c1168a6f0b792d4e0808b5311d92e3ea3883cc96a71ef4a0148b9a9820f32080c5a50b4e040445c8b53167e31725a9c101267e169c2d288b917f60fdc45e87b703c6500c3fc87fd18b631643758c3b2a5e2bc41c48b530ab21e0c2de96f9045a0b3c5414b538b4e22e42d2810128061ff462c933f17f629bc2de822d15060b3c6d04a6f8b4e16943fe8c590b5230742dc849b150654845a948b980fe040460988bd18d6101c5378b8f2e9e22e25c7c101167f1fcca014a6f917a01fc0808c1318d6101c2d485a514de30b456dc7f30b7d29be2d488bd00fe04046098c6b080e1694a978adb267e2fa41c48b3f045a29bc0fa84b313b614441f581e70f5e126c059857f1852321c3fe93ad05924af49fa8b8e967f16a420385a52a5e2b6c99f8be90f66078c2de85c32b7a15646148c2d0ce636cc1c4947314de0b2c5c7964d167d31ae99f85a90b4a31aca9782290b7a170c09d92bb2b7a13bc3de87bf083a107c28d86550406023c2438be915b629bc6148db3185931ae114813b25761ef43df87f30a365dfc45c4c1398264aec3df93bb0bbe17742d485a50b4e30742658409004a10ec2404c138b5216942d381f303ea4e6460e84090d1e121a45cc5a90b4a22e46094a0389c637f2080c5a30b4a280c2d48c270b4e315c1f5807f116e04046229653090e080c069935d151a1ef424d8c6b0d6a19445ad41018b4616942d48c27116e169c62b88bd1d1a31ac24d8a8d01a6121c3e697070a3604040478b5a9d1b133445b85a90b4a168c61385a718ae1a1c9bf84812f06080c053843b18da4d7433186eb0f7a31bc9d187a1075e165a706ce0d1bea13b46894e0d89ae383273ac48109061f34737c2030a3938ee24084830f8e07f42ab4e258b4e168c62f85a70b465a84711c49b150938663b785569c1b136c67f4de18902120c3e394e29ba7153c2a887c729dd36ae0d3945c997316a42d38cb89b1f1fcc6c74da59c7610fc6fe4d9594f2126c61f48b98b52169445c4d8f8b0649fcb044d55ac3e12023bbc7730eee17ba6a0c687256534e63398e789a672a14690c49b18bd336606984869973304461186eb1849329e54586eb1511320e3e6847b0a3930ae44e8849112622fc27692e519ea352245dc61d0e5217ba45ccc2b0dd630b240bc45908ba4f5c0268cd887ef22f445c84550d3e17d4317807f102e110c45d84591906374c6f08e0d09de0fdc0248424990717d46e98e1c9177205c45e88b908aa32e46538c831175329e26f8d38902f22f445c8455102e32e46538459117532e62d385a31bea1ce42698d210a4d329e40b8c829913013405180be990701fc45e8c8309ce134c9ef8d12990722f439c88b90d3e17d465c88cd119623e448786310b961bca45dce6309a6322240bc8b9088622f422a845908ba22ec6f38df91992150469285e52f6633fc40b8d32917722e422e869f117a17d464188b908b222f439c869f0bea01fc02693d7082e13bc65388bb1b4134f606d802c9a7339bc40388bf1aba4b9470c4c899912398a690cdab25c9329e2668ca7197213bc46497b51945306639c8c18990b139c6424cdf89ce3452667c62f084932ee22d8ce4917332ec73c88b9117a169c2d1873909be149c46488071aba389466784171959333e45e85a70b4632ec73c84df0e72149c468884919a6355265dc8b900fe22f42d385a327be347439c84e70a4e232446888bf1092337c9eb802f11b2355245cc8b908ae22e445e8cbb09ae322265dccbb087e390265dc453085239ac2fa8e792f5a15042f297b31a3a01047114c89a5ca23044658cb898f3232c48748b9917a17d46998d8f0d4a5ef245bc5a90b4a169c2d18c57080e309a40bc5f509ce00fc65c8cbb11a101fe40b86090d7222e445e8739102e348434f8ccf0c12174c2d485a70b4601fc45b8c5f2ef630ba45bc04d084a22dcae8974902761fe40fa82230eaa02fc67787250146568245bc5a90b4e30d4bbd8c64893f1fe4bc2407f917a17c42ea88171172333c6908609093e1ce434f85db0bb211642218d951b424c6498280a3009a169c69288b70b0a02fc069807f01fe5d2405a8c792e8e319245bc5a70b46317c20b97b8893f1a7c35c97bd0d3e01342d485a30e7222ec64488b7093e116422180e11a9a34f405193051a4a02fc2c48d490b0a134c62548b7916e201c6ae84171a7122ee2d485a301de127c45d863a9a4317c46d286a50e72348431d88cd11f1348639c85a70b4614ba65cc5a70b463502641cc831971333e6678d5508ba32e2667c5f11a42333a737c5a70b4623246a04ccf99ca1a7c641cccf190600d474696ce999f105c6678dd38c2a357439c88071ba53486bd5845d1b49337e26684ef25ca39aa45cc8170c1222e466f860908ba3a0a45cc8170c12354474185d5117a348445c4ddd8b0a542a690c1a908b2110c73a8e3b1a4a07340e88e671a3237743c28df29173205c02686091d06175445c80bf088638ecb0293189173028c2218e3a902f175445e85a90b464fc4bdb8e0108ba110c6648de71a4a37d473788c7118222fc3be88b9121a205c690849eaf5716a42d186a51aae03acbd557bd84823a3642088090e7218ea40bc0e10baa028c6928df51d1a205c05f57bb8e7a563abdcd29d0a2d5ede9f88e0108b237e2bdac8bf25c9) (ReplayFast.packedGroup 6 0xe24b7c479194ee1bac53a47738b0254340f985bc8a2701fc1b0c7bf0f7a5e020d0c5df0bc61044609407f828e040445e85a90b4e01fc0d087bf0ff21ff43f98c2318d2319424d8673151208b41b085bd0a8216046208e6a896f1a1c32686bc8343500c0a3407f828e040403f88bd0b52169c25b85130dd606842dd92bb0b0607d461287732565068645e85130dd612dc0a3810100fe16a42d387fd0fe630940d083610ee732646d04513828e04042d485a70a2630442c085bb0b7a1ff41168c21093629b2289c4b7028e040403f85130b022b6cb3985bb2a1616f4a7987fd03e207d4116842f25fe121c2d38773093627eca1b47738b4e2a2c5438a210ce615fc73c45138202051c25b933f07ee22f43d981e703c61ebc2d38bf128061ff43f98c3f1886126c3398a7901a608b41b084870b7a15042ac85851d062b9420a84190712380465687911856570a25bc735028e040445e85a70f7e16ec9ff85830b0232e43438d9503431cd43758ca702b3126c633414782020fdc03f88bd0b4e168c0a38513096e280c6d081a107d61dcc203815925661a1c62f8c8518c21bac63180b9093632d2642c4070b4e168c3298b5482b332140a380d70b4e168c3b9840713ee06841f5840b023e0562642c07f0202051c0d083eb01a632d425b8773117a0fdc2898a030832321407797108ee7051c45e81010a2612dc6d0848109061f34343820326ba38920d0c8bd0202144c25b8da1028e38ec45e81010a2612dc6d081471c1a0fdc501807f0b4e168c1f384070816102420c89f70eee22dc2ab92b3034a0684343802d18be012c6b48e22896f144c0a3810100fe169c2d184b70ee60f9c203840b081227dc61e87770a06141c45b85590b0e16240968c6315e632542188140992b169c2d189f703c636ac9598bdb0f9a524cb1896548ee712dc0a381010b4e168c5f48c3d0ee610c4ac94773820201fc0a38513083e168c2d38be913f227dc2838c9b0ee6011c64a848726fe1f3462f86e109360474a6e8a84992b169c2d189f713f2325264dd4930902121c2188c9581b6050225bc513028e040403f85a10b4e168c1f58c95083e34844fb8c3d097212dca498481090e10c42a6854103ea0824a6c8508992b0fac289814702020fdc03f85a70b46101c205840913ee30f425b94930bde10bc95981f50406035c6d284192d16326c21f8c948a27051c080807f0b4e168c1f28513194634f4203840b13ee30f425c84b707e600b4a49843101ae4aca69ec3e50b4e168c69089f7187a12e425b83f309de524c6f08487086234f2690c4bd096227ac6094ca3828e0fdc28988bd1a4235cc460884125ca328c6a48dd18c064d226b9c5a70b46144c46585289a4316a42d385a3082e106ca918e211cce4b9446088a111960ffc97485270c1e35cc39e943504d63742289c513117a01fc080814719320f941fb8d1327e2105424096a109061f3465a820326ba051c34385a70b4634829f8c4e71a31344e2668d0699bf1efc2404cb58b4e168c4a68a85080e12f46094513917a01fc08081471932144c9ef8dd2993313349eb804f09be337c2a0851389ce134c68941478b52168c03f83f70202169c60f89dd13be051c2898c99182a22f427384df196a337c683c04f27ad32d62d485a313be277403f85a7183e04041fb81470a26326493e93df196a11146834c9989620fcc616840d082a1ddc733854f1c8a13f468c4513828e16a42d189df13ba169c60f810107ee01fc2898c1509620fcc616840f081a10543bb8e671c8a34649ef8553015631660d0802c8a27051c62c85a90b46277c4ee85a7183e04041fb807f117a326421284d3081e10342898e66993301fc0a384cd0b52168c4ef89dd0b4e307c08088bd27e2517464c8512a8bb169c2d185a92776307a9f8c147082a16a42d185a7183e4af60b385168a2712fc25e85410bde10cc016804f09be337a0a3cc590b4e168c2d48c1f020201fc45e8427083e187c2078147182a144c6d0c4e309be134c6fc85411be931ae1ab81868a2716a42d189df18b2107c213861f13ba01fc2d38c1f0202368425e85ef0a22144c45e840f028e1ddc95e8c33267624941a98c6a924b16a42d085a303124b9c0fb8a71124a3a3299dc7ef2c714af62d485a3182a1bac618927f8ca62d026d0c5a90b4622f403f810118b2109c20f861f0b4e307c2078147182a27744ef87771c1a155c0d281a102b3053c01641478b4616a44ee89df0eee169c60f84b10a06141ca848587028e155cb4b81a52a1d051e2d485a30b0e30cc2ac8da102b216a42d189df13ba051a6d0c5a30b5227744ef87770b4e307ca848add025a12c40f184330bde22ec37082d705ce59545e74c598b52168c4ef89dd0b4e307c08083f700fe31646d084b10a0e011c61684191bfa11547414da1917a01fc1fb810118b216a42d18c15140610646d04e8d893630ba6d0c5a90b4630542d38c1f02ce22f403f810118b210742d385a30b52307c28d807b27321f1461886eb18660244635cb250ca931662d485a313be27742d38c1f082e01249eb8c2d896258bca9d85170f8a1cb40fd929d0bde10cc2ab4c29a64e51fa609d4930902121c21782032f3e17ba541d56d0a3122de0fe847d0aad04062d485a50b4e168c0808a8318ae309c45b8be98a2e145410187cd090d2d4e10f933a9507))))) (q (q (q (ReplayFast.packedGroup 6 0x51c03f85a10b460fdc0fe820908fe11f4bcb851d0f8a154c25889eb15c10fde23d84110f8e0fda208c47b08220fa4313814700fe16842d186fd080e121cb9884b10a9a27ac5368ba28dfb1b4c2a981fb03fe320cbcb447b8c4e051c03f85a50b4e168c62b89f913ee30f4507847b18c61bf43b7870d292653c421785ef1772168c2d3862713f227dc0a38c3d00fe11ec631870d0dfa169462b8a0f0ede524ca78842f0bde16840fe820908fa154cac084f5083911ee31385a70b46283c0a38c3d0b4a315c03f847b1ba613d40f5447b8c4e051c2d185a7187a283c56b8bd318be19cc59e89f713f2169462b807f0b4210bc23d879118fe182cbcb85ee97a7168c2d38c5f09362a1406986730b4a315c03f84870f8e1e4473c84f50afe54945794b3d8b46169c347849b150a102466c4ad7941e051c31385a30b4e30f44fb89f90b4a315c03f868715ae2cf4579964f033a2e8c0ab8bd30756075a5e9c68703ea2ee6204848697471ddc2f7842f0aa92cf603f8a0f028e189c2d185a70b4a315c59e8b930afe376a5c9c2f9060615fc68a8d4d1b7220b6aba803f022620b2507c1470c4e168c2d38c3d0b4a315c03f85870b12318c5798a0f167b0e041c4838717fa2f6c0d3877b06f60bd41ea4a0f80fe189c0a385a30b4e30f42d28c570b0e16245798c6309f6156437187b303ce078c3d7878f124e20cc28981b88c4f16ec50786270b0229ba313ca0f028e169c3138c3f09364ffc53c462780fe1a1c2d38147141e169461d85bb0b06168459e86272f2d2cf63438ad7096e1c5242ec4f10d551ede2a086aa8c4f07dc95d451388ba115c7004147a806051a165c2cb0635051e2898735028e133403f85a50b4e168c62b86270f6e21745798a8d14da1c52546c6d10da6549242ec5a70b46318c26685a10afa31f442e86872f2e2b5c38a485d8b4e168c6318d3918bd1ede0a385a70b46189c63185a518ae01fc42e860b0c0e4cc462f87b703d9217603f84cd0c4e144c39a87150da61b442ac85a50b46169c0a38c570b42167c660885d27b24f5c0248b53150a126c62f86870d6a5e5c20a8209090d21762d285a30b4e051c62b807f0da61b4466086cf0c4e318c501885d0d0e317c3dbc6730635189e2d285a30b4e051c62b84cd00fe16843b78b3d1726162c31381ed0f6e4acc240820901a622dcbcb9375003234449eb93068f6f169c2d184cd167a27dc4fc96808c4f01fc313860b0c0e1832313c5a50b46169c0a38c57085e01fc2668b3d0ede27dc4fc86ff2d0217bc31393d9151a317c31f86b48c4f16942d185a718ae168450187b72b02189c35a848718be034c7114b938b4a168c2d38c570ede1e9259ec5a50b46169c62b876f00fe1e7459e87910c164f645c8c817197639e259ed60b0da6374a48dc1a70ef60dea1aec35d07a9144ea0185a7028e168c2898af3294e01fc383835718c615f448d8b3d07120f545fe4b3d828e500ca5385a30b4e144c579807f0e0e318c2be891b099a167c6ed491b8b4e168c03f870718c61b8c3d981e703c61ebc1c0878f124e24a4419888f0372246c1cf8bfc923702bc2d385a3291203ac48d4513a806168c0a385a7294e27dc4fc807f0e0e1c2437d814b27c6524c5fe8513075608742d285a30b4e315c0ce81d703a633ecad584e51bb12a362d385a30936246e99e8a848e8b15e43c745138b4e168c4fb89f90b4a315c1c097931b260a54bc792ea828f144c0fa8203028e1d1495d85a50b4631b43dac72526b91d160a3851301ba034c10181f5099a01fc37187b50b4a078c3d785a30e6a283c5468ba3080e246c9ae8be90d9e2b8cac287150c5e06149ee833118021d141648d3a95c71074ac4842495af181c35a4a0fa97a144a0a3c51303ea4aec0a343d188ae33920a3c513028e147456b854b0902150439287310412168403f979701ba034c1e8491b8c16181c20e43d1899a01fc37187b503c61ebc2d18ae10036176c50788bd136e4f5c9ee841d139e5b8c317833307a2246c3a24ae187d201fc5368c1295af051c289851d17d2152e3e28511116d147610482030b421f5c203851d0a961202536c60b0f2122f62ed85ed0e291e4645e8790944328e424d8b628f6f168445e87b7140731ec22a8c7e917b114c22c8e0090bb16843dbc7d70a8e1e466fc84551cf11dce303871488231a3c20884868d57101c5f44513828e0fde20384868637380426884dd1cd6150473c42cb88aa1a7c6fe41ed80fe182c0f5ca6d1c8210fc70041478f9a539a03fc1472806051c03f86448203126c535407f8202051c03f87bd0ee6144c3f987fd267e0fdc3db85a903c616140f58be51836305c56b867309360e2459e8a6b2df259341658b8c83d704040a385850ab2144c3f987fd0ff21eec99f88bd0f6e16a40f381eb03da1ebc51086ab0ce611743518bef18722b8c643838107062f4c0d3837b05be364cab182d7177209fc5c983330636217415b46ab8b5222f40a387f90fe6144c08087fd1442126c3c8858514062d1c04786aa940716a445e81470ff21fcc28981010ffa288424d87910b0a4cfc1fb86eb14065934ba64a21986e1bac61a46ab8a26051c3f987f900fe4cfc1fb88bd0f6e16a40f1849b0f2259345018bef1726288416586aa94db110c22a8de694430cc4adf4a038f6e16a40f186eb0ce62fb45c88ae10596) (ReplayFast.packedGroup 6 0x75456e807f0dc61ecc0f381e30f5e10cc096851d084e013c28a870706ae0bec1818c332642056228ec12d182a2b744ef89dd0dc6011c0be85150eba1c1c17d83030ff6056461944338b4616a406982cb18d602445a042cb80f6169c2d185a901a6307c20789df13ba169461382cb03e21454045814f2ad10f4617d92d285970fdc06985a90b4a168c61389df13ba169c60f807b081a1ddc21985570aa60f4400b851d182a075403f859f0f32152c165443387a216a42d180d30a3a30541fb81d515ba10cc2bd8791102e39e2219c07f0a3a0fdc36987150b4616a406981d50b4a309c2a0854b084e01147d343d18a3a0fdc9eb8433084d082610483d11c010b2e2d485a301a61694613967f0d6a0b2c617443387ee034c2d485a50b46309c4ef89dd0b4e307c03d840d0eee103c03f85a1082e023453886ab0da612fc28887150bde00b4219855509361e643ce8c2f14062ec43eb46ab811a01ec20b85a70b4616a40698c1f182a0fdc2d28c2713be2774206877703aa01fc2ab88ed0d9e17bc219831b017e082228ec3f701a616a42d285a3184e277c4ee85a7183e01ec2068777081e01fc258851d084e23b404687bd0f9a29c435a8e8c8a3b13ec1f985530a2b069462c447b808a39fa03dc5a301a616a42d38c1f00fe01ec36986cf0a2901ee2d180d30b5207541fb89df13ba169c60f85a5184e01fc23d851d02ce01ec38a93d70a97169c2d185a9183e059c56e804f009201340c18187044e08945f58a7112160bfc059972d198914761f98c2c88f7168c06985a907ee169c60f841d083e51740b394af012201ec3de87cd0d7619520eac5a70b4616a40698c1f03aa177c20686aa83ab152c28e85a90b46034c2d28c2703aa162460a83f713be277403f87770bde1b4c6609319041211ea2a5c5a301a616a428e85a5184e07542c5858907ee01fc2f287150d56152c93f84268d5716a42d180d300fe169461381d50b160fdc2c487150b4e307c313c725295d152e2d485a301a610642a5808d14e1152e2f285a90b46034c2d28c2703aa16241fb807f093630bc341854b0d79082622e82088a3b0fdc06985a90b4a168c61381d50b124f5c024807f221e169c60f851382ce104610e818283ab1e441fb85a90b46034c4ef89dd0b4e307c2d28c2703aa01349eb9509185a10343bb41d580fe1e4488785a90b46034c2d28c2707ee277c4ee85a7183e07549cc87772a122e421fbc1ed00fe182c2ea80d326320fdc03f860b0a250fde672820988aa33220a3d4ed0f1d034e0a3836101a50566b0d837b1595034e28e85a70412168c4fb89f907ee05640a387bf00fe10442a58c5f09362a14069956a8a971fdc3f887148823169c2d182090a3a27dc4fc83f702b2051c2a594f3085e17bc59e8c5f0fe2051c2a583f70f7601fc31384112a49189e28e815900fe051c10485a70b46152c4fb89f907ee53cc21785ef167a317c63187ff17fa1334579857f07122e4c6ed454b8a3a169c10485a313ee27e41fb8159028e1efc3dd807f09f613c42a5842f0bde08240a387bf0b4e168c2048487083a034c31f8d328a3b01fc38982090b4e168c0a3807f0c160fdc30387910f3210740f6847d086227dc4fc87c30f7e167c61e831b08ba115466480bd038e4a6c9d4420987ee051c3dd807f041216042de81f10822154a104c20907ee051c40087f30ffa1fe40ac807f0b4e1c54305860703da1e442c2851d18860b2c633451d80fe1e442a086e30f66079c0f187af0b4e147418d867308aa2bd45ff8df507121354b0d451d8f2215042d38c3f084e023428e45b9871211fa1fbc1470b4a169c2d183f706c2315a1fbca6f04130d840a34159828e082440087f30ff2056403f86d50f7a1b8c3d985a503c61ebc2d383f718ba2fec62d86450ab216e423f8331066651445e045b98b4a169c1c08389070a2bc44a98bd888ff1e3ca378c088413168c0ac85a5028e1ef43df807f0da6169c1048c5682b301fc36981470f761ef42d385a302b2154ca9281fb08fe16e428c8c3d15e615ec73184d509a234548878df88b73051c3dd807f0da605642a6c55303e216f223fc70100fd056603f8701028e01fc3cc87bb0f66078c3d785a70b460fdc0ac859f08fe318c61e86e30fee1ffc6308bfd072a5e4c3a28929111e302419996671785152e24088b7256511fe2d385a318be318c61e86d3198619cc23d855682b30fdc0a3807f0f32156436987bf03ce1ebc2d387fd1002161423f95230902121c0698a6102b214745ff8af5150e0e242a4c0b3190d147603f85a7093619cc23d8a7882b30564545447f828e01fc3cc87fd0b720fdc36985ed0bd6177c3e187bf0f7616842d388b725661524218820d2536053c045818706a64c3c2138b570a3a1a7c339847f188514762d3847b169111fe369910f082a346426a8e6688f70c6c735910f09aa34721fbc14700fe1b4c3df87bd0413101c7378486828f01fc23d81470da608242038e74828f11ec03f81470c16181ca65420988fe0fdc3db847a828f11ec23f851d0c4e051c2d085a3041227ac25886aa8a3b0fac1f483e71aa90826a4981a118261ddc2f7842f256608242a587d688ff0fdc23d8627028e01fc2d285a310ba31121fbc47b080e169431385a307ee11ec0a38c4500fe2fa4208c4f50f210fde23d83f7080e37821fbc47b0c4e)) (q (ReplayFast.packedGroup 6 0x15842db4af58fee19349e94af18936541256cc1652bd1087e363821e921b43f409a48a78a8258da376c29125d917462f986a12f4d173e02b80768a7314e49e3401389aa004a058c463016211748c2454789e22b82255c6630a8e10ea1f1ce89114504ce133936d00ce0b0a058c133016211742288465232e3fe48c893df09fa443cacf85f10bae466c8cc82b3232a0046286861507be1ce426986c507c6004400684051146201c450890111e6174468486ec826711742328451016212ac2f991971ff246449ef910f09fa175c8cd90830e724f6c42288411202202431d86732562134c15991948163117405881330957466420a918c826717cc232845d15b204cc2668039232e13ec578919a82674654277919681632b64266845d169213bc0588133232a04541f1c6c50c2a17ec28687390956230445f8809121a33f2099d1950026466420d8ede81632b645a484fb08ba466a009c11507c600e402c850d15ea173c2e58405114e1df440d8013026602c40394af5822a00e402c850d09562cf44634af387c601642868013118e12aa578c73912a52b66228846515e60064086802527ae17543058ad915e25ce48c9959b23392bc6842959b21012b66579801915b24f5c304845d210646548cc84d515e12bce57a845d15e6420c8ca811518ed2cf63be881b026602cc0394af396922bcc22e845116792d2622e8465232d2bd6579845d08a2119426a8af5232e2cf656e919095eb11748ca4af388ba114423285e50bae4f5c00b8af309aa465c8c8959b23292bce2eb93d7002e179456c8071025a11742288465210617fc8cb91912b36465408a884f1a0a466c0c382ff23052bc62f9803919a6211c6f2882b103202cc03b800d02652b6622e845108ca2b6476f845d08ca106c0248417232e420c8cc918d124a17fc30a919b27b61ce442288411202202467c86f695b32b640249197124a139c8cd4ad99dc63b7456c8925003213547708ae18da62b762a084c895b3139c7724151840607d4045815103052b5e1148165068e565a543c7272f0d2a0ea0b80f694f30d64ab24a6f8afe29b441794b3054129b60c883870371283e51f82cf1675280e2a0958487b30e9c1ec47698b5e528a0f0c42b0ed20654a31881711ae0784459847693ef0e4c14f49eb8a12566c28349538d8a0454ad1492589f6242e30593d6916f0e4cab140fd808e373207bc0f703c203f242ec4972a8520ee27084df1fed205e2db94c90a7d0d763fd835c8f6f1ffc1ea47b38eea59423d7c3a72f491e463ee96e48d5b1274356934e8e8b1c1c3ad46d18da23efc7cc84551f651c4e22d84591f2d1c3608b97a88dfb17e412046d18da2115c23192688da348ac22e92188d9f1b3c22b846324c91b3e913845d24291aae3e2837a8637115418d45e18c0a17e48da45bb81765aaa2dcd3d7082e175cb0945a188ae118c85a45538bba175432a454d8bc2176432a454b84765daa29cd2c90909147643795d302e114461e187fd0d121f5a1fbd4b103a506ae0488186827314440d5805b05420bf46ff8d310bfe06ac150851100b604e46d68d7d0cb636341fb80971b860c44120883f0606214c0858e05050e003c96a45118a7206ae0d58dfe8867185c31a43f7812e0ab46be431b87da24bc22b84531f710a0682484e509aa487a127c34128710936383933a843f185c188863711e6212c085824f001a0b6a104c2091c9a38dc72884431cf508269668cda83db125cbd041e78d8a12b20f1c04d017d0766126828683ab20ec12141a5833a088c2c281d682bb0f0c34887d682b3087c05d81d881a70c0c140407f869a057203dc07b00fe079c0f680d30596182c2de85bb03e21fe40d286d309ea1c52069c07b03da3774165807f03ce182c99f80d30f6616a40f187af0b4e16040ac8be715b210cc0ea415980fe079c305807b03da16049eb801701a6082495d81590f7a1eec2f286d308722a0a104c22900f507b603d8b3f03ce01fc30581ed09f616942d480d30b4e30749eb8049221e144c2ce41eb8da623b20f3c1e701a607ac997820883db191403d41e783ce1754069831b03d9079e03d8ddd05964cfc069807f0f6616a40f187af0b4e079c36886d307ee2f9c56c84330b021532219cc2518221b8c2be83892e9e308cb33847f06662eda1fbc07f0d9e1b4c36885e501a614640fd855706374c6410442cb8fe6160c2dd41e780fe01ec0eac22902b106962a987bb0b75056695d85bd02761e642c0871480f7034c2d485a50b4e168c6138c1f13ba277c03d840f02b210640d28515029e216a0d2c5a90b46034c03f83f703aa169c60f807b081a056420a8add081e10640d2816703ce146436787250e2a4f745f589dd13be30542d28c270eee155c2a9939106364da43ce8455179e0e0c6ec41e78b4e168c2d480d3183e01fc1fb81d500f610340ac8add081e10640d2816713be27742d086d30a2217bc0f38715124a0c041a9818303ee4e920f3c5a70b4616a40698c1f00fe01ec0ac841902ce19343a88c2f25ce126c53841a58b5216942d18c2713be27743bb85a7183e1ecc0f187af0962277c4ee86e302ce23b43928c31034a154c2ac84ff0b0e060c0c38c33044e0cc42dc8bea834b06940a0885a82b301fc165870b0b52168c0698c150b4e307c165872507ee169461389df13ba01ec2068777081e) (q (ReplayFast.packedGroup 6 0x23ee0b58518871740a426f9022805f13942719054804f00bc1c58455004e0e2c352802f0bee01941f38ae120be185c31a88f311f6212c42c84571e9a04c483382ad255210fc22983ef215a42f4268847b014642e42f4959a95c3009c1c5802f0bee010c64683ef087e114c26684d109c62b8430b8e6895c343bc87f90fb15c244121c5c027005e17dc20c838b216a43dc0218617176618d46bb928f28ca17dc1f784e502fa410a5d9d0b5008617dc676438b8bee105c350838b20b6185c31a88f310a6212c2e490650262571a1c5c6a10bee010c121844908be211c420885910120fbc31a84cd09a2138c30b90f121f243b457090f2805f009c20b802f21c6485c30b838b222a04c47cb90a31916525c6ab438b804e105c01790e30c2e485c20c82ad21465c6464588f311fa212c42492a9048504c611d806507ce0114703402f805e105c098823b213e0e2c45ec443213904c601386a1005e04c42f986170c6a23cc429884b0b92105c83145c9855a196ca62800b050d0e2e20b909f00ca0f9c23d95c88263105c82c402f804e1a842f9841700ca0f9c0178131048620fc4218841117e23fc404863b0c6a1cd42e486170cea436c22184590efe1ce486c90df21ca11ec05185470bd208f445e843b21ba43442668533071504c601386a10be6105c01f82411082202431d86350262185c7e7873906024392017c5f31772355c1218f4f1f2200bc30b8c8b11e6212c9548443055a3e3c5d98f5497731a842f98841101218d430b90db176f11747a74027882e1064367841708322edcb8c806507ce01145e2802d004e19bc11d86b9242a489c5e986a301a24fcc4a8848f13c1009e11d86b917820b0415f80d10f7e07d495d8027242a489c35189510932282a013c5ed0bb6009c5dc4bc18bda08ec5e98bb917b2115427284e320822f049334bd9899a134426e926d15ba49ca5e9c23b0d724854870922722261a8c15689a4978b028c5dc921517872c049134bb997722c0421f925297830c0c15046cf8d9e3eec3678bc11f5d2c0622a8b0097831b3c22a8f94976f106420b90a1216611548604bb3847602b40164b018886482a477d02509ce48a242fc34f0f711bb62cf859b0bc31504283442dad2e166a170c60108590ace2f286ec846f0acc09882370116023404880650bc228ec17097730f730e7cab242e185c21efc3498b430f72500c5b147b98a4a124c6a7908c85c30f9ca74813f02c24e540c28b6303ea148c1628b57090a0b84969473f891e2d02260c3a126c910361f3840d02d61302365c09d2565130628c84c10bdd1b26846845521210b568478739212508de09882b3046e353c2f0806507ce0244046808b05aa14945b142d592fa16cc99f822925760b54bb987bd0f7e53a4012954e8bc3106435c43d3945e0ccc51542d5963a4cfc5b142d1ad260aa211bc743046e106439e82d105f6430a168c4191f9208dc09884192166139411e806507ce0b4421f8457274242ac7a5810d08f50b4620c969e846f10648438131083208dc1688fc902261394b4f93a085a31cf48618303213508de11b82b308320b44048862b047210640238ce100ca0f9cae98bb7090a0af49699303015a04fc01642d1878e09d482e831127560e041e98b16846f0e041824131882e10642f090a10832178420b91b50e7a48a4159823723ca0be41819187204a044c01f873d0e8255d441f8847108a210c085882b10ea218447f813702621384913971905a20b6416d83350322173436583c90cea1b3c0a34237882e10642f091b50e7a48a41598381078e1cfc8c3830505aa487408d823685ab1b3408b87b905aa20fc08582db05a30c4436490e0846f105c20c921500ca0f9c07e823725a60b443dcc85f10820b56b8c824085a30b4416a82ab01d635d47ca90e10142345c889473f878e106420b873d2452485403283e7047a0bec812803f2aea211c4228843105621d4430866d066a0b5490e86c901d604a48708f951a2e011470391128bc3105c3a187392372178417d908b1ffa00fcaba88470e6e46c420b823d025246dc20b91af00ca0f9c221974508f646b239bc4d52b7117865d984170e8645f439c91b9235e0acc20c908b0bc21cdc1c083031ffa00fc08988d91cd220fc2e5810b05b60b741878d75055600fc46c884310c2211c41581130e7e57f416980f101d6231409883cd09c22c0239bc743082e422c20c85e11766092411c917d0e6e1cfc8d782b3060a468c120883f10862104429810b117e23fc4048c8b0b92172c30888ef22161ee47ba845d236d23be1b18d5905111ee602384171b8237148d7806507ce028401680fd021a46c416d82dd06ca0d9c47787b9236e220cac884af088619d494894269767105c3a191af0832435430b908b0bc22b1e66e8c8a87a75e941ea83d326ca1eec3ff81f1158e0dec5d9838717891b2618783331aea0aac16842b3882e106436482b3242a1d0c8d742b38d920acc350874323a10ace3648419239e1cf493390b31a9e133426884e509ba496c820925f0da60acc5dcd6d324c91b2620c86a30d4a105c91384190d461a94aeb95452d3e010c1218453087e211c939925310b20fbc26684d109ca49b436495de976f574c24293f325a64f1a5d1c33d044e54dcab24b938d0e5aa25c8c7ef0f421f149f24b49a2d2138c8a34b3d842a) (ReplayFast.packedGroup 6 0x2724059819103e207ec3d689d50fca4a849658071025a060a3d6c7250a3e272a233c1bd139a31ec2ac8945043231744e3848f019200a400e83e907d61eb44548467115a1f7c64248ad928a31744e3848f18f6156406482190f5a22a423381bd139a1084014801d07d20fac2db88df106222b4642c9d72532161c05f89c909a23e82456c3eb07d236ac4dd855914da257c2c48cc113921eec9e9864d0a4a2752454c3e507d202bc98347ad915222b445788e10f5a11da0decc5d138e31ec2ac89450432123c21080c9037a321c2db8c8511b9321e3ec87e527a619344ea4c8598ba271c21588af11a611dca3187b11376241c14696ad12bd06f64a2821918ba271c24784210052007405f81bd25bd31ee62e8c7b138d06f62ae8c5d138e1f643dd85b72de623740de89ba98f725142478029003a0fa4aaa89cd1882257c05f96168b7f31044e6442193a6251462e89c70cfa125406483e507ce0fa42df89d104321fa45f58c7b13ae19cc2b993072b9602bc31792a100e2108263dcc5d138e0fac94c94b5139a26ec2ae81e097d700a41f2801d07d22faa2dfc9c707d20fac63d85bf139a1dbc2c1854e9907145c4e54c7b928a271c4e9849513ae19cc01483e5003a0fa49839249242e02fc215844718f6273263fc945005200741f494151b1e257c05f89cd01663e7a63ec585188131ee2c2926098cf0e1cabb45bf928a00a41f2801d07d20fac3f985bf271e27242c880bf12be10ac0598fa109a23e3a632c7052ce5318e0598da698bf1c5c38c94af1395317634983e707d203742444c5b82fa1d6a62cc3e707d64af262bc687090131060ce94fc985b25946168c3b87ca0fa444d4c2d985e07f461689ed033a27a41f383e9090655544ec4c2d817630bc057819b137e07f44a49357139230b41f383e9282a51d424189f313de27641c2944c985b0f9c1f480c7019230b261cc0dd256d30be10e814b03ad30b64ec92b7132d30ae0cb814303ad309e24b86730d5d30961cf833d0f6d308e24294fa984357cc1864c1d843a54aa60dcf472bcd205e0ca8816982751dc43d95fa98030d0cb0c4bff82ce4cda5fec3872b992fc63ff96148daf1b5c2644be5870a55da5e9c1672b052ece231844b1c7d27de2bb821527d524762b9856d16a11c0eb3e962488eb1b4c185432d8936123451842eb86520cb4175966285972ce4594838516d903fe14689f6804f023401340f1857a0a8a013c4170832009c5ec95d701fe05f45e9402781fe05f4013402b85fa0aa2013c02b176603fc20c86b9004e09ac51d80f101d61264247847514422d0c22c933f0d26037495c93f3166e5124678827f164e0b2c6ee8b6b155e5c34a754475947612642478a2116864cfc34980dd25724fcc59b944919e22c9c1658ddd16d62abc3f09546804f00ac5d98419082e1c0c013802508ea0b0445ec8bd214610fc85648bd88aa22f223ac0250582247423a845508862f0e86c901d0cdf185c73b447588ea10fc33784e5207111d68718475204d247648e8bc2858353ecb3f82c0923b115433784e520a100ae048802a88eb185c01f8ca4805703fc20b841902fa00ac5f28474805703fc015817702fe00945f88bb307860924315891d05460a4415d971526e654fc29c843b256511d65fe8bff17e22ecc07f833108321ae420b83f929f628ec5a182a901920e041a78b37042e302444688b508ea10a49834bff81fe05f420c86b9082e2f945b44bfd81fe05f45f8833108321ae420b8d852e9e0aa41c08be5166e2d8c97b92f080572fc45d9802b00ca0f9c045802d051e0a8a5f8c0ff17e218ac5fdc3411c652fc607f817d015e2ecc19884190d72105c03894fb17ca28ec5a180c917e251ec1469445166e0a845b583812b692fc620c86b907f201c41ab8b2716860324057833116d2217c59b82170fce03d4baf881d07025c341c288af05422dac23a86bf285e583a5f7cb4309262d8a5d9c0ff08321ae4048808d17652fb651282c9157d2e8e1d5830a81ff024407f42378892470207fc0ff1746106411b42c18d7e0b0211bc6b9011a08dcbb64be5abae2f645e9c2832bb914663fc9430820f0a4415040ff8122106408395db090a574c315802b00ca0f9c0458ad9278653a408e818503ea03fa083c10703ea080c5e98026820f03fc015c2390056009a07fc09101fe041c3158518820f1064aed809117461ae408345198832576c3ad83e72ba60b0c3338be481ff10649ac95db01222e8c03292b317da4d0c20980ff0e4a19a43ae87c30a320a44ae9451988321ae420b8027058a5dcc0b5851917de54fa5f6c4190d7218ac083c2c5011a5dca07fc4192bb64acc5d186b900ca4d0c20987250eba1f0c08382c32ba6009c151977302d603fcb5d410788320194aed92b308261c943ae87c326862e8c35c841717da009c162816b2ee614640838bef81fe4c1a5f6c065082610643ad84850a724b4c384964097d702fc9834be7a60e02b41514be58df61c242f74703ae325a7c85185f321411be637c87030bdd2e8e0488ba297b70e7c1544bd997b21a94af04bd9a42a1a8c9134ba387ce2e8c0138019004a00ac113929b17a704fc0c24ba397461ef49e64ba3974612125e2c1f503092f06a7d86be82630b3c5974107aa7e04c40834bb9a50e5a9a5d9c34f2ee52d6658882cd14792b86292851f16b1)))) (q (q (ReplayFast.packedGroup 6 0x14fe4fe94b7129514ee1f383e907d6479c28691ea88e714fc29d87b10a1a11ca43dc42b26a120de1098193036d20463b187e10f1d1fee43d95568f57054c283419b83360dda257c5a70b4a12ba2f3c3eb07ca14d22c8c3e907d627a445694fd1882153c4f981f10f761704210453582a61412233c0350c3207521eac7fb07a90e7696d83ee84571f143dd875883c31fbcb2e41bd8c325bb20dcc7c50f41032e0dc80cb02b30f9c1f496a08197032c4e681bd13ae08ac0fd88ad0b0e27240f089d107ce0fac28f8c8281970784b3889c713a206e40de89d7017226442ae842b0196588445888af1376235446e853512be0e740cd81590b26119c4e44535920e1eac59e446787ca0fa490383eb09a2490a0f0c1b9037a533c4eb41b9837a275c0dc89d103c200a400e8223a82a02fa0dcc1bd13ae06e445689cd03c202bc05c822313a626444a2855d291506e60f080af0446274c4a280b9132215640dc948b13a107864a281bd13ae179c4e881e10a6a164423345358172088c49e83e507d236420f0c1bd13ae179c4e881e1139a02e4111893d07d20fac4088f5f0a6a3d8a408c5e713a206e405c8223127a3d920dcc1bd13ae07844e685a50172088c49e89d31322251406383bb0ab216442c6895f1392126c108819301f220dc40e881f11524c9c469883113964d540dc892d02be09fc1c089bb2e5226ca2f3c22313a6251405c899118761564a458945037a275c1f585e7139a4a6423345e7928a179c29980b91322088c4e989450ab24d3c46e932726aa09fc2d981bd13ae165c40894ab1375179e0de89d70b26119e059895e8447088c652422b87d20fac70c4223928a08ac4e88ca7043222cc2ac8223037a275c3f880b91322119c4e680cb2c4222bc4dd88dd0ee20e6c2db87a10fca1c1c4ea4467817200a42f383e907d636aca1f422b837a275c1158467138d22ce61d8223837a275c014801d017e0ec411189c90b7f164c2c1c7110f4d088e1f481bd13ae50bc4e682231ab622cc4e84223844627540de89d70b2214944e84223837a275c3838dfb2af225ca0dec3e907d606f44af822313a2328c2c18cc10b121f1464d89c88b07321c4e68cad0b7e088c4e887df017226444a282190b6e237445785830196271a2c1c22b0b0619cc4e94ca3994616fe11189d1037a257c2ac855f0b7d32b611189d107ce0fa465389452d4259c2653c49d0926274c652c22b138d321e6438c7e9947088c4e881bd12be02e44c88c41187627340578c87128a522c45989d29937147c64d48b387d208acaaa89c68b07088c4e888b313a60f941f3858313aa27de326841c916722cc0de96ab12bd22ce11189d113ee15644598c87837a02ec4af49f7844627440de895f188227342af88b3017630ea459c0b9132219fc34b8945127a086424e86ae844706f44af82230b8606f44af88b30b1e274c33989c9037a257c1f283eb11af052c14048b3837a257c63e89cd0ace088c1f383e90b8251d43df89d3090219cc91d89c724c211bc92848a982b6321a2c1c52318b2272a0dec3e7037a22a445985832b76274a459c9d1042a1f7c2bf80b913220fa41f589c72ce216dc46e88df115e20c448880cb293e27346d589bb14da114463348a9837a274410a87df0afe06a43bf802907ca00741f483eb128a02fc24c889b0b6e166c46f8dab106232144dd4583817226441f383e9115106f605c899107ce0fa41f581bd070e26ec6d58583138e08ac4e988a9904a5a844a24583939a15fc05c899108564d4446b88b30196123c246894529aa274a0dec1a900520f9400e83e9037a274c98394d5017d08ae1f383e918ad06f605c899107ce0fa44128945037a5a844e341bd8172264441289450cfe1f742bf83e907d616a4a1289cd1b5626ec3c88921115255fa05ccc5d037a328c05c822b138e257c4eb85a90b06274c33e87dd194a329c4dd87650afe19cc3c8848d124227dcabf89d1115322a4ba489d4994f329405c81bd194608ac4eb858313a631744e3895f07d20fac6d59425139932960de8ca3017208ac4eb895f070e5af44dd4583994606f405c822b12be5e444e8941104fe275c2c1887f27ee26ea2c1c1bd04565e4462e9670817306f411581bd299e02e20f0c583115902e64e88c5d138e122c651895f0aea06f405c89bb07d20faca5d89d30cfa1fa40f089cd0ede155c04694d6817302e4a254ca3a6ce06f264dd64313952606291898099334a7c47085b687430e841a79364837b217c0de4c95815e5ac2646c6532ded321e1f383eb0a2d31fe1f283e9260d2556291895498f70f941f581570a09317e2249244915b0fa41f58d1a8f5b1ffc96f4421884215f42bb89ec884325942b78968837b06f4344842088e350aca568906837b06f44e897910841119e4a2848f18fd06f64a28c5d138e123c2f585d907ca0f9c1f483eb043231ec2ac81bd139a36ac4dd84670f5a275c3ef87650b6e237c418891118be11c445689d5190a257c2c489c90e2a1bac3c58449240932160598a6c915b108432688ad0841317e63d8559128a31744e3848f04321eb44eb87df0b6e23741f583e9037a27346d589bb084216a4abf88a915ea2752456c7f727a522a61f38c5e8f5b0fac1f481bd139a36ac4dd85ad18f615644a2821918ba271c247842101920f0c3f892990ede161c4af87d70aae) (ReplayFast.packedGroup 6 0x4542b2c82107dd15362a6973722b610fc8a4454da2b2458c22391468a7f02fca2780452ad114f600e87750ef218f229dc5650afa15c46374535842a084c1088a628a3308f411d877b06fd143e10a8575093202cc95045039ebe4514231915e89af2d34098c1311465023e047827c89470d6c3d744738296054c2cb444b90e62102210c7f92c790faea6b960c87d30e3cab243e78ee20e6c9cd43e58f8a1e8a117d2571f52483c2288f988447411426b901e82b30e4c16f830481a70d4cb6040cb916a220c246842b2e96509a05cc387276d00a6b6888de803b31640ac87ab01720564bba80cb044627b41f28a130842007450689bb01a61f740f883e729fa281200ec01d0446032c05c81592eea27b41f28a13084211cc4b489c7045e00a4326853b13660c0c05f844a87cb032c05c81592eea27b41118969045e0f941f588ad140a128c2b2921b09c61c1c93540d381720564bba80cb137627b41118969045e0fa41f58421138e1f741ab83e7140a53f42a781fb0456034c46a84d123ed0f9e06580b902b25dd44d1822312d208bc1f383eb094614f4287923882b302e43228159019608bc4a289ec82b302e42f340cb845e02e41f283eb0a3e148c065853513e1032e117851f0446032c3d58964819708bc28f85b3017205641c089c706ba032c1c185030fde15344df87070ee21e8a281c22f0f5624f20acc53f01720fac1f2858d0a061b8c282812d0b2215840c993111062237c28c821507ce05644fb8a1682b35e849a7849112b205644f245918ac208543ef961c8b1b14fc28c8215045e147c2d9893d125a21744f74519845e147c28c854d8172319229fc53f045e147c05c83e507d20fac28189e90a9e0d5c115453f845e147c2d980b907ce0fa41f587ab06ae27a42c894fd0a9e27340f881fb03fa1f143e380d32efa122474391ee845f02e41f283eb045e14d44f343d98fea0f62117c22312ce02e42f585d907d20fac266853f13f208bc11485c101965dc43ec87bb0fe6084c4ff854f14021c544fa83890afa1bac9bd961c8a7f1334111896701720f941f589d10ae211cc29f921b09c649ac18182fb132247da29fc223099a259c2b8847313a202e41f284d109a6489418182fb1322478a239c0b907ca0fac2a6422381720f941f58c410a7e088caad847313ea279c4fc855b02961536823902309aa486a239c14b0172556c62083e507d611cc28f9047140a128c81084e1243511ce05c853f035230b41d7892d0a7e02e462089e92ab627b449e855f27c611ca111c53f0172088c4e9814b0a9a19144f6454d93a602e42f585d907ca0fac290904b14224e3c38a453f817231ea111c0b90bd617641f283eb13a2279c4fc938f2c5a280438a89488173088c29f80b90a9a0f941f388b08a9b27344bd40b98a7e316405c851f0a4615344f787ab1429153663f80af0ab20f941f384971002235c483854d084601c40468da70b19241e4e6853b015e1564014801d017e07440e6835d019624c4198818700e2369c49c48d798b202e429189af11ae16344e6893891af31fc04696f70a9a273405d895a8a9b316405c853f0a99200663f8029003a06a429d80be8a9b1534b3589d28b1b088c62c858d017114fe1f283e717c2024420e864d0a7d16364aa894e8a7f088c62c80b9130225ea28cc9cd12e9088eb16853f0446316405c8c7f0bd6176401483e5003a0f9c1f483eb0a3202fc0d481cd0b1e505438a904b13de27cc33989070856265c4b1453f8446316405c8c7f0052007428c80bf0b1e31f4504852113d114661f283e7083a107c047854c844714642c640b98446032c29f83a70446032c29f87f5017231fc014801d269a02fa29fc0b91002088c0658c7f015e235c4a580e10a7e27e450087df12ce08542ac83e907d6166c3398dab288e27024a5c0b917d5235e111839f0195200605c8223019631fc014801d10024ffc05f40b991ae31fc0e682230172266406580af0ab227e4aa9834f0ffe061c4fe808d2916252a2c6cc7f00520074ba480be844731fc057855913ae088c0a987ab0b1a16049cf858f13fe28044fa86e312ce1f9c0c9876304260e240a3422393ae31fc014801d12ee14ec111895e93af27e44eb89d112ef27344bb49d7acd625da46bcc7f038e163c46b89e693ab08740e981fb0309274e28f852313e127464f3852513fd27360488c8c93970d7c0d549c98fc203ea4e3c38107120d7406549a3876a0eec05c89a2937719f433f89df18ba268a4d7c2cf059a02e40658d85135d26ce1f283e718b6108a4b1c9d90b1e258a46bc5c3282a28041f283eb13fa19cc46b499799be500a4c8c38106ba032c1c48a010e0e0d5c183497382a60d3c182495f93ce28042f585d907ca0fac4ff87150a4a27e4b16894993fa19cc93849458a42284249eca130a3e27ca496c3e507ce27da239c0cb0fda086c4f781ed092e237447088af11a64a7c482892d127a2764a168472927b032c10d89ef03da2384482929f0fda0f941f38c5d02b2265cb6489490cfe031c57894f51c2124b621589d918ba05644cb894915e21144a42490787ce0fa41f5924d0a1a48ba3d5c3e507d61c2c3d548b1883a107c048854c8a7702345f0444b8a7622c422588d587ca0f9c1f591e10a1a4772459c7ef195522c61f383eb1f0e14347c541b5816606d2454c0b32915)) (q (ReplayFast.packedGroup 6 0x5e3200ec01d0df1258e00e94fe92c300749c942b3803a0aca07ec01d01f911ee00e847a8eef00743bb41a1803a068245dc01d1175257e00e93c08a2b007428a43f7803a0fda4aec01d2edd256e00e94b092b3007498e4957803a5e3a0aac01d02a9255600e945e92a30074bac494f803a5b2a4a6c01d2e15252e00e8bb092930074b664947803a594a4a2c01d2cd1250e00e938892830074a49493f803a53a249ec01d2a5124ee00e954e92730074a364141803a050249bc01d26b524d600e94d8925b00749d64929803a4bb23d4c01d0f51249e00e9344923f00749954169803a05a2483c01d25351e2e00e929c805b007401645ef803a17ba065c5670cfa19cc3ee87630196249c3c544b78fee12da46bc23d04720d049d5487b8ace21ea46ac7e117c922c606c9646862b17b418a48ad8076236a448c5f92b8120de10b96fc8a2316ac28848358fda30323c9c3972e511c7e03d8d0c8bd301ec6f745e380f6327a2dcc07b1ca915ae03d8e4e8abf01ec6e5454b80f6350a29bc07b19a911e603d8e5888ef01ec717447180f639221eac07b1cb90ee603d8e1286ff007415580fb27890db61c396d886d708549da436984324a821adc56b2c390cbe1f68f1686331f84b1543178ae61e4a18ac72b25e50c4e9f995f4816346240588f6c85d7504c99482b8836f54542db414d843a05340eb419b8b86166a001c6cd00060eca082c35b07a903ee07d819b020a0344175854b09260c544a84105833603ec082823d047208ec068957d26120afc49b87cd0cee1efc3e38951018207f40fa832f06fe51643f489430436250449f85a306d606dc1d6895706260eac49a43138eca086c1dc85a30322520c2bb88dd25e221e4407831306d906de1dc823d047208ec8c1910d062e435a082c10501f608e411d957d057e1efc0fa81b72a6625ba0dbc35304725982082c19b0432168c07d81b7047208ec3f6810506d20b3c23b941308e255f415f87cd0cee03041978319136911de07d819b020a0da4167823d047644a41b1910886d308ec2a5831512fa0da40648219047208ecabe82bf0f9a19dc3e381fd04060cbc4dc84770662598223bc7ed076a2244978888d0ab222d423c847707f210a428d855513f6281c38f815f0a6d041607d819b020a08f411c823b2afa4c2415f87c72cde27122a5c1b7047208ec98489e0820b1fb410c81b7047a0b3c1b5940f282611c44de810513b615842af89612c96278a238c88b120a223445a8823059e19f49a094670d6201c41fc8cce86d708ec1b4c3810541066e0cd80fb036e27744bc8315141619f42d4823d047208ec068957d057e253417587cd0f7e1f1c06081fd03ea0cbc1bf89b713860c64a2c89ce86330ee411e823904760b3c3f5821722524424865831786d20dac18b831927150c5611c823b26110bae0cd80fb036e0c54175894c862b066c07d81b7093a12544ee42eb8922251a14fc577281d06de06e86930a95066e07d80d12afa066c0db41b3885611c20cdc7bf27fa5a3411d8cb681f7046c1c0819b053e1e3407d899f0ffa0eb44d88393131600743b285b9131e1f840cd81b312ba084c1da80230bb617a411c85e32d1a4b0435d80af13261f3433b92e10b5220bc418887911d6221caab83cd06620c54175898681f703ec1d689b081f70a7c1c081b312ba16e44c7839313165a3405792e1106220d444380fb066222423c6c1b3036d0a7e0d9895d033615642ba899f280206deb5b968c83670eac08d419b83360a7c4ae419b836e033c4c5819b0b72263c4d287eb047a084c0c88383075a0c2c183812d06620f344468833036506de4d885b9131e0a7c4ae83890426066c11e81b72bf22234419878d061604b4456898b020a266c2b58836915b16e44c78389042606440d9c1b3015e5bba3c6c9b1053e25740db819b0726262c3c6835312d51e362dc898f042657e44468833047a0c24096857f277106de14f895d1362066c11e8331060e0c241c9898b032204b419885b9131e0e24109823d0472054c9d58995130e15f419981b7135620d407d974f133d0a7e0cd823d0756052c185419b8b72263c45889b1053e0e241c2895d0336262a14fc9a5116226c437185b9131e1fac11d88ad12ba066c1d5898b0ce61d943c68929111e235448f8217127602ec14f48d5847a0cc40a58304915b269445889b10dc616e44c787eb042623544cd81930ad61d8c45648d58b72263c10989a5116226c437187eb020a262c0c887650afe22b64568146833708f411d8399033522c61d6811a915b02bcb464811892e193e2ba940e8b730e7c08d451982a60c2207dc2150aee239c3ef85b7125208f41c48519111a20cc07d812d06121b8c408878f13361d94082898a8a330e2411e8519131604144cd88110dc60e4c1834519a91257ec1c48c670eca1a8c3c789a50e7a1ae44d5864f12d504160d3851881f70e242bb821501725bfc988898b1336063428c40cf847a08ec1cb93b0819b033426884d51ff9033680184e5236102d63f380fa810f01242dc407d803a0894067807d010e02d406640cf803a04149e880cf0169220e1d5830c90e71a4cb3f485d947a28d42918a389043188413793829003007438287c5263a4f923d5c34d098118f60e685eb8146513a2f3d3af1a05159602085648bb320ec7f8459199ea00fcbb1458d8082) (q (ReplayFast.packedGroup 6 0x342cc4a0d8e020c32176c2ed0bdd0fee4ab83fa94170b9c1834a099b9e3202503c26b286928160bf81770415280619f8d7493ff10f413449fd92b6082a4fdc11d005927ce3c187892285279e93086a122c527960fe8203025527861df82e50b6200b24edc90725ad273e73e9574939b1ef43e686ba938f177414d49bf8f121e1c93449bd8bfe180c82a497baabe35c2055c0ab014e16aa49ac7770aa914f61df853d0419249e28681150d8a36d44ee48d185e20aa20d1c1a3033e00b23ebc04b02e605e42d887d7017e06fc0304695a62e1a548af843f229922e61e08165041522966c9963690d304fc0a7837e904f0d04a4647d78f1a16c40258939017d1f4e114816703090b1e1bf82c68f9f01ac033820a8d1707f4996928d0d16121a3e0c5f52549087e2fa821e8f53182cbbb477d8c024f523afc0dd26fd1d56054820a8ea70d543ad470d86be061a31dc5ff0481025604a863a8e0702544df46d7812a1c0a35ac0950dad18a604a8c1c82bb02540ae45b5812a5e6a2d8c0952cf916be04a97968b5b025494145ab812a4b422cac0952b0113fe04a875e89430254a9f4473812a24d2227c0952939018604a8060887b02543144435812a1ea21fec0950ea50fee04a892687bb02549614119812a0462106c0950fad082e04a820c841327945a7414783221d940a3410384260e0c45c93b8812b082404a810308aa10fc7214209812a040c22b84551c9a339a103c06304de50ca081c0950206353c6a2420187124bc2081c09507da271c10489f309a234fc7254095812a11cc20b844f083633840818e5f1c2a396c1008e4b002317d40084201812a113c4e382090b5616b46b384ef0b6a16542cb83af0401040e04a847308361f0422787cf0eaa1f4c35a8ce10b5616c4081869f1d1e1ce44de8d7a82070254239841b0f82113c3e787550fa61ad467084170b5616c4a8e87391c563a3c2218e471c9a10d4081850d1ce107e624e8b40812b113c4f98e09139e11cc1058083012a378c4f08ce10bea1ce43798c790a6102561ee820b089e27cc70489cf0f821f3c1fd853111a2232c3be890f0de258e404a844f13e6271c10385ab0b5e07e42d68c6118da054c2868d01030a0cc41a7813512f6301a1fdc095089e27cc70484730e7a371c0be85071a0237c4250846f139a37a40898e4d1c0627ec66543dd88e6024410585ab0b622d02105c20b1be2122c23987c1089e1f3c3aa84191bc61d6439a89f31c12273c1a188211ac638d445189010de6180c69a420b88e616ac2d88df1011a082c291952c812b113c23987c10f9e02543aa809113b502566f884730832025422789f31c1211cc3e087cf1b8e1d6439e8e72812b113c7048de313e613fc2378de91c0617ec7268ccb087a35fc04a865b046a11cc2d585af02fa3404046803907ba385c61e43dd9bc60f742278e09139e14341fd83fd27c2273227fc4730f8216ac2d787cf0b62304460a85232c7239ca227c9c70412081c2d581f90b5a279c2278ccb0e1a061427f8e568e1b271c1048d3f13ce37dc239817d1a6a340408a8dd7007e399441488450e1a279c239817d1a02375c69a89c7041234fc6fb81151cca209c45f84191bc64b1c17a8db08e1b2364670444f938e082469f89e71bee11cc10387cf13fa340422784191bc60bec0be870d065621a441088a513ba358a4fec9e71c06279c6eb89c7041234fc6fb811513f731dc69a49f7908220246404473938e08242d585ad08e627da4fcc41f0c3e19524fbc20703f2060a4fac5d70ca927ce4e382091bae27cc7048d2309a2359c73849f39bae271c10484e309a634046b38df68f9300d470545999036259a100c9c704121f243e085ab03f208042d6859887bb0f741ef8de293e313446a749ef806a173a4f6c26d1aa527a699a896693cf271c687820893b716ac2d789db0bce27965708b648e1b371c10387cf065636c44108dbd0e19278e188870c93c316bc2d889df8c3e104a1b1c50d13ba360cac8400386c6000a486c0411219277628692e88deb180c37a49db8b5616bc2f38b4e93b32b942918aec93af00fc68549d38a4631524e8c81912cd26ce02c89b2939f1b1436389cd9bee36ec6d849c7938e273422c844d1c61273672184411cb5271e2d685b1265e271c673845b1cb5271e22c846519ad27162b9893093871fc435d49c1926e258a4dfc0a902fe5cd24dec5b317c526ee0a98c6a937315cc97847098e121bec2f749b78fe2252435d49b585922c324d9c50d022a14a44648807117e36da4d8c0d701b605024d7c67f12d126ae232914c934b12642b9940e93471f743398af0933f086407c499badce22324ccc2110afe3212454c575115114164838182828b12e40a28504932f192432085ee932b1fa4a0f47f581664c323d1c57303d90e8e3fa871107461e8a4c9c21d271a074a4c8c0db0059077640081dc931f0d04a06498b875e06742c58c2e930f0eb42c14981843a052c0c1497d866630221cbc397052a2ed42f7414d8b1206740a6497b83264fbca8395fa92f3127410c93e692ef1254af649758c063334ac68240826f0004006813692df1dbc3d0496b8f821efc1248097041a4a140b289072ac209a2279c4f326f125a62b98c268c77188411c86070e9a4b0cbcb86650bdd18e631d85c50c71259e019807692cb03b403c46f98122) (ReplayFast.packedGroup 6 0x15beb478c708ab714ec2b7855a8b1b16345e68387181d08be11784e713550df6383975706f920ee41193408717309c1c54495964a20ec5fc8387178d0c6e497831b092930b624d96dc964b20ec1c4838317ad1c4e4a88b24892b1c4c911845d1f2504062468100892330b42488a95092a30ca248c491093a29da6b3d0a908a242d26a1c60324f12b5639c89d68b4357942d0458d959a2b520e4c1fb0b19070e0e481c30415339628a855698c31a7c7fa4363a0e2415c1b19068985f1f346304c2d953231cc2498c368243048467249eb8e220c324d5cc2d185e1144231901c8cc7566c2f28adc88c311847ad89ab22911186331845f08c23da2331d17308c63d92265c9eb0a0e179421784ca8a07350c281465f8cbe198c1fe85528b43427c2d08f489ac7126462545e18bc21422606c65f1819356602489249443288424c84971475355e08e96f49a7f120c240952303ea080cb3c474998f6141a1b1c36320ed1ace33286610e9116d635985b4991b323469f44459aae35642228f689ab311742218f5e9aaf3d848ac845122cd35567ac845d226d354e1c996ea888b11148af4aef80862bba6a6c59f2a72166a6a4c2a32a462ec26a1cd43294a3da26a2c38d15de08fa6a1c4491a85308e61195229a8711447ad4d3f9ef6474422891c09a7b0dd441ec83d05dd0976148825c9a771c9c49d4bef8e5e50d2152c0ad0549145ea9186be807b00f428b4aef807600fc79a4ac999e2246c6b849f58bbe27d241dcac915de0e1456745d9907617642739174979f127424a8bce96b35cec89a8739227125de5ac8b6883f357bc5f795ef12ee07e269cc941090d34d649b82c49a67544449f425d84ba17ba698c5090a0e16042654ccb899a332a342c07d0f1a1a12691c2ff055122562fb889507dd16360f981d28a7b1fdc29e44d989b216321fbc11b07ed05162c4814492c755f44b1496181a22582159c5d5056506862e981a0927b034449e492981a224a2413c165104d348624a940a9163058c45840d181a21e324a9c54109de175421d80250bae132221ec2490879131626d8952824f049c2624813870e204a68ec3872a0524eeb2c893a9a3754d465d8b66846f346c22a82369a37471c21f91d085db028414e8d4b005a067e0cf82ec98ef055ca274c2789ba31da1c5cc270715346610e939d13b533b6016829718f617ba673cced19cd345ead382952c8134563e186ba821301f43c681089a1f1ffc9e64d038836340a381c0a50e0531de2718c769a1b2084684d2bf1a0b21a45e24d03872634066b8930699fb2cbc51982c91615336e36a8cda99f7117c8b1437385460dcc14d4cf999f23da4a038f6099f333e48a3846322cd33e622e8457229933b6676845308b246da3edc4ef098d0dce1518373055111fe3ed847e92ab59644aa48978aae13bc49a4675912e19d2676d1d1235e117c8e64bc999722f2422d8f7496332d3c58c8b2e86fb0eb457242ed82360bb41be407d80fa0234b3b4ce7a3ae46cc22a91cc99cb04941054ca58c9a1ae2595cee908c63bca550cb2b1541328e5908b1506662ca25e4ccb923652cae5e4838907062caa550cab315422a8a5c7c7e1171d25be3d3896f0b2d31f63bb86e085db0a54176837a844b1794332861d041904264968c7c80fb089404681091946046c652807c994702340848ca299c3167c2a185068d6b128435a46858fee1a12014c7df005216da66fc2d72aad1da63b4820c99b71b4c0954cd98c8e17ba66bc7851e3d1af62218f068d0b1a1435e4cd58f8e1e92632c7c518c91c260a7813f00591a1634186850e1121964328242887b025c21e4aab8aba15d45554cbb8ae632ea665c4c72095332616f963a8adb15d42b68aa6998b1f9cb814cbb8afe2ab22dac5b52f3e17ba28bc0411e5905ae0b5851699735cf48e684571efd007608d801d0f412be65588a9f06662a8a2adc55b15f132d608c84a10a0d32b62218fa49957174c2ef8714994f43dcb8b90e2994b04fc0c14ca385fa5c8a64fd0db089243b264dc439260d2bce2698af2991b3de4b804b1f92de167a399cb1f16760ccc5b6461d8c3a1cca4ebc61713ad321e36e8306990b01047e04c838bfe5c7a5e2c20317890c8e1018323058931fe022818698fb19a42f74c6d98da09ca28bc4b50a2d1036acc840d2af531eeb4a859a98f31de43ba89968c031804302931b218931de613904e98db18842d64c678e4a07823acc7cd0f7e1d623e8c7d1040a146a632c669117531863e286690e55179e3f886b68413179c1044c5d8f9e0982578c27704fa0cfc5784c5b8bf25d9262cc06704cd257600f895c8e131c24ae84c41823211ca52fc35317c9257600a895c8ed31da439685ee94a3297c53f833314a130ee0738078985f5a9481c4c2d9e6a3cf42248f36984f139427384e124491cae397872b0bdd3076483820a8e9f125c3a74c0d8cc608323a7c49914e50a6614c85ee8e931d243a7820c980f3e0439c8f8497d7569c2834be583ea080c434818097c32f843a1873d23fd2f8e10e81d297c346a439c91a6843f1cec10f4bb18d7e4c1a598c11b03fa07d40aa81d29297046c3f8894b0d6d2bc66ba842295cb1c1c570c7ef0f41298e133895b02d2082a4aec02112b9285e0fe8a1583ea075a509cb31167128460e381c10415166613693a68acb13946508565113a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f413a8085087a09a25efc025033e0a6a5e7cbcf17bd2bfe37d899695ef32ec7358ab294bb2974a9e8aff0ace2bda079c2172ab203ca3a4c7490b3d05d60bd804b02ea052c6874a7ba5e2284a535ca6b14f6123c60a4a6b891612645354e6b8aea2d9a63ec0e71e7131ee2cd8c7b18f9289e5658499144d399e40c800d00ed388643a83369c03194c3ad49b389aa26ca69eccef1c0129762ba8a5c9a7702a469e4343868634ea69ac0d11a69036e06d94d299c3019c71044b98b1212e2334c7790cd10ace06882b298cb156444d49fb847a27ea579c07d0f190bb611d82ec95cf1dbc6704a638472298a4b5c23912d527863628af2881b175c20648978f9a3192330c777112d08963308224872f08f44f040cf819e0e5a00ec7ef0039158e19895448ab72b9c2ad85628ac32d7c2b08b649283250424182e91321398e32185ee9cbf102c7064e5da8f625da72dc26d04d6109a72cc25102e1395e1bf8e55926e0b0a728d51104b61f344aa4a53859a294a727c08b1c9b020c0164c6fa7961bc2631cacf2da924a69d389f5125130de2ba8c6295db1bacbb64acf8e7a1d0c93349f993f2109a562c2192c4529a65628aed06662b3a12cc64304b209e252ec57f18dd289e5348a1d14ba0e0c513468f8936123c61b440988121a3c2404e4b9be64582724c2cf2d7d391e167970c9c8747c439c91f498730b3c5094aa9955a2ac42918aa884c7121461c82629c833a1471e4a7594ea126c2478c3494eb2a5c2468a749c7f45a47689075219638ee30187c89c6f135427391f895ab3fb48b4907522ca2b548654e358e9e366a718c039007e3d22717c229030538ae11495689c4b283c5b54e23a55e3d9a710c2bb04c138664d884869bd3094c6f44e1784a624fa70ac93f04d1384e6a78fc098e731cc24b8499153138364c884869c17452c6a7907a9c1314542ab4e07851e37ba702c7392df5380ead882409c031e34688847a9bff280413b4c0ba412302a6fec4f12b5904060808a7d091e305a45dc8bb295d37e61c18bd494e329c483c4c6f8ad231ba69fcd711a7d37de03480de9baf375c1624a15890e1a2c50a4df595223e8c5334bc1978235c26f8ca9114ce1494b6446af8f621aba5e8c49d09262f426f7c37f057d37a615e893e9bcf2db45b285771561378e0598a9c9bc3130c8254ddb91522c426eccab1016628f2530ca6714c21484b644dd790d250ea6e9d30105893736b1f92ba9b9700dc0208eaa9b270d0c24246ef8e721bba202c50b080930b605b80bd005929ce05b80bd14e5050e12480970285280650095d294e7087449c850494e3353c8a4474f8e9e29c22d6c277069216b2426c37f058512266c9884d0875098eae9826104c6019c2444a71985a29c42468a7298e72a5424d8c729323035c4c84c4fab1a1bc21f2c7bd07c9276630b81d493a7274c2bb89d88db7364cb1b837906ee1b6cb00456395fe158c57b4c43816603da452c8a52b4d274e62189d3189d11d6b1b84750991371e08092a29b8b0b7c66487c506f1070e0e1859e8daf071c0e086d68eab1d544c94dc380fa2a9c5198b4b16a2521c59145578eee155a6cac0570c2e3652626caa3016628ba5f9c73d0e863ef25ddcbf317760ccc62644bd889e12f46384dbda26e44c42318f589b7336f46dc4dc1ab4e1decb1b4db9875636e26dec14b0ea936ee39594389b73052c4c94755817a02dc483937c814b02943aa4c71889e31c2373c8410bf21b9a207c40f084d36de8a191410f0644f2643cc87086936d679780e91fd936c60e6944e9b5728bc50c8389147d103e328840e897312e4a924da785920ccc5814d95a6e218d2207c40f0d7123ee17795a711f5343e2d880be95274cbc084440fac5a103a544c0b31989103e0c3814f02a6188c2074a858b1a24b4773912f01de4692496d29315122a142908a928e2703bc971440f8c8e103a37bc6891a65103e2078d7710aa599c37b807d0f1a09749fa440f8c9a103a334c2951b01189633480be881f061c0a781530c46103a2c6c495159614942c644bd852a17ba207c1870296054c09f814f025a343c03e878d0e261f343e38687129250e41048647083e23b4207892d005a12f41498aa11b2a2be458d87330aee18943ef967b06d51c4e6d381870296054c09f814f025a343c03e878d04121c4c0b88dab15f22c6c39986bb0f7a0d84a57840f005a0b441c08dad054602bcb3d95f69b5b0a745d84dab8cea061a6d3c18709d3052c0a7807d06065b1c1544435860e13a41864143828610d26d2cb3905922c42334c0a3052e19a26d0c06d12a919d603e8d9487df17f433a83ee9b2b3654ba181cd19cd12ce25985069b2b08dc2f597429b232af45bc838317092a26292851f15111cfeb3d873f1471363e2328f7a959b11348e64237846e46dcba091ae8b1b2b342c64d8da38a1ce48e4444b8676112c12146238c124f5a2dac157061907ae0b387690b6a1f340f586229b0723b41044d7f8ae2514a6bec05703a935ee0b3886f2f3e099a6bbc1f527d90f4e1e98a3c80df103c0374d73890e036ca194d699d925bc48994cb98b2a17ba638d48f0bdd04ce3108132986759949b64c278bee17f48ec4bcd8c0e19525e4c9970ccb198433283dc8243048417746f7aba6107a378c6f70b8e1bc2592cbc9197246ba4a0c941090124be5b2849d1479) (ReplayFast.packedGroup 6 0x61c03e821d030a1e34045890715070eac9ce419f8732067a50ac21d02960d5c0c28567843a01f43c683992a624e7405e89068abb15742b38b66941310440b1821d00fa1e34539953088e701f43c68473129d132628a84c892b7423c34f908c924700ecb7d432985ee0ca2395cbb50e551f46a5c89228b870ef43e897730b8608223d2c6c51cd91df63838b908d170034bb24635a95e2172201c4ed0ef906c627081b10269017e84487a521a6466c4ad919f0c2e017c77280351429017e8d09089150600ec7b9803f1ff6010c8c5800114121e343d290d312b6467c30b85f9233636fc34f863511e6201c42592a90556105c8c78e3d0806464c23680a31912017c34581c518812a0e3d290d312b6467c30b9089142a466a504c08d14112856734912c941303843d290d312b6467c84485f919ee3b924fbc0ef24f51e968d09089225a256c8cf85f90f4a463c8cd8cdd19211e964fb87a5225a466c07784171dc927de8c5845523351e96844912d12b6467c3d289f71dca09f466995ff1086463c430919b0d4a0b4c500c2ab140127de3d289f712b6467c896808d04d6466c8c08e010d4a1d0c54b47a593ee44b44ad919f14123b9404687a514752826844912d12b6467c66995ff1086463c43095d323360aac35282d293ef1ae44adc9f71dca106c4ad49f7a25a27dc8c78059211246842ff927b01de466a4fbc41512b7466c8c58455234125662fc8a0892a317e44fb95c091d317e470f47cf9a0a0b123d2c6a523351db62a08cf08daf13941c6861da58a04d2289c7cf2f31136e1678a83106d0f663b69460817702ec36b42239322508a043c08719d2182c38881fe810f0ec404382a884431f1c2f3408787621e9c0e6975d02ee505497e811b017a02dc0e384d927ca14140438091041105de11080d32d6a0ec41108177128504f609e957082ef08840e383d92b56164c05d83b10ca605dca0a82a12932088c1488df10d29088e1d882210c86181c08d86ff0bdd08860a582230e0e0ec40bb851319d2088c26d86070236154cb2b8655274e187430f83b113f2088450a9318844302f41d8811b0442075c041895a844302ec0fa8221058a1b9ebb9869489b702bc74681cd00b5088e1d884d902ee33a405d80bd0f4e073408d80b7120e1ad497e8553260a27d43e3975d0a265054208841909021d3c97a822289b31ef40dc42238d2a062c0d483a909ae3cb411184d909b6486235ac11b176518a63cc87950e0e165432a45bf823625645724513876216fc289461d8f321e542d78cb88a27182467481ff817a4f5a0bbc3b102361fc44a887a5273648340bb840f02ee19341d8811b12a218fc323861d0d06179431487f103fe0d04289820c82ef1b9ca5d81768c3b0ec408d876b0bdd144e289861c8c531fc41d8811b12a223a43d24225ac2637820bbc7f10762046c0bb89510f4905de1d8807d0fe24c2c08d89490b2605dc20d814b03fe30744ea4177883610641ab8341043a052c0bb939d00be08940ffc1ff00b602bc5f142258c52087450886b5054e4af4112829a983b01f40e381c1017a02dc207805f183921962ff8864885b5e747429023089a407216ac2d50e8657521b0cdcd06c10c7603e842c82d70c7412494fa82a305ac0a889909e7b10ac690424d8e4a0932243c72708410d862038361297a121a45ad3f9111a208c45a95d901f1373620387bf1b99334666887e92aa133465b187e316c92ede86d8bb721c52ece4ac8ae0807b2bbc01e47fb8ff65222142cbb3050a3342701c6031c05076630c81d89e6f485c903844d2425317e22f8c5e99ab1efc66a4ae780fa05d2373c6871385017e02f80de828b0514616423f8dce08fa4ffc1fd15cd06d610881b4864b083419289fe9e6b08b4a214f2da422497422492429e4713bc9eb4f178d423c8a4f9c78713e645ea783d1730f0a45d22f0c5e119e10766156805d03b13b9e2fd85f322f12c7e58f85968f8f1efc3e387a097df0c9c5f794509dc733c41504bb997725d52770c771138f1fcc3d04127aade049c95e45578236246c4e385569dbb3c8484f45618ac22ac2095d76102553b26678826298db31b413e4eab97f22efc1998c548c03180499c4e8f847201b40164afbad3a2bea746c7c329b5097e12f85ee9d1320045704c2f985e58ea743c5f90bea17cc8624d43990641f42f9907a8007196c001478184865b3c6a146998d321e02680d14d19db353c83e4b93947619cc51f4ae7840604ac4c84a93852a0a823a4c9cd295d1af6229914c89771154753442d885a0bcc17e8e8689671af4786442d8a0e1ae431f864709660d0468b830b07560a741a0962d09661e3435c86470c7e26dc9c085070a120aa41c987490106022c25d842d19d91d2635c86512876107c24292bf1a0112ee9c880ad097512ce15182a1015e0eac02d84b3099705fc0bb80451a1d12ce3c689b705460a841d584b3083d12ee25d802c89671ae4323863f2702141c6888cef099612cc25884071525132e35c850913be2e4c96097af09961ff431f86470e92166c57381089d0f0aa41688c7706153a1622f844920693a0e741914684a30944a7d4e8389ca3fb26e3c4910dd6371a73fc05925c539ee5a493be9cf318546b64e758322586a60fc5a30b4e16a460f4e738afe0db2738c02d1cdf020c2824e6b9e3e3ecc07391689977)) (q (ReplayFast.packedGroup 6 0x3674ad48d870226565209cc24b027236a2125c21f183904e669587cb0496368c09c8cbe8497087c6c4824b077e09c464743bf8f9632fc10f8d89012e015c1808da90c0633746cd424b843e362417e830102961e8210fc21f1b460cc402d841b0ead087e198820503ee087c6c381850f960bdc154421f843e092c04b82d70c5e0cc412482750606052c1e0421f812e087c6d4424b8662092a09cc0970e72248a02dc139015e016a142c53319e504e609c83bf07865bac142405b8f96016a21ec7950f3210f25e7c62118651d762ca875c96a7264424140e99ed203a48b347c180ae259c39c936f0f812c7e07380ef1f612bb635c8a3a959303bc03c495397a22f3a499c1ad1ec11dee1098d2e8cc70c7467e4533835a362a205cc8b1f8e00cc76144058cfe0ae2133c5df2cce099a0f3c1e70cc63f9a0f3c3f50c161c4c7fa84051fda1ce42ed85d508b21a7c22e84431fe218e47978feb11e634940519305117e3fbc016853309a604340f3440587e2182c3898ff50baa007c2028fe908163fb421c84431fd5101601080510e72175c2f886150022325c7f788f326ea201c202466387da1b8cb888e128b3b135c5768e248b2f240449941cf9e9614547d784591f6e073c7da854392a613bc9eb80170032198a0e7c1cf1e7612b626a803f2d9e045473e41cf839e3e74027910f1f5e11647db84fd27be14544a985431ee23ed47de84d3258e231c424863a839f3ebc22c8fb70a2a443c7de804f09fa4f7c4a98fb50a861dec0e78f71022e1b1420b8ea5006a134c53084ad0a66165c59f859c94c317fc6a3477b9ee217fc7c6878500063d5c56486bf2a46105c752877b2b1a4d2a001c5ff0005150e2ed8fbd1f5e11647db8515023a0bdc7c687850a862984056802d004653343df87c7280631cc58f808d16a5298617b82a68a871afc15340a7814e264421c451598be113628a84490462110c90a42318a2a110c22695ab24ce298411884fd09de4104427925a84631454221844d2b56499c53085ff259e150c82084e704623c6c573c03f19ea5654733884684631454221844d2b56499c53092cf0a864104273803f24fa174c04684172466213c92d8ae70a1621bc67491f103a20a74677916522463014118960321e933a693382470f0a20fc422880712024ba437890f51c66318a573cce926ea34440d485908a87499c2a1925b09a62b9c78d8cb9811a1f5a573d26724b61b14729803500fa05d4631958e8a8707349338e5326f24e1403e87d715ce56fc2a1854528ae36c478d8c63239e0a4c1d68dd1086a21141878e20995b00d4bdd444d8a2a1134221925e8857201c45f84010856129a580c5930b1658da530c515088642ca4b5c1151b92349a3bdc4d32e1d14fe0b385b10a7d14569238b0118be11649278cad12d6145465c90368a2b046cad5804d1c7213f40e692cf0b3e167403e8cef017e1454050809d045205d445c877b086925ae5808c5f08b2493c656804d03a232e481b84fd1a0e167c2ce85db0ba6074471c933f00fa33bc05f86b922ba145404e974f0452500c3eb81752b7e29843df896b058932e65808c5f08b2493cad592550bf6139c65c80e12156023401f82431e2a211c4158d81826e49ea69dc84919e932e622190ab007e110c5808459249e56ac92a84e70bf60134121884710561cdc92584ef259e32e40d4813499731e34688937504461ae40804737908e00fc39b4cad80fa110c5808459249e56acb9285e7010e013405f97af167e1d3a62fcc5f08ba32b262fccb91f5d10362f2840c95f7115462f402380462bea0b0c7fd258104f60b0813c807b0fb401e4125824a34ea638c3ed0d29098613385df0472174c72a8260958b086c03e8ac48b5b16b413e49d38b66274a4a0c23d128117b608d8c70897b046c25e440d8bda103229fc07d0a7d2bee00a8e5e81a3034472b46ef8bea1bba244d2810911097611d825c80eb13942fe971300e91dee0d3877b1b011e7e382879e8f1f1cf43c74159867e05621b4c0af06d12b7e57d849709162b7a229c45508a610fc9284d158c96398a674c10d022a4dd492d4c8b806a00fc75a45f7991642cc2fb909e991717e4302921498430c2461095a68e2741546748c8b082a40c468a8eb91f96016482287131fed322e6db8f3f20a636fc75c8fcb082e0234818904520aa110c81d8c891916116465b904e9bbb54bc6ee94c727ad322e30a86bf1fee11b46458c931b9b23cc40380089b7f3fdc6df80ef208936fe82990550be637947e54db7a0aa11748224d15a0aa106c674d02908aa411266ec0e924f532e6228924680d7092404b8cef00ce01ac50841afa4ea3ef40d7905298b3005c0518e0895a73dec0d790008657080c1958c5893e736dc4f98f0682db05b4193468d839a1e9a1ecc68d07b109ee9f98091263e4f1c4ef827a8faf1f2c3eb4a1f95a6392450f4c4180fa37c25dac07d1be91f2e03e814b176a1f0ca0147a18f960efc3e183bd1b161e845504bb598820f0c1de8bb52ee61f54a2797af1c692ed61a98bb498831f5468a4c1d8602362235bc6b72ee50f0604b83bf07820ef46c38d8b06225cac58b4bb5812e0924b304ac78bf22b1a539c07d0f1a29ca572c35715c92ece27284dd1fe12e4610e807d0f1a2f8caa08e4f10b5075e10e807d0f1a075c0ed885b013e065c0228e4c95cb) (q (ReplayFast.packedGroup 6 0x505407980cb09b6085c07a881f122202d41e8976d1c4a5dccb5e8319164d02d64e480b518e9032e03e962d282a024405780f30b1e01c40d48b372c5a01f407b859d1c4a5dcc06e8b3301962cb207bc0f72806207c48887d909022ccc5978b3b0dd619ccbca448197ee303c6018673208642d42c89794844b410493290b30bfe5d92079d4310fb20304038848f09362cdc07997730bda0aeca7d8b428203052c0e9808b043a2a0c5c8807d0f1a241c0eb8a110b1e02440d293572c5a2b945188ab9146e50c43df84190aa608949828481020128de03e962d0296074c572935703ae0694048821d15062e443c6808b120e28445188083005a0434a0a81a9161528c62c794150b3a3894bb985ed057653ec51d8a37019628c2112d415083627d4a1887730f7a089255cc21d02962a0c0e9808b00fa1e34041802d021a075c2c780912c5a50540d48ab91616106c7414b0b80fa2e4c83e8ff5050a5d9255cc53322cd29ce22488631fc1291610b97668b8701f43c6837f051e170a4cdc60904f9204638984d522dd06665f18199172117b665b82a2829301f43c6814902e627f22e1c907041510460a581d38822058c42d821d075629cc0e943d180fa135a1a8c3510f5d040e08183d10ca62c2a1e8cb0b02060244bc54259829606aa081c1032a3e2c2a081c07d10be5b245c08b99173629140818259172e12742e18b8d07a224c42918559172a15cca738b9d076252a21e8c3d101222c2a2e1c07d148a2e6412c8b97093a040c42f8b81161602442f683d181f60cc46dc4259820650545ce8b990ce601f4522849b10be5b248b3410396162e6442f807d04b25b245cd87e306a62e0403e8a451572040c1e88db317390f46048839b07a22e5c0d585c310ae0bec9bb43d180fa291441b888d11c615d49a7410397022ae45bb972f07a22e740818811172d040e0d58103271d0f4603e8a45133620da081c12d0ab2040a12ccab900fa217c5c08b9917362914198833316162dbc0488ad704b22e5cbd18b9d075a32d4b9794530a4615640d58b9507a21e9a65ac3ad2cce37140678cc8915b15dc4564c9d815603f2647cf251e2e3b52645c70f0dfe24f263fc7dd2a8d1e0646c87808a7f14fc22b846321ed14fe7a984551ea1016e02d853e8ebb016c3ae4a0580b62812090c05b024111ce02d84728157016c05540bb80b602ea052c05b014918a602d86288a27016c289432580b60c920bac05b02e931b602d8c6c98bf016c68741c380b6070a2d6c05b0b59284602d8a1083d7016c0f5466580b6199262ec05b1969197e02d865e8d67016c3594c0d80b630323b4c05b0ed1312602d8c5c87f7016c1fd4a6380b6298a381c05b0e0516c602d85b08b5f016c2d74bc980b652fa461c05b118516ae02d85aa8b2b016c2ca44a180b61282030c05b00c10ff602d83fc923f016c48f43dd80b60f7208cc05b0231083602d820c8417016c1054a6da3de47b422191fa812b016c15e80948ab7156c050807d289e29b211dc05b04762f22536c55b18fe22d603e96b886eb016c1ba455b814208ec05e814b13b514ee2ad95190a7631242bb8c44904b15dc10a9483264629b22f6c217059e19f406488b5106d113e4128db3160d0a66344844f0c8e18fc14c85ec8997016c2654bd1802e2f424ecc5f913b130ce1cc8376915b237c41888dd10f222b45364c1d8e1e17ba602c1432d552f7e0c38d7727ea0a3c38449fd80b608744fe4bd1804a381a5c7ce1712c52bee14682a0933f1c240c342018aee0802491c1592d661c22456d43d28ed0dd61ba8061072d18760d6861d1159079e0f38ff28fab1ae43a747d182a64e523e5c07d0f1a34620f3c1e70e251f0e27184e50e251ade10e83f6888f2bec924844724c111b634395231ae5002600490170d6e402c80c8fc30bfe105420d900d1c3e3ac2004d011203211b480c9011001211747994009a022002480c869f1d623f0c35b900b2b561c4c39c8dcf0c71002635b900b082e404480c869f0d6e402c0248fc30bfe403430a80090c621ce4389892508db116480a40098c2a0f7c80c86b7201623cc0048fdb08ba365c22184591e66403c80a95ab0a86404c389400991e6201c30a8fc320323f94734844308da00222e4c85310961722236c46d0d7e403a3bac11b0bde0a6c3ba8bde8f4336946d38a128eaf103cbb946b7a032115480845b58e1616d20c0c08103010db63b287e106da0cc45c7436daaee0db4490812d10f2337c18445c387363b822b4cbf90ce62fd2299ca810ce629f20d9c56903650dde146837703fa1f421e1c2531bdd0f0616896e105510efe8b2861522a50ef671681bc850b17fc2fc9176849741f42219072843f0b34063899e840b211448087a483ef180c57341398bfe375204bc5211189016e10f8353012e081403e813907860ef4bb9805b03ee105432685c2812f01f409c87d50f860f0c1de86b7012e09241424205812e0924102824b050b024413b424b840a01f409c87d50f860f0c1de86b6840b016c10281f70836327210fc07d00b608140fb8189083604e404b82490faa1f0c1e183bd04ea1ada09cc21f1b12092c6d482ff1b16092c6d4805b1a5604e4679821f1b120bd46c3803f077e368c46c8847105617e4089976503620a146cf95ab197d0efe09c8d6f00b5092e695813919e6180c2738cf50e6e) (ReplayFast.packedGroup 6 0x5dca00ec3b10542019c0b487950b26045c0bb85bb0752505407a8069003a186c2f38df0803b1acc00e406981ea0ec416885bb0f1a0aa405e81690382071c0bb807b04ee018401682a10bba01a414d40f582ee01ec13b816907620aa40e680bd0542019c3ca87990b26162c2dd878d052204842e985df0d221da417a976101e904860b48177010e16ec03d806707620a8414882d10f1a0aa405e81c1038e018401681cd0242080c0dfccdb18390486a7d878d00c2247c440407b82d20ec415481c7038202f415082d100ce1e543cc811702ee16ec21e806b02420aec645807a8243099450383250b5a186a05bc3b1055202f404380b70b761e340a18907142e04844fe40b7816e0a9444d416982ee0ec466a85e7022e019c2dd83a9282a1bfc383870f0e220c0450b81691a6a37c20b4c3b1055202f40338301270e285c150870f0dfe05dc66a85e7022e16ec3c683a9128627f4bb9829104bd049e09391670d7a45ca093c127228e11648a4412788aa33ea08bc3b1022e0a82090c0630181045e4c58cf1010e1a52069c70700cf034c03340f5927a27945c7407b8576298a033c3af055202f403383af02ee0882033c3af00f60c2c97d8b01038e164c0e080670b760ea4a0a877f035237ec26c808702ee02dc15086010c1a045c0938ae10ee20484a488ce101e9049e1d7807b06164beca0a859309b22c046c140f594421e3415582910bde183c31680f509ae009c7ea90bb1d6e102c6be41178bca1ecc17485c31a9503d683a8fed1c9645a2033c3af0b761e3407a811706820c3404e83af039a24e41f2806712a9045e022882681eb16ec3c680b7017a4bec0b48a1080f7072c346406985ca592a032c6070b5e17ba002c54b000a0194272811680cb17a400283d500f6182c0268e452eee11c2002c71f077203d438f8005045201a41ea804b00f613e411486d326f201f43c6811f005a0c0498f847300ca049a034c3d500f613e43699379013a027c461400587aa01ec03e878d023e012c00281bf038a0c0c034802d2d260f52034ccef07a900161ea807b00fa1e3408f95850096001404e8991005a12c403484dd024638720dfc3d500fa012c116809f037e02fa116c07b09f21b4c461937881eb152c02180f508e1045e2d385a31c4e026207ac5a70b46134429485a50b4e232446688bf113234dc2534005800a16e407a807b0b4e168c6ae88a3119a1c7c180855f0e8614ba07ac117000a13941168d51022e139430280f4822f045c2f4400588f20014238839d022e01ec36985e9089211dc1f184f108be15aa1f1c3d5011a34f40bb878d00f61dcc3a68747181a265a1cec117000a01ec2f484710bc617f422486d30b0a11dc40388931942117c38f97b10ad5048e03e8db0822f0f54026807b000a1ea42384005800a045c26684d507c60e7208bc0050bd2045c46088a10246178c20d8d5d0b710f8e00283b8822f0014714811707c61c7c03d850105f636ba1f1c07b073a0bec8878dae873b0f5403d8e8119fd00162d485a50b4e13441f184a9094e00141ce43e38b52169c460880b114222641ff84010b8a23921cec00d0b8e0e7420043d58a6e0f54231847887ab0ee429b85e907aa14dc2b5846508f10f5638f8e4508e2150c23b845108f10ee603d910f0bd1045e3668117095d08b640f954a8247169c2d183e30b0903d62d485a70b4614a446488cd100e226447b407b87aa03d403d84e30bd101ee1ea89c90a6e149c07a84e70e3e07344e4853701ea1334293927d0c12176c02683d509a611c42a192cf00f616a42d1811f09e601f402d8175044608a43ad8c63186103d629389c90a6e0f5446585e901ea11c497288c71092048c27e871f19ea152a091d2e511822284463884924fa18242a585b91aba0ee420b8cd30bc503d629389c90a6e232c2f4804d0b5216942d385a30a8613bc79185db01ea30546228c3d097e088a07ac8cb0bd2149c4e48537009a3c8c30485b909de0f542d485a701ea304424f8c1881eb13bc967836101ea4dd42618545024608b45e448cb8a4e0f5423c89c90a6e152c4658471089211dc2a08d250bca5eccb8d871e9197010c53092e48a4f11e42b5852708be17a2293c56b136a11e41ea88cb0b721e0c29348cb8b52169c2d1841b082a178c67583b88a4f1ce42d385a30a4e233446588f9121e4ac24e4c479139211942b549c987aa11e44e484630bd127264e484710a86114423b49c989a64b94463884927b6152a258c5a90b46307c2588c14936b137c1ea48f791ca100240fd2db1ab91f663eb87d28deb26d459a458f8be632a22c2c5a90b4e23da261c4c326ea161468845058a7e2eda26dc7d7017a1f2a240c08b010624e44ed43198f06137c37a41d39ad25d0c20a831903a610de7798eed08ba3a6218cd08d1e86117484841d383a639fc8df41d38bfe49ec02c91bd08ba3dda0d2c05913ed04066de928b164a04047ba8f431a9e27c427184e51efa3e145018f3082032cac0d280e7020218142319699237d06968458463212104068db91ab0bfe5a6207bce37001103d621b84c281e7145493240b5875602d2065c015003e39ba060c21d00fa1e349ce8504816b08740a581d315064d5c0eb81a501162e443e58331020208740a58a8303a6022c03e878d010600b4086890714220304057858f0ab20244038962d15ca)))) (q (q (ReplayFast.packedGroup 6 0x129c76885291ad644ec0898526894f07d425386e3083609ac56a44a7a0ea180c0fa8fed007e1b8c267912905e244ec2948ed108360d048b2817f0e722b5426284a7123245843ed91628a5307d47f6907509ce1b8c1f29165018218747b044cfa0ea07d47f68113099e20a44228cf4899f07d47f6907509ce39921f2c4e707c9001e39e8311066e21c443b810b1032001c2e741f58a52133c0fa907522ca17e429791690e7214cc8949587122a243c424880919a6325c768841722a514ce26791650a5e45a439c916703ea41d417b913b0f0a313c31d452fa21e14a69df81f583ea451c5a484dd09a2458c294916083eb133402781f522c6137c485916883eb14bc8b0804f099a150c68985d709e611140e6807d02ce317c08481f504520eb40e1452f89a6443c8b444cf8a5e45842a284d1099e14cc8a34545a0ea488483a84150836459c8a98ed10a6f17fc70f4533ab3e458a297d07522ce17fc297916308be451c20a841b22a6387c768452f8a5e567c73d452fa21e451c294ca0318e1149e17891288a2b02ac0a045138106022c0d144f980fa1e344d88d4089e32b1429a8ad086ff07f41bf8cdb10d9136e56c93c889af028c11b44b18d460b4a175c0fb058505c6af88b4d02e22b5c6254171abe231445fa8165169a0cc453e82170fce135c61f96190e6239640b88bd502065b5c124826f018e52345758383032212c417588850f62045a26bc52318a1130e2269050897f010c6e54041808200fc76044b185925da2257c71d0b2912a63f387e118e901de01f8a8f00ed129e27381b10f0e31ba220c4e7124d073e22e81ce82ab1164220915e8287050c0aa82c4893f1e346728cc119dd11e62a7952519110d0e2ae834316c1102628a927287ab1cfc62b8a20872b31cc29986731ac50bb648e8b670af22d2a0f9c7bf2565066e5b68b6513722ce209dc09110ad036e5f282c4818301f406d95a502a6106c02680c102130134b6340db81b659acad240db8c1249f41d5829d009a18246888cef0212054c06d4109af3250cc69986f701a258d4b2b40db87560e4c1cf829d075a0e0406d841b02120bc40c341099a2201346f780bf013e32243c6841b082a18241848331021207cc09d97730c9a18fc4e686610a3638bc52e83ff0e7e29ea09dc41b1c7e08a439f41099a2201346f780bf013e33bc644878d083602bc30481090ab23c8c0cd97731c7e1d3c09d832d14ea2cdc5578cc5164d066e31f8c59033504263c6841b082a18242de873f1c7e5dcc1ff864d0c7e4e0449a810914ba58bc53d40db81b601f43c68415009a0eac6448d1116a5036e03e8609082a106c1ea82d105420c5414a80db05da102462b865485db4f646448c771411036e20a83150f1a548c026860918f219044cb82ed072a322406d43d58c861e3420a9523009a182416882a1062a2a4c68a8775072a32245a94315aa4634fa0cbc78323dd04ce20c80470ebe18fc099841b17f636b49844133808e1a244ae817d064601f43c68133127e191c31f82a105520a442f782e90616336c0cb84ca826701141544047a5be1ef43448d090c4204cca88945108f2011c5e293f5051e0a4404583148267194496f87bd0ffe0f54684862115b21fc43fe8af50d122c6c6868133090a5234562818704fe0a34a578af9025a054c58c85250a3e15c45ee8d1d18d10f5696f87f10ffe1ff43de865115ea1a2403e83d51a1a35dc0c38857257e4fd4a248513090a0874a57849f02a62a1224fc29d1ad2054c49643d5a5be1ef4344951128a250e431084790836011c5e293f5051e0a4418a80452e850c56344951100fa1e3418a8cd8808f011c1ea44798d12544403e878d17bd0dbe0c880b710fa0dba14fc389053d11de79c901f08c6410a0a4c1490d6d11ceaca8847001a2742047d001011e11cc7fe841b030d023e7f18473011e3ff2239c455201111c632e81d8811f40040478eaf011a4024221845908ba3ffc8028f311912074426d408f8d72402480080ef200e1a9422c845d200a3cc4ad587130eb61ce45b4808f152d11960778de4887b0e144dc4119809604647474257a4c21e14931416d84ae05b207ad4d101e90ffe37a8a3887af269c1eb4345844e05941a243e58bea2b9a1f1c739007e33d468588450b9624046b243d5823a24fa1dcc07d14410ebe078861a87533174698439d803e36821a1c57316b50c961c982e706150a9612d834285372ecc2708fe684cb40048e9884f2395097e22f8455216108b601a970483df07bc15142219d423c4c0758ece81d32c7c07442039b6a03bc63e41efa722199c1b986e0838f111c79b41c5845222e20dfcd3d178217b20ccce492d8505de57d977282d32b4c8e640fb855603ec49b415d82960662002c0050d3104ae002938a824300144784117800a539207ac005107102de00281ee80f700144074069800a23aa033c067190a41ba033c043007e3f9a00ec177003a589c10e811702ee0ec42dd83a9055202f40338cd5016e179cbb98c2b12c5019e1d882a9017a00740e687ca803b019c0b487950f32164c2c5811702ee0ec42dd878d07520aa416880bd039a070403d801d00d2174c2ef895f2ee605744e0890705ea1cb4095406982d20ec415481c1039a02f415082d100ce16ec3c68907142201a414881bf06fd01a61d883a9003a16ec08b81771296) (ReplayFast.packedGroup 6 0xa2cadb82fd0b1e23cc47e884b1092090cae080011fbe377c7e942ad882e18bc8de8615055a0ac68878c631ad90ab631783d7011d07d620b808d03b217e40fa91bf0c2a44dc8e88e69192211bc6e641f5adc2028404985f903ce09ac08482fd03ea3fd48b390cf22ae3904ae041f583ea48d4875866f205d07d630a81f508e2449473b8fe083eb43dc73b8fd683b3079c0ec8417011a5b84050922f238e4474135810922be43bc17e805d055a40e401f89d883b3105c02281d90142023405f41d9811a079cb70809303ea470488d922d04d6196c14581d921d907d6b7080930bf2079c34f81f504d60a8417e82b12b82254441f90e722a2172488b42b19fba40ac7e882b11fd507d634f91bb12a21f5c04741e7811a5b8469e84cb013a0a0420d84170906079c01f81f5068a10b48e391bb19264702216c417011a0f5c8e891bf065a25421ebc3d7251e110c4a891bc87af110c8994345846247620fac08d1a7a5b8404e809f0502105c0fa81e7011a34f4b7080a10502106c20b80f3007e22443a1883f2c0e342c4299119245a183cadb8863055650d20fac48307aa58b4114974f267e22e4196970883cf011404684cb2dc2027c04e85ab0502106c0f38d1103ea0e7c1a2822712e628341eb82ee83eb0234b7082810836027c04e8045099616ac0f384171a7a120c0fa830d13d6356427a86450aa21cfc52e903e83eb0234b7082810836027c04e8045099616ac0f384cf07e2133404784171a7a120c0508d11075a1ae40fa87131ab213d438086450aa24af406887d514ba2ed48b141f58e7a07d4bb68ff283cf242c93e87130eb60c341cf86b903ce0eb42ce4281811a5b8404e809f0b5602842658d3d1a2214cc2a28d4f071a13340178281107e23d442987d909ca40e42168a730b3e0aac3ce851d114a0c122a7c4e5011d15160468d3d09965b8404f809d0b5614cc050809319de46dc88a902726c2152c8a680272aea480c41f884503b2214c43a90e3050e0984155830f02ca2fbca19833705f2158a299c08d099614cc2a2808d1a7a1a522a2c08d2dc2027404f80a1012634f42a2454b811a0f022a2c5ff011a1f5c0138545048220fc420885310121744226854b0d460f5499f962d04525d3c45c97088a9719648889201050e07641558207193d15162248455050640ca299c08d09ae5b82202c031269d0f3e33f881d10464c9c48484050d620924a6f401b879e506c2b740178036005c00a87088a5f15f468e4529945a2c841678b268a4f098415f4501aee609f4139862104d10de631f8cd8805f00bc81384e724550a5614a8378899f0d5c9b144b5ad421e345a940ab81561c2201ccaef1e8a00e47e241e1890a34ccae941b983c21fbc38383ad0371129e0998206877f133448585d8847f1f743398e72812f023416c80970a0200241df841b082e0f045dc952f0faa425c8f8895123d1025e04b817d077e106c16c84cd011a1ae411f84cf0e9d08fe0048bb9212e47d48f88e43007e08fc2e5958e812f0b6420d9363077e106c253809705b22f8427d808d05b619143a744a788361ae4048808d077e217c53a976d001d0efe20d8bb90d720b6404684170122129c08d804907e20efc5b48b57096a133ea9783c0896b148c5b144a7aa465d3c25b835d2ee6288400743bf97d2251c25a8e0c85b30b641b7c08d0fae0aa216cc2d90092242c18642d986ae0b6404680b502120aa216dc41b0d710b6616c804902fa242c18542d980920d04048808305b2105c95e820885b3046c45281290e0600b2158c65b03b108161028cf483eb25d42e58d6c835b061c08d89d5008a276a088c9b11789043e6c791d0812f46943a191f0801f04448b2810f001e45a40fa8fed20ea17e404b84cd09ea39848b04097801e45a404b82f5021e06b420b915303ea3fb483a803f0222459489987432c0d06b608891651da207d47f6809720ea17e40079169021e182c17c927d22763d8403b81ad0d15025e83a828b022245940079169021e182c0fa8fed1b3244a40898097219608e41df84a71da20ac46698c5b09aa23a441f884722c2454c429810b103249f4369862b2ba612144b380791ec217bc155830f001601540298211035a195c14382d905b61d9c1b744a7a2520efc00791692b16043a1dfc4cd056341d4088916503ea23147f64097a25207d47f6811122ca00fc46c88471032025c4f78ed0812f07d47f6811122ca275c01f88d9107e201c0878417012e454a145c11122ca043c0fa8fed0516432c83a8277007e105c8a982b1225223644eb883f100e025e04b92e88563003c8b48111197a0a2e145811122ca003c8b4810f0c1607d47f69075007e17e41df8ed1056244ec46c88471032259c345927d12650efe0fa8fed007e04448b2810f082e09ac1df9133063f1d0c68542b18222003c8b482ff04f90a2e0fa8fed001e45a408784f522c20454266811122ca567483a411183ea3fb4087841b1da200cc83a9575108e2064122889e821f07d474193be801f07d47f6907509ce003c8a380991a762272007c1f51fda41d401f84a72266180c39e84c522c21b8c18482d709ce366467a844b2b2a20fc4238845001e044408788531056240443a81350de21bcc19b87fb042652242e686c3061e22244468c2110d602dc884831f05620a2a253c1f51fda41d467a88471056)) (q (ReplayFast.packedGroup 6 0x1f1c2ac8b8f269e129408188dd018e19fca459327192a0ada106d51f1006083433b96870c5e131430d82a11bd209ca262c9d31c2111e61c98a0a8333287c0cc8bec86ff4a245bd82c914b5099e5d882a282df1944ae9816e83ff0bf40bdc1750551046609986890646260403e82a9021201f43c682a105220de416882a9026618fc344841f03fe005c01e93011ba605ec08c41ff8ca250ec95f806d04cd019603e878d05420a441bc86d30552130c34481330c0e0c8c32883010e020dfc03281ff142e2a3495f9305257214e420f406589862bd4344832305ea01f43c6863f00ca1ffc15482a106020dfc14883790e021b4c3dd8377098a132429d8479024d13262c6913c898b130c57a868906460bd403e878d0c7e01943ff82a905420c041bf829106f21c0409983770ca21314264858d23de47ec22a91e3191229b2264c4c32a6913165658d1b23de3bfc0778a3886ff01f43c6829106f21c042cf80bd06fe2842032c10700c9130e03e878d136d130603e878d0e9614f20c2c08b010601f43c6890701fa0612250c20b0942132225ed0c50982476c25e92688983130419880910976106c26244c189861302262ccb90da1130e20b841b248249e49348615158e45ea25ed0c502fa1c4c25e84c1a45600bc6a744bd807e105c20d924124f21854734917a89775514254c75b019d127e2ff971c890f0c3c24244839d3a12ec97c44079932310a1a4c349090d05462038151284111c68588d4f242511b60c880f483bb084405981f48237046c0ee42ed88d20074234846d05da1564a85446d8ab211a40abc15703ad11a62348af70ab21912234c3ad08da11a423885590af6160c5a5447188d22ab4236c7f32dbd11a62ac8aab0aea15b42d984690e224e8ca348aa888d31dbc3cf41c590ae35dc0e244538e662a7c1c48b168347052c3aa416d91da4af420a956682b30e4c16f81592d6605b402581a30d5624ea226c57f2bf60e24a61444792f633c2206d41b110e24442068c5515022a245eb440d9b661e4452b43e78e86033a0ebc3ab03ad0f0e0458410819701f43c680ca83970a840e582a2874b0d7c70042cb859633221d1c0151ca10e760a58ae4843f127410f416f8ca211b2037c16f00dd0606229844682c7058c0c0437d802a0f0a1b8c08d09950dae391875c807b1ca42064039807a00e214ac77905290cf63f584a8864f00541ce422d808608b2011c0210045098e2ef8c7a83fb01346ee41fb806613120f8c8d7185d001634e800483db046c39541eb82ca2fba0bac07d02e9066e16f8326832b256c848418da7e63b24a7d40cf819e2d9499f818d085a003c0678b65031a2da424d848d147a2d140468f34831b033cb168b64819f0654558818d165206440678b6d070e1f7c03e9405147906360c68b11019e2db40ca8ab100fa28f445480c716d2545c5f88da4831b033c5b681950b66379c558947b051a2ce41c4807d147a4fcc5a2849303fa503a067c195156216cc0678b6919a2066c1cd807d147a24bc0f581ed1672098c7459563031a07c40fd8b5f0ac22cf449888df11c20cc4418929f188606d403893b284c7033c03e8b69147a06546ed8ab083db01f451e819b019e2da40ca8ab128f6376a0f5ce5d2ed9066e0ca8ab103362d3c2b88b29019e2da410a81ed11be20c403e8dd925c24f7459c419b965216cc0678b6903d62ce49a9892f147a065455888a90aea2c444ca88dd0f5e234c19e819b16be5104a318429168a098ca7d41eb832a2ac40c885b3019e33445b48383092e15d41b592f1025a0cc41d689ea819f0654558807d147a2fc459c87ed06fa033c38883e6819f2fc459c837116520f9c3f885b312fe1dac4a484ff0e1e0eb43b88209277607ac06783a305ea4a021b8c19515621fb403e837114790e8e1a284bc86fb2ca41b8c38328b50d16289885685971cbc65a419b8ede161c1d14195868a217c59c8195003a2db40cd8b11059626920cdc85f1672086c0ca819b16d200744d78b6c832b066c5b4837d003a2db44bf842d074a554c26087bb0f7e01f451e8977043251ec594833d0eca0aa415080af028602f413f85730ce61e8c01488dd11be1b8c43c88ab174611a416b95a708520dc424f819516bd10ce2b996a2885b01f4bb6419b83360f5e10e83ab02960e3654181ac859725fc1c082cb06ee51f417280d9185a2cc21bec07d093228f214cc7df2d09066ea4d807d147a00745b684990b660cc459c819b138a0e041658da506ee0a3434480ff05ca02f442641fd81c25db44bf828d27ea07f41c993fb29020a64bad434580fa28f2156c3ad2d5e59d43c9872f019d0a2e38383ad0d6a0df2135c7ef1d1225ba118c6030bfe49a20fac67318fd000600081d9811a34f2000c1e7000202340ec81f52dc209c426b41f583ce000404681d903ea0f0417e844d09860a0c91341f5889a47620ecd6e1082e106c0508093068a09ac0ec844d247e494c89384712205076611891768003079c0ec828b03b20234b7080a1000217e40f381f504d60a8417e83d7193e0ab447988fd0b9221241c6911087af485c6579042855b1a842198c9e83eb000411b41d9811a5b8400081e703b2135c050826b05420bf40fa804308aa39a430b8ca683eb2f0c22190e30cde409a0ecc695000302340ec81f50886105cb7080a10bf2079c156826b0212) (q (ReplayFast.packedGroup 6 0x548c65c93192d22071c76e8281035217b410e81c10b860434bb240a7804a011404680a71042081c13793a706960f5c05f8d1101425584b1a80d0814f029c01280df011a0354b7083ab0541035600780d501225dca053c091004a023405096e1003a029c40181a9008a037c007829d0f1a106cbb996570caa05dc160896312ba32e42578edd2d2204340a285910dae32ac90c40a7804a0234050839d2dc10096048808d0f1a106c983831b0832029c00c80250222154ca0484392b36548c06c8a0502fa0dcc4ff40d988364c1c18d8419014e009408885530872548c21d89f5011a00843c6848102a2167c08d860701b1054618d85870f5e37c467c4111811a106c983831b0832029c01284ab0042037c3c6811110e60ff41ee84810372046e2cf85150dd904460078d852ee5029e08d841b06364c1c2f29409011a1e34045815107ae029c2d5841b06360444983411b88364c1c08d88210a0a060c324864127220a8a0c1c41b01be02342a9831b260e50242d0878d0116054405397430b5611dc06782832aea1cf490c9201107e151c40389dd2421046e20d811b1a92081a08dca8708360c6c983808d0f1a154ca04811b02a3022c0538a048237154c20d808d0f1a5d0c067873d1b76181c368411193ea1bec0dc86ec81bf02340488a2081b3044469c406181b22d340308aaf016a2d8c06f8061155e02d45b1821d029603645a6851f17fe2d5a06fc525019d018606c8b4d00c22d5c06f8521019d037e0308b5701b22d34ba7851f16c5018608d974f02364cfc114816701b22bcc067806106625c243e9886f2cce1cc428e92c9064e053c43484a080c3018403e8a3b02364cfc59b815116d603645a6857d071257ec4468833016606ea030c07d1476084408d933f166e05445b580d9169a15f437581ad16ba0e241148167025a1f4c0c1833108fe1d843b28b27034e230c0308361052622dc06f41ad87121f843b1835b08fe04b419887d282a32cfc08dc11b16d62d8c06c8b4d0a4a0934067411b96c61f7c06c8b4d0ae2059c03e8a3b0422149406787b51962189c5a181f907f20324a9394870d022c9c587839318020a34452837681b308fc5b181f5019e03642918b57044e2f4c1a780d981b2046c5b58b37071208fc5b1857703ea033c03e8af30a462d5c0b381ad281e05440fc41ad83ea033c11f8b630a462d5c06c811b16d601f4bb9820d035a520a106d77903f106b603e80d902362dac11f8b6314765154593839302ed05361c9828d1b890366557821d0296046c11f807d07562a0c0a68a210686036419881ac81b30e8459b811b16d608fc5b1807d15e64bc44e283852ee62c9c619947d2a620b9406c8c2c83eb046c5b5807d147608fc5b1821914420bb414c88df11ce20c4447820d155e26645938d85166e07d4a448b5d116e5dca135c39106b9083603e823f16c6046c5b58a2127c62cdc0a5821d142a2c9c1c289b906620eac1c6411b847e2d8c1068b370fda01f451d811b07020ec41cd82e3155d08361d3811b84d6046c106426b847e2d8c10687050b262abc2c38b5d03260adc57983a704d50ade557807d14762cdc3f69405070222ccb93420d80fa28ec11f8b630432334400e8aaf27ba2cdc1dc89870ab208342db972711c2239c05982cb253e223cb84948525de0adc58742e3a8b62c9a11fc2ed047e54bc557423f95b608fa15bc1a900fa28eca228e46847f4cfc0fa8b5d0b022dac99f81f5047e2d720fac07d14762cdc5b583890352064c0fa9573105e21e4469887b1686037434993f3289209fca3c423f80fa4cfc59b8389147608fc15b8b27116e5dcc89e42b781660844537423f80fa28ec0598b3707121f841088393164e06444cc8147089a20bc371833110f2555c16b8518841b1fb42d98213078a01f451d83b9281e16dcbb988df288a20c4b748b2683eb0384bb98b370fc20bb42a440f9847e01f4528820d177602d4534821116320cc405982b72be203e4b5e8bc703ea3aac1d684a514be103207cc2b72be208345dd8b19012203e215bc20d2c5a2eea11fcb19012208345dd8b19079e57c424a80b514d201f45288db32d6a3aaa10fc5590702503a106c4a505c62c645fb807d14a21e341988db9079e29a4af8849d041a3aaca4188e1120a08fc24e81032dae19fc3a192aa841b01f45288b19079e57c424e8bf70fca16cc1d6820d0206087cb6b867f015e1d0c15382b70d6108361d6833114be5114645820d08690b8e58c84a5079e0b8caf844a581222c621e7c6512d0d087e03e8a510206031c58c83312be25b5c24e87e9079e087a07cc07d14a202d453480b30422040c0638b190662129424d80f9079e1f8c3f58bf6892b01f452882cf0fd62c6419880af092a040c063849b079e521224ac07d0f1a0cc46dc8a6914a22c6452f96bd1b663aac1d6840d9916321c4e342e380fa2944167807d14a21274007423f94d201f45288b192a3e5af4af88495047e2eec171857715fa2fe41998bbe85c708449a7945317f222b45e3423f96320cc4048827304a65a1ca8f95f100fa5af452882110f1a06ac1148857025a053c09f87090b864a5416882a30b820c0c060855905c60b3c5fc823f178d0b8e680840d0ad10ade6148902841b217c198830705c60c340a58b192a3e57c403e8a51029e1b7c36c88ed0dba04745dd820d0f4e) (ReplayFast.packedGroup 6 0x7a405286b917b20182052c00f014a02340f481f510be5dca0fac1e9014a0234007820700062fc40fa8f0902fa08360d68662840f46bc00780a5081e081c4e681e928722fc404694af2c5a0ffcbbe87a10c6907a6a8f9201001e427c0f492150bee1bf4420880917b232020f4c025083d0296900909f03d2029490a88e901223c22052c1e9213e0aac90081a7014a46bc136827121b63c2402b8466814b427c0f481a7116235249008331014a387c78441f985560a3c05181f8814b427c0d382ab011a1e34022826f21b62f4430c805d120e0754052803f02f2407a0fcd11110c6481a0fac071083d07a60f481f502661ae20fac1e9001e01840128bd883d3485c900909f0a6e3c22070c30f064257148c2408da13e03840468f091bca069e2ff921681fb000c21340a5855601f43c6909f21b646bc13984192402357c428884b10ce20fcaba901f002e029407e918513c648420d2cd212a024d3a0bfc7f709824cc2087cc8d086e069c8de8f7b021e06948e68d070a8605fa0d3c1d70a86069c9ef808e834f00cc0d38f7d1eee26cc286805909161264707840083af075c22e845b23ad075e7c184591efd069e22e91bf002647520d2d1bd1ef6043c8e693df09de05fe0478013239500e6266904b034a0d0401c8dc12b4e0bc44688ccb052605fc36d41a5835a071c3e181d71d661c4c30081a71086218401786a3034a03bc80d8cf705a628049de41d7838e1f0c30084e71e1e11940d641c78f863f1427390a480730c2c0e3829d0071071e185838117461f0c19882a3038e000484a41c789ce0004852417f847a01143c5817f06e900e601c82a905460bfc825838b0eda08ba01cc03906620aa45ed96ab2d6a0e4c15182ff1782178403e8e5b154e2cbc5a88b231466084c0e0c191033502c62cf831a8073306c4d580391a8a211c42c8c1b27d2306c41688d1016106e61bf8b7514a60dfc5e540a5823a27ec0528dee835b1f0c90c84e7203d069e1168242830719cc2b986ac827b145c2234065881e000e03286070ea2000c1a9862913ea1c5427d84cd0caa187c6fe9657069e0c0417a859900fa04f40458dd72ee6060a09ec2f506020194303875100060d4c3148dfd05fe0b4409e82a9032701f405f413d80fa1e3410e83c3027a39c2032c30103ae348c3038751000601f417f83530212064a001c301035a075c0d3830105ea0bfc03e87512c5a000c69682a107820b44032938110b65a0a001c07d0f1a1c041bc8657099a58b431f81ad034e0c0417a82ff17e21a5c14a81b914ba070420d84f5038e47bc8cb90b124c240fc92c840b159617fc432811300065d9443f83b2838f289c00491f723f612b484c41c188e2289c8fd845523c506e638081ad06020bfc03e878d0c0e1ddc15083c12722216c2aa41ad834e0c0417a82ff00fa1d443038dfd035a18fcb16859f0b361c0415083c105a201949c8885b0aad06b60d386070ea237f418082f505fe04f410e807d0f1a05740658c2c834f01f43c687f1129a1aea0c9c02513f1060e033836302e3353c8a68fe7014e3b2a020c0411f890546bb9800e80d70eb403585d70baa1f1c26c817104da0aa415082d11a9610d4a88815082e305c418381ff061505c626c806b0bae1754659843505520a841688d4b04b605460a88017127501aea2282390baa175c68a936d040e0faca2282390baa175c68a943307360aa403587a682d71c9c9b6415fa6260cbc2594151875a5c8202dc22900b5045e63c9358816f02dc03040c78aea06da05bc183016e1be408b40b7878a01f453e8171187e1be46288719035a22244358151016e031c0b5810282a3148c62540b78df231440d6888910d622340b88c3f076a01f453e81a715d6084456b8bbd02be53e405b82d70322064c5ea8151188d05c60b8835f0e4a07040dc8421189506e662981a715d606e410041c186be319a0b8c07d14fa069c575821118a21f9c0d6888d11c607041148c4b02e258ca0e0c16706a6565a0ddc5b1014a0a8a0d6c7e7078a01f453e81a715d608443bd95fb079a5b240d68c52834f06ec05a8c4b078a2fd40e0807d0236069cb64801d2d7a314c21e8bd4834f069c0e0c07d14fa02d46b141b7843206da0ddc3a117e905c603e8d6314f9045e03e811682d701f453e81e9019205c460b8bbd01f205aa0dcc07d093229f20d6d4451bf1069e4e2801d18a5066e059844c8307217c5fa4171818e03240818251182d05461c9891a822f046c57583c5066231440b895f10fce58440b28a7d078a040cb64811718a6060c9d5819b05ae05420c1cc5329122214993888d1066031c12482b504fe069c1c98182834f314ca44888d106637140c1c99917a9045e0638217075a0b2c5ea838303225da4446888510664c9c0c18249056a0ae413f87b1054e045c05794a90ab24b820c1c09104f105463fd8bd482931f0c6a74089829608740b1899301120fda0a2c6e30ea5035604880d482370cc41eb41118106022c0a440df97660a6c8a440d98e9e071a06ac14b0e19029e2ff84732d9d00960488025014e0354022933f0836023405a94032dc2344469e87bf01420b1c37340d5808a0234310826f016a08a456c8c5e814f009420c841b01225d3c2a980a7198e548c64d40a788362f9a012c85f014e192c06f800f014e17542f88025008a106c04684192ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x3bec41682f11dbd069e0b7803d0076139c053416f80ca04e42ff803902423c7c20a923700b239ac93d41398d7218141f68121007a4be423181390a7e03a467b413981ce05bc13341218d72048420d803900ca353c27186d082431ae420d85a081cf1a2457a86b90ca2048420a80e72f22011c4e683230a360822073c6b902421054a91865108362bd403e878d007a0fccbc882a3001e273414786bf2a9a2174073822108a23c72090d4bb0d7201943449381139a0c6c28882a9008e0c74191826701ba070a089ca2f281e28e2032c2a90226001e17c80030ca2011c4e68065179e001c0c3411385520a8c00180471a05042e12381a7108a17342cb403d807a3d241f68d4f13e2138c272931506363eac7d98a031e7100f67a4822f1e7200f47d984e71f22042c39c8faf083607dc751410b9f6208bc79c803d1f663d2467a88471056139c73281131ede04d40d488451202233c39b8fab1f221bc43bf87831f5a13bc263850b1a3e14aa01ecf91045e3ce47188f49007a55d4423881908363a8c12292a6807b3ebc7a48f910c161b8c1178f391c623ec409c877f044e3dbc08989cf11b2133426a84e1107e21047d5810b101256b439a8d0b0c72172c30886130d3a0b74090803c844f1dfc7d88f490bf23e44305822f1e7238c417c8f890f12089c7d684fb28520bd439a8f7b08960e24bb241399f623d247d78f91045e3ce41548139099a13d47d58115139d04e62fc8f910c1608bc79c8e3105f23dbc08989cf11b21354270883f108621047d58fad021623fc404879d2b5a1cd417f81390c6e18e47bd85cb0d3a112c16e97032ec908be7c8910f1f6608bc7bd873d00da3e447d885fb009e3d24b998e03099a172c6b686231f5d08be0368f911f6217ec7a48241108a24041798f6f0d8e0c643778fad2b3e3eba113ce31001a044c7b7822700ee3a8a113cf91082e106c7cd8faf05ea581c3a18f7a844b15dc3c7420780fa1e344914205a82e4d020fcc35701c7038c0c3804908361d6c9b1890a81c7013c071841b1376188a0fac603040907ce301849e837b0d5c0de841b2b3e061a0dec75b09f6182c683875b1ab2061a044c35307560222010c02101022e3cb4d837c835b1f0c47741a78f0a2192014c6af0051065e8ed91b9089247220c5d07d22f645dc1f18ff4810f00e40708087021f0aa4084c07d021101b6036803901c2062c887810f032e47d20c5d1f3221e043a036c03901c21dfc0c5862f00da01c421282a909fa4f7c0e685d30b3e01f40e6863d1b6233bc04e940300b607cc209406da21e0dbc036418b831606b488781a7082a47a43c29236834f069c8f841ada4ca105491a418b89fa062c88782d900d9069e3c2926683170fe4038959f084904e63508ce2821f26fc12b40e18072443c17e80e118c6030420d8c63082a1824087873d1e3e42dc735968924d1038617e80e102a604e4067899b1a0d04e6887804f0c461d6a095cdd500b248c2078c27d019d038607083030836499c85b8d6d0c2a105c91b40e3a21e1d6a070c17d0dc6106c052c75b0122033a04ac47d07320c52003c2fd06060bdc060841b012a10540038eed1d8e3b7c7888ec31d460c4401d81bd101a236a003d2ad014a423482d8007210502963018243108e206471d824521d1025620d91d31e3e43e402f92ad0622105491b83bd0489023600180c1055101b678e8cd71df501463a386fb012a0cac175403daeca17e4112403983ea0294103803d008e000c18e868906465e4408c94bb001e038c013898105fa5af401c8dc2807b07d4052800f01c6009c784861f007a2f3484f818b044e07d405280e30c3e00f45e69219001e009c784909f019e1cf48d7818b006a090c41f810b10a6081c036848526660c3c0709185203e18cc00b810d127e3a3c0fc80f0807b081c01e813929f500f639a81f5014a081c046878d00a2277c095801702722f44159803d132d04e639a909f01c6029403081391b2646ba09cc00f014a038c0138f09242e17fc01a8243108a21d442388191bca173c16790db090e0ce2095c50b03ea029490b800f01c6009c784901f213e17fcae0968900c21f244238845059e436c4678875090a14b418781ad0672000c8d7405180a2029490b800f004e3c2409c909e81db005c4fd40e383ea038c8d7826d21b6000c0c5909f014a10643e48f0881c702940fa820708323c24155808d0f1a003c6f5909f034e00d49a4883f108a042c43a822f27e60a446f28d15242e039c07680e30d8237547c8800d00aa0a748ef83c7066a0cecafe871b0e7a1d0434d92190daa461416e836706ca04aa117c0a503ea081c20c8f09001e0cc4117909f034e4d24423882b107e214c01a93c70c9637940738dd51f22002c00681f9047200f400b901f0cda565490886d3035908e605281f5040e1064784909f034e4d2441f88530556187c046878d127a17bc15d8657050e4442117c0a503ea10641394207814a07d4046800f040e0cc442f822f0ca2009484f800f03ea023405282070662217c11781a71e124d24422887504e635d41878651066e1cd456b966b1be108be0138756840f427c8d781f50006062c10382711e1209b4113c7c921b5081e8d780a52ba6436c84f800f004e3c240fa800303161f220fac6b9001e2f640308353001e2f64b13806083d3354c98340a5801e) (ReplayFast.packedGroup 6 0x3f04019829d20c2037c057907b00160134492907f0f820f846b0905720d24ccc838400b9d7641bc272906f20fa41ec2f9865b1a5215641c0892b113a206c44988530aca259c03c800b00a60154108846d0511070669285e50cbe0c7456e40df83820bf41c580df08d229c21c5c46905fa070402683bf1fe241e441682f1225507061b882fd053a0a1c23482ff03820b040f1809d07de5694266838a87df102474383ef00c21a149fa80cf0e721c4c79390bf007e36544ac91012ba648f21f7c6a1191e0fbc85e83e520990fce35c89e700c10e2e0268415096a0e2c930903f21623c6420580a687170b641968d5b00c1070617f82fd0a120e2c553823904220cc41c9839f2ea22c8c59781c116a10fbe234927682a32bcc727407d80fa0542089c07d022506e603e81b883c701f40f143eb95e6267a1eec07d1bed0d165798344822f2bcc08b43d595e62bfa0accaf302b102ae57980aa87a701f4294437995e60de21e7c07d0a010f0e03e84f0878301f41ea439580fa0e520a1caf302850ef65798c9c837f01f40df417780fa05da1d9c07d07fd068e57981a2874f2bcc240439d95e627f21ccc07d15d9066603e8198871b01f4712437f95e61c22111caf304450df603e8dc686ef01f45c9426395e6098a1bac07d14d50dce03e8a7486cf01f4605436595e622ea1b1caf31c190d865798e1886bb01f4b70435b80fa31ca1a5c07d18990d0e03e85ea867701f4312433980fa0f4a19bcaf31b750cd603e8daa865f01f4a96432d80fa1cfa195c07d09210c9e03e874e86472bcc44b432180fa33f218ccaf313b50c4657983fa86032bcc4cb42e980fa18f2173caf310010b9603e944e85c701f429a42dd80fa2172098c07d02610b6603e832c85a701f450742c795e611ea160c07d19110aee5798956857301f4bb942b795e6253a15ac07d14390ace03e96c8854f01f4677429b80fa2a4214acaf312890a4e03e8a66850f01f4688414195e60502141caf3120d0a0603e8a40805b2bcc016427980fa28d2138c07d145109be03e8a2a84cf01f450c426580fa28ba12fc07d14b5096e03e8a5884af01f4516425195e617ba126c07d1435092603e8a4e848f01f4521424580fa292211fc07d14a908f603e8a76847301f4519423580fa2a02118c07d14fd08be03e892c844f01f4532422180fa28e2106c07d148d080e03e8a4c83df01f451f41e980fa2a6a0e6c07d1449070e03e8a22834f01f454c41a180fa292a0bfc07d152905ae03e8a8a81b301f406c41398d3e073a095d1c50d3e471a056c0ad1d7d0146073862100a1039e0b58bce817f56ac06040ad81ce3c0c77d80ad1e0602fc77d845908863bfc77c959f0a8656ac0048efd109e3c12090c6b900c1039e7818ef708aa3bea05fcefb017e3bdc22a8f02817f3c0c77d845908ba3bfc74d95ab1e0a3bec0228f0308b2110c77f8ef901460f8c0918008815b117474d40a991ba265204fc34107ad019603e951a808b019404b804480cb47f4780909b0bfe00d41218847103247c4564913e808b47948f8845523f9010e5f084a88027027c05482a2800f1ae4003801300fa010c0018065030e01143e596c6808f58b42cd40438d72001c0218119008d010e02186b9001e001c00980ad2a3e01f415480c1041902b603e878d0f6e1eb448b80030d060de4612830b05420b4417382e91079010e003830d0027001c00982a8807701f4b6340138026073403e804b000e5b1a009c03b0072004c9308449248a028c025807d029602fa01dc0130d72106c30493df082a42c4930803b1e31004ea8f82ec800f547c1768007007a004c9308451248a001c0738d52800f004c090812b053a02b422f91210cb6010c34b813910ca1ae4a8f864d1a9e033c375800724c504e6056812107da547c1d582808257547c1769260824302b4009825f216902b6009951f015a0bb485840ad8d72547c01c841b00260bb49308f19082a00ee2ff812a802702b401d801300fa048475a80e10c7a0cba090c0ad00761ae409084cd2b4a00e4207800305fa1f0a090c121015a00d40e8829d00261ae4a8f807d0d2e353c01c80e10c120134ad58c89208626f43898fdf0c9a105479190332692196c067902d207a20fc43286e500b2143421540ad824200ec00986b9007a039c03281390072038430490431d6a1c4c22890330a8640f426986c5195a099405682a282932cd440b8b32815b547c03e8d71015a1afc6789381139a080c0f7868702c205fc0d0885c8243004c7e380e107da048407381e88243004c7e380e100fa18f4790403b80261ae403e8121083600e401d90b51f8e18f4785403baa3e04840e881e68027547c009812103a2079c35c8121083601f469e8edc80271ae40098f1d007600f403290b524d208c467a88471056139c09a80b31b0100ee00981492169004e009829d03a200ec0a4c6b9025a061c001816f029200e20b7c6b90006030201dd065046a196c35c803b000656ac207403b825a102c35c8697216e139c01d816f00723b7420783ef0a820c7496e416f89de569201dd0b71d8601f4096840b0d7242bc08a803b03c6105404989e1214d00ee85790b70bf6596c01c40138d7200f4231803900763b0c6b38543215e004c20a90a680771ae4096803b030d042e2a1925a807705bc0d3803d0076048434b84e70216)) (q (ReplayFast.packedGroup 6 0x3bb2090c27d024107060e08ee91de6116422184371de23bacad5854305820ba477a8eef0352074404780ad0f0a37cc75e41c19de6115477641bf85ce1e7a0abc0c902ad06de00a801f04520ada0d9c5bf0ef9067e2bd87f480d30e4c034419b869e0fa20acc33f02b106260a5831880fb001c03e406b8c0e01aa0c2c01f074505fe0a5856682df052c5f1416d80a210b20b5c4bd1e55059e30d804682c30e241b6415d8bae098a0adc4970865055e24681b2823b07f41604119800602d40a58119023a055c20d841082af003c011831d2e220dd20a3c4ed12190476012841082330d4c10e814b008e5aac54183ab017a046414180251301029e17180a6821f254c12d40a7958a029c1e140ff898e13cc18540ed97e6301a05dd2cb03ca06da057c2d101d9027eaee80af1fe5011e02380fe80d31ecc3348250808f02ec087806905a20aa41728069008e000c15482a1028e01a402380030282027c3418a93063a245c08e832082835c849b6411d939a1794001830b049e23ec665410f808e000c034810f05420b440a5830b023a0874b5580bd0506052c001820b0282051e6a5832506f10506341866700461aec1ee80070ffa0f0208ec3410249043e1d082b8813f027c1d08069021d03d61f9925e813f011c03482a902de0ae2023c09f008e0b2403482cd00c21edc01180f51659011e0349565023a0ae4028962d008e0b7208ec11d00d25594132411d878a1ae415c40ff8d7202ee42f82b8813f217c07f8b0d04e20ae40ae8141023a2c1c07f8b0d00a2033c13882190532239c44782b90046051c54e8069043a052c04f8b0312fa14941c28103160a055c9e78567019602ea0a3c141023a2c1c07f8b0d04e201440678069290e080458283311b4e332416f87c506f607ac42b414189860ae207fc27100d24d5c15c8161161203d6247800680d301441c080cf01fe05040d4819100d20edc1388211073e0eb415c8b07023a1f9c0b38b0d02c22c240648de305da066c07a81470662056c37587d10205059e034839f075a047415c8271028203fca43815d8926008c5844069873e03fc0a0815d00d20b241d68b3a82830e7c1d5814081ff0e7c1c980fe82bb01a4166806105922fc40ae83b3290e124c0118b2c82bb01a4166962d00c101a602880cf07020e7c1d58393075a050413280ff023a1f9c3b2815d044201a410987e7110a24841128c0882bb0e7cb1682b880d30144067887900d2555c38b871b05ae58ec13740698eca0eec43c8069055e51da0a0ca9d15460b24133411d96762c4c16481ee81ff2c8458282c904ad014665280511b0a0ae2071c03b055101461ab805081af035c03040db83f2108a028c05101b6009c0fc842681b70144071841c80a3014406d82f7023a0bec00b82a9028203ee602803a81b732940128c6a80a3036c028830881b7036c028c6070df6014407d87ce81b703fc06d8307053a0eac14380170eb2213207fc707075a0c1a06dcca5004a0aa418180ff01b505063ac896281b71d6406d40ff85460a3c13f96ab01fe005c6c28ca50c420a94af489bb031204b41078229071a01841e98d1b1a3a035e13382cf154502c60388673199e1aa204ac061012a099c5568aa5154620d4a0c4095812a2cec0f78b47040a507204ac09504ca2cb459a80c90aee25e204ad41d053e22345a0883b0441011e3238047012a103c027816d09ee188a04ac083083205e495e94af06ca06141de82970645011e0c384190e91008eb168023096e547c02380950d7202c42078003063a0822058c1672876508204ac6871386011c01186b908324dfc5e28003063a1a1c04583632c5a025414380b0812b008c35c841926fe2f14045868706c6315c25380d702ba025415140d788324dfc06b86470c7e002c50b84ab033e06fa023c2db004650ec0a0937e80471a1c011804706c2050620a86b8808f008c0a786230d71008e96087fd0fe2053c0a586870046011c18d97af0325011e0a5859f008e050421884f881fb03f4241845d1e1903f6241845725f1037e07e817f03d2149406f40fd83d208a40f783532cd6024411a931f0a4205aa06fc2352cd607ba057cc61001d029e10b81c2813b007404e4041897e08b4020409d80160a84050835d0e223a0407e400b8756002a02dd7111a9e02ba006c8bd1db9002e1a9800d000603040058371083d002e006800301be105400584c3063a58b42cf400b801a0bf406f800b082a187c14e809d06260eb4001805b1a9902761cf82b8801b002c1b882fd05fe1ae40308f292bae577401a878100ee211c006882b1ad6015eb6d95e28017002c02b82fd013a0dc414280670486211c42c82ff014d02be76587c9218d029eb888e0b01323b2c7f383e5229d0276005805701be0dc417e829d050e0a9c0f1804d124a027405781c1014e3ab43898fcd1fe600d470240a7814e003c35c8061050a062c3e4869f2199070613095d327e61bdc03082d9001d02be02b83710849029e76d83e31dad015e00180c10016000c64182fd00ce090c423885901be0dc414380572e22026476580031906019c121884710b25c4404c80a72299015e0018ff51fce11246a78feb03824e5a005c37105fa0a9c7e0800b000641fc057906f00ae415c4f682e120d1015e8378ebb00ae000c83f89e9080502be160824b001d002e1b88ebb05fa) (q (ReplayFast.packedGroup 6 0x18c9d08099184d0006041808b008e34140898151021a0dfc141939510be009c0388d7b2f32045c011808f0002309c9d0411782da014419c813d18722c6a089cbd1051e0982018c06100a20f5c0fb81f92e9e029c0fd87e900621c1cba981b30f2e1e6c3a287590ab20e041b5862f0c920c440899453268e384459687b10cfe2c1c1ec839b085210bc0a48b2080630bb40fb8b3b07ae07e4ba781fb00c207bc4c189850fd2029c02885b7281e0e045508031068a045ca898b1283f7014403080a704422cd45568b672ea606cc2ac838128361fd444641f9ae9e062a0fbc051021f01843398032800f001c0874095800e025206cc00701b107d600385988373001c0dc40b7800e02da030c00700c1006e003801a83d7001c1e941e9800e0f3a0f2c007067905de00381768333001c0cc41e3800e0e320ecc00706f9075e003837683a3001c49441cf800e1a3a0e6c00706cd070e0038c40837b001c19541b1800e2b7a0d3c00713e9068600383d08317001c1dc416d800e05b20c4c0070aa505f600382b282eb001c14d4155800e0a4a09ec007163904e600393a6826f001c32a4127800e097a091c007170d04760038b9e822b001c11340ff800e073207bc0071755035e00381a6817f001c0d04065800e2dea026c007174900960038abe8033001c5b94011800e2eb2005c033000e0094026800b017e17cc00c80651ed6388c00784450272150c7b184d3002202dc7ae84fd082e3cbc0fd8e9680330094887804d001600640328f2e8033035c01289250032013400580651ec6151c22240d7800e009427d804d0016135405b8139001d002ead5800a817f01340e7800e809b0094acf800f08ba02fc79784450a863d8c08a84d51e8217fcaca4025800e0134012800f08b23b5483c84150bfe387c8aa404d81ae0134005890b221e133427a800f08b245c47f8916b022a567483c40d780ca3d9422c800e80cb1174007400b800e0124007806500160474193406581ae019406b800f00920134019817500160424091830b01ee0fc42c48ee3000e4ae44a084171bfe0ee207bc00706161dfc007804d259e0e5407b88a701fe04a411140f781ee1e1440841238016047605a810881af001c00780490016042400e80b506b50196024800b13e501260038123001e105c06b8b590eb600cc0248065088604748ae8e7922a1035e091800f082e00cc22e844508b23dac7b2854301ad048e3ad811f96b203c2024c00f20f600cc34f8121009241ac83f873b1dce1d6c20b90710c2a18c447c8901023e116483c411f800e41c483f800f024613f405b84d320ee150c08f9073096a11bc61a4123800e41fc7e087a509ce41dc27780b681d33b6c3c18ed481af3d8c7b380111eb901e67668ead1d8a3b6c2208ed2806f001c06b4033806e3b64074914d083601e40198091097500ce01b8ed902fa00ca03cc0e900f24532074c03301d245ec67684d109ba45b48b986d32f62457c21f800e81d3138c6764079a21e00ca01bc07900e200cc01b910f01d205d413e84ba81d33da4074917308b6003a074c0370066443c8bd807922ee1ce427e844501d2150c8b684d304721d4c1184079806e00cc02786090c464f7c20a800f09ee45cc22d81551ed20b0409e81ca80673fd4093812320fa06248bb8ff51db200cc46c8847105620640c5917b12ce01e409b84e122e656ac074418ba0fa048c76c8ff503120f948bb4189800e062c8b981890006320c30481231db21f2486781bd0b31062e7fa8189000645ec0918ed909d607da0c4c18702473fd40918127a29a139468041238836024420b818b1fea45dc83e91570c2a048c89b800f0312049c8b692bd0a1a001c0308279093a2d520c4c6452b56348a093c60b09ea2b8a091c03f063d02660038024806f453483e860501323fd4650889d109241f43028037048502660d8917b0132049c2a6812306060b42093c2e9024d02668a6907d0c0a3da428184610312026444e884925b106c68a6907d2b8622744248dd08313138c268917b140645b20b4c0cf01f2149458d41438e6621fc65141338aea101a011c54f00c5001e01180072a3e58b4196412ba0fa41b43c2907e81db050c44140cd8146064a04bd65f014d018e0e080970002009432891310266011a000c097038244c411b91b5236e1a8435c806104ea018c01c845d1eea0b1c01c91b7211611747ba84d70d42000467385ed05d212ac678876d0972033405b4097838201240e88097025606240b48049083603b449281d68313323420d84590886470cad58d8c81db1174076412b83a207040e1812b0046106cab38d792c5a0cba095c12b031206c40de8372836319141934189882e548c0238d5482570124095816983b2028c0c4412b8886106c09582db00c1025e20d91cf211a025c0b48417237a18541584169a38205a4846808f0836473c2f981b12b8105a6228803d0836318cad58acc812f106c8e785f30092078c8e98925239a07940b480968363106c8e788411012325c20b91bc812f023c84684e1007e106c8e788d915d2211c8bf81b105f2025a0b4c1a9058205a20d8c82b0361079620d81e3221e474a0f1d1cf0be6423437187390eb6078c8e6878309be5cca0f1c5432396134c0fa808f09fa01b40438c5483a307040e1841b0976012449282ed23ad070e04881c18382) (ReplayFast.packedGroup 6 0x40a01dc03b161a2cfc0278b12807709c40308047093a00ec01e803f019e013c589801d153a0bb4a07893107060cc41998b05055a2c0a027c047021d00ee01d93dd162500ee01d8a9d04e20864030849d0172066c582403f9b0a00f401f8a9d0077011c0198061003a00ea01fc03f020609c4030849d008e0a7c2b88b1300ce503a01fc03f074200fc1a88b1304e20864030849d153a02e41358b04807f011c019803d04e2018424e802b007719cc589402b8366087c0df401f803e0aa41c9800717824c1a00fc017029622d2005c099030e005c01f800b0eb2557400f85e508f200ac15082a91a9603b401d402b8016194c1458051000e0eac17b815d022e0d0c17286cb01b1007e32980510c821924015801e80170c0c005402b830e194c3248017005600fc027829d014200ec6028954809f005c15081cb05ee030c14380d101cd00ae180801700560c0c11d82a0805708ac3ac802a807f005c32980510c8219243e287cd0e421c9c3a382bb003e00ae19d83ab152610d200fc2a327221112005c3d50cca0a82003c02b003e106c0038303030d001e00f841b001600ac1d683ab0726194c20a83ed01820a8c13f8315007e06acb2280e106ea050c19781b1037a03e44098525000d00fe15181ab10ae04fc11481c5009e170c636400b8c12017401f81d1008e002a02ec03f00560a7400f86090836062409c81d3066e00b2015c2a9003e106cb2f8108803f0d4c304807300ba007c198841508360fb4317807d007a548c036943b005501b6030806d010e2d1c6f681ee80e7017400f87350ca605b4007405d873e0232015c1f52649007e304811103ea000c20a841b0056030474882a905460e4c00f800b01de03ac74f8ea91d2a3a4c75385fb0c32017422181d51d420aac6b8401f883610540018609022207d401580c101ba0a8c1548393062a09fcb5a96ab17b63a4419880d7003e00cc03b866b0ce201e4864835324f601cc09b907120ae41fc83488150c1e0f7c119949480f301e4065854301d1007e198800301822f6cb5596b505520e4c151827f01ae106c304811103ea1a9c351811301fe007c0f140ff81fe0d4c01b4113882a0c54246823e81ff15fc5fe40d781fe049c06b8c1302290446329803e81bb000c06088d081973a5c2288ece805703040154077839e01da064c2cf00c102c60a6845280ef044c11e406b8682599c1d682a1030a0a3c14881ed287224ec035825d07ea1832035c06b0271016610c8132807b00f459a80b5007a2cd459f8b3b00c204d43f18265154608441a5867303ba113c590828d116e2ccc3b181df02ae0e0459692b9031a0b7c244403d85da00f4551801d167602c402c806104ca127403b40b1807a052c55140778ce6410a02cc03d15460184132934f11c2241446e88af028e0e0424e81350fc601dc1fc8059165a032433e81a50852032c59d8f3d16660674058836902dd032e1328061285e3cf45994059807a01645514077807a2a8c0308265269e23744579467165a016600e812d028e0e0401e8aa3043a4e740308265269e238448285b31676268c58380dd00b202f414180cb073901660ed81c902de0444a7b8cc2807b05ac5908191028e06a40308265269e237c4188381093a086409a87e3069606d40cb8b2d019219f40d29527007a143c214810900b201dc006419780c209944548b07026a1cd4bbc8a1282d7051c1c081ad0541051e0cb806104ca086415081ad164205ac0cb82a1028e06b64b6897104ca01841468b0705da10120cbc393164201841328219028e05ae00e8b3b02931d940ad41479642018413287e928b62a8a09ac0cf06ae00c2063c2d900c1030e17e83288173520c46f89111062237443c85770eca0e1caab80b9252e0b5c09686e3073e0c2a055c2eb04ba34d2054c39114f1029605d80c3018a03940978804811f02cc0634085820a0142041c0230381019e1c081b280933efc7a6973f1f2d00fe028800a800b008c01f973b0066350c0249711000a018e6a7914f22960f8c7f3400580ce3f04694907b20fe41bc9af95af1226051c2e586c311321e0c22a8895119a00140548530807f00fcaeb8148807f00fc0a495dd09ce015a017c1ad0d4200ba01fc1f3004609044208809108a2404423882b1a9e018c0529545011e00fc04192292b2a19b4086926f026a2b3c3518443016e018492a84ef010a0b1c0d740838e7a008a031c0630e764ad4666406380e217440b5402380e2018c0118d4f00e21b24031402380e2018c01184e303f2020c038806307da02ac0cb41f980e2008c0fbc30306dd07663a186ce811f023c39e8712836f0b0c29387cd28a10526048806081f303e41ba414383b20cba040d55701720b5cb62401f84e60d5406f4015802a007c04082b6827b02cc6218a45018603140728804822f002c2304113839e123406b40f9836215f40de406f866201bc0c3814f10ae35dc11481b7052a044c624406f8662217c018964502d100b61988187027e053cb228d7710be10440188af901f20a0c01693c900de082207cc331030e045c096964510be0b441c083ad00c200c439980f90672033c65187dd0eca1bac1088e74822f0e4c168400190be011c68280510116020c0898527074e0a0c0a8837f04fe0a3401b9395021a00043e794fb022e2c6c19689610285045e0388023011e)))) (q (q (ReplayFast.packedGroup 6 0xa9c32581f104d100961a9800104e60a8c0128253051e0faa012c2a304fe0eb41c983ab073e00ac01a96cf108e2064014812d1ae200946328965039a066468e81b880530d4c0134009801200bc014800108220422017c029055100ae003801b80025a1a004c0290002006c017802b05e60bd41ab8341069e18040208411034e00f400481772e2205c2015c02f003600ac0148001030e0bec00580af2d7a069c0c28434805f0d4c00d802b005200041398255005e1b54303810704a100be014830d005200ac000827304a602ba00dc029009e018400d82f306820d3c17a804d02ee00bcad385070261006e027802b005200040c395652cbe0bec01e875b008600ec01b80c90706006c19a404f800209dc72d827c801300a4ad382ef0a0e412c0868b23154e56541c18008807f04a423a95632b4d00ae01f802900020bd417986010056011c026814100b50136b888062805700fc17a860105e600a4000833f069a0134136805b05a20a84321864b0056345c6ab904b02f901360008af0807f00fc0148001034500fe014802705520b44172403b8002047a015c12500d220f2014c2f705e2009e0008186800b03f497c4001800205e409f817303760542000c00106a60d0404c801900c2027c6119575018e003c01382ed083a03d46ac805707c61cdc08580f2800300041ed8b3f00e2020c05a82290356263c0308031007a2be419c8db30e65000603880830132001404580910f722f140c58031003200ac20b860b1216548c3888701005202ac0004029807a033c199811b014e025405880288057024403880830f7200c408d81e7019e02640ec4029814e2a8404a4025854635c4222401d95660184176849b0fe9006ea2281ea80330064023885f0066018401f81d68033217c59f818b00f9004601d8019002200a41c7807e8023004401d801900ce040c00d8b890a4259245c1401b80ca0066008801b004a0e04026824702461fa400c802b0762007200cc04f00360064012404f80360044026824702461fa4012838101a600761cd8ab728b60072026c029071e009600d803b009a0164082804d003600ec02c82a906aa1dfc012855b0076004402781030db632c428f8b82809f0d7c38595ce809b006c008804d009e2e2a026c03b020a006c03c805c803700ec0088b85015200a2008c03b009a02141a9808100ee0eb4af5804d010a020403b805d00da01cc55e83c502ea26744d0824500221fac081801b1b220b2c5b88333106e22344198823093615ec09e818f025e06d200dc04d010a01740368011048a0f140ba8073157a040c10b801b111a126c0cf4081810a013402e806d048a00440398080810b02140338086810b02d404240878206004401d80870a4202d41a9822901224c7c55d8db30419021e59f822900760d4c048931f0a422e82042cb3f009a00441018ac11b662eba02ecba700ba00aa03bc02b1751013602681b300ee009401d865306be0e944e5813b26b20bec1bd4077802201dc02681b300760354ba78ba9010336cc55e4077807601dc06a804d036609240328245049a0e2418b801080ef00ec329814480cb00ec1a487f90ca60d549ac8cba809b00ec32987530606272a00cc3930049004600c8011167e0134027c3ad00da021a00cc03b009e00643bf806500562b5c02640658076013c00c83470efe5e24393804d29c2081c012404f80760c3c048804f007602443bf802b01ee0134b358353020656fc290811c809f194c1af80db1aea09d2012c025003a00a40e68b8b00ca013c56140658022092424e83830c9d0096015801d009e019401280be80cb00a4562801d0eca00ec03b849d00ca2adc1c385772906237446f835f10f220c448880810dc64a5a032c76500c901de0148ac5003a1d9415a815a80cb0e140ad404f8056035401d40299b0a01dc014802b80da0222014c03b003a51ac1d080771752091402681dd157900960128499290d007600e8b7d00da2de4047828100ca00a45bf802b1b662dd2015c01d16fa01b45bc946b007500a600e8b7d167e01b45bc401d805200745bf402980ca02345bc8281093a086439a898d131200ec2b9867306aa00ac4b48183009e00a433c867b156a17d41d585b502061ba470d402b83720e7c042401d8056007455a402b8076128c015408dacda2cfc5bf808d011f02d455a408d96ea01946d98280805706e45ba806505022cfc0158b78811301645d740878366017602e80f7135226b403b815500ce040c00e8ac10ae212743f480b3186e0294047407980b201dc1d08ac3007602a45bf819100ba1f941ac95650702501203bd36b00750176036820280b3016402e8215043609341d0824680bb016405f87a311ce223c03c824d10be0164123807700ba522203cc03b00b202fc3d188df122219cc2b983ab0f56091c46a828100ee08740a5808902fe058c18280bd072d01de1a9803a80b30164039c03b06a6096401d405980b22b04036c5250206019eb35803a80bb00ec2d981c302a606aa02cc4990166209402c805d059e00ec42f8b7506a60e4c168854b05520a9c1f5405d80ca00ec1c9854b05520a9c0ac885f06a607a202cc499053e013c42f8122809f12643ef80592a2e039406280b30aee02ec10c829911be22ac339802908d6100c04d889c807f126c03e402b893a06cc01583811afe) (q (ReplayFast.packedGroup 5 0x4ea1d82291c560ea2007c85f001e004c3ad801b03ee09f4018401b801e272c018801386ae003e00796290031003e0098023001e0cc4b14803d02da0f1c02b83030035004e011800f0662012c09f80390e8603c42d5801302a1008e011800f066258a401e80c9078e0f2419c839902ca017c03182d3272a095c0a482208047003cb1483e70071003e0118353001e010c030400f806600e4007869f00c1008e011805d0241004601f801080330aac00c4063829a004202fc06b00210006000812a801b0004006405d8002065202dc001038d0086010801080b30aac0dc405780020b5202ac2ab0331014e15581cc809f0aac0e1404d9bd20042025c86900210126a7d8010808f0aac0b34045855605f2021c0012bad0106162801080770afc0084039800241ea01bc00120dd00d60008fc0805f0004834402b800241b2014c0011d75009e000906a803f000483f401d800241da00dc3e7008900265f5830a800b000402f87131fb24292000c01b0002061cb2f801701c6001400d80190002597c6bb801d053a0a9c004401d800a006c000801d0546061c09f801710be5914003800b003e006431082bd09b6078469981690201007600e84e90036009a004c005001206da00ec01b000a0024183801d075a0e7c03084bb0ce60b4a00ec01b0eb600ea00dc0050036011cb5e81ff066200041a781eb003a0bfc69182a1013a09fc2088024803b001401e80c905da01440048ba3061600dc1d680df0426075c0b0401b800a0d3c01e8357068200cc2ff80610662002400081ff003a0aa4150830b013a09fc0eb883729422224442801110d65af42088aa1003602b200ec005069e00f4019806106620e041d683ab0796075c44686730039009601e81e3006e304c0f5401b8f920ed400280cf1baa37940298055042e552403d8b1503222a7a002c353000209cc002800900360d4c000827d000e001401283ab00520d0c0af402986a606aa00dc03906090016000801b000e00940024015827e071411480151c2900961a98001005200941398303002e03ec01a4025808200ac012802906a6002400083070c02006c017804b02960a740c980cd054e0eb401980130c96010c6a78181099a167c11481f104f631b2021c46501c101060158001083d00d6014802f06060aa2017c025005600d430080490486211c40c8c3b006500961a98029004a00bc00082730073012c07d402f8552009601580352d9e210c430884710b220fc429802906060eac012804b053a00bc1558193019a024cad980390892570c88f4039a20e00e407784b0805f0d4c000802504e609f4310829d0052012c1d58009019a) (ReplayFast.packedGroup 3 0xdc00f873d2b86138c44c89012b0e0bdc0174003830e00061a7800f013200040bd82fd0003003c08c8353001e000c00380050e6a01440048035006e007c00089128013003c001800705e200dc011801e800b003c001800700b6062401e83310682001418582a1055209fc00480b7034200d40198037005200ac00f896b00ea0074a5080108013142428380091a4a05dc34a4005801e000c003805b0c020bc400280130342008c01b4013801e000c003803d075a07941c983812876069c198862f0026029c1e6888b120a006c03080190082012401d8677065a09fc01286b0804700d4170802e8037003c003834110a9))) (q (ReplayFast.packedGroup 2 0x540274007801e00040018007002e00841bf80a30019004e000800f0016001400183ad05ee18840048011027e59141c983ab002e04b415183af04fe013400a804500aa016402980970a5d0046b22803d09b601bc06492d3045d00260008003001e001c33a400580060c0c001800f0002001c30080270052) (q (ReplayFast.packedGroup 1 0x3c04c80010006061c0a781a301c5000e001800105ee00240028273275600b2002c00f0c42000c17b8005002e00040059645001200440098007008e) (ReplayFast.packedGroup 0 0x10be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33659 : (runProg 6 (evenMask 217) (s33659,get4 s33659 0) p33659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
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
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3300 127),(R Z7111 u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),Z4692,(R Z7734 u104 104),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),Z5743,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2549 49),(R Z6563 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3602,(R Z7219 u82 82),(R u76 Z175 76)⟩,⟨Z1037,Z4888,Z1037,Z1037⟩,⟨(R Z2024 u104 104),Z5954,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),(R Z6702 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3823,Z7394,(R Z400 u88 88)⟩,⟨(R u90 Z1330 90),Z5192,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2182,Z6132,Z2182,Z2182⟩,⟨(R u90 Z3001 90),Z6836,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4248 u20 20),Z7577,(R u76 Z612 76)⟩,⟨Z1500,Z5457,Z1500,Z1500⟩,⟨Z2375,Z6314,Z2375,Z2375⟩,⟨Z3182,Z6979,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3395,Z7131,(R u65 Z25 65)⟩,⟨(R u79 Z787 79),Z4762,Z7758,(R u79 Z787 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5825,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2624 113),Z6591,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R Z7254 u82 82),(R u65 Z226 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5061 u20 20),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨Z2872,Z6723,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R Z7470 u104 104),(R u65 Z446 65)⟩,⟨Z1369,(R Z5247 u20 20),Z1369,Z1369⟩,⟨(R u44 Z2245 44),Z6167,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3045 127),Z6873,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4355,(R Z7632 u118 118),(R u79 Z657 79)⟩,⟨(R u90 Z1538 90),Z5498,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2401,(R Z6387 u88 88),Z2401,Z2401⟩,⟨(R Z3225 u118 118),Z7010,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R Z7155 u104 104),(R u1 Z44 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4801,(R Z7796 u118 118),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1926 38),Z5841,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u100 Z2681 100),(R Z6623 u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z300,Z3699,(R (R Z7290 u82 82) u118 118),Z300⟩,⟨(R Z1177 u88 88),Z5100,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,Z6050,Z2125,Z2125⟩,⟨Z2912,(R Z6754 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z489 76),Z4002,(R (R Z7520 u88 88) u118 118),(R u76 Z489 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5288 u20 20),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2326,(R (R Z6206 u82 82) u104 104),Z2326,Z2326⟩,⟨(R u44 Z3090 44),(R (R Z6903 u82 82) u88 88),(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨Z706,Z4492,(R Z7660 u104 104),Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5638,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u104 104),Z6453,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3251 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,(R (R Z7188 u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z964,Z4853,(R (R Z7828 u104 104) u118 118),Z964⟩,⟨(R u38 Z1942 38),Z5858,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2739 113),Z6658,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z353,Z3761,Z7359,Z353⟩,⟨(R u90 Z1264 90),Z5170,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2149 44),Z6092,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2961,Z6812,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4158,(R (R Z7546 u88 88) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z5306 u20 20),Z1447,Z1447⟩,⟨Z2352,Z6254,Z2352,Z2352⟩,⟨Z3124,(R (R Z6952 u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),Z4638,Z7691,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6535,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R Z7080 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3320,(R Z7116 u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z754 79),Z4704,Z7744,(R u79 Z754 79)⟩,⟨(R u100 Z1797 100),Z5749,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2570 113),Z6568,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3616,(R Z7226 u82 82),(R u76 Z181 76)⟩,⟨(R Z1048 u22 22),Z4892,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,(R Z5963 u82 82),Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z6707,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3831,(R (R Z7404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5214 u20 20),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2188 u108 108),Z6140,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3006 90),(R Z6841 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4321,(R Z7595 u118 118),(R (R u76 Z616 76) u108 108)⟩,⟨Z1516,Z5462,Z1516,Z1516⟩,⟨Z2381,(R Z6354 u88 88),Z2381,Z2381⟩,⟨Z3197,(R Z6985 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7136,(R u65 Z30 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4769 u20 20),Z7767,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1871,Z5829,Z1871,Z1871⟩,⟨(R u113 Z2635 113),Z6599,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3671,(R (R Z7265 u82 82) u104 104),(R u65 Z237 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5067 u20 20),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2105,Z6018,Z2105,Z2105⟩,⟨Z2880,Z6730,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R (R Z7494 u88 88) u104 104),(R u65 Z452 65)⟩,⟨Z1389,(R Z5256 u20 20),Z1389,Z1389⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R (R Z6177 u82 82) u88 88),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3056 127),(R Z6881 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,Z4361,Z7642,Z671⟩,⟨Z1542,Z5505,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6398 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u118 118),Z7015,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R Z7161 u118 118),(R u65 Z65 65)⟩,⟨Z917,Z4809,(R (R Z7801 u104 104) u118 118),Z917⟩,⟨(R u38 Z1930 38),Z5846,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u100 Z2687 100),(R Z6631 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3725,(R Z7311 u88 88),(R u15 Z309 15)⟩,⟨Z1190,Z5131,Z1190,Z1190⟩,⟨Z2134,Z6063,Z2134,Z2134⟩,⟨(R u49 Z2927 49),(R Z6794 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z496 76),Z4024,(R Z7527 u88 88),(R u76 Z496 76)⟩,⟨Z1429,(R Z5292 u20 20),Z1429,Z1429⟩,⟨Z2330,(R Z6211 u82 82),Z2330,Z2330⟩,⟨Z3101,(R (R Z6910 u82 82) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z713,Z4528,Z7666,Z713⟩,⟨Z1623,Z5659,Z1623,Z1623⟩,⟨(R u49 Z2514 49),(R Z6466 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z7050 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R (R Z7202 u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z969,Z4858,(R (R Z7832 u104 104) u118 118),Z969⟩,⟨(R u38 Z1948 38),Z5862,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2750 u118 118),(R Z6666 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z366,Z3765,(R Z7363 u104 104),Z366⟩,⟨(R u90 Z1271 90),Z5174,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2153,Z6098,Z2153,Z2153⟩,⟨Z2971,Z6819,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z550 79),Z4176,(R (R Z7551 u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1464,(R Z5310 u20 20),Z1464,Z1464⟩,⟨(R u38 Z2357 38),(R Z6266 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3140 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4656,(R Z7698 u104 104),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5727,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6540,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R Z7086 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R Z7121 u104 104),(R u1 Z15 1)⟩,⟨(R u15 Z760 15),Z4716,(R Z7748 u104 104),(R u15 Z760 15)⟩,⟨Z1808,Z5817,Z1808,Z1808⟩,⟨(R u49 Z2595 49),(R Z6574 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3620,(R (R Z7236 u82 82) u118 118),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u86 Z1053 86),Z4898,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2038,Z5978,Z2038,Z2038⟩,⟨(R u127 Z2850 127),Z6713,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3847,(R Z7446 u104 104),(R u1 Z411 1)⟩,⟨Z1343,(R Z5220 u20 20),Z1343,Z1343⟩,⟨Z2229,Z6146,Z2229,Z2229⟩,⟨(R u90 Z3010 90),(R Z6849 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4328,(R Z7605 u104 104),(R u15 Z621 15)⟩,⟨(R u86 Z1528 86),Z5486,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2390,(R Z6366 u88 88),Z2390,Z2390⟩,⟨Z3201,(R Z6994 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z7144,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4776 u20 20),(R Z7778 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z5833,Z1912,Z1912⟩,⟨(R Z2668 u36 36),(R Z6604 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z249,Z3682,(R (R Z7274 u82 82) u104 104),Z249⟩,⟨Z1141,(R Z5071 u20 20),Z1141,Z1141⟩,⟨Z2110,Z6027,Z2110,Z2110⟩,⟨Z2884,Z6737,Z2884,Z2884⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3885,(R Z7502 u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨Z1394,(R Z5262 u20 20),Z1394,Z1394⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R Z6194 u82 82),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u127 Z3063 127),Z6889,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4366,Z7646,Z690⟩,⟨(R u86 Z1546 86),Z5591,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6412,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z88,Z3503,(R Z7170 u118 118),Z88⟩,⟨Z948,Z4831,(R Z7813 u118 118),Z948⟩,⟨(R u38 Z1934 38),Z5850,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u100 Z2692 100),(R Z6640 u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u79 Z334 79),Z3732,Z7322,(R u79 Z334 79)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5144,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u44 Z2138 44),Z6070,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2943 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4038,(R Z7531 u88 88),(R u76 Z500 76)⟩,⟨(R u90 Z1433 90),(R Z5297 u20 20),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2343,(R Z6223 u82 82),Z2343,Z2343⟩,⟨Z3112,(R Z6925 u104 104),Z3112,Z3112⟩⟩,⟨⟨Z717,Z4540,(R (R Z7671 u104 104) u118 118),Z717⟩,⟨Z1631,Z5684,Z1631,Z1631⟩,⟨(R u49 Z2524 49),Z6483,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z7060,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z141,Z3581,(R (R Z7206 u82 82) u88 88),Z141⟩,⟨Z1016,Z4879,(R Z7842 u118 118),Z1016⟩,⟨Z1989,Z5869,Z1989,Z1989⟩,⟨Z2764,Z6672,Z2764,Z2764⟩⟩,⟨⟨Z373,Z3774,(R Z7377 u104 104),Z373⟩,⟨(R u90 Z1315 90),Z5178,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2168,Z6110,Z2168,Z2168⟩,⟨(R Z2988 u26 26),Z6825,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4211 u20 20),(R Z7561 u88 88),(R u79 Z557 79)⟩,⟨Z1473,Z5439,Z1473,Z1473⟩,⟨Z2361,Z6282,Z2361,Z2361⟩,⟨(R u127 Z3154 127),Z6968,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4668,(R Z7715 u104 104),(R u79 Z742 79)⟩,⟨(R u100 Z1752 100),Z5732,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2541,(R Z6544 u104 104),Z2541,Z2541⟩,⟨(R u127 Z3292 127),(R Z7091 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R Z7126 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R Z4751 u20 20),(R Z7753 u104 104),(R u15 Z767 15)⟩,⟨(R u100 Z1854 100),Z5821,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2610 49),Z6579,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3637,(R Z7244 u82 82),(R u1 Z211 1)⟩,⟨Z1064,Z4902,Z1064,Z1064⟩,⟨(R u38 Z2045 38),Z5998,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2860,Z6719,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R Z7454 u104 104),(R u65 Z434 65)⟩,⟨Z1356,(R Z5240 u20 20),Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z6159,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3024 63),(R Z6865 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R Z7615 u104 104),(R u79 Z646 79)⟩,⟨(R u86 Z1534 86),Z5491,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2397,(R (R Z6373 u88 88) u104 104),Z2397,Z2397⟩,⟨Z3215,Z7000,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R Z7150 u118 118),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4780 u20 20),Z7783,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),Z5837,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6618,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u86 Z285 86),Z3690,(R (R Z7281 u82 82) u118 118),(R u86 Z285 86)⟩,⟨Z1154,Z5095,Z1154,Z1154⟩,⟨Z2116,(R Z6035 u82 82),Z2116,Z2116⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6747,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z484 u26 26),(R Z3984 u20 20),(R Z7511 u88 88),(R Z484 u26 26)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5266 u20 20),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2304,(R Z6199 u82 82),Z2304,Z2304⟩,⟨(R u44 Z3085 44),(R Z6894 u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z695,Z4458,Z7651,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5631,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2496,Z6435,Z2496,Z2496⟩,⟨(R u63 Z3247 63),(R Z7032 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R Z7178 u82 82),(R u1 Z92 1)⟩,⟨Z952,Z4845,(R Z7819 u104 104),Z952⟩,⟨(R u38 Z1938 38),Z5854,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2706 49),(R (R Z6647 u104 104) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3739,Z7354,(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),Z5166,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2145,Z6087,Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4048,(R (R Z7539 u88 88) u104 104),(R u90 Z505 90)⟩,⟨(R u76 Z1437 76),(R Z5301 u20 20),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2348,(R Z6230 u82 82),Z2348,Z2348⟩,⟨(R Z3120 u108 108),(R Z6947 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z721,Z4624,(R Z7685 u118 118),Z721⟩,⟨(R Z1656 u88 88),Z5693,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),Z6495,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,Z7067,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3589,(R (R Z7211 u82 82) u88 88),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1020 u82 82),Z4883,(R Z7852 u118 118),(R Z1020 u82 82)⟩,⟨Z2002,(R Z5899 u88 88),Z2002,Z2002⟩,⟨(R u63 Z2808 63),(R Z6695 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z377,Z3797,(R Z7382 u104 104),Z377⟩,⟨(R u90 Z1321 90),Z5186,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2172,Z6126,Z2172,Z2172⟩,⟨Z2992,Z6831,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z602 76),(R Z4238 u20 20),(R Z7565 u88 88),(R u76 Z602 76)⟩,⟨Z1495,Z5450,Z1495,Z1495⟩,⟨(R u38 Z2365 38),(R Z6294 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3165 127),Z6974,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4680,Z7722,(R u79 Z746 79)⟩,⟨Z1765,Z5737,Z1765,Z1765⟩,⟨(R u49 Z2545 49),Z6555,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3296 127),(R Z7100 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3316,Z7112,(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4694,(R Z7739 u118 118),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),Z5745,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2550 49),(R Z6564 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3613,(R (R Z7220 u82 82) u104 104),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1044 u22 22),Z4889,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2025 u104 104),Z5955,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6703 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3826,(R Z7395 u118 118),(R Z401 u104 104)⟩,⟨(R u90 Z1333 90),(R Z5209 u20 20),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2183 u108 108),Z6134,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3002,(R Z6837 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4249 u20 20),(R Z7581 u104 104),(R (R u76 Z613 76) u108 108)⟩,⟨Z1503,Z5458,Z1503,Z1503⟩,⟨Z2377,Z6318,Z2377,Z2377⟩,⟨Z3194,(R Z6980 u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3397,Z7133,(R u65 Z26 65)⟩,⟨(R u79 Z788 79),Z4764,(R Z7764 u118 118),(R u79 Z788 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5826,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2632 113),(R Z6594 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,(R (R Z7255 u82 82) u118 118),(R u65 Z227 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5062 u20 20),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2084,Z6007,Z2084,Z2084⟩,⟨Z2875,(R Z6724 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R Z7471 u104 104),(R u65 Z447 65)⟩,⟨Z1375,(R Z5251 u20 20),Z1375,Z1375⟩,⟨(R u44 Z2248 44),Z6168,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3049 127),Z6878,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4356,Z7633,(R u79 Z658 79)⟩,⟨(R u90 Z1539 90),Z5499,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6390 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3226,Z7012,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R (R Z7156 u104 104) u118 118),(R u1 Z45 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4802,(R Z7797 u104 104),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1927 38),Z5842,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u100 Z2683 100),(R Z6624 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3703,(R Z7291 u82 82),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),Z5101,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,Z6054,Z2130,Z2130⟩,⟨(R u49 Z2914 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u90 Z491 90),Z4006,(R Z7521 u88 88),(R u90 Z491 90)⟩,⟨(R u90 Z1424 90),(R Z5289 u20 20),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2327,(R (R Z6207 u82 82) u104 104),Z2327,Z2327⟩,⟨(R u44 Z3091 44),(R Z6905 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z707,Z4498,Z7663,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5639,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6454,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3252 127),(R Z7042 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R Z7192 u82 82),(R u65 Z117 65)⟩,⟨Z965,Z4855,(R Z7829 u104 104),Z965⟩,⟨(R u38 Z1943 38),Z5859,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2743 113),Z6659,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z359,Z3762,(R Z7360 u118 118),Z359⟩,⟨(R u90 Z1265 90),Z5171,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2150 44),(R Z6094 u118 118),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2965,Z6814,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4160,(R (R Z7548 u88 88) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,(R Z5307 u20 20),Z1452,Z1452⟩,⟨Z2354,Z6256,Z2354,Z2354⟩,⟨(R u63 Z3127 63),(R Z6953 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4646,Z7693,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5707,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6536,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R Z7083 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,Z7118,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4710,Z7745,(R u79 Z755 79)⟩,⟨(R u100 Z1798 100),Z5750,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2575 113),Z6570,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3617,(R Z7228 u82 82),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1049,Z4893,Z1049,Z1049⟩,⟨(R u38 Z2032 38),Z5966,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2846 127),(R Z6710 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3832,Z7424,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5215 u20 20),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2189,(R Z6142 u104 104),Z2189,Z2189⟩,⟨(R u90 Z3007 90),Z6842,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4322,Z7596,(R (R u76 Z617 76) u108 108)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5463,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2384,(R Z6358 u88 88),Z2384,Z2384⟩,⟨Z3198,Z6986,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,Z7137,(R u65 Z31 65)⟩,⟨(R u79 Z792 79),(R Z4771 u20 20),(R Z7768 u118 118),(R u79 Z792 79)⟩,⟨(R u38 Z1873 38),Z5830,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2636 113),Z6600,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3672,(R Z7269 u82 82),(R u65 Z238 65)⟩,⟨Z1129,(R Z5068 u20 20),Z1129,Z1129⟩,⟨Z2107,(R Z6022 u118 118),Z2107,Z2107⟩,⟨Z2881,(R Z6731 u82 82),Z2881,Z2881⟩⟩,⟨⟨Z455,Z3880,(R Z7497 u88 88),Z455⟩,⟨Z1390,(R Z5257 u20 20),Z1390,Z1390⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z6178 u82 82) u88 88),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u127 Z3057 127),(R Z6883 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z683,Z4362,Z7643,Z683⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5506,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6399 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7016 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z7162,(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z4810,Z7805,(R Z938 u20 20)⟩,⟨(R u38 Z1931 38),Z5847,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u100 Z2689 100),(R Z6632 u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3726,(R (R Z7313 u88 88) u104 104),(R u15 Z320 15)⟩,⟨Z1191,Z5134,Z1191,Z1191⟩,⟨Z2135,Z6064,Z2135,Z2135⟩,⟨(R u49 Z2930 49),(R Z6796 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4028,(R Z7528 u88 88),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u76 Z1430 76),(R Z5294 u20 20),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2338,(R Z6218 u82 82),Z2338,Z2338⟩,⟨Z3106,(R Z6914 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z714,Z4532,(R Z7667 u104 104),Z714⟩,⟨Z1628,Z5660,Z1628,Z1628⟩,⟨(R u49 Z2515 49),(R Z6467 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R Z7052 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R (R Z7203 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z1004,Z4876,Z7839,Z1004⟩,⟨(R u38 Z1950 38),Z5863,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2755,(R Z6667 u118 118),Z2755,Z2755⟩⟩,⟨⟨Z369,Z3767,(R Z7368 u118 118),Z369⟩,⟨Z1277,Z5175,Z1277,Z1277⟩,⟨Z2155,Z6099,Z2155,Z2155⟩,⟨Z2977,Z6821,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),(R Z4194 u20 20),(R Z7553 u88 88),(R u79 Z551 79)⟩,⟨Z1465,(R Z5311 u20 20),Z1465,Z1465⟩,⟨Z2358,(R Z6268 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R Z6958 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4658,Z7706,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5728,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6541 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R Z7087 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,Z7122,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4720,(R Z7750 u104 104),(R u15 Z761 15)⟩,⟨Z1817,Z5818,Z1817,Z1817⟩,⟨(R u49 Z2596 49),(R Z6575 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z194,Z3632,(R Z7237 u82 82),Z194⟩,⟨(R u86 Z1057 86),Z4899,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2039,Z5990,Z2039,Z2039⟩,⟨(R u127 Z2852 127),(R Z6714 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,Z7450,(R u1 Z414 1)⟩,⟨Z1344,(R Z5221 u20 20),Z1344,Z1344⟩,⟨Z2230,Z6147,Z2230,Z2230⟩,⟨(R u90 Z3011 90),(R Z6856 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4338,Z7611,(R u15 Z622 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5487,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2393,(R Z6370 u88 88),Z2393,Z2393⟩,⟨Z3203,Z6997,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z7145 u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4777 u20 20),(R Z7779 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1917,Z5834,Z1917,Z1917⟩,⟨(R Z2669 u20 20),Z6606,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u38 Z262 38),Z3684,(R (R Z7275 u82 82) u104 104),(R u38 Z262 38)⟩,⟨Z1142,(R Z5072 u20 20),Z1142,Z1142⟩,⟨Z2112,Z6030,Z2112,Z2112⟩,⟨Z2885,Z6738,Z2885,Z2885⟩⟩,⟨⟨(R Z481 u12 12),Z3886,(R (R Z7505 u88 88) u104 104),(R Z481 u12 12)⟩,⟨Z1401,(R Z5263 u20 20),Z1401,Z1401⟩,⟨Z2295,(R Z6195 u82 82),Z2295,Z2295⟩,⟨Z3068,Z6890,Z3068,Z3068⟩⟩,⟨⟨Z692,Z4428,Z7648,Z692⟩,⟨Z1553,Z5595,Z1553,Z1553⟩,⟨Z2454,Z6414,Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R Z7021 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z7171,(R u1 Z89 1)⟩,⟨Z949,Z4838,(R Z7815 u118 118),Z949⟩,⟨(R u38 Z1935 38),Z5851,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u100 Z2693 100),(R Z6642 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3733,Z7331,(R u79 Z335 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5145,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u44 Z2139 44),(R Z6074 u104 104),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2946 113),(R Z6800 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4040,(R (R Z7532 u88 88) u104 104),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5298 u20 20),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2344,(R (R Z6226 u82 82) u118 118),Z2344,Z2344⟩,⟨Z3115,(R Z6930 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z718,Z4544,(R Z7672 u104 104),Z718⟩,⟨(R Z1653 u88 88),Z5686,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2525 113),(R Z6486 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R Z7061 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3582,(R (R Z7207 u82 82) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4880,(R Z7849 u118 118),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1998,Z5870,Z1998,Z1998⟩,⟨(R u38 Z2767 38),Z6690,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z374,Z3793,(R Z7379 u104 104),Z374⟩,⟨(R u90 Z1317 90),Z5179,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2169,(R Z6114 u88 88),Z2169,Z2169⟩,⟨(R Z2989 u26 26),(R Z6827 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4212 u20 20),(R (R Z7562 u88 88) u118 118),(R u76 Z593 76)⟩,⟨Z1478,Z5440,Z1478,Z1478⟩,⟨(R u38 Z2362 38),Z6283,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3162 127),Z6970,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4672,(R (R Z7716 u104 104) u118 118),(R u79 Z743 79)⟩,⟨(R u100 Z1753 100),Z5734,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2542 49),Z6546,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),(R Z7092 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7128,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),Z4753,Z7755,(R u15 Z768 15)⟩,⟨(R u100 Z1860 100),Z5822,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2621 113),Z6586,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3639,(R Z7245 u82 82),(R u1 Z213 1)⟩,⟨Z1075,Z4903,Z1075,Z1075⟩,⟨(R u38 Z2046 38),Z5999,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2863,Z6720,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R Z7461 u104 104),(R u65 Z437 65)⟩,⟨Z1364,(R Z5243 u20 20),Z1364,Z1364⟩,⟨(R Z2240 u108 108),(R Z6162 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6866 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4350,(R Z7617 u104 104),(R u79 Z647 79)⟩,⟨(R u86 Z1535 86),Z5492,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2398 u102 102),(R (R Z6374 u88 88) u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3219,(R Z7002 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,Z7151,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4781 u20 20),(R Z7792 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),Z5838,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6619,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u86 Z287 86),Z3691,(R Z7282 u82 82),(R u86 Z287 86)⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨Z2119,Z6038,Z2119,Z2119⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z6750 u82 82) u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3990,(R (R Z7515 u88 88) u104 104),(R (R Z485 u12 12) u26 26)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R Z5267 u20 20),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨Z2317,(R Z6202 u82 82),Z2317,Z2317⟩,⟨Z3086,Z6898,Z3086,Z3086⟩⟩,⟨⟨Z696,Z4472,Z7652,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5634,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6438,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3248 127),(R Z7034 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3536,(R (R Z7181 u82 82) u104 104),(R u1 Z102 1)⟩,⟨Z960,Z4846,(R Z7820 u104 104),Z960⟩,⟨(R u38 Z1939 38),Z5855,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2707 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3756,(R Z7355 u104 104),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z5167,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2146,Z6088,Z2146,Z2146⟩,⟨(R u113 Z2955 113),(R Z6805 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z4124 u20 20),(R Z7542 u88 88),Z512⟩,⟨Z1438,(R Z5303 u20 20),Z1438,Z1438⟩,⟨Z2349,(R Z6231 u82 82),Z2349,Z2349⟩,⟨(R Z3121 u108 108),(R Z6949 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z722,Z4630,(R Z7687 u118 118),Z722⟩,⟨(R Z1657 u88 88),Z5694,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2529 113),Z6519,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z7071,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3591,(R (R Z7212 u82 82) u88 88),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R Z1021 u88 88),Z4885,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2015,Z5915,Z2015,Z2015⟩,⟨(R u63 Z2811 63),(R Z6696 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z378,Z3799,(R Z7386 u118 118),Z378⟩,⟨(R u90 Z1324 90),Z5187,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2179,Z6127,Z2179,Z2179⟩,⟨(R u90 Z2995 90),(R Z6832 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4240 u20 20),(R (R Z7566 u88 88) u118 118),(R u76 Z603 76)⟩,⟨Z1496,Z5451,Z1496,Z1496⟩,⟨(R u38 Z2366 38),Z6298,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3166 127),(R Z6975 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4682,(R Z7728 u118 118),(R u79 Z747 79)⟩,⟨Z1782,Z5738,Z1782,Z1782⟩,⟨(R u49 Z2546 49),Z6558,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),Z7106,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7114,(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z4696,Z7740,(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),Z5747,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2551 49),Z6566,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3614,(R Z7223 u82 82),(R u100 Z177 100)⟩,⟨(R Z1045 u22 22),Z4890,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2027 u104 104),Z5959,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6704 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3829,(R Z7397 u118 118),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5210 u20 20),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2184 u108 108),Z6138,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3003,Z6838,Z3003,Z3003⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4251 u20 20),(R Z7590 u104 104),(R (R u76 Z614 76) u108 108)⟩,⟨Z1504,Z5460,Z1504,Z1504⟩,⟨Z2378,Z6346,Z2378,Z2378⟩,⟨Z3195,Z6981,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,Z7134,(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4765,Z7765,(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5827,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u113 Z2633 113),(R Z6595 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R Z7256 u82 82),(R u65 Z232 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5065 u20 20),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2086,Z6014,Z2086,Z2086⟩,⟨Z2878,Z6728,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R (R Z7472 u104 104) u118 118),(R u65 Z449 65)⟩,⟨Z1376,(R Z5253 u20 20),Z1376,Z1376⟩,⟨(R u44 Z2254 44),(R Z6170 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3050 127),(R Z6879 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4358,(R Z7636 u104 104),(R u79 Z659 79)⟩,⟨(R u86 Z1540 86),Z5503,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6395 u88 88) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3227 u118 118),Z7013,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z7157 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4806,(R Z7799 u104 104),(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z1928 38),Z5843,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2684,Z6627,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z305 15),Z3704,(R (R Z7292 u82 82) u118 118),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),Z5120,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,Z6059,Z2131,Z2131⟩,⟨(R u49 Z2920 49),(R Z6765 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z492,Z4008,(R Z7523 u88 88),Z492⟩,⟨(R u76 Z1426 76),(R Z5290 u20 20),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2328,(R (R Z6208 u82 82) u104 104),Z2328,Z2328⟩,⟨Z3093,(R Z6907 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z708,Z4502,Z7664,Z708⟩,⟨Z1606,Z5651,Z1606,Z1606⟩,⟨(R u49 Z2509 49),Z6455,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R Z7043 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,(R (R Z7195 u82 82) u104 104),(R u65 Z118 65)⟩,⟨Z966,Z4856,(R (R Z7830 u104 104) u118 118),Z966⟩,⟨(R u38 Z1944 38),Z5860,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2744 113),Z6662,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z360,Z3763,Z7361,Z360⟩,⟨(R u90 Z1267 90),Z5172,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2151 44),(R Z6095 u118 118),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2966,Z6817,Z2966,Z2966⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4164,(R (R Z7549 u88 88) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1453,(R Z5308 u20 20),Z1453,Z1453⟩,⟨Z2355,Z6262,Z2355,Z2355⟩,⟨(R u63 Z3128 63),(R Z6955 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4648,Z7694,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5725,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6538,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z7084 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,Z7119,(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4712,(R Z7746 u118 118),(R u79 Z757 79)⟩,⟨(R u100 Z1799 100),Z5751,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6571,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3618,(R (R Z7231 u82 82) u104 104),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u86 Z1051 86),Z4894,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z2033 38),Z5970,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2847 127),(R Z6711 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z3842,(R Z7437 u104 104),Z406⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5218 u20 20),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 Z2191 44),(R Z6143 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3008,(R Z6846 u118 118),Z3008,Z3008⟩⟩,⟨⟨Z618,Z4323,(R Z7598 u104 104),Z618⟩,⟨(R (R Z1525 u22 22) u26 26),Z5481,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2386,(R Z6362 u88 88),Z2386,Z2386⟩,⟨Z3199,Z6989,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,(R Z7138 u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),(R Z4772 u20 20),(R Z7769 u104 104),(R u79 Z793 79)⟩,⟨(R u38 Z1874 38),Z5831,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2645,(R Z6602 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R (R Z7270 u82 82) u118 118),(R u65 Z239 65)⟩,⟨Z1130,(R Z5069 u20 20),Z1130,Z1130⟩,⟨Z2108,(R Z6023 u118 118),Z2108,Z2108⟩,⟨Z2882,(R Z6734 u88 88),Z2882,Z2882⟩⟩,⟨⟨Z459,Z3881,(R Z7500 u88 88),Z459⟩,⟨Z1392,(R Z5260 u20 20),Z1392,Z1392⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z6182 u82 82),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u127 Z3061 127),(R Z6884 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4363,Z7644,Z688⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5507,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6410,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7018 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R Z7168 u118 118),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z4811,(R Z7806 u118 118),(R Z940 u20 20)⟩,⟨(R u38 Z1932 38),Z5848,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u100 Z2690 100),(R Z6638 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3729,(R Z7317 u88 88),(R u79 Z328 79)⟩,⟨Z1192,Z5136,Z1192,Z1192⟩,⟨Z2136,Z6066,Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R Z6797 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z498 76),Z4034,(R (R Z7529 u88 88) u118 118),(R u76 Z498 76)⟩,⟨(R u90 Z1431 90),(R Z5295 u20 20),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2339,(R Z6219 u82 82),Z2339,Z2339⟩,⟨Z3108,(R (R Z6915 u82 82) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z715,Z4536,(R Z7669 u104 104),Z715⟩,⟨Z1629,Z5661,Z1629,Z1629⟩,⟨(R u49 Z2518 49),Z6478,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z7054 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,(R (R Z7204 u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z1005,Z4877,(R Z7840 u118 118),Z1005⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R u38 Z2756 38),Z6670,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z370,Z3769,(R Z7370 u104 104),Z370⟩,⟨Z1280,Z5176,Z1280,Z1280⟩,⟨Z2156,(R Z6102 u82 82),Z2156,Z2156⟩,⟨Z2986,(R Z6822 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),(R Z4209 u20 20),(R (R Z7555 u88 88) u118 118),(R u79 Z555 79)⟩,⟨Z1470,(R Z5312 u20 20),Z1470,Z1470⟩,⟨(R u38 Z2359 38),Z6270,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3152 127),Z6961,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4660,Z7708,(R u15 Z739 15)⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R Z6542 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,Z7124,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4724,(R Z7751 u104 104),(R u15 Z762 15)⟩,⟨(R u100 Z1847 100),Z5819,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2597 49),(R Z6576 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R Z7238 u82 82),(R u1 Z200 1)⟩,⟨(R u86 Z1058 86),Z4900,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2040,Z5991,Z2040,Z2040⟩,⟨Z2855,Z6715,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z3849,(R Z7451 u118 118),(R u1 Z415 1)⟩,⟨Z1345,(R Z5235 u20 20),Z1345,Z1345⟩,⟨(R Z2236 u108 108),Z6155,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3012,Z6860,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z634 15),Z4342,(R Z7612 u104 104),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),Z5488,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2395 u102 102),(R Z6371 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3209,Z6998,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z7148,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4778 u20 20),(R (R Z7780 u104 104) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),Z5835,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6614,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u86 Z276 86),Z3686,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u86 Z276 86)⟩,⟨Z1150,Z5090,Z1150,Z1150⟩,⟨Z2113,Z6031,Z2113,Z2113⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6741 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3978,(R Z7509 u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R Z5264 u20 20),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2300,(R Z6196 u82 82),Z2300,Z2300⟩,⟨Z3071,Z6891,Z3071,Z3071⟩⟩,⟨⟨Z693,Z4438,Z7649,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5601,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u44 Z2465 44),Z6418,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3242 63),Z7024,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,(R Z7172 u118 118),(R u1 Z90 1)⟩,⟨Z950,Z4841,Z7816,Z950⟩,⟨(R u38 Z1936 38),Z5852,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2695,(R Z6643 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z340 79),Z3735,Z7333,(R u79 Z340 79)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5146,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u44 Z2140 44),(R Z6075 u104 104),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2947 113),(R Z6802 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4044,(R Z7535 u88 88),(R u90 Z502 90)⟩,⟨(R u90 Z1435 90),(R Z5299 u20 20),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2345,(R (R Z6227 u82 82) u118 118),Z2345,Z2345⟩,⟨(R Z3118 u108 108),Z6936,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z719,Z4548,(R Z7676 u118 118),Z719⟩,⟨(R Z1654 u88 88),Z5690,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2526 113),Z6490,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z7062,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3585,(R (R (R Z7208 u82 82) u88 88) u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4881,Z7850,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1999,Z5872,Z1999,Z1999⟩,⟨(R Z2775 u22 22),Z6691,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z375,Z3794,(R Z7380 u104 104),Z375⟩,⟨(R u90 Z1318 90),Z5180,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2170,Z6118,Z2170,Z2170⟩,⟨(R Z2990 u26 26),Z6828,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4228 u20 20),(R Z7563 u88 88),(R u76 Z594 76)⟩,⟨Z1490,Z5443,Z1490,Z1490⟩,⟨(R u38 Z2363 38),(R Z6286 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3163 127),Z6972,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4676,(R Z7717 u104 104),(R u79 Z744 79)⟩,⟨(R u100 Z1754 100),Z5735,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2543 49),Z6547,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,Z7129,(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4756,Z7756,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5823,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2622 113),Z6587,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R Z7249 u82 82),(R u65 Z221 65)⟩,⟨(R u86 Z1110 86),(R Z5058 u20 20),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2050,(R Z6002 u104 104),Z2050,Z2050⟩,⟨Z2870,Z6721,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R Z7466 u118 118),(R u65 Z440 65)⟩,⟨Z1366,(R Z5244 u20 20),Z1366,Z1366⟩,⟨Z2241,(R Z6163 u118 118),Z2241,Z2241⟩,⟨(R u63 Z3031 63),(R (R Z6867 u104 104) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4353,Z7629,(R u79 Z648 79)⟩,⟨Z1536,Z5493,Z1536,Z1536⟩,⟨(R Z2399 u102 102),(R Z6378 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3222,Z7006,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R Z7152 u104 104),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4782 u20 20),Z7793,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5839,Z1923,Z1923⟩,⟨Z2678,Z6620,Z2678,Z2678⟩⟩,⟨⟨(R u86 Z290 86),Z3696,(R (R Z7288 u82 82) u118 118),(R u86 Z290 86)⟩,⟨Z1168,Z5098,Z1168,Z1168⟩,⟨Z2121,Z6042,Z2121,Z2121⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6752 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z486 76),Z3992,(R Z7518 u88 88),(R u76 Z486 76)⟩,⟨(R u90 Z1421 90),(R Z5285 u20 20),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2318,(R Z6203 u82 82),Z2318,Z2318⟩,⟨(R u44 Z3087 44),(R Z6899 u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z697,Z4482,(R Z7653 u104 104),Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5635,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6442 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3249 127),Z7035,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R Z7185 u82 82),(R u1 Z104 1)⟩,⟨Z961,Z4848,(R (R Z7821 u104 104) u118 118),Z961⟩,⟨(R u38 Z1940 38),Z5856,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2719 49),(R Z6651 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3758,Z7356,(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z5168,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2147 44),Z6090,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2956 113),Z6810,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4130,(R Z7543 u88 88),(R u15 Z524 15)⟩,⟨(R u76 Z1439 76),(R Z5304 u20 20),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u38 Z2350 38),Z6242,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3122 u108 108),(R Z6950 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z723,Z4634,Z7688,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5696,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6523,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7074,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3595,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u76 Z172 76)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4886,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2016,Z5939,Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z6698,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z379,Z3800,Z7387,Z379⟩,⟨(R u90 Z1326 90),Z5188,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2180,Z6130,Z2180,Z2180⟩,⟨Z2997,Z6833,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z605 76),(R Z4242 u20 20),Z7568,(R u76 Z605 76)⟩,⟨Z1497,Z5452,Z1497,Z1497⟩,⟨Z2367,Z6310,Z2367,Z2367⟩,⟨Z3175,Z6976,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),Z4684,(R Z7730 u118 118),(R u79 Z748 79)⟩,⟨Z1783,Z5739,Z1783,Z1783⟩,⟨(R u49 Z2547 49),Z6559,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),Z7108,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,Z7115,(R u1 Z6 1)⟩,⟨(R u79 Z753 79),Z4698,(R Z7741 u104 104),(R u79 Z753 79)⟩,⟨(R u100 Z1796 100),Z5748,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2569 113),Z6567,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3615,(R Z7224 u82 82),(R u76 Z178 76)⟩,⟨(R Z1046 u22 22),Z4891,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),(R Z5962 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),Z6706,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3830,(R Z7401 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5211 u20 20),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2186 u108 108),Z6139,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3004 90),Z6840,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4318,Z7594,(R (R u76 Z615 76) u108 108)⟩,⟨Z1510,Z5461,Z1510,Z1510⟩,⟨Z2380,(R Z6350 u88 88),Z2380,Z2380⟩,⟨Z3196,Z6983,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R Z7135 u118 118),(R u65 Z29 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4767,(R Z7766 u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5828,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u113 Z2634 113),Z6598,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R (R Z7258 u82 82) u104 104),(R u65 Z233 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5066 u20 20),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2104,Z6015,Z2104,Z2104⟩,⟨Z2879,(R Z6729 u118 118),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R Z7486 u118 118),(R u65 Z450 65)⟩,⟨Z1388,(R Z5255 u20 20),Z1388,Z1388⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6174 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3051 127),Z6880,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4360,Z7640,(R u79 Z660 79)⟩,⟨(R u86 Z1541 86),Z5504,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6396 u88 88) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3228 u118 118),(R Z7014 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,Z7159,(R u65 Z63 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4807,(R Z7800 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1929 38),Z5844,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u100 Z2685 100),Z6628,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R Z7310 u88 88),(R u15 Z308 15)⟩,⟨Z1181,Z5124,Z1181,Z1181⟩,⟨Z2133,Z6062,Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z6772 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z495 90),Z4018,(R (R Z7524 u88 88) u104 104),(R u90 Z495 90)⟩,⟨(R u76 Z1428 76),(R Z5291 u20 20),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2329,(R Z6210 u82 82),Z2329,Z2329⟩,⟨Z3099,(R Z6909 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z712,Z4524,(R Z7665 u118 118),Z712⟩,⟨Z1617,Z5656,Z1617,Z1617⟩,⟨(R u49 Z2511 49),Z6456,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R (R Z7200 u82 82) u118 118),(R u65 Z126 65)⟩,⟨Z967,Z4857,(R Z7831 u104 104),Z967⟩,⟨(R u38 Z1946 38),Z5861,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2745 113),Z6663,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z365,Z3764,Z7362,Z365⟩,⟨(R u90 Z1268 90),Z5173,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2152 44),(R Z6096 u118 118),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2968,Z6818,Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4168,(R (R (R Z7550 u88 88) u104 104) u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1454,(R Z5309 u20 20),Z1454,Z1454⟩,⟨(R u38 Z2356 38),Z6264,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3137 63),(R Z6956 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4652,Z7697,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5726,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6539,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R Z7085 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,Z7120,(R u1 Z12 1)⟩,⟨Z758,Z4714,Z7747,Z758⟩,⟨(R u100 Z1800 100),Z5752,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2594,Z6572,Z2594,Z2594⟩⟩,⟨⟨(R u100 Z186 100),Z3619,(R Z7235 u82 82),(R u100 Z186 100)⟩,⟨(R u86 Z1052 86),Z4895,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z2034 38),(R Z5974 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2849 127),(R Z6712 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3843,Z7445,(R u1 Z408 1)⟩,⟨Z1341,(R Z5219 u20 20),Z1341,Z1341⟩,⟨(R u44 Z2197 44),(R Z6144 u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3009 90),Z6847,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z619 15),Z4326,Z7604,(R u15 Z619 15)⟩,⟨(R u90 Z1527 90),Z5483,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2387,(R Z6363 u88 88),Z2387,Z2387⟩,⟨Z3200,Z6993,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R Z7143 u118 118),Z35⟩,⟨(R u79 Z794 79),(R Z4773 u20 20),(R Z7774 u118 118),(R u79 Z794 79)⟩,⟨Z1911,Z5832,Z1911,Z1911⟩,⟨Z2647,(R Z6603 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z247,Z3680,(R (R Z7272 u82 82) u104 104),Z247⟩,⟨Z1133,(R Z5070 u20 20),Z1133,Z1133⟩,⟨Z2109,Z6026,Z2109,Z2109⟩,⟨Z2883,Z6736,Z2883,Z2883⟩⟩,⟨⟨Z466,Z3882,(R Z7501 u88 88),Z466⟩,⟨Z1393,(R Z5261 u20 20),Z1393,Z1393⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z6186 u82 82),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨(R u127 Z3062 127),(R Z6887 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4364,(R Z7645 u104 104),Z689⟩,⟨(R u90 Z1545 90),Z5508,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6411,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7019 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,Z7169,(R u65 Z70 65)⟩,⟨(R Z941 u20 20),Z4812,Z7812,(R Z941 u20 20)⟩,⟨(R u38 Z1933 38),Z5849,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2691,(R Z6639 u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z331 79),Z3730,(R (R Z7318 u88 88) u118 118),(R u79 Z331 79)⟩,⟨Z1202,Z5141,Z1202,Z1202⟩,⟨(R u44 Z2137 44),Z6067,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2940 113),(R Z6798 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4036,(R Z7530 u88 88),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5296 u20 20),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2342,(R Z6222 u82 82),Z2342,Z2342⟩,⟨Z3110,Z6922,Z3110,Z3110⟩⟩,⟨⟨Z716,Z4538,(R Z7670 u104 104),Z716⟩,⟨Z1630,Z5683,Z1630,Z1630⟩,⟨(R u49 Z2522 49),Z6482,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3258 127),Z7058,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z139,Z3579,(R (R Z7205 u82 82) u88 88),Z139⟩,⟨Z1006,Z4878,Z7841,Z1006⟩,⟨Z1978,Z5865,Z1978,Z1978⟩,⟨(R u38 Z2761 38),Z6671,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z372,Z3773,(R Z7375 u118 118),Z372⟩,⟨Z1287,Z5177,Z1287,Z1287⟩,⟨Z2167,Z6106,Z2167,Z2167⟩,⟨(R Z2987 u26 26),Z6823,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4210 u20 20),(R Z7556 u88 88),(R u79 Z556 79)⟩,⟨Z1471,Z5436,Z1471,Z1471⟩,⟨Z2360,Z6278,Z2360,Z2360⟩,⟨(R u127 Z3153 127),(R Z6964 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4664,(R Z7714 u104 104),(R u15 Z741 15)⟩,⟨(R Z1736 u36 36),Z5731,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2540 113),(R Z6543 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),(R Z7089 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,Z7125,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4728,(R (R Z7752 u104 104) u118 118),(R u15 Z766 15)⟩,⟨(R u100 Z1848 100),Z5820,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2598 49),Z6578,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3635,(R (R Z7241 u82 82) u104 104),(R u1 Z201 1)⟩,⟨(R u86 Z1059 86),Z4901,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u38 Z2044 38),Z5994,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2859,(R Z6717 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z3854,Z7453,(R u1 Z426 1)⟩,⟨Z1355,(R Z5236 u20 20),Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z6158,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,(R Z6861 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),Z4344,(R Z7614 u104 104),(R u79 Z645 79)⟩,⟨(R u90 Z1533 90),Z5490,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2396 u102 102),(R Z6372 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3213,(R Z6999 u118 118),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z7149,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4779 u20 20),(R Z7781 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),Z5836,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6616,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u86 Z281 86),Z3689,(R (R Z7277 u82 82) u104 104),(R u86 Z281 86)⟩,⟨Z1153,Z5091,Z1153,Z1153⟩,⟨Z2115,(R Z6034 u82 82),Z2115,Z2115⟩,⟨(R (R Z2907 u88 88) u118 118),Z6742,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z3982 u20 20),(R (R Z7510 u88 88) u118 118),(R (R Z483 u12 12) u26 26)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R Z5265 u20 20),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨Z2303,(R Z6198 u82 82),Z2303,Z2303⟩,⟨(R u44 Z3079 44),Z6893,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z694,Z4454,(R Z7650 u118 118),Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5626,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,Z6426,Z2478,Z2478⟩,⟨(R u63 Z3244 63),Z7031,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R (R Z7174 u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z951,Z4842,(R Z7817 u118 118),Z951⟩,⟨(R u38 Z1937 38),Z5853,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2700,(R Z6644 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3738,(R Z7346 u104 104),(R u79 Z341 79)⟩,⟨Z1235,Z5165,Z1235,Z1235⟩,⟨Z2144,(R Z6076 u104 104),Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z6803 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4046,(R (R Z7537 u88 88) u118 118),(R u90 Z504 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5300 u20 20),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2347,(R (R Z6228 u82 82) u118 118),Z2347,Z2347⟩,⟨Z3119,Z6943,Z3119,Z3119⟩⟩,⟨⟨Z720,Z4552,(R Z7683 u118 118),Z720⟩,⟨Z1655,Z5692,Z1655,Z1655⟩,⟨(R u113 Z2527 113),Z6494,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R Z7066 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3586,(R (R Z7209 u82 82) u88 88),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4882,(R Z7851 u118 118),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2001,Z5879,Z2001,Z2001⟩,⟨Z2806,(R Z6694 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z376,Z3795,(R (R Z7381 u104 104) u118 118),Z376⟩,⟨(R u90 Z1320 90),Z5183,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2171,Z6122,Z2171,Z2171⟩,⟨(R Z2991 u26 26),Z6829,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4232 u20 20),(R (R Z7564 u88 88) u118 118),(R u76 Z599 76)⟩,⟨Z1494,Z5447,Z1494,Z1494⟩,⟨Z2364,Z6290,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6973,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4678,Z7719,(R u79 Z745 79)⟩,⟨(R Z1763 u102 102),Z5736,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),Z6548,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R Z7094 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R Z7130 u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4757,(R Z7757 u118 118),(R u79 Z786 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5824,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2623 113),Z6590,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3642,(R (R Z7250 u82 82) u104 104),(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5060 u20 20),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2055 u36 36),(R Z6003 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2871,Z6722,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z7467,(R u65 Z441 65)⟩,⟨Z1367,(R Z5246 u20 20),Z1367,Z1367⟩,⟨(R u44 Z2243 44),Z6166,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3037 63),(R Z6868 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4354,Z7631,(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5496,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2400 u102 102),(R Z6386 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3224 u118 118),(R Z7009 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R Z7154 u104 104),(R u1 Z43 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4783 u20 20),(R Z7794 u118 118),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1925 38),Z5840,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u100 Z2679 100),(R Z6622 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3697,(R Z7289 u82 82),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),Z5099,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,(R Z6046 u88 88),Z2122,Z2122⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6753 u82 82),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3998,(R Z7519 u88 88),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1422 90),(R Z5287 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2319,(R Z6204 u82 82),Z2319,Z2319⟩,⟨(R u44 Z3088 44),Z6900,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z702,Z4488,(R Z7658 u118 118),Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5637,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u108 108),Z6446,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3250 127),(R Z7036 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R (R Z7186 u82 82) u118 118),(R u65 Z115 65)⟩,⟨Z962,Z4852,(R Z7827 u104 104),Z962⟩,⟨(R u38 Z1941 38),Z5857,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2738 113),(R Z6652 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z349,Z3759,Z7358,Z349⟩,⟨(R u90 Z1262 90),Z5169,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2148 44),Z6091,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2958 113),(R Z6811 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4148,(R (R Z7544 u88 88) u118 118),(R u15 Z531 15)⟩,⟨(R u76 Z1440 76),(R Z5305 u20 20),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2351,Z6250,Z2351,Z2351⟩,⟨(R Z3123 u108 108),(R Z6951 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4636,(R Z7690 u104 104),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5702,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6534,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R Z7075 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3596,(R (R Z7214 u82 82) u88 88),(R u100 Z174 100)⟩,⟨Z1023,Z4887,Z1023,Z1023⟩,⟨Z2019,(R Z5947 u118 118),Z2019,Z2019⟩,⟨(R u63 Z2815 63),Z6699,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z390,Z3813,(R Z7393 u118 118),Z390⟩,⟨(R u90 Z1327 90),Z5189,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2181,Z6131,Z2181,Z2181⟩,⟨(R u90 Z2998 90),Z6835,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4246 u20 20),(R Z7571 u104 104),(R u76 Z608 76)⟩,⟨Z1499,Z5453,Z1499,Z1499⟩,⟨(R u38 Z2368 38),Z6312,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3177,Z6978,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),Z4688,Z7731,(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),Z5740,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2548 49),(R Z6562 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3299 127),Z7110,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33659 ok33659)

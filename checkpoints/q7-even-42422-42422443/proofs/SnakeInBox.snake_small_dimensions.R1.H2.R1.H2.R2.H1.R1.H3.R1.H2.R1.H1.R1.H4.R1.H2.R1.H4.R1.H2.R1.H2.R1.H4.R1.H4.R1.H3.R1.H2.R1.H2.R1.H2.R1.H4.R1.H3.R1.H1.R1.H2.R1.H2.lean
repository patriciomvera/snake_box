import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s15474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122604942032908) (lf 57349) (lf 57349)) (node (lf 7583670313) (lf 1044926379994841126) (lf 7583670313) (lf 7583670313)) (lf 7852630117) (lf 3178861)) (node (node (lf 11611119757) (lf 1099000915765919782) (lf 11611119757) (lf 11611119757)) (node (lf 12953559213) (lf 8117540285406610391122) (lf 12953559213) (lf 12953559213)) (lf 16040714415) (lf 1080971124496269356)) (node (node (lf 1286173) (lf 1099000919121363032) (lf 1286173) (lf 1286173)) (lf 12175328513094792527882) (lf 68727329366077) (lf 9150404801462079504412)) (node (node (lf 7046766631) (lf 990910671452045332) (lf 7046766631) (lf 7046766631)) (lf 16711950553) (lf 3522845) (lf 9150404810258172526636))) (node (node (node (lf 2483101701) (lf 122607492284436) (lf 2483101701) (lf 2483101701)) (node (lf 16443220147) (lf 7969939289228668715050) (lf 16443220147) (lf 16443220147)) (lf 15638257831) (lf 3187075)) (node (node (lf 1147016) (lf 1099000916571226162) (lf 1147016) (lf 1147016)) (lf 4362575929) (lf 7852679219) (lf 1080971124630487086)) (node (node (lf 516129) (lf 8560036922513145774088) (lf 516129) (lf 516129)) (lf 1071978770998050958) (lf 2056415) (lf 6715389554328785485864)) (node (node (lf 15570641032) (lf 990885382684229668) (lf 15570641032) (lf 15570641032)) (lf 1810651) (lf 3359031) (lf 8855419034664868462636))) (node (node (node (lf 13355835527) (lf 105015306240036) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023607) (lf 118753162035256) (lf 66524816023607) (lf 66524816023607)) (lf 136905372803241) (lf 1008913529384468508)) (node (node (lf 151734483853316) (lf 1044957722250641476) (lf 151734483853316) (lf 151734483853316)) (lf 1459221259480481796) (lf 16980549861) (lf 1080969474624847936)) (node (node (lf 6509830173) (lf 8560181037701221892104) (lf 6509830173) (lf 6509830173)) (lf 14564352197) (lf 8657969217) (lf 8264961092519480180776)) (node (node (lf 24741897609229) (lf 103359462211620) (lf 24741897609229) (lf 24741897609229)) (lf 53332555800657) (lf 3260741) (lf 9298140903429819285568))) (node (node (node (lf 10403029131) (lf 122610311200804) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150619963546) (lf 891820485607211076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 68726792478765) (lf 1008898686447255592)) (node (node (lf 14496743560) (lf 1004423676739420234) (lf 14496743560) (lf 14496743560)) (lf 5973352519) (lf 136905775456473) (lf 1080987068958376032)) (node (node (lf 88859811120685952419553314) (lf 76973062160396) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 8191327264458147414166) (lf 3285391) (lf 8855446054063609479208)) (node (node (lf 12617883788) (lf 127550328799268) (lf 12617883788) (lf 12617883788)) (lf 1876163) (lf 3342675) (lf 9298167939321234718810)))) (node (node (node (node (lf 155655) (lf 122604942196748) (lf 155655) (lf 155655)) (node (lf 11289920813158002606098) (lf 1044926379995037734) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7852564517) (lf 3482023)) (node (node (lf 5301985295) (lf 1004423674591936554) (lf 5301985295) (lf 5301985295)) (lf 16980091053) (lf 7584194665) (lf 819750800632234030)) (node (node (lf 51131384569869) (lf 127558314983528) (lf 51131384569869) (lf 51131384569869)) (lf 13624713357) (lf 1153060609606975708) (lf 9298023790048298139676)) (node (node (lf 2751766537) (lf 91264834125860) (lf 2751766537) (lf 2751766537)) (lf 9224371956933029675210) (lf 3227941) (lf 7896071249239915102252))) (node (node (node (lf 2483200005) (lf 122608834625556) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 972875381952938034) (lf 1499191) (lf 1499191)) (lf 16577781927) (lf 3416479)) (node (node (lf 5570207763) (lf 122609640030264) (lf 5570207763) (lf 5570207763)) (lf 12953567420) (lf 16309182643) (lf 1135014320159031342)) (node (node (lf 86441664369572614215221262) (lf 8560054936911655288840) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7583965263) (lf 1958111) (lf 7895981175048344272936)) (node (node (lf 102816082665643) (lf 103358120001572) (lf 102816082665643) (lf 102816082665643)) (lf 15101304989) (lf 3309881) (lf 9298239971626505338924))) (node (node (node (lf 1122313) (lf 105015977410596) (lf 1122313) (lf 1122313)) (node (lf 11511308769138242404392) (lf 1098997064119550008) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 1117020816129425576) (lf 774711505823563816)) (node (node (lf 1237139) (lf 909835989198389318) (lf 1237139) (lf 1237139)) (lf 5302181895) (lf 7986667575) (lf 1008919579315667022)) (node (node (lf 319523) (lf 1044909887589253128) (lf 319523) (lf 319523)) (lf 14832836805) (lf 17249050817) (lf 7600923341861002149928)) (node (node (lf 3020201997) (lf 1098981670956531748) (lf 3020201997) (lf 3020201997)) (lf 106390194929471083827036192) (lf 3424585) (lf 8855401038958056620110))) (node (node (node (lf 11476885643) (lf 134153237332004) (lf 11476885643) (lf 11476885643)) (node (lf 35738222026781) (lf 8560262135479863541828) (lf 35738222026781) (lf 35738222026781)) (lf 13429788191944845590572) (lf 1116985077504344104)) (node (node (lf 1946378251) (lf 1099000918181838922) (lf 1946378251) (lf 1946378251)) (lf 7047012361) (lf 1153058410315284712) (lf 1117024662070427760)) (node (node (lf 100617059360903) (lf 76973062357004) (lf 100617059360903) (lf 100617059360903)) (lf 1777753) (lf 3260685) (lf 9298275998224501112872)) (node (node (lf 131403384971431) (lf 990910671452045348) (lf 131403384971431) (lf 131403384971431)) (lf 1892547) (lf 3318163) (lf 9298276029010826690656)))) (node (node (node (node (lf 1204359) (lf 1044957718492545036) (lf 1204359) (lf 1204359)) (node (lf 16308953267) (lf 846770195682263082) (lf 16308953267) (lf 16308953267)) (lf 16443547845) (lf 3309941)) (node (node (lf 1695887) (lf 1099000916034355242) (lf 1695887) (lf 1695887)) (lf 516155) (lf 140753663541480) (lf 878307492130979886)) (node (node (lf 103914386186381) (lf 765686706262540296) (lf 103914386186381) (lf 103914386186381)) (lf 13557596300) (lf 1007727) (lf 8265105201110486532124)) (node (node (lf 57727112224777) (lf 91266713174052) (lf 57727112224777) (lf 57727112224777)) (lf 9224371956382669815962) (lf 3162407) (lf 9150449846254446313516))) (node (node (node (lf 13221568645) (lf 122610042732564) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407757334) (lf 103361341259832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 66528037642281) (lf 3383707)) (node (node (lf 12013756563) (lf 134155384815672) (lf 12013756563) (lf 12013756563)) (lf 565315) (lf 1675407238955417700) (lf 1116999922186387510)) (node (node (lf 1826971) (lf 846751503984590856) (lf 1826971) (lf 1826971)) (lf 63228026216531) (lf 8658067577) (lf 9150359772062875484200)) (node (node (lf 8633859947400709554314) (lf 118753161838628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 778331) (lf 3350935) (lf 8855301942174068244526))) (node (node (node (lf 1122437) (lf 122608834625572) (lf 1122437) (lf 1122437)) (node (lf 94905178124558541550600218) (lf 909830486070214716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7315742795) (lf 878297596123529256)) (node (node (lf 12282159251) (lf 1004421477447696454) (lf 12282159251) (lf 12282159251)) (lf 963883583311200390) (lf 9150697582724241866934) (lf 1008923975214694486)) (node (node (lf 1400995) (lf 76969572335628) (lf 1400995) (lf 1400995)) (lf 120960776290500) (lf 17248952545) (lf 9150449844055423057960)) (node (node (lf 7315234829) (lf 1044942872669356068) (lf 7315234829) (lf 7315234829)) (lf 843877) (lf 3260747) (lf 8265123247394833252438))) (node (node (node (lf 9887652997285959254020) (lf 1004400584578973734) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723839311917) (lf 972886377069412422) (lf 68723839311917) (lf 68723839311917)) (lf 7449927759) (lf 878297596391964716)) (node (node (lf 10537361547) (lf 127558314950736) (lf 10537361547) (lf 10537361547)) (lf 7047159877) (lf 8389615707) (lf 7084306414808068325404)) (node (node (lf 8486322021408760414342) (lf 103358120001556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8120967257) (lf 3277077) (lf 7600842279266732589100)) (node (node (lf 1071961176664227982) (lf 127550597431332) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990851) (lf 3473761) (lf 1004393985495842824)))) (node (node (node (node (lf 1597579) (lf 14965571604) (lf 1597579) (lf 1597579)) (node (lf 102816619585683) (lf 891806190077001770) (lf 102816619585683) (lf 102816619585683)) (lf 6912794663) (lf 3449251)) (node (node (lf 9597722761) (lf 1004411580500721714) (lf 9597722761) (lf 9597722761)) (lf 1564859) (lf 140753663541480) (lf 981880387217866798)) (node (node (lf 120958896808090) (lf 891787497707962376) (lf 120958896808090) (lf 120958896808090)) (lf 100949364644900102929465358) (lf 2105583) (lf 9150666010240467468316)) (node (node (lf 128104447402121) (lf 882798990016725028) (lf 128104447402121) (lf 128104447402121)) (lf 68725718605853) (lf 3162419) (lf 9150512896649229615148))) (node (node (node (lf 4765048839) (lf 105014500835364) (lf 4765048839) (lf 4765048839)) (node (lf 1107989974220161174) (lf 1044942872669356088) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 136905372803303) (lf 878297595318222876)) (node (node (lf 1243008891726479364) (lf 122608700489796) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1614019) (lf 16712114405) (lf 927848738507571264)) (node (node (lf 1564815) (lf 8560172030501967134728) (lf 1564815) (lf 1564815)) (lf 120410953375891) (lf 8658034801) (lf 8264925063722461151272)) (node (node (lf 3020251173) (lf 134148203675684) (lf 3020251173) (lf 3020251173)) (lf 1827035) (lf 3522881) (lf 8855301946572114755638))) (node (node (node (lf 2885787659) (lf 14965932068) (lf 2885787659) (lf 2885787659)) (node (lf 102816351084699) (lf 1044938474891575356) (lf 102816351084699) (lf 102816351084699)) (lf 16040943787) (lf 878307491728326696)) (node (node (lf 14563860617) (lf 108864469827654) (lf 14563860617) (lf 14563860617)) (lf 5436399685) (lf 66528305946681) (lf 1117010368419266646)) (node (node (lf 10773348921001831055364) (lf 76973061996556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 65426781003799) (lf 3162371) (lf 8265105207707556298792)) (node (node (lf 103915460059277) (lf 1044943972181000228) (lf 103915460059277) (lf 103915460059277)) (lf 106994141370981130044981282) (lf 3490127) (lf 9298167937122211463254))) (node (node (node (lf 11610988683) (lf 945860936248999974) (lf 11610988683) (lf 11610988683)) (node (lf 106115557187757) (lf 8560262136579375169606) (lf 106115557187757) (lf 106115557187757)) (lf 16175194319) (lf 878307491996762156)) (node (node (lf 14698111123) (lf 122609640243282) (lf 14698111123) (lf 14698111123)) (lf 7047094281) (lf 16846119099) (lf 7084324429206577840156)) (node (node (lf 31338833174565) (lf 1044943972181000212) (lf 31338833174565) (lf 31338833174565)) (lf 16711885015) (lf 3375389) (lf 9150368781461153497132)) (node (node (lf 4362461225) (lf 891803990382542886) (lf 4362461225) (lf 4362461225)) (lf 7315726437) (lf 3162467) (lf 1004423672310235144))))) (node (node (node (node (node (lf 90117) (lf 860278797688422412) (lf 90117) (lf 90117)) (node (lf 7583834157) (lf 91266713321510) (lf 7583834157) (lf 7583834157)) (lf 7315693637) (lf 3244397)) (node (node (lf 1286285) (lf 891817740988891178) (lf 1286285) (lf 1286285)) (node (lf 12953559197) (lf 8560262143176444936274) (lf 12953559197) (lf 12953559197)) (lf 8855513644349823500462) (lf 1116987276527599660)) (node (node (lf 33537050976269) (lf 1044957723861254236) (lf 33537050976269) (lf 33537050976269)) (lf 14698504331) (lf 114852675792889672658419772) (lf 7084387479601361141788)) (node (node (lf 57728185999399) (lf 127550597431316) (lf 57728185999399) (lf 57728185999399)) (lf 51133398278219) (lf 3359007) (lf 7084387488397454164012))) (node (node (node (lf 1409392645) (lf 14965735444) (lf 1409392645) (lf 1409392645)) (node (lf 1540274) (lf 8560262121186212380714) (lf 1540274) (lf 1540274)) (lf 16040911047) (lf 3219847)) (node (node (lf 1204243) (lf 122608700391480) (lf 1204243) (lf 1204243)) (lf 4362543137) (lf 7718199347) (lf 1116988376039227438)) (node (node (lf 221207) (lf 747672312182259720) (lf 221207) (lf 221207)) (lf 1071978770998018190) (lf 2056383) (lf 6862963506918730334248)) (node (node (lf 1400875) (lf 1044928579017981988) (lf 1400875) (lf 1400875)) (lf 14832853149) (lf 3424567) (lf 8855446056262632734764))) (node (node (node (lf 11208417415) (lf 122607492284452) (lf 11208417415) (lf 11208417415)) (node (lf 66524279136297) (lf 127550328799288) (lf 66524279136297) (lf 66524279136297)) (lf 1117024664621465828) (lf 1080971123422527516)) (node (node (lf 1237015) (lf 107764958199876) (lf 1237015) (lf 1237015)) (lf 1876165) (lf 2072821) (lf 1080971125838446656)) (node (node (lf 6510092321) (lf 891787500258377736) (lf 6510092321) (lf 6510092321)) (lf 16443449555) (lf 8657838145) (lf 8855256902879259574312)) (node (node (lf 59926403964965) (lf 990895278289027108) (lf 59926403964965) (lf 59926403964965)) (lf 106390194929471084095537232) (lf 3293509) (lf 9150593972437638709312))) (node (node (node (lf 11476770955) (lf 127556167467044) (lf 11476770955) (lf 11476770955)) (node (lf 9224227823600260169882) (lf 972885277557784644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 68727060930605) (lf 1008913530189774888)) (node (node (lf 1769608) (lf 1044946177043005514) (lf 1769608) (lf 1769608)) (lf 7047094343) (lf 136905641238745) (lf 1117015863829921888)) (node (node (lf 88859811084653856798556166) (lf 846753701128798220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076798002144061571222) (lf 3293443) (lf 9150593959243499175976)) (node (node (lf 1433647) (lf 7248412708) (lf 1433647) (lf 1433647)) (lf 1876131) (lf 3424599) (lf 9298239996915272777818)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1004413776973873164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920815357025861650) (lf 91266713518118) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 6778560549) (lf 3506545)) (node (node (lf 1171595) (lf 1044940128319766570) (lf 1171595) (lf 1171595)) (lf 16980091037) (lf 7584194641) (lf 878301994572759086)) (node (node (lf 85837127663781805736280084) (lf 1099005867393450088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 14832722061) (lf 1153060609606975676) (lf 8043708243428550230044)) (node (node (lf 7046766629) (lf 972868784883023908) (lf 7046766629) (lf 7046766629)) (lf 8191345281055680184474) (lf 3260709) (lf 8043645201829859950636))) (node (node (node (lf 4630683653) (lf 122609103093780) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 990889780730855474) (lf 31339772796967) (lf 31339772796967)) (lf 15503777959) (lf 3506557)) (node (node (lf 5570453523) (lf 118760074313784) (lf 5570453523) (lf 5570453523)) (lf 140750441922748) (lf 9224480056519836713138) (lf 878307492667850806)) (node (node (lf 1269911) (lf 765686710691774472) (lf 1269911) (lf 1269911)) (lf 62128917192783) (lf 1958079) (lf 8043555127638289121320)) (node (node (lf 102816082649227) (lf 107756703383588) (lf 102816082649227) (lf 102816082649227)) (lf 2072797) (lf 3359035) (lf 7084387489496965791790))) (node (node (node (lf 1188972292462395396) (lf 107764957872164) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1405189058262908968) (lf 1044956066809086008) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 1117024664621465768) (lf 774711499381112872)) (node (node (lf 1237127) (lf 108864469598278) (lf 1237127) (lf 1237127)) (lf 56630687948871) (lf 16712130775) (lf 1117005970372755534)) (node (node (lf 352291) (lf 76969572204556) (lf 352291) (lf 352291)) (lf 16443482329) (lf 17249018097) (lf 7896071247040891846696)) (node (node (lf 7315234853) (lf 891820483057057828) (lf 7315234853) (lf 7315234853)) (lf 123709958095064) (lf 3457353) (lf 8265123242996786741326))) (node (node (node (lf 13624500363) (lf 134155384815652) (lf 13624500363) (lf 13624500363)) (node (lf 68723839311931) (lf 972885278900027460) (lf 68723839311931) (lf 68723839311931)) (lf 1957999) (lf 1116999921246863400)) (node (node (lf 3959660571) (lf 122610042732624) (lf 3959660571) (lf 3959660571)) (lf 5973352517) (lf 1153058410315284696) (lf 1135043458626453624)) (node (node (lf 6715398561535624495238) (lf 1044912086612508684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6510288983) (lf 3293453) (lf 6715398563727063498796)) (node (node (lf 855780147877691534) (lf 1044953867785797668) (lf 855780147877691534) (lf 855780147877691534)) (lf 1892515) (lf 3375457) (lf 9298276037806919712880)))) (node (node (node (node (lf 1597575) (lf 122604942622732) (lf 1597575) (lf 1597575)) (node (lf 12550824083) (lf 882798990822244394) (lf 12550824083) (lf 12550824083)) (lf 134155989721284) (lf 3252619)) (node (node (lf 11745222795) (lf 122607492333618) (lf 11745222795) (lf 11745222795)) (lf 516151) (lf 140753663541480) (lf 927837191689322542)) (node (node (lf 121508719730829) (lf 74770549080072) (lf 121508719730829) (lf 121508719730829)) (lf 14765605004) (lf 115457138689183988937637950) (lf 9298122869240100470812)) (node (node (lf 3825541129) (lf 801734195516096548) (lf 3825541129) (lf 3825541129)) (lf 1810525) (lf 3211559) (lf 9298023798844391161900))) (node (node (node (lf 13221601413) (lf 127558314950676) (lf 13221601413) (lf 13221601413)) (node (lf 100617327796375) (lf 891820483057057848) (lf 100617327796375) (lf 100617327796375)) (lf 7584161833) (lf 3506559)) (node (node (lf 14161240211) (lf 1004418178241675324) (lf 14161240211) (lf 14161240211)) (lf 581699) (lf 1675407239156768868) (lf 878307492936286266)) (node (node (lf 1237135) (lf 7305793433487435923464) (lf 1237135) (lf 1237135)) (lf 12470512451469747699730) (lf 8658067569) (lf 9297933724652820332584)) (node (node (lf 8633913990596238000266) (lf 120952453529636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 778327) (lf 3408193) (lf 9150449847353957941294))) (node (node (node (lf 11342520453) (lf 111063492804644) (lf 11342520453) (lf 11342520453)) (node (lf 103916399648939) (lf 990895278289190972) (lf 103916399648939) (lf 103916399648939)) (lf 7315742763) (lf 819747502097350696)) (node (node (lf 14429642899) (lf 1004423676470984774) (lf 14429642899) (lf 14429642899)) (lf 1035941177349128326) (lf 2039929) (lf 1008923977362178134)) (node (node (lf 1466531) (lf 846753699786424332) (lf 1466531) (lf 1466531)) (lf 134154915823812) (lf 17248952513) (lf 9298023796645367906344)) (node (node (lf 33538124849165) (lf 107759387836452) (lf 33538124849165) (lf 33538124849165)) (lf 942181) (lf 3359055) (lf 9150566962934502342742))) (node (node (node (lf 10537246859) (lf 122606687027238) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311901) (lf 1044943972181082182) (lf 68723839311901) (lf 68723839311901)) (lf 7449731119) (lf 864785690750451747)) (node (node (lf 12550643867) (lf 12818677840) (lf 12550643867) (lf 12550643867)) (lf 7046995977) (lf 8389615675) (lf 8855193845887406506012)) (node (node (lf 8486322024707295297670) (lf 120952453529620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16711885015) (lf 3293461) (lf 7895990184446622285868)) (node (node (lf 3154485289) (lf 134148204101668) (lf 3154485289) (lf 3154485289)) (lf 1597603) (lf 3490145) (lf 1004400582565707784)))) (node (node (node (node (lf 1597587) (lf 105014500835348) (lf 1597587) (lf 1597587)) (node (lf 133603213631667) (lf 7969885246033140170794) (lf 133603213631667) (lf 133603213631667)) (lf 16040927463) (lf 3473785)) (node (node (lf 9530605704) (lf 1004418177570586674) (lf 9530605704) (lf 9530605704)) (lf 1564855) (lf 17181843688) (lf 1008901984982138926)) (node (node (lf 120958896808076) (lf 74772159692808) (lf 120958896808076) (lf 120958896808076)) (lf 100949364644900102929432590) (lf 2105567) (lf 9298239962830412316700)) (node (node (lf 11342758024) (lf 891806189405683748) (lf 11342758024) (lf 11342758024)) (lf 68725987057693) (lf 3195187) (lf 8265105209906579554348))) (node (node (node (lf 11208302727) (lf 122606686879780) (lf 11208302727) (lf 11208302727)) (node (lf 1107989974220062870) (lf 108857020432440) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 136905372803301) (lf 878307490923020316)) (node (node (lf 151734483853330) (lf 945863686705791044) (lf 151734483853330) (lf 151734483853330)) (lf 1630403) (lf 16712114405) (lf 963877535526600768)) (node (node (lf 1826959) (lf 882780301003620360) (lf 1826959) (lf 1826959)) (lf 133605092909203) (lf 8658034785) (lf 8855220874082240544808)) (node (node (lf 4094009387) (lf 882808885621522468) (lf 4094009387) (lf 4094009387)) (lf 1827031) (lf 3547567) (lf 9150593966940080570422))) (node (node (node (lf 5033271307) (lf 115461539381284) (lf 5033271307) (lf 5033271307)) (node (lf 7010609527555859234970) (lf 891820483728162884) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16846250187) (lf 927848736896958504)) (node (node (lf 1228936) (lf 122608834936902) (lf 1228936) (lf 1228936)) (lf 5973270597) (lf 113643749955258445950943320) (lf 1135024766928781398)) (node (node (lf 10773348923200854310916) (lf 765688909715030028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 103367511432038939215151126) (lf 3219847) (lf 8855401018067335692328)) (node (node (lf 103365704237196) (lf 108858899480612) (lf 103365704237196) (lf 103365704237196)) (lf 1892581) (lf 3162451) (lf 9150666042126304673878))) (node (node (node (lf 10537246853) (lf 1004418176765280294) (lf 10537246853) (lf 10537246853)) (node (lf 12685107373) (lf 1044943972449714246) (lf 12685107373) (lf 12685107373)) (lf 16175194287) (lf 1008900885470511148)) (node (node (lf 12550627467) (lf 1098993770618060882) (lf 12550627467) (lf 12550627467)) (lf 12101532535098593296392) (lf 2072701) (lf 8855211860285916020764)) (node (node (lf 57727112241189) (lf 120952453726228) (lf 57727112241189) (lf 57727112241189)) (lf 16711950553) (lf 3391773) (lf 9297942734051098345516)) (node (node (lf 7583686697) (lf 91264834273318) (lf 7583686697) (lf 7583686697)) (lf 7852597349) (lf 3342691) (lf 1044940126038065160))))) (node (node (node (node (node (lf 155653) (lf 1004393985764278284) (lf 155653) (lf 155653)) (node (lf 7583834153) (lf 846767996659007526) (lf 7583834153) (lf 7583834153)) (lf 7315693605) (lf 3285391)) (node (node (lf 1417357) (lf 105014769614890) (lf 1417357) (lf 1417357)) (node (lf 16980123837) (lf 8560280160873489334360) (lf 16980123837) (lf 16980123837)) (lf 1974385) (lf 1116999921515298860)) (node (node (lf 51129237020685) (lf 122610311331932) (lf 51129237020685) (lf 51129237020685)) (lf 8634058124478159274122) (lf 114852675792889672658288700) (lf 8043645193033766928412)) (node (node (lf 57727112241161) (lf 91263223513124) (lf 57727112241161) (lf 57727112241161)) (lf 104576584825608357357961242) (lf 3178789) (lf 8855274919476792344620))) (node (node (node (lf 2483134469) (lf 107764957872148) (lf 2483134469) (lf 2483134469)) (node (lf 1999026) (lf 972870985248866346) (lf 1999026) (lf 1999026)) (lf 16040911015) (lf 3375485)) (node (node (lf 1543675923) (lf 122608834625592) (lf 1543675923) (lf 1543675923)) (lf 8657575993) (lf 16443662547) (lf 1116999921649516590)) (node (node (lf 221199) (lf 7231889363602151653384) (lf 221199) (lf 221199)) (lf 8781650092016033906830) (lf 2023663) (lf 7084324435803647606824)) (node (node (lf 32438747504683) (lf 93465736462372) (lf 32438747504683) (lf 32438747504683)) (lf 1843421) (lf 3178809) (lf 9150593961442522431532))) (node (node (node (lf 13355901063) (lf 12818251812) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023593) (lf 972892974139195448) (lf 66524816023593) (lf 66524816023593)) (lf 9150666052579048063144) (lf 1116999920441557020)) (node (node (lf 5838921751) (lf 122608700719172) (lf 5838921751) (lf 5838921751)) (lf 1630279) (lf 8121147479) (lf 1116999922857476160)) (node (node (lf 1335331) (lf 972852292208951304) (lf 1335331) (lf 1335331)) (lf 14832787653) (lf 17249050865) (lf 9297978760649094119464)) (node (node (lf 59926403964941) (lf 1044938474622779428) (lf 59926403964941) (lf 59926403964941)) (lf 106390194929471084095537184) (lf 3342661) (lf 9150666030031676768320))) (node (node (node (lf 13624254603) (lf 12818677796) (lf 13624254603) (lf 13624254603)) (node (lf 1548349) (lf 1044942872669454404) (lf 1548349) (lf 1548349)) (lf 68726792429613) (lf 1080956280485314600)) (node (node (lf 1269787) (lf 1044957722653294666) (lf 1269787) (lf 1269787)) (lf 5436399625) (lf 141303956185305) (lf 1117015865977405536)) (node (node (lf 88859811120682653817520134) (lf 846753703007846412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9076798002144061472918) (lf 3293449) (lf 9150666016837537234984)) (node (node (lf 3154468903) (lf 134148203872292) (lf 3154468903) (lf 3154468903)) (lf 1925351) (lf 3359067) (lf 9298276025712291807322)))) (node (node (node (node (lf 1106053) (lf 1004418175020449804) (lf 1106053) (lf 1106053)) (node (lf 12550856883) (lf 7969939287029645459494) (lf 12550856883) (lf 12550856883)) (lf 16443580645) (lf 3178869)) (node (node (lf 1171591) (lf 1044957720505810986) (lf 1171591) (lf 1171591)) (lf 9298023808194401632412) (lf 7584161873) (lf 837765199141748782)) (node (node (lf 85837127663781805736280076) (lf 134155384815724) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14832672909) (lf 9445872513900345000124) (lf 8855364982673246896156)) (node (node (lf 31338833158153) (lf 990883183660941348) (lf 31338833158153) (lf 31338833158153)) (lf 9224371956933029675162) (lf 3309861) (lf 8265006130714777223212))) (node (node (node (lf 4630814725) (lf 14965932052) (lf 4630814725) (lf 4630814725)) (node (lf 93694038668630720082395158) (lf 7969885250431186681906) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1908841) (lf 3539325)) (node (node (lf 12013723795) (lf 122610042732600) (lf 12013723795) (lf 12013723795)) (lf 17181450430) (lf 2007157) (lf 1008913531129298998)) (node (node (lf 1269903) (lf 74772159856648) (lf 1269903) (lf 1269903)) (lf 7584096337) (lf 9445859000902036996286) (lf 8264916056523206393896)) (node (node (lf 6862972516324592599178) (lf 108856349229092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1810589) (lf 3506491) (lf 7600923345159537033262))) (node (node (node (lf 1122439) (lf 122608700391460) (lf 1122439) (lf 1122439)) (node (lf 1531963) (lf 882808888305942588) (lf 1531963) (lf 1531963)) (lf 1117024664621449384) (lf 878296496611885096)) (node (node (lf 1499287) (lf 122608834707526) (lf 1499287) (lf 1499287)) (lf 47834057990151) (lf 16712130743) (lf 1135020368882270286)) (node (node (lf 417827) (lf 76971182817292) (lf 417827) (lf 417827)) (lf 16443449541) (lf 17249018081) (lf 8265006128515753967656)) (node (node (lf 4094009357) (lf 107757508788260) (lf 4094009357) (lf 4094009357)) (lf 140752589668572) (lf 3490121) (lf 9298140911126400680014))) (node (node (node (lf 1155085) (lf 860280998456541222) (lf 1155085) (lf 1155085)) (node (lf 33539064438813) (lf 8560280149878373056580) (lf 33539064438813) (lf 33539064438813)) (lf 7584211023) (lf 1135014319756378152)) (node (node (lf 6107144219) (lf 122610311200848) (lf 6107144219) (lf 6107144219)) (lf 7047094341) (lf 1153058410315186392) (lf 6346436651858344083484)) (node (node (lf 8486322024707362447522) (lf 7248052244) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 66526963769431) (lf 3178773) (lf 6862972516317008347180)) (node (node (lf 1071961176664260774) (lf 118754504278052) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990891) (lf 3408225) (lf 122604673466376)))) (node (node (node (node (lf 1204363) (lf 1099000914021089292) (lf 1204363) (lf 1204363)) (node (lf 16308986035) (lf 7969876238833885413418) (lf 16308986035) (lf 16308986035)) (lf 7047274567) (lf 3375481)) (node (node (lf 11745222791) (lf 882810542271004722) (lf 11745222791) (lf 11745222791)) (lf 516143) (lf 16175186152) (lf 927848737299611694)) (node (node (lf 103364630364300) (lf 846751500763168776) (lf 103364630364300) (lf 103364630364300)) (lf 14765555852) (lf 2105595) (lf 9150566931048665137180)) (node (node (lf 7046897705) (lf 93462246801444) (lf 7046897705) (lf 7046897705)) (lf 68725987057755) (lf 3162411) (lf 8265069181109560524844))) (node (node (node (lf 1105927) (lf 14966161428) (lf 1105927) (lf 1105927)) (node (lf 855784546461073558) (lf 107757508788280) (lf 855784546461073558) (lf 855784546461073558)) (lf 8121032745) (lf 878294296783290396)) (node (node (lf 14161436819) (lf 1004411581708681284) (lf 14161436819) (lf 14161436819)) (lf 614467) (lf 16712114419) (lf 981891933633462330)) (node (node (lf 1564823) (lf 882780299124572168) (lf 1564823) (lf 1564823)) (lf 12470512453668770955282) (lf 8658067553) (lf 7084333443002902364200)) (node (node (lf 8633913991695749628042) (lf 127550328602660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 778319) (lf 3440961) (lf 9298023799943902789678))) (node (node (node (lf 1384585) (lf 122609103093796) (lf 1384585) (lf 1384585)) (node (lf 103916399648923) (lf 103361341423676) (lf 103916399648923) (lf 103916399648923)) (lf 7181262891) (lf 878301994170105896)) (node (node (lf 12282159239) (lf 1044943978019749958) (lf 12282159239) (lf 12282159239)) (lf 1035945575395639430) (lf 66528440393785) (lf 1080981571400237142)) (node (node (lf 10773348923201055662114) (lf 76971182948364) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 134155184259268) (lf 17248821441) (lf 8265069178910537269288)) (node (node (lf 59927477723173) (lf 108857020432420) (lf 59927477723173) (lf 59927477723173)) (lf 942183) (lf 3440975) (lf 9298140915524447191126))) (node (node (node (lf 11610988683) (lf 1004410480183771174) (lf 11610988683) (lf 11610988683)) (node (lf 68723570745373) (lf 7969939304621831503942) (lf 68723570745373) (lf 68723570745373)) (lf 16175194347) (lf 864785697394393132)) (node (node (lf 14698127515) (lf 134155384815696) (lf 14698127515) (lf 14698127515)) (lf 7047159889) (lf 8255135803) (lf 9150341751067296202780)) (node (node (lf 1384489) (lf 103359462211604) (lf 1384489) (lf 1384489)) (lf 1777879) (lf 3326229) (lf 8264925065921484406828)) (node (node (lf 4362461229) (lf 7969759143044550311974) (lf 4362461229) (lf 4362461229)) (lf 8929278100447367282850) (lf 3514795) (lf 1004411577682149384)))) (node (node (node (node (lf 7158066364012550996100) (lf 122606686879764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602945163411) (lf 1044928579018293290) (lf 133602945163411) (lf 133602945163411)) (lf 16577798375) (lf 3506553)) (node (node (lf 1163404) (lf 1044957721042681906) (lf 1163404) (lf 1163404)) (lf 1564847) (lf 1990771) (lf 1008913530592428078)) (node (node (lf 270359) (lf 1044909887320260616) (lf 270359) (lf 270359)) (lf 1071978770998051014) (lf 2105535) (lf 9298275991627431346204)) (node (node (lf 15570641062) (lf 93463857414180) (lf 15570641062) (lf 15570641062)) (lf 1567320846489067548) (lf 3309875) (lf 8855401020266358947884))) (node (node (node (lf 13355786375) (lf 105014769303588) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 972886377069330488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 132506789388457) (lf 927848736091652124)) (node (node (lf 151734014066692) (lf 1004418178778546244) (lf 151734014066692) (lf 151734014066692)) (lf 1663171) (lf 2040053) (lf 981891934036115520)) (node (node (lf 999903581216882830) (lf 891787498379329544) (lf 999903581216882830) (lf 999903581216882830)) (lf 8929206034056095482002) (lf 8658034753) (lf 9150368779262130241576)) (node (node (lf 3020251149) (lf 891816085010481188) (lf 3020251149) (lf 3020251149)) (lf 1827023) (lf 3178821) (lf 9298023806540972556346))) (node (node (node (lf 5033517067) (lf 122609640030244) (lf 5033517067) (lf 5033517067)) (node (lf 9224227824150620029098) (lf 7969885260326791331908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16846250155) (lf 963877533915988008)) (node (node (lf 14496743560) (lf 1099000917913403462) (lf 14496743560) (lf 14496743560)) (lf 7047012421) (lf 113643749955258445950812216) (lf 1080983770423492698)) (node (node (lf 1368103) (lf 846753699786588172) (lf 1368103) (lf 1368103)) (lf 103367511432038939215052822) (lf 3252619) (lf 9150548923247225389096)) (node (node (lf 12617883818) (lf 111057922768932) (lf 12617883818) (lf 12617883818)) (lf 1925349) (lf 3277139) (lf 9298276023513268551766))) (node (node (node (lf 11610988677) (lf 1004421475300212774) (lf 11610988677) (lf 11610988677)) (node (lf 16980091067) (lf 9003056051943247773766) (lf 16980091067) (lf 16980091067)) (lf 16040943791) (lf 1008913530458210348)) (node (node (lf 14698111115) (lf 1099000918718709842) (lf 14698111115) (lf 14698111115)) (lf 1663051) (lf 68727732084845) (lf 7084333436405832597532)) (node (node (lf 3825541159) (lf 127550328799252) (lf 3825541159) (lf 3825541159)) (lf 1843417) (lf 3440925) (lf 7084369473998944649260)) (node (node (lf 7583834159) (lf 972868784883171366) (lf 7583834159) (lf 7583834159)) (lf 7047258181) (lf 3178857) (lf 1099000913752653832))))) (node (node (node (node (node (lf 548869) (lf 1004396184787566604) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 7969876236634862157862) (lf 1466419) (lf 1466419)) (lf 7852564549) (lf 3457393)) (node (node (lf 1171471) (lf 1004418177033715754) (lf 1171471) (lf 1171471)) (lf 12684992669) (lf 62129722695761) (lf 1135014320024813612)) (node (node (lf 51131384569877) (lf 127556167499880) (lf 51131384569877) (lf 51131384569877)) (lf 14832722117) (lf 114852675792889672121417788) (lf 9150449837458353291292)) (node (node (lf 3825541157) (lf 846767993437601828) (lf 3825541157) (lf 3825541157)) (lf 120410684874907) (lf 3195173) (lf 7600923344060025405484))) (node (node (node (lf 4630618117) (lf 122608700391444) (lf 4630618117) (lf 4630618117)) (node (lf 1999036) (lf 1044928579286925354) (lf 1999036) (lf 1999036)) (lf 16577781959) (lf 3391869)) (node (node (lf 3422724115) (lf 14965932088) (lf 3422724115) (lf 3422724115)) (lf 96718788228421268288241696) (lf 16443662515) (lf 1135002774548742190)) (node (node (lf 188431) (lf 765686708812726280) (lf 188431) (lf 188431)) (lf 6510223439) (lf 2023647) (lf 7600833269868454576168)) (node (node (lf 90068884478223274941366282) (lf 1098971775351734308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16980386013) (lf 3211577) (lf 9150666019036560490540))) (node (node (node (lf 13356032135) (lf 14965735460) (lf 13356032135) (lf 13356032135)) (node (lf 1405158271937331240) (lf 1044953867785797688) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 1080992019110461608) (lf 1135014318951071772)) (node (node (lf 10256777044238822162438) (lf 1099000917779185732) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 5839118407) (lf 8121147447) (lf 1135014321366990912)) (node (node (lf 303139) (lf 1044909887320621064) (lf 303139) (lf 303139)) (lf 16443400389) (lf 17249050849) (lf 8855274917277769089064)) (node (node (lf 4094009381) (lf 103361341259812) (lf 4094009381) (lf 4094009381)) (lf 106390194929471084095471648) (lf 3375433) (lf 8265105228598277226574))) (node (node (node (lf 11476787339) (lf 14966161444) (lf 11476787339) (lf 11476787339)) (node (lf 35738222026797) (lf 7969939303522319876164) (lf 35738222026797) (lf 35738222026797)) (lf 13429734148749317144620) (lf 1080971124227833896)) (node (node (lf 1946378259) (lf 122609103372362) (lf 1946378259) (lf 1946378259)) (lf 7047159879) (lf 9445854497302812360920) (lf 1135030264486920288)) (node (node (lf 96218610196615) (lf 990868890010124300) (lf 96218610196615) (lf 96218610196615)) (lf 9076798001593970114710) (lf 3244301) (lf 9298239969427482083368)) (node (node (lf 96218744414351) (lf 972892974139195428) (lf 96218744414351) (lf 96218744414351)) (lf 1990887) (lf 3244381) (lf 9298240000213807661152)))) (node (node (node (node (lf 1138823) (lf 1004423672578670604) (lf 1138823) (lf 1138823)) (node (lf 12282388627) (lf 8560280133385698639910) (lf 12282388627) (lf 12282388627)) (lf 15638241477) (lf 3277173)) (node (node (lf 1433743) (lf 122606955888682) (lf 1433743) (lf 1433743)) (lf 532543) (lf 111225898279995991999184976) (lf 864786796906020910)) (node (node (lf 85837127663781805736230924) (lf 747672307484622856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14765605060) (lf 1153060609606779068) (lf 9298086840443081441308)) (node (node (lf 57728185999397) (lf 1044926379994693668) (lf 57728185999397) (lf 57728185999397)) (lf 9224371956933029609626) (lf 3326245) (lf 8855301941074556616748))) (node (node (node (lf 9463472261) (lf 122609640030228) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855638) (lf 990895278289027128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8121098345) (lf 3359103)) (node (node (lf 14161207443) (lf 14966161464) (lf 14161207443) (lf 14161207443)) (lf 1597507) (lf 1675405039932162148) (lf 1080971125167358006)) (node (node (lf 1564827) (lf 1044909887320424456) (lf 1564827) (lf 1564827)) (lf 1728595) (lf 2105473) (lf 8855211866882985787432)) (node (node (lf 8633913991695816810658) (lf 5369167908) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 794719) (lf 3522875) (lf 8265006131814288850990))) (node (node (node (lf 11342520455) (lf 108864469516324) (lf 11342520455) (lf 11342520455)) (node (lf 94905178124558541550665754) (lf 891816087560699964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925227) (lf 783718705078321192)) (node (node (lf 1761431) (lf 1004418178912763974) (lf 1761431) (lf 1761431)) (lf 1035945575865442498) (lf 16577650871) (lf 981902379597906006)) (node (node (lf 1368227) (lf 765688905285795852) (lf 1368227) (lf 1368227)) (lf 16443482309) (lf 17249018049) (lf 8855301938875533361192)) (node (node (lf 7315365933) (lf 972885277557686308) (lf 7315365933) (lf 7315365933)) (lf 140752589668568) (lf 3162443) (lf 9298167932724164952142))) (node (node (node (lf 1206988890263601156) (lf 860285396503117862) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 68723570860061) (lf 1044942872938086468) (lf 68723570860061) (lf 68723570860061)) (lf 7584210991) (lf 783720904101576748)) (node (node (lf 10537361555) (lf 127556167467088) (lf 10537361555) (lf 10537361555)) (lf 5436383241) (lf 2056315) (lf 6715371533333206204444)) (node (node (lf 8486285992611741450374) (lf 972868784883023892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8120901719) (lf 3227925) (lf 7084333445201925619756)) (node (node (lf 1071961176664260750) (lf 1044956066809085988) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1925315) (lf 3440993) (lf 122604673597448)))) (node (node (node (node (lf 1335435) (lf 12818087956) (lf 1335435) (lf 1335435)) (node (lf 16308920467) (lf 8560172049193664806954) (lf 16308920467) (lf 16308920467)) (lf 7047274535) (lf 3424633)) (node (node (lf 13892968591) (lf 1004410480989077554) (lf 13892968591) (lf 13892968591)) (lf 1581247) (lf 17181843694) (lf 963877534318641198)) (node (node (lf 120956816408716) (lf 882780298319003656) (lf 120956816408716) (lf 120956816408716)) (lf 44535523139655) (lf 2105591) (lf 9150593952646429409308)) (node (node (lf 7046766601) (lf 846770192460890148) (lf 7046766601) (lf 7046766601)) (lf 53332555816989) (lf 3309867) (lf 8855364991469339918380))) (node (node (node (lf 2617319431) (lf 134155384815636) (lf 2617319431) (lf 2617319431)) (node (lf 1107989974220161190) (lf 972885277557686328) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 108807751488355205487820840) (lf 783715955829489692)) (node (node (lf 945853788618670227) (lf 1004413780731969604) (lf 945853788618670227) (lf 945853788618670227)) (lf 680003) (lf 16712114419) (lf 1116999922454822970)) (node (node (lf 1826967) (lf 7969876220142187741192) (lf 1826967) (lf 1826967)) (lf 16309215443) (lf 8658067521) (lf 7600842277067709333544)) (node (node (lf 1417261) (lf 7248216100) (lf 1417261) (lf 1417261)) (lf 1843423) (lf 3506497) (lf 8265006136212335362102))) (node (node (node (lf 1138699) (lf 12818448420) (lf 1138699) (lf 1138699)) (node (lf 103916399583387) (lf 8117540273311982485564) (lf 103916399583387) (lf 103916399583387)) (lf 16040943819) (lf 864783498371137576)) (node (node (lf 14429905047) (lf 1044957722384859206) (lf 14429905047) (lf 14429905047)) (lf 8486466157489704943750) (lf 66528306077753) (lf 1117010366271782998)) (node (node (lf 88255274378863047984037892) (lf 1044912086343516172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 48934106587207) (lf 9482761497348356702400) (lf 8855364989270316662824)) (node (node (lf 59926403915789) (lf 972886377069330468) (lf 59926403915789) (lf 59926403915789)) (lf 942187) (lf 3457359) (lf 8855446079352376918102))) (node (node (node (lf 1155211) (lf 1004411579695415334) (lf 1155211) (lf 1155211)) (node (lf 12953559227) (lf 8560235114981610897478) (lf 12953559227) (lf 12953559227)) (lf 16175194343) (lf 864785690951942188)) (node (node (lf 12550627475) (lf 1044957723190165586) (lf 12550627475) (lf 12550627475)) (lf 5973352457) (lf 16980598971) (lf 6420241642551826022428)) (node (node (lf 2751782949) (lf 972885277557686292) (lf 2751782949) (lf 2751782949)) (lf 15101272279) (lf 3277079) (lf 8855220876281263800364)) (node (node (lf 7583686701) (lf 882796790993584166) (lf 7583686701) (lf 7583686701)) (lf 1876069) (lf 3539297) (lf 122604673957896)))) (node (node (node (node (lf 1089541) (lf 122606955347988) (lf 1089541) (lf 1089541)) (node (lf 8929061901273685835922) (lf 93465736773674) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15638257863) (lf 3539321)) (node (node (lf 1163400) (lf 122607492759602) (lf 1163400) (lf 1163400)) (lf 1581121) (lf 7852679251) (lf 1080959579020197934)) (node (node (lf 270351) (lf 74774038741000) (lf 270351) (lf 270351)) (lf 999912930287337614) (lf 2056431) (lf 6420241649148895789096)) (node (node (lf 127554691580040) (lf 972870983906312228) (lf 127554691580040) (lf 127554691580040)) (lf 15101305051) (lf 3326259) (lf 9150548925446248644652))) (node (node (node (lf 11208351879) (lf 122606955348004) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558569) (lf 1044943972181000248) (lf 35737953558569) (lf 35737953558569)) (lf 136904835899561) (lf 963877533110681628)) (node (node (lf 1243008891726479364) (lf 1004423676336767044) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1728707) (lf 16980549861) (lf 1008913531800387648)) (node (node (lf 4362346525) (lf 7969885227341442498568) (lf 4362346525) (lf 4362346525)) (lf 14832836819) (lf 8657969249) (lf 7084369471799921393704)) (node (node (lf 7315234859) (lf 909830483788398628) (lf 7315234859) (lf 7315234859)) (lf 1843297) (lf 3227973) (lf 8855365002464456196160))) (node (node (node (lf 9597722763) (lf 120959097602084) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150620029082) (lf 8560181070686570725444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15772246187) (lf 981891932425502760)) (node (node (lf 1769622) (lf 111063492853834) (lf 1769622) (lf 1769622)) (lf 4765294601) (lf 113643749955258445145505848) (lf 1117012567442522202)) (node (node (lf 88858040197222780681601030) (lf 990868890009927692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9076798002144061571270) (lf 3260675) (lf 8855419032465845207080)) (node (node (lf 11611226252) (lf 118753162035236) (lf 11611226252) (lf 11611226252)) (lf 1990885) (lf 3293523) (lf 9150593986731289870426))) (node (node (node (lf 1155205) (lf 105014501408806) (lf 1155205) (lf 1155205)) (node (lf 139100906021021) (lf 1044953867785797712) (lf 139100906021021) (lf 139100906021021)) (lf 16040911023) (lf 1080958479508570156)) (node (node (lf 14698373275) (lf 1044957723592818776) (lf 14698373275) (lf 14698373275)) (lf 12175328519692063694914) (lf 68727329366109) (lf 7084369465202851627036)) (node (node (lf 2751782921) (lf 7248412692) (lf 2751782921) (lf 2751782921)) (lf 2040025) (lf 3490077) (lf 8855256905078282829868)) (node (node (lf 4362444841) (lf 990883183661088806) (lf 4362444841) (lf 4362444841)) (lf 7047258149) (lf 3211625) (lf 105012755988492))))))
set_option maxRecDepth 524288 in
private def p15474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x175207cc0f9027915562aa83cc964b0dd41b245818b020432591c57f0b59189e215804705a9165e04b86268017002c2cb4b218116027258fc55115752c4e0758b12963b03bc078801c962709bc5894b1b88e60c6258cc5b70be60f22134c0eb04d2043258bc39b0a6a0f1a58ac0eb162713cc12845ff877617fa588c54509c9151e2f1835c874f151c1d34b0f83d607c423e81b2961b163c2e24b0b80aa2be4584c13301b52c1e044831a80fb13e41c8407580fa01d400e4b0586d60b1c26480c506b92be602a809a95cf033411c462d811a027a1c7c0ff071d16062c0862c95cb00ec0b74ad9884205ba1d3c3a707992b2e20281d715562ae42344abd81222ace042809c9543023c0034a9f897e1422543cac7021918a604786288c6703ac086463188da0b1c18d42fb858e0bea317c08f035218a623d80068c4f12040034623881e107c224462189e20e1230cc5f90bd90ab614b82ac8bef11e419145af8b5e17da043c141010d087614d821c8c270ebc54f41ef829e07ba307c29b15c918260a78ae68c0f1004559460587722be22fac14715b10b0615882c088ab115456545e980522a822ecc1471579069e0a581a6878f0ebc1e34231852608c20b2c14902c905860a4816082c705240b1415f8292057a116c293045905660a3815882ab051c0aa415b828e056a105c14d041516ee1478a86854f0a3c1534333856e0cca18cc3b5063116e62dd85b88b5f16ec2d7457f8bea15fa2e6c5f50bb116c62fa85cc8b1f16c42c7459f8b62167a005c5e9001515ae2f4856a8bbf17a42ef45fb8c12181a2ebc6090bad172e30485ca8bc718642f145c98c3217222fcc6290c4d15de3188576825318c409445e58c6217922e9c6310ba516ae31885aa8b4318c42d040c78c0a031a2f3c6050c1d176e30985e68acf184c2b345a78c46169a1ecc62107b1156631085588b0718842ed45138c66144a2bbc62f0a250f662fc83d88ac717ec1ec41298b0604a2063c577018d002e2b1800a8abf157c00545598ab2002a127c291049d09461488250870b0ec41c2435b87660d6a1aec3b306b90c6e1da831a85ff0ad417f4335856e0cd21e2c3af07890f0e1d783c295fb050c57e44f7853213da574c14f15d12b6e1dd8ada95df103c4e94ac989522b22552c2b115492aae2028aaa89c30a7427041ed853a07b2192c3bd064906b60a881ac836305440d841af82a206ba1c4c3b907110c1615e8304863f0ef418f431d877a0c72191c3bd064508de14d823684770a6c11d423d853608f2131c29904c5097614c825c84b70a6412d4171829e05c20b6c14f02d905ce0a78172836705440d9433d857e0cf20b5c14f02d50b5615d82d486cf0eec1b3436587760d921b1c3bb06c508d614d823484730a6c11c421f82a6087a0dac15103690b4e15d82d2859f0aec16742d185760b421afc3bb06bd0d861dd836087230ee41c8438d87720e321c5c3b907150e3e1dc838e87970edc1e543cd876e0f3216bc2bb05ad2b7e0a88ade87e70fcc5774aa985362aa22bdc09f007e05ba043c3af078a17b4314857b052203ac54f810d010e01b404d41ef82d605c421281ee8b4718642d14b038ae6184216bc04708560b5a04ac09501260072580c3e9002605ba57fc29b099a033411c4afd875e150c1e24afb853a023c2704af981fa022c09e45818b76160227bc4f704b90f261d783c895ef10842244af588ee11d41fa4af38536033411a4af18bde185e30c86168237020408d4aef87d2004c0b8425f8532097a576c12b01b52bae09b80da95cf2b9c574c03b02e12b9e21484250a5908260a682088acb17a42b24ae5819a08ea571c2bb083e0b4a570c14f084205b2130c29904c12b7e22f806b036507c614e81f085530a5c1544add88fe11f41fa42ad8aaa0ab256dc0cf06c5009e01382c188060b022e1c5e90b852b66054802915422b5e54e80bc8ae717a42b94ad58b8a15d62d88574951b10ac5464ad3811e02722a4c54905552a562008a9495a3122c4e64acf85760ef41dd82d6959b15541e74acb80ba069a2ccc6210b312b2605a833c845f0a4c117421d803a035410e8238958f17b4562c6290af52b0e047809e82df053c0b74a8d829e2a32560c29705590c061de809706012afe2db85f38bea17ca55ac3d9156a11a255ec3ff02b12aee23d84969573180c2c44ab78322055a55ac6010c4217e22aec55d0b112ace27f84b09557051c0128aaa9563121c2288466955f0ac41604aad85ba28da301c6130c0515862b0860f09612aae0eb815a9553133c06b8238948328f416c8a408abb15743018aa78912119a552c40700560b02551c0a9017d2a86204815a953f050409483c50b0618c42f54a9d8b1615c6302857089cb11e424b44e188f607c21e7c3b7079d126e27084e50a59125624a851909350c8620789f0860312041904007853a07ba001c00700060c0254dc0cd01b52a661de832095272a3c09e4595952616522e7c6210b9d2a5e3108594952b140423445ff819e04f22eec5610bb9156e2ad85fe8603114418045938b26188c2cd4a938c421802548c6230b2507ae14e81ea8b2318842c840d581aa034400e4a8f8196032400e42ab852e0aaa546c04702e12a2e2d586310c49014e02780530039256e0e581c90372256a544c14f00260fa40b94157828e055a543c143054d) (q (ReplayFast.packedGroup 6 0x16fa1cec39d1022242418488c1080620cc05485bf805601e4557456f87720ef4035845f06090e764198909004602a438185e90b7e23041a680b90ade176c183890b00da14a428d8131077a240c08b84ff073a23c4248870c8b7f008c05482b70b7e009a2f4c5e90b391c0e2ce810512061c0c485834b0bd11c0e0828903004602a438145e98bd223fa381c3071192230237ec02b119117a61ab85e88c3f0eec1dc85928bd3235c1dd83b9077a0b3c16883e5001e0c122f0cb030961167e2c983548b3b14a428d88f1092216742cf45c3864e23c22dfcad5017116e60428af88b3f0edc1dd83bd0f8e0ca43eb459d865a0eec1de83270f91164e15f8ac88adb00f41684569829e06722b1c54b09d913ee12681b289bb00e40b1446983ae17a205fc0bf0ae215a202ec05d0bc10f4e260850a87a3133c26e40b58b1a170c016840b155d002e00580b5081621fa005c0b50016209401483d1110a215a1e8c895104a029c0148ad682c316642c24113822616140ac83d307a208242c98160822716442cc81128517102c016828b02b5085e2298468835f16e430f41498416167c2b140b58016212c05a8844826b101c015812f0b8a2aba097c0a700b902d645d80b482330e0c19a40b5902e21040d7822b016a216c01580a7026a02f42b680df0b320824250834310d1044e0b083d5041102d601580a7035e08ac251820910f21672005c8391186212c3ff800b10d2088440b88451092220c05a883d022606bc14c829d052e079415087ab0dfa09bc26187b4822704bc08c81350696037a05ac02b05320a5c5ad87fb036e219422782a1155e17142df85750c0602fc234810704de1c0c42f400b9072212c46187ff0016205c01582990536087c05188c880f3171402ec5750179002e432800b1036205a005c817016a216c24f88630c2212c427d83ed042e0fc40a9813505320a5c28084ff1092217c089828d036e01e4005802f01b5002e0d787fb107a079401582b10292007401a885300ba002c22a48c9817a15c42e08aa4918720e442588bb8806219241cc8390816221620288c290af215c0ac4883814623ea41cc83910ff215c2ae48638b862a922aec02d0ab9215e0bb81ae907302d40d788bb104a00a441c884f81522b5a41cc17702b11fee14c829d16bd1576145815888cf135c257428b90f216320d7c857109e1fec145883910c606bc43f81cb0aba119c22982e31105119e3fd8487109e0ffc233455d90c606bc43f888508a615720d7c84f0ff60ffc145883911aa232c464848708a2119c0db81c3035e220a233c1551572119a46ac7fb05c6213c14588df08a215740db81c3035e22122aec7fb109e0ffc2ae815490c71fec0c5884e90af0a2c3fd883911b20b8c47947fb909e2d7414587fb169a05d44318907080a215c0aa85890c06119c24588ee9117029c05e486396ba0a2c42781b70372222a3fdcb5d051620e446a88630ff5222e0d7888a90c70b94477485788a61144445887f11c5214e1858852909f2d74431828b1072213c171885696c302a405e4b5d85360a2c14e8ae103322d7247dc0a905320a6c05a821f094e23ea40dc0a70152210405a885a835f0a6414d829d035e206c0d64b5f80c606d243fc299053a21be22f806b0369176605385d890730a6c14e842b008e05ca40dc3e5001e05ca145c28b1035159e01e82d4851721bc41c802915ae159c41c80290516056a43cc5c3155d200e56b815a8ad716342b580708acf20e42b381b710722d6c401428b880a21fa144c28905161be2437c0a9014e21e405a886e90db00a405e40b585320a6c05a84a9043d159e0dc886c80df159c0374b5d826a036a5adc299053a2d62553c3f9154d159e2b3858896b3018c0d64a9d8052176605e8a9d0bb12d5e0148b55817a2a740ac4b5386fe037a5a8c4af169f179c2c5480390fe075c4014b4d85360a74586c03b02d50a4614884f30aed0d9e586815686770f9c169833a83db05440a781ec86770cec1b34b4b8aa62b025a4c4f30a0d2d1e262836f09b51ef62a883ce8e070eb438183ab0f7a09d43c1808504ca078258dc08916352d1607f84f90719186629a86189687022c046801c968303c40778b1580a2013400e424f81d613cc127454d8a9a0f3a0d2c275034a2c5259bc08f166e2cd40034b398736043259bc08f15a6018c59c8b3702a22b04154851704ee0a040d983e507de2b0c017803b16762ba259fc54f15812cf60ca818713e124be4978197031226d2497c92f0316244a59dc0d5003a083c11c4b3983e21464155827705022c3a59bc2a915a6018c1408277036601541f7815100fe2a1e54780da8e1b0cb4193870c92d705040768397150e0f12128c14104a1255e0e881cb12ad25460e881cb12a125864b081c9136d1f764f881c912d51f4e1b8836b0fa60e543ee4aad830e06544f54a3d948e2ab451e44dd81ae0d9a059c4c509b902be05980af02792cd628c8ac08a930a142a44b3385060aa2079c29901e604f2591c0f304c113d62408097064508be062822e889b06c403380630139094607584f5072e0944591810c8897112c1ed844c8bbb177419a45d589021752598c4f10a0d2cbe0688234965b07ac0d580d49657086404a45d78bae17c2594c0cf06c918661e286190a092c9e15f82bd0715175604b81f0845f132411745478a8e) (ReplayFast.packedGroup 6 0x147c280878f0dee0a844da840d0a161fec4dc46f7938a103411345018a320aac28f848b0dee2044206850b0a021e4c15089ae904b0dc403cc07907911406206848b0a01206e26384de9023122c4f045018a0227923ffc03d15c51bde24589c08bf7020c04d45f18296089c20689f088cf023c0f5419d8be217ec247414b87ba10b437b8467039e06fc0e6899700c606c40f4819d02962702233c4890a320aac216878f1022206c4d488250342067401d83db0a3e146426084670f521ffc0b9827303d22c8c37d48258a32206c4d4842d0a3e14a43978181125e2614304846787ba146426087ff041a119a40dc42d032a1cbc40bc05503412046244851905561e3c216851f0a4a142c27487a90f4e20441508501137120464e484d713511bde28c82ab085a0f7437b89c7039a26dc0dd81950542269403181b103d20674300874e8ecb1d9410187508def146415589c7136e0a843c78601891a278a2cac5950e5d0e3e37b81fd0df1069e01e82d282970f740a58811039a0c34184838e829712341ed872f0302065c4c38915034e143c572899703c6114c5538601152e052c4df830910230bb44dd454d89021c2a0e6c54d039e07344ac454d92a607444e3450f87ba0f6c2a6438f8a3e146428789c3138e12240df899700c617440d881e9130e060404187670de60e641c7875e90171d4c13a86f08b2b10bc39841a7938e254c244872f032e245457281e303d2265c22981a70b2a2a9a403c7330dda09cc392412f825e17123ffc7a90f0a09ac155878e8ff714043d4454d83d205bc00781b088cf147c12e825f03d201a40d843d393c6073c4e042b78a3e14641e94149856e05221bdc37b0a9908761f8821c87f70fec23345d9805217623eec9570fb91fde0a08b388c132d34304444f872e113a3f8c02902b111a60a384688fcf0fe45584289850a0a223e3c3ab153d18c61948630834f07140d3445183321f1a010c02108a1093e137824e88ab050458b414b829611522ddc5430b7517de04885f683cb053c0a88a1d03ca28223f1c12d01391f863f081f503f219223f0c65703e619d23ebc92f030e065448e41a780b2114c0d347c9961e06b23e3c40d09c62bda3dac41b083a14b23d5c06300be001a388c3c70bae0c6a386c3e907c2110a19dc33b05de0b9452e433b927e0b6449b40d38256045a008c01101a60cea385c42305a51c0e020813c8c0b01240c9892e8bd31c2c2f4870305d218122f4c70b0bd224d417189388e171c34381870b0c091c362f489328e171c0c17c8a5a8c0b1814532470385de0bcc16f8a728c0b0be41728a5e8bd317a44a382dd127917a617682d91281176e1de80910279174603181b28b9f146428f850889f7181458a80f9877203e2227c0ed07b1042e0a0810a87b305040864269827e09a215ac02905690c1e474856f11210646250820881bb03741738191060e037208cc0a902310e7605480a711350d161dd83b9094a0cf216bc0a916ad06460c8834d05ae21341ff834500520d0c22788bc85af064416b818f069a213217fc801020a218216bc18b108d0b2e1cc871083230b7406ec0dd07760ef41ce40dd81ba1744010819107fe10b41ab8b550152029c16585db09520b5a06ec0bf119a02fc06e840105ea22d41a682fe85970eec1dc80a301520cf42ed40dd81ba0fa416584fb017e0f6227dc3bb0772127c25085db15920b5a1ecc42d06ae214416583fb0052173c26b818f16a2056206ec0dd10a210b41ab83d905ae187c2ed85cf0052063c1ff844f909e05621ecc0dd10ee00ec09b8527040e08e40b8817510a20ffc1a280a716ad05362cc814d07b2082c22784fa8bc31d84193875685af0eec1de82d68bbb2d3c0ac42d791320b5c43845db87760ef443d82d7119d17461dd83bd0fea0b5c3f845cf87760ef445282d710e5170e03181b08b7f201c2b7880a8b3b239c1c188f88ac3070438d41498156128c0a4416382c61bea0e0c7e3072e1f9a0c2c1d70382223a0b1c3b707721e8c1cb87a0806f105c01b818502c511461ff8ab688030bcc16e82ed119a02fc3fb439d90760b5c428435780060d1641682e3105202fc17c87ec860f0b8c47542ff87760ef443e82d711a10b2e1dd83bd11020b5c46e42b5893e178455142b187720ef418b83830e1501e657884de804f128425840039066000c460802711ee242401580a900f20b02013c8330006230401580270b8a15d41dd83b9057e2b24445889c81bb00f456740279212000c46082c1005620ca001c3071216000c47b849f004e2394158834901ba240c41985d1070602a42ee40dd800623dc183890b004e239448485210a360edc1dc8349120614241c184ff01ba170c3f042b1800623dc2ce8137056223fa06ec45107060bfa001c909060e242c20082b9004e239422882b50b3a04dc1dd83b915922274419814d0942029c1a283411206037430380bf0c1a184446b85cf07b215cc165800301790c1e183834711ed0c1e183834d11fd0c1e2ce813706d20ac61ab88d701ba02fe1dd83bd0ad901c62b085c0804f20cc48485bf1022008c2b7888d00b20eec1dc82bd073a23dc564889d014e071401388c1060e240c08280bf00e1009e15885bf1022008c1dd83b9057a0e7447b8ac9113a029c03c80268b7f0eec1dc82bd073a23dc564889d014e242418488c10806))) (q (ReplayFast.packedGroup 6 0x10ee21d849487ef1cc43c881f90ef10f363ba81f90f190f1e0c5817712410e7e5218a3b05ba28d20cbc3270e4d0626572857a82ff065c0bf8189131d0e4621e8494837b256c0de420d841a2aa2179ca1d05e6284a049c093161d0ce628c852509d10cae19681568633151c18d42fd86361314093884485d30e6c13986f682470ca429c842f06de123c09182fa859b0cb43ba848106521e52136c14104da18ca13fc53f0791055e217815684d3049c18d40e981d212ec420878f03f21dda130c2f305d2272a128c91b139a0bcc4f0415786e2055a116c02d155d067612c813c82af14fc0ce83c8829702c409e403587c600d402a885a825b1e340fe877481af035c11d4125805a0562091c5b10c15043e4a48a6f05be29ea07cc41909b900d601a848281df033c59240e98976210439740e5968204f201acb35006903560768581166100d60748035029606e40e580d5030e05dc0c480e500ee00bc50183e111750396495850f124503560a580350976020c07780e50372071c3798761011e0f84295852900ee01fc096807f00ee01b41f0852b0a3e14a428c809f0c1200ec06a801d027a03e407b875f04a21d1a072c4810372072c10080e5011e0f84295852900ee01fc087815d0259043e50f850f141503be25d84810372072c0e38a110a1e28140bb80ef0bc22952077ca5501cb080c44e40358a322b040a58035030e0394077878f01061bec08783a70f51043e09f806d0a3214dc13982a70b6e15fc1e68393073e043407687a081df052c01a8187040a21042408787065205dc1f0807700fe043c42d40e5829600d428f851902461e8c3e3878f03f21ddc240879702ee061c3d480e504ca16ec2db85f3010603ba091c2050f1a081442084810f0e0cac0bb818707c201dc03f883b021f22ec4fd40ef8df60c9c22a40e583f21ddc2a181430f5201b41f0851f01061bec139839b054e16d42db85a30afe09a43fb87850246039412f826100fe081c287822d0f621dfa01ac14b0e5e1464560803501d31464073c3a5079900d642084810e4e1c942a0806d0e5a050c01a80e70dda12fc1e385ed158a09a4391827d056d039e420808f07c20f6c295852900e601ec07782b7022209fc09e8895161d00d642084810e4e1cb4195872502861504325806d028e0f841fb851f08d61ccc04186ed100e0e6c22a810f0bd617b401485d3158a055c22787f70b0a1cac09280e501ce03a438883190ab20bf401a82cd07221ca419c80770c0112fe28f851907262a7a1e3c4bf06560f1c22a83930b9e1cca0b4c48d14a903be295852901aa03cc09e8b0f01de05a400e483d839607244b2410f87361154563810e9077061c0c4892c8a9b220c023854c8297052c02a883a82cf02c4112405381ee014a0a5c1670a32052c5608ad309751f5e12187b886431d3c1208742829720ec0b3814b07c214ac2948519005e2b0425d8321013221cc20784bb09020f7428787d7111a1ffc44843218296059c41d802f07c214ac29484bb013220f41908872882706540be898e86430f7428787d710ae0c8420882ed11190c8642b85190a4a13a420987650642135c424483d805e0f842958529136e06fc4ca850f107904b60968a929177147c29485190a4a182401d8b3a90e7119c41ec12d00c62a4a41dc5191582059c41d819b0342103c1ee87d710e607a441e82ef111922763a4832b0e992256021817091230b64448483b82ce2b0c25d47658eca07fc10087c4837b20ec0de448387ba0f6c56984830139223644689d29123266c0df89da911f278c0e8895490e7103c1ee80a10b8620f40f5887305de22360df8998910b14ec412487390e62bba25dc4bb040607dc100873490af215c4f844bb89761d3c0fa873a9107011c0b7487f921e060448e487993da06fc4cf41bd934a06f44ac4857837e268a424c1bf134d024e0498848907b247c0df8910907707440df894e8faf278c0f581d103d2170c4aa41eb93c606fc4ce41af854e06bc26f412d825a215c0f547b18f6204cc59647b18a5614a4292813d165608f225dc1ff03e61ec221fc43f091a122c4c1443f92fe12244be416782ce10fc02a872f0a3212ec3d3883d0f4e1cbc2258435136910fe28c87d7034210fc20787a710f220ec1208a9b0efd21e648989ab05de26ba3ebc72f0a321f5c3d3883d089624ba3ebc5190a4a181420688628c0b18143eb48718a320f3a408c3930a11180603f801c8be321c430089f08863050c2f841678a322b0421880550862205c20783dd07b621e40b3881090fb024404f41678336103c240816715c6122c48d8ad105be275243cc87313a521a6434879090e7247c17789e290e3122c24489e086430c8426b89f290d307f43bc44319082120443882050f0e12ec2858431089621a2438c84109021c9c25d850b089610bc434c32913c112ee28c85250976218e1bf84ea90bf214c1028787058e1e22429c8530e4d216e1ee83db1586204242bc25700d22c3a429c2c70e51213e3be82050e41212e0a088249093018c0f54845858e0d72420c84103fa081438f48418e4a07ec3b7483d848a20ee560878e907310d439748338266026a408c09f0907024424147fb85d20bcc53046f795fa2afc2dd45f18a862c642dd450b8f2208143984501875614220a5c14b0be214040e786f68a0314640a585f10556) (q (ReplayFast.packedGroup 6 0x31c3bc87a70d061a1423c8af50f3203ac3cf8b3507ee0b343c083370f7a1e941b58318866f0da41be83190f490b3602a8a9a818f146407380c705930154144cb09013d065e2eb8b06818f0b3423b847908ea2cd400780350a4a031c1448197066e0b2454d8ae50c1d0cde23b8475001e00d429280eb06ea0474149867515e9065e28781968593003c1c7847708f211d401a846b066e0a4c05982c8871f1e2439481f90ee50b3659a800f006a0b321afc87d0f2d0c66044832706310a261b8828901d6016a19bc76f0f0e1e2426e877c863711dc01a844909290b36074823180aa08c40d042c98ed607e4390429385260fd43f0866e852719c40fc864c84ff04cc04f415782660272043c00f0a3214942428b3501d201540438157033f0e0407082c909da032c20d812c82af00d4242800f166a08c40748055090a068407440878a321494043837f043504b60b9819a810f003c59a848501d2015404380db026617ea061c173033d021e59a800f10d204b429f848501d2015428f8519071e055c1ed84c301b60cdc061826504fa09fc408808682af003c59a812d028214fc1d7848501d2015423582cd0736038c06d836906ea03341e2832d06360d7c2f785eb085e055c26282930c2e15dc27e8b4687b7003c59a837102590f360488391810602721afc76b03fa1df211bc14f02a608da1adc4590b850cde28f851907561432197c42f09bd0c6e3b981fd0f110bf620d8444859b1e4c0fe877a84ff1e0c0fe876c8463106c221421b897a13aa007c1eb001d02ce0a180b2842b12d443140b38a8609041b683c9016617ba075c37501d503be10a825e8167185c07784ad016507ae02a8ac282bb033c02a837901c1049e28c8525065d047e33a867907e9047615f82bb06bd03ce0a982bf09520fd2078c6830d0a0fd202dc67b0cfa0fd2007c47b006a146459a805b0f1e003c3d180f10f4e0e041e740f1890211ec02d8797166a00d43c7800f0f4603c43ce82c708fe0b3c39784470252091451f400f821611ec3408add09021e5c23f84470a3211ac29283270a86050c007879d06d60b1c1e485ef0bd6178c2e98b0506361dfc0938845098a0cdc3d3400f8286150c240847b0f2e0c9c085868115ba1cbc23f84470a4a033c17e87a70252091441284c7001e1dfa02dc47b166a00d423f84470902016c07882cf01e6217c10284330f0e0ca453940f388fe120423d8b3500b603c41678035088e03cc1c0887081e7214c39383290a1604a453940f18a320ddc1e7405b80b611ec01a847f088e2cd428c852503d60814078832f0f2103c62408b3503d608143c3878d0866078c166847b006a11fc22380f1059e1e2442f80f3030e2762079c4c506e214fc41284df023e18742e6863081e32cd40f582050f1a0dc429f843303c60b3402d808f0a5614a406785ff0436213c12184c71036209430a811d0282168437c823101e603c40ae8b0e8437033c10d400f801e0f442548ae683d72cd40f182cd00b611ec01a847f088e120428c85250e4a1cb4393814303d60bf4394836b04fe17bc2f18b05109e0cde57f84a709d10bf628c8525019e0de427384a506c507ae3968b350e4a050c2a084810e4e078c166805b08f600d4085846b0a1604a41b8827f0bde17ac2f186170ba60cdc42780cd001e07ac42982fd0e510cde120881a80b72cd4085847d08fe00d402d83f5040a19e2197c4b709d1086e00783d109522aa2007c47d08fe1204292854d05a6119c11e800f043606ca077c4c9018a147c29285e30b4603ba164c0cd01c108461088ae6856f0a243d2836b0f3d0a261b8836f0f3508be4ec82df13a107ae1e882bf066e2b72094c42f1071042e0a8814f08cd03be1ad822f065e081c25540eb866e2b6a02dc6490c9a2b7201ac035072203ac02d8b35006a11ec06b848e81d700d41c88035166a11ec02d80c701af0df43de40c7879a1cb2052c4bf03d5016e59a803508f211ec05280eb006a0e4401a8479166a0294063805b08f610ec24140a5814a00d41c8803500b62cd423d843b07ed016e59a803508f211ec02d80d701d703ac0ff81f50b6103ae2878391032d035e02d8b35006a11e423d80c701ae07cc19387ac81af00d423c8b350af6016a063c3270f0d016e02d80a5806a11ec226405b8a7600d423d83db0a4a16d40ba843500b607e41228143104a131c262876b0ee6062406b405b8b6a00d423d8b3508f210d41b8853b075e147c28c846b0ede1e1c3398677052a0224077879309820adc144850904ca09f40a083930f060f2438880eb0bde17ac2f682c9058e04a430b85d3158a2c6c085810d014a016c011855f018e0b16121881a81df2cd401a84790f0e11ec3b783710a7611ac29285b7078617ac2e98b07058a0b1c07787888b6f0e4c1cd83950df21e2c04180f5022d16d601a8391006a2cd42da814308f214ec23d846b0a4a1c7c3938371079217ac2e98b07058a03bc42945b587221c92287c3bf0a1e0c9c0fc87868af70e441938748889b0f742bd844d097d16c619383910e6d15ee1ee844d03d5156603381b08a8f29fc53182dd14e110f621e88788a1f1dc4193877489bb022418cc0c50631123e26e81f3091d13763d781ff0e7112fe0dc81cb143d123e0fa874c86330b1c26483188907120c0ff81f30f65120e39e81f50ea110f60dc81cb1449) (ReplayFast.packedGroup 6 0xf415d844b083e1ffc2d885670892024429583e3081a125c28e850f00ca059c2ff418189ba104c0c043798a3216d42a585b106f212622dacb3f0b690de620f83790acd16d62da8091156603a22dac51906f215b228cc5b5167e14622dac54b092e16c623c84be8a330bc404280e889db199432781fd0cad08ce11980e8802f00bc00a801700bd08ce00885ac833b08cc0ce44a7874a0d4202fc03d05760074032805e87fb149428c84ec87f3129c1fe89d307f227422d7c4cd04790a0614082a880bf017c54c418189ba26140c089b489bb062c26e45ad811e07c2295c0910a550d8e06784cb06f20d8a2d1c07702ad168606688948b0309940e381cc8ad715cc0024563899a183a197c4c506de0cba2a8c39901a90f7e1f383df0891153e0478390896b154424b435f811e2aca12ac255043d08262a782aa82db05b4570849880cf06b4033835e82b702ac1044025804a15ac0ad40e5951e0392200c4410ac5052e14d80d10296133411c415f963a0452089c1130b0a00242c8815e80df152c24b405982760272010c86111da01bc00184b5080222fc2c088d3017e1fe401085890c06016418488e10fce24122c0c06f00060b8c476406f80de016420088bf0612238425a83bd11da0b3c4698317120a02142458796859f0eec1de82ce80df14a428d849680b30c4c4078025096a15bc4448905155601640374401877a23b420082d905de000c46987ff0ff112e620485dd094912d60e58904866b127c19a43f5897212d41fa42cf883e0b3a032c02f00c915ee2c085048abf0664225454d86fa0f2a2a0c0cf01bd0f2e1d283ca8a7f152c272407d81fe01f229ec091153114ae23c8a9886470244191450f81220272286c545092d142e2ef861080cb019400e4501831e1fc2104c4a30411038602680e083db0de40f6442b8536133429642d3808e0b4a130c035092d08be2808261045d0b4e21582d28a03247448b82dd123113f61f283dd089113ae16387cc89c30b1c387404195c6107c020804709c113a6210817089cf152c55d4365915a22ac09e41ed89960d9204ac1ed003a025401d81f089bb05dc0c38a0087530af415c830e85af0df41d483ca81bb037400140c18a96126205dc40b05ad001606080050175136e20f8446887f2d0408a439f873e10fc51c82d9147d0ad620482b487fb102c1fe44c988e62c1a260c42b11050bc60ab80de8307060c0c7898c85cf27fc525817b13650b6e16d8a5b05ce299216dc2f105b629ca25fc03d0e1512de16d82f105d629ca0b7c03b02dd109625b823f048a1eea0b6c42502d912de3e182430f6d12ae3a6874104821d8a254c1fb040a1a3a1e3c24504861df20bfc17f078e21fa201c66b0caa090432c43fd88060ff44f844a787fe10142058a6e82df10940b744a5893e12c2241c1f50e6d11f623e84830d8607ec3484483840a07e4350447d8cce19440fe865884ff09fc576809f0bb601021c7c38f06de0dc43ac443b8cc20cb433242f385e6249449482ed124d0bce17982f908750d760a9835c88cf10140ac44598a3e1464226c4c30a01111644781cb12d20724447443f873e0bb41718a3288770bbc50b43f7810a0c4218dc51f01ee0c6c13141dd835209ec0ee416588aa16bc5894039807205921e7c86f03bd0db61ca870486bb0c6c00e40798a7613141b68078867715dc27e84da835f131c12081ae865714ec193884a863f0af415c8310863714ac29480ad0295014e07d805285fb00b40148976843b17c45ab843e842b024418f41af8a7a06ba108c33b128a298c16f8a7084031c241cb87c0816705440ef4087810e02cc372408786e2021a073c085014102ce1b586d8810f0dbc369406180c2017c09e404180820b4a008c215001e00d428c8201053e07fc101821d009a0844240847b011e042c3858765010e2b7404e80110eb6039c23d81ff040612043ab82c70a4a1d842f080b313aa1d0c0dc8a1903d2183a008c52b0a4a17fc0088061162909a626282c704d20d7210ecac30421080610a800f006a14ac28f85290a321494100844500a20134108847b011e042c59a808715ba02741e780d9027a018400e821d01ee18245874211842a146418d83f6840300d410a8211090a0bf40078201088a10ec240808f02162cd43b280870e921d3419581cb0be10cae024852b08d60cac09181410e961bc45a085fe888b0844561843b842a121421d43db88b206c2108c215001e00d418d83db088a042c59a808715ba149410a800f0eca1d3c01a82fd0a3e14a428c843504221ee43048243140205dc4da4445842a10ee28c83f7958203a21edc035042a0c6c17e8519158218143a7431b842a0c6a1c7c76306d61d721afc069027908c61b8836b0fb5085610a803504610cde0e58a1085270c9c35c426d82a6088a10ac055153611dc23d8055013e023409641a58736069410a85ad03a215fc136421584ea06945458b48833f0e5c0768612823f06fc4cb40c792a22582043c0870d8607fc33340878402080c32c400f818e021c0078441102d003e043847708ea031c00780350a32149459f8215023d05761c087bc823f0a4c08f4087818e021c00785190a4a1ddc59f80e900aa05740cf87a282bb05743ce8055167e1e3c235814306d6150c1af8197864e0b1c0cb83c881d7106c22340c7810e003c01a846b0a4a)))) (q (q (ReplayFast.packedGroup 6 0x17dc23e41d1864e0bea091c087024603545808180829b044c061814d03ba021c1cd853502820f142f585ab0bde185c10381d10cbe079436f41d1810e0e6c29a8141078a17b42fc81d112d5081e15c82bf07420d520f2c0870d9e131421a84df048a08941138089040e09dc12786b483bb021c1cd853502820f142f78617057a0afc256834b0c3213bc27883890d9e1b7c32f8435168d05361cd8141010e00641f782b9057a0afc0b38353036e12b430c84f1029a06cc0d8807d01aa1b7c32f8123848a0ba2061c26f0c82044c36986e707e20f841f783e902460774061412387661b9412485310416021c1f083e90cc6112421a824b0dc20794148804903521b2419482fb0246171c2e5861b06750a4615c82bb0bd1092e331843505760af429586c9058e28fc1228b4b0111030e13786410dca021c14880c31696092c04440c38dca09bc148864100260fa4386829301aa015454d80c28527021c125c13f035e092a148c42d05720aec02a85e882270dd4089426f875a0ea2125c2cd0d59092615d82bf098a131c1b041a985760af410a414d810e10f40b34087857e0da40d4814d010d05860b0869c84670bd452f421d83fe0222105c28f052a035434e41e588da11bc36480970d39021e043836903c9021e1d2808684130eb41d5864683cb0ae415f84bd06a5077613a827300b6068e140808882c307f4370415b81aa022410486a4829b0da4089c2bb057e08ca055c0ab0572077451b40ab8156044c092c18702fa262a089c0ab02ea08740b340bb88160492055c167036e00641f782bf017602ac06a8249036216942cc815b13ce06e451040ab8176053410381670242080c0fa811302c2068c05581990521068e05d82bf13ce056c2cd85a70495044e15d82bf0226279c0f289d68227102c01681130249058615f898b141a102c0ad8161024902ee0b3801307d208a411581a301aa080c05d866702e22bea0d1c167036e00641f78a890362262c0dc89f4817708ac0a6816702420afc10181a30332262c50680bb12dd068e15d81a30157059c0db801907de0afc20581b9024a16142c385990ab609bc5418a230156128c105426f82ce06dc00c83ef05760afc16e843714ea286c1ea80ab041706cc126820a829b059c0db81210026006415782b907d20aec15f8a5d14ce273c05584a304de0a4c114822b140e0fcc0b9819901aa29a40dc8203082a0ffc50a8437029a17f2149c2b904de273c15f8a670576297410381670242056c2cd8a910ab6169c01c8249140e0a440cc8a69082a0ffc1018436852319ac57f865484df0ae40c389ce843b2c040ff80d483cb07940ad421185720aec51e41e58b362a4401c419f847e1a2a0b3c19f02ce077615d8a4083b7151c16c82ed14f1068e4eb82dd13d5059e0cf8167033e0aec0d1419f8572273c17e8977033e0ae415f8a670152200a0cfc2b9033d06a615c83508347275c16c89de833f10145354167881600b4557818706cd059659f808882430ae415d821081eb1974163865a818b13342004039883200e2044c08906ee1b1a044c31f0112020c31d40898112153435f4089818a02243628531043a03543488295057a0afc1d78141073607941e285eb0be6144c14880f4818b035434882bb057a11ac239831d0d710226044837b0d7e14d41cd81210d7a13c40f280ed064a1aec0a083af01aa1a4414a83c5033e17ac06285e50d560e141bf84cd0c1e0d645808577080211bc361408981aa1a4415d82bd0112085435c412187422c9c0958b5281cb0aec15e80e481ab0d7c1bb854f166e1b1c06a81a302ca1b0c04b86b905760af433c828d08c6293c528831714a903560d183770a9e2cdc36381650d8614cc04b86b908da0ed431d82b9057a0afc03e86bd01da13c41cc81dd0cf2118c598862b0c4a15fc188806d07b2035435f81210aee08740b341a38a9e0ddc59b86c70c76099413782750d6619e40d4808503b505961bb854f166e1b1c31d816504de09d4359862f0cf105962a78377166e18ec58f86bf0c52068c36382b9057a0afc149845502ca17b43598ac500fa1af4227806d06210a4e59b8b1f0d7e025c149437785720af41d5830e86c31ab41e886d283a313c40e88506864b0dcc08e42d58a2a0aaa119c0cf06c10476265811c843b0aec15f84c7098a1aac1e886ba83cb0afc1b8836b0d8a0d8c35d416786f61b1201ec3a30079025e240809681eb1acc278807d0d79025e15d82bd012e0c92072c479063900f607a8b26802f005c01e82bb0826175404b8597029e189c546805f053a01442ff806916750326437831080cb20f40e6405f884e133c2b34017802e01942608180802f104c048816700a201941bc84c1017e00f415d809d03ca0b541f5842300be2a6400b8091013a021406480a307d6024404e806d00a208cc14b84fb01ca0c2418583f90aaa0e3c560852f0552099410e84dc83cb104c0b383790982079428b8abd158208ca0f2c41302ce0de426080bf007a0aec0f28091013a107c0488297019e0274030837700a210ec00e80af07c51376379876112d61d7a0f2c0cf0826024404e816700a201941bc80bf007a0aec26e829700c20f8c057801d0cca19a4327842f03c913762098091013a059c1bc84c1083f0214119437786ee2b32209c56d06ea15021f1c37515b5059e24a806586f2) (q (ReplayFast.packedGroup 6 0x57c0ad856f030a219c0e2883e82b716740eb815a82bf204c400880d03860e0c2df415b90aa0e0c42e4151820e22ca038c40709fe01c4160408982a6053c0444045808a1c0a08ac083075a052408b406b80d6117c0d8407b82560454039807b0219002618082d28003000400480bc80fb2d14185807c8027004c1fa414d8026057a04ac013012905260098b1c828b004c21f414180262a1a09fc01306b9014e0098052825b004c27d412380262c52090c0131681047e0098b42823b004c59d411b80262b72086c013151d0076009801c8217042c1b8836b0dad042e371836f0da103d60a9814f0b5d03161b580c481e302c412a40e187fe1402065c0cb01c103b61b580f081cb14d40d240c381ca030c360801903c612a2072c01903c613b2061c1f9003102ae3f0801881132bcc3294087819e07b200cc10b0032030c33780890d1e07fc055401981da03d4061808901060394043801905190396061866f01121a3c101869f0a8a0392076c0890d1e050c09f869b05ae18da043c6a70d3213c41d880890d1e14dc03680f5010e030c337828f02a605140a8811b08c21194231869f010618dc14680ed07320934086857b03fe06fc0e5857d0af22b1424a864f1326268430b85e50b6610b4220830b0c420a9c351852b0292136426a869308e20cea08dc0890d1e14dc03680870aa2020c31b40f5810e030c337815101ea03fe0dc833681eb054406ac11f138d021e061866f01121a3c13382710d1a021c35340c3810a02ca055cb0b0c9d02260a9814f01122bcc3444089967e0a0407a863701121a342a486a709e61a8c5a5869f0a72030c055814f0cde118c28186250b56093c06a8991045626da06ac0c30d462d2c34f85390156022434685490d4e13cc33784630a0618942d580d501eb054c141822281ab19bc044868d0c6e06e458940c384ca09b2055c4ad011b054c112408982a6054413b82d504b9006607f8018810f054c0a8827d09ed01d60098087009a2c5403a8b20810f004c050809f011a01d202fc42103322ba202dc25f04b611742e1403d8c4e017c307401b92c6294c08289748033054c0a884f904c5004e043803d0036059c1c0801b0032016c0918013040a12140b0812d0cc5006601e8165077e0064043801b02ce030c01e82b9057610c4132839f09c6089a00dc013007a080c0b240198236004e01e837f002605d400c80c3007a134c04383f100360ae415e82bf023a02ac10f807d011229144d88a370882102c01681590daa1b742c584bd0662179c2578a48815700f426980870156030c5144089810e030c10840138032035400983e901860f8415c82bb088e0e7a009c03d0a96004c1f48171010e0aec15f85f715f62b0404481f90d161a5407a869d0286150c19383c90bde178c1b18b050d2d03d60ae803c81ab004c00c83e902e2199c32a8afb0ca20aec2fb865b08e600f404382bf06c6057432e83190cc503162398318803300f4061808700320fbc57f8563019a03d406a8167018a06dc5808629011e06cc12c836481eb03d401e85630576030c04383e105720fa406a8a3d0332111a07ac03d010e0dfc090405b807a021c1f883e107de0fa40b3838100b5030e01e80c302c903561bf803c81870a94151829f007a021c15f80c303ba035423e836302ba03d432e865b0cc603c432840f581860354580803d0ac607e40cf40d5853e030c0ee803d057e0d8c06a837f011e0a7401e84d3010e00641f782bb02ce02ac55683fd036e03d455081f103662344516819d07e5035601e80c307c20fa427384468187015406a81eb034200f422080c281ab0354096c08f0b71048e0b2803c82370aec15e8329065a085436441138a4a040628b849681cb116424b403d86ee0ae415f803d06fa129a01ec03d03d6035600983e900aa2a6c09640c3818607d410186a081871a040fe8670812f015406d403d807a1bac08986db018614ec3368087086a025c323814101ca091406a86a903521b34078c473032d039626282bb057a0cac10a86cc812f19b404b8b330439025e0808687050e082408d403d8186044c29a8097007a039432f8395010e0aec15e80f10bd60f0c19382150cb503c62e981a90cb603d419384c90a9e1942072c03d0226039436c86df072a021c1f883e107de0fa4091808915fa17bc2e482050dd2053437b827104d607e407886b70c5e1a920a6c087057608fc3588a9b009217dc365819503a1048e14f8ac10506154c09140e587c20fa422480e5048a090c06a808916022b0428b85530c1e1abc0fd868a81cb0ae415d839e812f030c04b86350c8a044c31f814d086a050c122820500f2190c19380e50c79053631a80d5011218e40fd8b4b0c85025e06185350226021c0a0839b078a17bc30b809704ca09d413980d501122c0415585170aa6183c0a681a30c99053606a8123029a1a5c350868b04860cba0a6c087086a07ec16286ae8247056c0fd86e8812f030c08983f107c20fbc1f4814d02461b64078866b03ca1b2c04b86a503f2068a0f2c087073614d40a083c50bd6174c2f785c9064e0b1c26486a501aa0ba40ca819303a1048e0a6811301860fa41f08449010e0e6c29a8141078a17b42fc85eb0ba617bc2f185c90246197432681a3053e0ba420180cd01b601240ee865b064e09a40e8851109ae14120eec2bb012e) (ReplayFast.packedGroup 6 0x26b40bb89f8808b10840cc8044822f015400a40b5836202d427e40fb83fe07cc3d640e188b20a3205ac1b107b60f9405a40dd936205dc4fe40d3935e05dc4fd40d182fa061c4c440bf8ac6112420e860e8057112427e802b053206d200ac04d002900c6181838a802b00c400a834d008a0fac17880bd80ee02de08680de802b00c402283eb002a112c05b8b52817303ec07b801c802b00c402283eb022a1074210841b07ce0f9430780b701be0d241a08b4b092e145428e85450172021403a87e3062600541c683048173089411380f1051a008c109811e816f168c0864045881e0114223837f0a9602dc292821a816f011420780b580de111a057c40f064611e407540a785b6151a051c0d1016d01c614d80cd0045019e047802280c30184196832906461d52030c761064e0c8c3ab4045881e1122021c321048a1f5a01fc043007e008a001c00300890176001849a80b3000c03340498006052a01cc00300c100b6001842a8057000c3da4029800602ba013c0030a59008e001813c800b034c06f4003800600140118aeb077a0d5c3ff82d910510016001802b00462bac1dd83b9077a0b64175856d11a2001446e8aa5026a171444c85750b262d844674023804621640c388a68047216405a8002804300ec0cc8ad88007000c0108023061a0162012c10303a60092011c5290a36125c45c88c5091622e41de8aeb017e22d401188b7118a0c5c1fb879703962132011c05900060c2c010400580060d2c0104003804e0d5c013802301ba000c014817b07fe1fc45ab858d014615cc1a281a50009008e014802706ae00b445880391012008c2b8858b08d222ba01cc8b1004e000c294851b114e124409d402d804e0d5c57580bf000600a41ff818f01c217645ab858b0152179c01684d7096613fc0b3402387760ee408280230172222c054815f112500b646e802700060b8c47a40298052009c0018847109a00b4435816502c620041ab810507f615ac308402d826e0d3406f4029804e000c01487ef017e0b744284029826e012406d4027826e036c0b8802d0682009c42e8027007201740538070804f05c401682c3022e0d041a682cf004e229446e8829119e21dc014803902f212e2013c171005a0b0c08b8119004e00e405e805c804f00a42938137047605c40168341069a22a447e887b11f210240bc84ff02b205542c6858b0b1222cc2b985e70c0612c401381a3093a226c443886d04a6028c10f411982e200b41618117069a051a08bc19906fe2bda05ec0a702e200b41a6851b0a420e4c28480bd11d20c1c18484531596205205ec0a9076e0ef424f82b50c0e18342c1833506660e5c0cb40a782e200b41a6851b0a420e4c28482cf07760ee41de83830f9a1f5416388dd1052127c08c850b0c0d01c60b8802d069a146c29083930a1200e401682cf072604c442888550612045c0b0815a80bb00e40b8802d069a243441a849f10ce102415a84a5020a1834409858306120464473403980ba13fc01c886680bb00e40b8802d069a21aa01cc171005a0d3402e818500710176016830900e2127c27f883511ce02a4014805d023101c6016830902e20d3416783b707720ef446e88f511d20e0c18b87cb01060e6c158403982e200b41a682c306fe00e4458883701522d5c0ba817915ee220201cc02d058613fc41a80a900722d5c404817502f22bdc4024039839217d2016c18d072600b41aa80bd014e00e4015861f00e2228409782c1121901c6015861f07760ee409a86fd01460cf424e8071113d00e609b85270c3e08e402f8823106e208440e8407045600e41168818807312841dd83b90b7a17042c885990bce00e40c884af02ea028c26983df0679029e05e8393005a0d540c680a705be1fb2053c61f02a2029c16f87f282a31bf416f87fc817b0e4c01683550c3e209c4638897014e12840ce80bd0ae6184430388c4805b0544016819d904e00a4426402d805600b440c415182a221340a8882702e20d0c45e80a911462bac43684510ae221d42c5817908ce23120a8c19f033a102c116855d0b8a15d40ba817109c610341a18af702a206964368221073906760b8834310ba206405480bd0ae217040ce41a38386085a0cfc17106862bac228819d0b8a15d42c7819f081605640028151904605e440e400590da00140548150833f21745b08818833b2abc160840b10cd06361678851059e22d4205855d02e20b3c4528393026e0eec29383b902f2063443b87f508a2017c2cf823882e304dc06f415b87760ef42708712804f10240134147906a0acc0a3851b0a420e4c28483bb07720ef42028171068220dc40e882f09fe106424f815b09d61f520adc82f070620ac2b7830902b6207a0b8c51b0a420e4c284817109fe0674418415b82b6114c55a419d876e0eec0ce87d9078220b20cec3b7077a0dac0cbc2c70f9d058e24f84a102c621720c2c405081224320b8c90105c223d20b3c3bb0772227c2c988f882ab07540aa858b0b12179c30184b107ae2a520b2c86b00060e4c29485210a360edc1dc88590a12124443384ff090e020c2b041638c3e210a09dc13b091a027c0428083017e058c0b282e311b5059628d8521072614241db83b9039613fc0e083930a42146c2848867091213fc38d40bb885e10cc37a40b5816a02ea0b0c2ff1031057e2c988a882b7))) (q (q (ReplayFast.packedGroup 6 0xa3201ac067031100ae08b8623015d00563a2875304821da2008c069036606c407b847b01290026089823880030004047801101390006004800105922cfc25d400980020b2400a40018056139c004802b15f61084314808f053a00441648001036e026c2d084fd00a2019c023803380d206ca015c2c90056152c2728b3f02ba123c019832700221112015c2c9001213f400881b70056027200ac44b001100460048011059204c2008c2c9001200040db8011006a023c04f802f089600540f887ab012a10840248ae8806b023c14e862915f611ec21085a1004614340254015806a03aa008c2c9097601dc041807f036e02ac03680090002043401b80df0132005c09185f700220054005800d01ee1434146403780fe01dc0a0402b8ab206f2008c0e106b60c6a004c04f0012125425d82ad0021007e086801e8023013c00480370022125425d8ac10a2e152401f8297008202640db804d005e000413b8b59005607bc03b811c80830264017812100e60102008c1b7009e002424a84bb167e00443ee8037002e031c156819500c21112029c39b06d9013e02a8036805700240298181005500fe00c81f703e6199201bc495006e20cc01b804f052e002400081b704ee01640de4037806e013c5608517046e01dc03f862d023900de02781a100020a0c13b8285006e0a5c00481b700ee0c340d68aed0aaa014c01f817f0055014e05285f1091612340dc8a26807f00fc0b54037809e0a5c01b8009036e017413f81b907ca170c179404f8012068425d4009809e078c00c81b700122a82001c00305a1013e59b8053011e027404781b70002013c22c81f1102e078c00c80630ba20f9404f812315d2083c261822480a706dc0478001009e0e44146404f811e0a7412b8047004601fc02888328097095c088828c808f078c00c829d0356095c020c10d0045009e22d8026806f08bc0e5810f0ff624ec16e894280571d1c39d86f30ec203943b34009806a002200fc0f70045002600881270235000600080090baa007c0208065008e018c01b81b7011e2bec04981f1006a11fc25f804f088e00ac01b81b70012000404781f1006a2bec23f8065008e018c049801f009e111c2f885d50a3e016c25f8041039e014c4ed831713b90026023800103d2019400f802f00c606dc004849509ce10840cc804b09fa06ca004c065003e00040238063005e07a404a81e70012017c024855e801300040328041006e00240e789c505da0b8c05a400993e20bb417189d30012276a020c03707a5007e000801f00ca09b40db808f15da024c0f8851f006a03bc08d401f803e12540328037000201f40e7891513820bbc17289bb008226f203ec495123e278c17782e513a6276c020c3090081007e0008065006e007c03e81cf122a270417782e5016b26ec00489bc80fb108448f89e305de0b9417b8aef13b627b422183730c4d007e01b807d039e007c4e2407d923e278c17c89f080bb094402e891705f2274202ec2ed05de247202dc45f060a01141c3845f15be0114079825e808f00dc02380d480a71d5c0ff8b370f7d0116031845f15be01f418240418602010201bc001036e071c0dc81cb039225945088063006e023c0228afb03e21f2401a80eb0336013e28f826d005e013c029813f04bd011601b81cb038e07244b2800100b629340228a5512620c24172830105a6293a02dc05b0332295400b82d9149d016e49882ef14a900de0e581c70002078c0db8a5903160ffc02d85d5140a105c04781f10022134c01b85910bfa05a421b4037806e03e449884bf149d016e0e381cb14b206e450881c912ca00040f381e900b6293452a82e3149e0b4c1848a9880b70bb452a400986120022025c08f15d2025407b8070808f06ec0e789a4805700ac4e2403381f6016a00fc9c105f22452000c04b016a066c0db801f00ba011c0008032816b031400f81b7016a0172062c0ff009706dc00f806b0002011c4df82a9027a01741ad85c30a7a0f944e081a7009626f202ec1cd008f007c00081cb018a0174498813b028a011c0cd4145836e02d62e183dd00c602d209dc0c501ff0aa40d08495097503160e582a9036e007c0358001027a01741ad85c314a214f41f28a55034e293c025c317028e016a019c91513820bbc17289bb006626f2023c1b714aa0bbc1728a4d149e00ce019804700950176000883c80b7120c3a4404b8b86018c1f2805b035900ae17189bc803f000406a80ff0003071c0dd81cf00022692009c0130671003606c8022800306dc03581cf02760a840e3858110ca05141ad85c300c60f7422e800100ba0aa401584bb0e6a14ac2a587bd0e92009c016848f09961cfc062874a800306dc2c08063035a170c1f2813b038e073c0a282a1028e066c48f814b001a007c0b9896d0452091c2d485730aca0004025414b8b0206dc316805b84da00740b980f70432016a0a3c063035a09b4017804f00a6016c109801c80bb04ec0e381cf028a0aa425d802b0a960174249414582fa064c59e89910042247a015c13b05420aa403d84bb101615140158492827704ec0e381cf136d01ee136822700f6036c06f8121069a051403680990016008a09ec13b030e05f40c98195130e245401089c4827726a40e58a3080cb1604032413796520ada09ac139013904c659f8b4b089504be1a483128233) (ReplayFast.packedGroup 6 0xa6c01c8051003a008c01082390a4a001c1ba803d09ea00a40028085008a00d4187400d80aa08a402f81810112048a005ca9b0003000c042800300160264028804d000209b40078063003e0434006400f8002002c15480550076003a006c0150f91002e001800104da00da000c003010a002c14480550262001400b800b05122cfc2a482ad00aa04c414b80d904ee005402a800903020064001805101b2026402a804d000a0024096802b044a0d2c000801b00ea0192005c013000601b4144809900220014005800c8023000c02a80090065003602a8051009a00340088ae9001d00461f383eb0022130c0174013810a000e001826d013a04cc045808f01b6025c0918013041e0082009c09d0266000c045809701be0dfc048837506fa023c09c80050552002400980e8800715340014021846a08e4214818880070bc405080510fc6008403880030166047c3f18005062a083c02e40218fc6028406c802d0006001401083f700b6077a010c37f06ea000c002809d0272022c0488013801201841fb80130aae0f941f684d1004d000e1788031052e028402a8051009a1f8c002800906ea0dfc06c800d000600b42ed8ac10a2e00940458020804b05ac225831506220d2c19f8181009e0092018c2f1014201543f1800901b200c201ac34b0449006e2ca812900d1001600280830035001600d808500120a2402a8005003600ce02880190179001600d80850512006c04c8051009a00140468225044e00fc015c077003a008c14b851d0a4601ba00dc2f100360014112809d011e04bc01583ce80370bc4004828900aa006c028800506ea0dfc06c8341013a1f8c09a808b011e0244001808d044a047c1078213161a06b40c081bd004b16544298024806300b4074402594fa29dc4bc85f513b1006e2078046802b01545868ae9007600b41f28032800b0d3c1a680150106001200ac34d07960d3c1a384bd00ce130c20880e30012015402382a901c6014406f826d021a00c403b8057019a033c02a8009003601ec02c802500e600d41cd8053048a0052012c06b0092291a00dc009004a01cc01a8041065a006a020c2310086010452b4025945e26cc525897312be0ffc0124067897a0024208834d01c6015402383cb01be0334067813302560144065834f068e01fc11084c3166e05ac03c807b013a0a04184806703020e2c21e807480f301e403e818313de05e4507407f869a038c06f82f100a2015400480770186043203dc0cf021601ec018810c80f30e3c03c407d936628ac525897305ce1762023c4db008d01ee02c87d306de1f6416587d080f3260454089e9150a02a454e40758e561cb41ca873280a7014c100406783b2019a00fc299003d01ce21284aa80b3016438b871d072a1c52035c0730212041c4a5405980d60e6c1cb87e48037006c02c407392e228bc082895c808301043e2401b80e6006a001c5db000501ce0838109129901ae03587e8808309cc3f54035808200d4122823f0e0101be226828c80d70e643ef406988661e9a033c277166e2d62032ca6d051627ba030c3ab062900660008018801f0024074800f0b59017e14d8023165d006600c864903f619fa011c0ad0045016e035827910dd009e22b8026809f06dc027405994a6259c081897a809f01ac0de404981761c6421a86f280772d3401d8b0d011e07ba00bc0170091012e136814c808f02bc08b403181fa00c2016c29d00cd008611b811c801f0004007401386220c141d08314802308940788226801300240428495002600440ab802d022608f414d84210fc60082016c01102a6002410780748057077c12981e08023004c00840238162008a008c011010a0022008c0110012078424a802d022e14fc015402d8012077c24a805f15f600b201ac70704861bfa016c27b0191004e02a801181ce002616480010022004c066829b0c92002410780db00a2048c08f80390139004e008800116961c94016872104821cc42a5801300b22bec272805b0e3d00b6164802d0a8a00045a580110e4a12540258b110e4e00d4398842d02860c9c4428261098e2bdc05f8720805b0044000802d01ae1cb2016c00100221ccc025873116961c9424a842d06e2050c0238079086200b4394826b0e420834391404b80020044025844102ba1cb42a584e50e4e013c193808710a628ea02dc00116960044220872502ba1cb40a185430e4e013c07680870e51013e57187ff0c59012e00880010025011e0008b4b00221c9419382e90e4e0f3437640138a96126400985690c9100d61d3872c805b050c1b882e9035e1bb4132807a8043168401a4011851201440268175009600b424a802109fa13a4314808f002201c2016c1750096011c5a68051009a152c0608439004213a42d0862900ce00b422e80108097000400784b5009e1254026806500d22b8c5a5800100de012c08c805b00c101be06c81130475016e0ba802b05b226ac0bb89f6809f016c24a804d00ca01a457180010202013a034c175002e17da032c001001e01ba030c0d101a5017619f80a280b7049406e40598a96139c0b6404f86d204da025c3c70f2208fc3c0403f8532012a017c149007d004e23a84770025007e017801f0039012e05c800c8093029c02481db14ba0b8c5344049896e0b84119404788f605ba020c6f50dde0904378403f8172)) (q (ReplayFast.packedGroup 2 0xc026805101020a1c025400385120154004801905120134000805102290006004800300020a6c06680390016014402a800708960012003c0cd06fe03d405b40058006002c04c8001019a0a6c01c800500a202dc0a7800c800b000c00580990002033414d8039001a053c001800b0132013402a8001019a) (ReplayFast.packedGroup 0 0x2890002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15474 : (runProg 6 (evenMask 217) (s15474,get4 s15474 0) p15474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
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
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6036 u82 82),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1195 24),(R Z7340 u92 92),(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R u49 Z2546 49),Z3810⟩,⟨⟨(R u72 Z287 72),Z6292,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u90 Z1537 90),Z7833,(R u90 Z1537 90),(R u90 Z1537 90)⟩,(R u127 Z2852 127),Z4304⟩,⟨⟨Z671,Z6688,Z671,Z671⟩,(R Z1894 u38 38),Z3195,Z5125⟩,⟨⟨(R u24 Z977 24),(R Z7163 u74 74),(R u24 Z977 24),(R u24 Z977 24)⟩,(R u76 Z2287 76),Z3458,Z5350⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6120 u74 74),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1321 90),Z7474,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2624 113),Z3866⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z6448,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,(R u24 Z1617 24),(R u49 Z2921 49),Z4360⟩,⟨⟨(R u15 Z729 15),Z6776,(R u15 Z729 15),(R u15 Z729 15)⟩,(R Z2027 u104 104),(R u127 Z3255 127),Z5195⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z7198 u82 82),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,(R u106 (R u102 Z2379 102) 106),Z3572,Z5409⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6182 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1401,(R (R Z7668 u92 92) u104 104),Z1401,Z1401⟩,Z2691,Z4176⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z6560,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,(R (R Z1737 u38 38) u42 42),(R u90 Z3009 90),Z4542⟩,⟨⟨(R u15 Z762 15),Z6853,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u106 Z2164 106),(R u63 Z3273 63),Z5243⟩,⟨⟨Z1082,(R (R Z7241 u82 82) u104 104),Z1082,Z1082⟩,Z2465,Z3637,Z5746⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6220 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1497,(R Z7739 u118 118),Z1497,Z1497⟩,Z2762,Z4238⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z6616,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,(R u36 Z1823 36),Z3105,Z4712⟩,⟨⟨Z939,(R (R Z6980 u92 92) u118 118),Z939,Z939⟩,Z2237,Z3324,Z5307⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R Z7275 u82 82) u104 104),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,(R u113 Z2528 113),Z3706,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6056 u92 92),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1259 u26 26),(R Z7380 u104 104),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2550 49),Z3830⟩,⟨⟨(R u15 Z320 15),Z6336,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u90 Z1544 90),(R u24 Z2872 24),Z4318⟩,⟨⟨Z691,(R Z6704 u118 118),Z691,Z691⟩,(R u102 Z1957 102),(R Z3224 u118 118),Z5147⟩,⟨⟨(R u24 Z982 24),(R (R Z7181 u82 82) u104 104),(R u24 Z982 24),(R u24 Z982 24)⟩,Z2342,Z3491,Z5367⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6136 u74 74),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1341,(R Z7573 u92 92),Z1341,Z1341⟩,(R u113 Z2635 113),Z3875⟩,⟨⟨(R u1 Z415 1),(R Z6472 u92 92),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1653 u80 80) u88 88) u92 92),(R u113 Z2958 113),Z4368⟩,⟨⟨(R u15 Z741 15),Z6790,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u36 Z2036 36),(R u127 Z3260 127),Z5202⟩,⟨⟨Z1051,(R (R Z7227 u82 82) u92 92),Z1051,Z1051⟩,(R u102 Z2389 102),Z3586,Z5416⟩⟩,⟨⟨⟨Z141,(R Z6190 u82 82),Z141,Z141⟩,⟨(R Z1416 u26 26),(R Z7681 u92 92),(R Z1416 u26 26),(R Z1416 u26 26)⟩,(R Z2697 u100 100),Z4190⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6570,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u36 Z1772 36),(R u63 Z3037 63),Z4636⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6881 u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u106 Z2173 106),(R u127 Z3294 127),Z5260⟩,⟨⟨(R u24 Z1088 24),(R Z7247 u82 82),(R u24 Z1088 24),(R u24 Z1088 24)⟩,Z2479,Z3654,Z5825⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6230 u82 82),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1503,Z7760,Z1503,Z1503⟩,(R Z2778 u38 38),Z4246⟩,⟨⟨(R u15 Z620 15),Z6628,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u36 Z1828 36),(R Z3119 u92 92),Z4724⟩,⟨⟨Z960,(R (R Z7020 u104 104) u118 118),Z960,Z960⟩,Z2242,Z3376,Z5312⟩,⟨⟨Z1168,(R Z7283 u82 82),Z1168,Z1168⟩,(R u113 Z2532 113),Z3756,Z5871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6092,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1265 90),(R Z7442 u118 118),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2575 113),Z3848⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z6348,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,(R u63 (R u15 Z1569 15) 63),(R (R Z2906 u104 104) u118 118),Z4328⟩,⟨⟨Z705,(R Z6749 u82 82),Z705,Z705⟩,(R (R (R u102 Z1973 102) u104 104) u118 118),(R u63 Z3238 63),Z5179⟩,⟨⟨Z986,(R (R Z7186 u82 82) u118 118),Z986,Z986⟩,Z2347,Z3498,Z5371⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6152 u74 74),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1366,(R (R Z7641 u92 92) u118 118),Z1366,Z1366⟩,Z2665,Z3881⟩,⟨⟨(R u65 Z449 65),(R Z6492 u92 92),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2990 u26 26) u42 42),Z4464⟩,⟨⟨(R u79 Z750 79),(R Z6837 u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2095,(R u63 Z3265 63),Z5206⟩,⟨⟨Z1072,(R (R Z7233 u82 82) u92 92),Z1072,Z1072⟩,(R u63 (R u15 Z2417 15) 63),Z3613,Z5461⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z6200 u82 82),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1471,(R Z7710 u118 118),Z1471,Z1471⟩,(R u49 Z2706 49),Z4196⟩,⟨⟨(R u79 Z550 79),Z6584,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1813 u100 100),Z3068,Z4678⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6905 u82 82) u92 92),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u106 (R Z2184 u74 74) 106),(R u127 Z3298 127),Z5266⟩,⟨⟨(R u24 Z1092 24),(R Z7254 u82 82),(R u24 Z1092 24),(R u24 Z1092 24)⟩,(R u49 Z2509 49),Z3666,Z5853⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6244,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1515,(R Z7777 u104 104),Z1515,Z1515⟩,(R u63 Z2823 63),Z4256⟩,⟨⟨(R u79 Z646 79),(R Z6644 u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u36 Z1832 36),(R u63 Z3127 63),Z5062⟩,⟨⟨Z967,(R (R Z7107 u74 74) u92 92),Z967,Z967⟩,(R u36 Z2259 36),Z3417,Z5319⟩,⟨⟨(R Z1180 u88 88),(R (R Z7290 u82 82) u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2537 113),Z3761,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6104 u74 74) u82 82),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1273,(R Z7454 u104 104),Z1273,Z1273⟩,(R u49 Z2610 49),Z3861⟩,⟨⟨(R u72 Z380 72),Z6416,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u127 (R u79 Z1595 79) 127),(R (R Z2910 u88 88) u104 104),Z4350⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z6755 u82 82),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z2001,(R u127 Z3250 127),Z5190⟩,⟨⟨Z1006,(R Z7192 u82 82),Z1006,Z1006⟩,Z2358,Z3553,Z5395⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6170 u82 82),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1390 u92 92),(R Z7649 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2678,Z4132⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z6544 u104 104),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u113 (R u65 Z1695 65) 113),(R u106 Z3005 106),Z4524⟩,⟨⟨(R u79 Z754 79),Z6845,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2122,(R u63 Z3269 63),Z5218⟩,⟨⟨(R u24 Z1077 24),(R (R Z7237 u82 82) u92 92),(R u24 Z1077 24),(R u24 Z1077 24)⟩,(R u127 (R u79 Z2443 79) 127),Z3619,Z5605⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6208 u82 82) u104 104),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1490,(R Z7730 u118 118),Z1490,Z1490⟩,(R u113 Z2739 113),Z4212⟩,⟨⟨(R u76 Z600 76),(R Z6594 u118 118),(R u76 Z600 76),(R u76 Z600 76)⟩,(R u36 Z1819 36),Z3087,Z4688⟩,⟨⟨(R Z888 u26 26),(R (R Z6915 u82 82) u118 118),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2205,Z3317,Z5299⟩,⟨⟨Z1110,(R Z7262 u82 82),Z1110,Z1110⟩,(R u49 Z2524 49),Z3686,Z5859⟩⟩,⟨⟨⟨(R u102 Z283 102),Z6270,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1528,Z7788,Z1528,Z1528⟩,(R u127 Z2840 127),Z4272⟩,⟨⟨(R u79 Z657 79),(R Z6668 u118 118),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u36 Z1837 36),(R u127 Z3166 127),Z5077⟩,⟨⟨Z972,(R Z7142 u74 74),Z972,Z972⟩,(R u76 Z2278 76),Z3451,Z5325⟩,⟨⟨(R u24 Z1187 24),(R Z7334 u92 92),(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R u49 Z2542 49),Z3765,Z6016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6038,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1197 24),(R (R Z7341 u92 92) u118 118),(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R u49 Z2547 49),Z3813⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z6314,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R u90 Z1538 90),Z7834,(R u90 Z1538 90),(R u90 Z1538 90)⟩,Z2855,Z4306⟩,⟨⟨Z688,Z6692,Z688,Z688⟩,(R u102 Z1906 102),Z3199,Z5127⟩,⟨⟨Z979,(R (R Z7170 u74 74) u118 118),Z979,Z979⟩,Z2300,Z3460,Z5352⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6124 u74 74) u92 92),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92),Z7480,(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92)⟩,(R u113 Z2632 113),Z3868⟩,⟨⟨Z406,(R Z6456 u92 92),Z406,Z406⟩,(R u24 Z1623 24),(R u49 Z2932 49),Z4362⟩,⟨⟨(R u15 Z731 15),(R Z6777 u118 118),(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2028 u104 104),(R u127 Z3256 127),Z5196⟩,⟨⟨Z1023,(R Z7199 u82 82),Z1023,Z1023⟩,(R u102 Z2383 102),Z3575,Z5412⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6184 u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1403,(R (R Z7670 u92 92) u104 104),Z1403,Z1403⟩,(R Z2694 u100 100),Z4180⟩,⟨⟨Z512,(R Z6562 u118 118),Z512,Z512⟩,(R u106 (R u102 Z1755 102) 106),(R u106 (R u90 Z3010 90) 106),Z4544⟩,⟨⟨(R u15 Z768 15),(R Z6854 u118 118),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u106 Z2165 106),(R u63 Z3274 63),Z5244⟩,⟨⟨Z1083,(R Z7244 u82 82),Z1083,Z1083⟩,Z2475,Z3639,Z5748⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6222 u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1499,(R Z7749 u104 104),Z1499,Z1499⟩,Z2768,Z4240⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),Z6618,(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92)⟩,(R u36 Z1824 36),Z3111,Z4714⟩,⟨⟨Z940,(R Z6985 u104 104),Z940,Z940⟩,Z2238,Z3325,Z5308⟩,⟨⟨Z1129,(R (R (R Z7276 u82 82) u104 104) u118 118),Z1129,Z1129⟩,(R u113 Z2529 113),Z3719,Z5867⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6072,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1260 u26 26),(R (R Z7381 u104 104) u118 118),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2551 49),Z3831⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z6338,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,(R u90 Z1545 90),(R u24 Z2875 24),Z4320⟩,⟨⟨Z694,Z6708,Z694,Z694⟩,(R u102 Z1959 102),(R Z3225 u118 118),Z5167⟩,⟨⟨(R u24 Z983 24),(R Z7183 u82 82),(R u24 Z983 24),(R u24 Z983 24)⟩,Z2343,Z3493,Z5368⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6140 u74 74),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1343,(R Z7574 u92 92),Z1343,Z1343⟩,(R u113 Z2636 113),Z3878⟩,⟨⟨(R u1 Z426 1),(R Z6474 u92 92),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1656 u80 80) u88 88),Z2961,Z4428⟩,⟨⟨(R u79 Z747 79),(R Z6791 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2038,(R u127 Z3261 127),Z5203⟩,⟨⟨Z1063,(R (R Z7228 u82 82) u92 92),Z1063,Z1063⟩,(R u106 (R u102 Z2391 102) 106),Z3589,Z5443⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z6194 u82 82),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z7682 u92 92),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,(R Z2698 u100 100),Z4191⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6574 u104 104),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1782,(R u127 Z3050 127),Z4644⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6889 u74 74) u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u106 Z2174 106),(R u127 Z3295 127),Z5262⟩,⟨⟨(R u24 Z1089 24),(R Z7248 u82 82),(R u24 Z1089 24),(R u24 Z1089 24)⟩,(R (R Z2502 u80 80) u104 104),Z3656,Z5828⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6232 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1504,(R Z7761 u118 118),Z1504,Z1504⟩,Z2806,Z4248⟩,⟨⟨(R u15 Z621 15),(R Z6636 u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u36 Z1829 36),(R Z3120 u92 92),Z4732⟩,⟨⟨Z964,(R Z7034 u118 118),Z964,Z964⟩,(R u36 Z2247 36),Z3378,Z5314⟩,⟨⟨(R Z1176 u88 88),(R Z7284 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2533 113),Z3758,Z5872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6096 u118 118),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1267 90),(R Z7446 u104 104),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R (R Z2593 u82 82) u118 118),Z3854⟩,⟨⟨(R u79 Z340 79),(R Z6404 u92 92),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u63 (R u15 Z1572 15) 63),(R (R Z2907 u88 88) u118 118),Z4338⟩,⟨⟨Z717,(R (R Z6752 u82 82) u92 92),Z717,Z717⟩,(R (R (R u102 Z1974 102) u104 104) u118 118),(R u63 Z3247 63),Z5182⟩,⟨⟨(R u24 Z987 24),(R Z7189 u82 82),(R u24 Z987 24),(R u24 Z987 24)⟩,Z2348,Z3500,Z5372⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6160 u74 74),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1381,(R Z7643 u92 92),Z1381,Z1381⟩,(R u36 Z2666 36),Z3885⟩,⟨⟨(R u65 Z450 65),Z6512,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2991 u26 26) u42 42),Z4472⟩,⟨⟨(R u79 Z751 79),Z6839,(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2107 u42 42),(R u63 Z3266 63),Z5207⟩,⟨⟨Z1074,(R (R Z7234 u82 82) u92 92),Z1074,Z1074⟩,(R u63 (R u15 Z2420 15) 63),Z3615,Z5462⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z6202 u82 82),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1478,(R Z7714 u104 104),Z1478,Z1478⟩,(R u49 Z2707 49),Z4202⟩,⟨⟨(R u79 Z551 79),Z6588,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1814 u100 100),Z3071,Z4680⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6906 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u106 (R Z2186 u74 74) 106),(R u127 Z3299 127),Z5267⟩,⟨⟨Z1093,(R (R Z7255 u82 82) u118 118),Z1093,Z1093⟩,(R u49 Z2511 49),Z3680,Z5855⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z6248 u92 92),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1516,(R Z7779 u104 104),Z1516,Z1516⟩,(R u63 Z2826 63),Z4269⟩,⟨⟨(R u79 Z647 79),(R (R Z6646 u104 104) u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u36 Z1834 36),(R u63 Z3128 63),Z5070⟩,⟨⟨Z969,(R (R Z7114 u74 74) u92 92),Z969,Z969⟩,(R u106 Z2271 106),Z3418,Z5321⟩,⟨⟨(R u24 Z1183 24),(R (R Z7292 u82 82) u118 118),(R u24 Z1183 24),(R u24 Z1183 24)⟩,(R u113 Z2539 113),Z3762,Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6106 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1274,Z7456,Z1274,Z1274⟩,(R u113 Z2621 113),Z3862⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z6428,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,(R u127 (R u79 Z1598 79) 127),(R (R (R Z2911 u88 88) u104 104) u118 118),Z4354⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z6757 u82 82) u104 104),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z2002,(R u127 Z3251 127),Z5191⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z7193 u82 82),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,Z2364,Z3555,Z5404⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6172 u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1392 u92 92),(R (R Z7653 u92 92) u104 104),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2684,Z4148⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z6546,(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,(R u113 (R u65 Z1701 65) 113),(R u90 Z3006 90),Z4532⟩,⟨⟨(R u79 Z755 79),(R Z6846 u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2125,(R u63 Z3270 63),Z5219⟩,⟨⟨(R u24 Z1078 24),(R Z7238 u82 82),(R u24 Z1078 24),(R u24 Z1078 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3620,Z5648⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6210 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1494,(R Z7734 u104 104),Z1494,Z1494⟩,(R u113 Z2743 113),Z4224⟩,⟨⟨(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),(R Z6596 u118 118),(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92)⟩,(R u36 Z1820 36),Z3092,Z4692⟩,⟨⟨(R Z889 u26 26),(R Z6944 u118 118),(R Z889 u26 26),(R Z889 u26 26)⟩,Z2212,Z3320,Z5300⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R (R Z7263 u82 82) u118 118),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R u113 Z2525 113),Z3697,Z5860⟩⟩,⟨⟨⟨(R u72 Z284 72),Z6272,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u90 Z1531 90),(R Z7794 u118 118),(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u127 Z2841 127),Z4298⟩,⟨⟨(R u79 Z658 79),Z6670,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u36 Z1843 36),Z3177,Z5085⟩,⟨⟨Z974,(R (R Z7154 u74 74) u104 104),Z974,Z974⟩,(R u106 Z2280 106),Z3452,Z5326⟩,⟨⟨(R u24 Z1189 24),(R (R Z7336 u92 92) u104 104),(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u49 Z2543 49),Z3774,Z6018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6040,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1200 24),(R Z7351 u118 118),(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u49 Z2548 49),Z3823⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R Z6322 u104 104),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u90 Z1539 90),Z7843,(R u90 Z1539 90),(R u90 Z1539 90)⟩,Z2859,Z4308⟩,⟨⟨Z689,(R Z6696 u118 118),Z689,Z689⟩,Z1923,Z3200,Z5143⟩,⟨⟨Z980,(R (R Z7176 u82 82) u92 92),Z980,Z980⟩,Z2318,Z3488,Z5360⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6130 u74 74),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92),(R Z7481 u118 118),(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92)⟩,(R u113 Z2633 113),Z3873⟩,⟨⟨(R u1 Z408 1),(R Z6460 u92 92),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u24 Z1624 24),(R u113 Z2946 113),Z4364⟩,⟨⟨(R u15 Z732 15),Z6783,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2029,(R u127 Z3257 127),Z5197⟩,⟨⟨Z1025,(R (R Z7200 u82 82) u118 118),Z1025,Z1025⟩,(R u106 (R u102 Z2385 102) 106),Z3581,Z5413⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6186 u82 82) u92 92),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,(R Z7673 u92 92),Z1412,Z1412⟩,Z2695,Z4184⟩,⟨⟨(R u15 Z531 15),(R Z6564 u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1765,(R u63 Z3024 63),Z4548⟩,⟨⟨Z811,(R Z6864 u104 104),Z811,Z811⟩,(R u106 Z2167 106),(R u127 Z3292 127),Z5246⟩,⟨⟨Z1086,(R Z7245 u82 82),Z1086,Z1086⟩,Z2477,Z3641,Z5750⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6226 u82 82) u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1500,(R Z7751 u104 104),Z1500,Z1500⟩,Z2771,Z4242⟩,⟨⟨Z618,Z6620,Z618,Z618⟩,(R u36 Z1825 36),Z3114,Z4716⟩,⟨⟨Z941,(R Z6990 u118 118),Z941,Z941⟩,Z2240,Z3357,Z5310⟩,⟨⟨(R u24 Z1130 24),(R (R Z7277 u82 82) u104 104),(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u113 Z2530 113),Z3733,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1262 90),Z7383,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2569 113),Z3842⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z6340,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,Z1550,(R u24 Z2878 24),Z4322⟩,⟨⟨Z695,(R Z6712 u118 118),Z695,Z695⟩,(R u102 Z1968 102),Z3226,Z5169⟩,⟨⟨Z984,(R Z7184 u82 82),Z984,Z984⟩,Z2344,Z3495,Z5369⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6144 u74 74) u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1362,Z7600,Z1362,Z1362⟩,Z2647,Z3879⟩,⟨⟨(R u65 Z446 65),(R Z6476 u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1657 u80 80) u88 88) u92 92),Z2965,Z4456⟩,⟨⟨(R u79 Z748 79),(R (R Z6822 u92 92) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u36 Z2047 36),(R u127 Z3263 127),Z5204⟩,⟨⟨Z1070,(R (R Z7229 u82 82) u92 92),Z1070,Z1070⟩,(R u106 (R u102 Z2392 102) 106),Z3595,Z5456⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z6196 u82 82),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1447,(R Z7695 u118 118),Z1447,Z1447⟩,(R Z2699 u100 100),Z4192⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6576 u104 104),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1783,(R u127 Z3051 127),Z4648⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6894 u74 74) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u106 Z2176 106),(R u127 Z3296 127),Z5264⟩,⟨⟨(R u24 Z1090 24),(R (R Z7250 u82 82) u104 104),(R u24 Z1090 24),(R u24 Z1090 24)⟩,(R (R Z2504 u80 80) u104 104),Z3658,Z5831⟩⟩,⟨⟨⟨Z247,Z6234,Z247,Z247⟩,⟨Z1508,Z7763,Z1508,Z1508⟩,(R u63 Z2814 63),Z4252⟩,⟨⟨(R u15 Z622 15),(R Z6640 u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u36 Z1830 36),(R Z3122 u92 92),Z5057⟩,⟨⟨Z965,(R (R (R Z7051 u74 74) u82 82) u118 118),Z965,Z965⟩,Z2248,Z3412,Z5315⟩,⟨⟨(R Z1177 u88 88),(R (R Z7285 u82 82) u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2534 113),Z3759,(R Z5960 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1268 90),Z7448,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u49 Z2597 49),Z3858⟩,⟨⟨(R u79 Z343 79),Z6410,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u63 (R u15 Z1573 15) 63),(R (R (R Z2908 u88 88) u104 104) u118 118),Z4340⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z6753 u82 82),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,(R (R (R u102 Z1976 102) u104 104) u118 118),(R u127 Z3248 127),Z5185⟩,⟨⟨(R u24 Z988 24),(R (R Z7190 u82 82) u92 92),(R u24 Z988 24),(R u24 Z988 24)⟩,Z2351,Z3517,Z5393⟩⟩,⟨⟨⟨Z88,(R (R Z6164 u74 74) u118 118),Z88,Z88⟩,⟨(R Z1388 u92 92),(R (R Z7645 u92 92) u104 104),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u36 Z2667 36),Z4124⟩,⟨⟨(R u65 Z452 65),Z6536,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u106 Z2994 106),Z4496⟩,⟨⟨(R u79 Z752 79),(R Z6841 u104 104),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2108 u42 42),(R u63 Z3267 63),Z5211⟩,⟨⟨Z1075,(R (R Z7235 u82 82) u92 92),Z1075,Z1075⟩,(R u63 (R u15 Z2421 15) 63),Z3616,Z5463⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z6204 u82 82),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1479,(R (R Z7716 u104 104) u118 118),Z1479,Z1479⟩,(R u49 Z2719 49),Z4204⟩,⟨⟨(R u79 Z555 79),Z6590,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1815 u100 100),Z3075,Z4684⟩,⟨⟨(R Z886 u26 26),(R (R Z6910 u82 82) u104 104),(R Z886 u26 26),(R Z886 u26 26)⟩,(R u106 (R Z2187 u74 74) 106),(R u127 Z3300 127),Z5288⟩,⟨⟨Z1094,(R (R Z7258 u82 82) u104 104),Z1094,Z1094⟩,(R u49 Z2515 49),Z3683,Z5856⟩⟩,⟨⟨⟨(R u72 Z276 72),Z6256,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1520,Z7782,Z1520,Z1520⟩,(R u127 Z2834 127),Z4270⟩,⟨⟨(R u79 Z648 79),(R Z6652 u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u36 Z1835 36),(R u63 Z3140 63),Z5071⟩,⟨⟨Z970,(R (R Z7121 u74 74) u104 104),Z970,Z970⟩,(R u106 (R u76 Z2272 76) 106),Z3420,Z5323⟩,⟨⟨(R u24 Z1184 24),Z7302,(R u24 Z1184 24),(R u24 Z1184 24)⟩,(R u113 Z2540 113),Z3763,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6108 u74 74),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1277,(R Z7471 u104 104),Z1277,Z1277⟩,(R u113 Z2622 113),Z3863⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z6440,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,(R u127 (R u79 Z1599 79) 127),Z2912,Z4356⟩,⟨⟨(R u15 Z727 15),(R Z6761 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,(R Z2024 u104 104),(R u127 Z3252 127),Z5192⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z7195 u82 82) u104 104),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,(R (R Z2374 u38 38) u42 42),Z3560,Z5405⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6174 u82 82),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,(R Z7655 u92 92),Z1393,Z1393⟩,Z2686,Z4160⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z6548,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,(R u113 (R u65 Z1704 65) 113),(R u106 (R u90 Z3007 90) 106),Z4536⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z6849 u104 104),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,Z2135,(R u63 Z3271 63),Z5220⟩,⟨⟨(R u24 Z1079 24),(R Z7239 u82 82),(R u24 Z1079 24),(R u24 Z1079 24)⟩,(R u127 (R u79 Z2447 79) 127),Z3632,Z5662⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6212 u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1495,Z7736,Z1495,Z1495⟩,(R u113 Z2744 113),Z4232⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z6600,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,(R u36 Z1821 36),Z3094,Z4700⟩,⟨⟨Z917,(R Z6971 u92 92),Z917,Z917⟩,Z2214,Z3322,Z5301⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z7270 u82 82) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,(R u113 Z2526 113),Z3703,Z5862⟩⟩,⟨⟨⟨(R u72 Z285 72),Z6276,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u90 Z1533 90),Z7795,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u127 Z2847 127),Z4300⟩,⟨⟨(R u79 Z659 79),Z6672,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1871,Z3182,Z5091⟩,⟨⟨(R u24 Z975 24),(R (R Z7155 u74 74) u104 104),(R u24 Z975 24),(R u24 Z975 24)⟩,(R u106 (R u76 Z2281 76) 106),Z3454,Z5341⟩,⟨⟨(R u24 Z1191 24),(R Z7338 u92 92),(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R u49 Z2544 49),Z3793,Z6028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6044,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1235,Z7357,Z1235,Z1235⟩,(R u49 Z2549 49),Z3829⟩,⟨⟨Z300,Z6328,Z300,Z300⟩,(R u90 Z1543 90),Z2871,Z4312⟩,⟨⟨Z690,(R Z6702 u118 118),Z690,Z690⟩,(R u102 Z1955 102),Z3201,Z5146⟩,⟨⟨(R u24 Z981 24),(R Z7177 u82 82),(R u24 Z981 24),(R u24 Z981 24)⟩,Z2339,Z3489,Z5365⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6132 u74 74),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92),(R Z7486 u118 118),(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92)⟩,(R u113 Z2634 113),Z3874⟩,⟨⟨(R u1 Z414 1),(R (R Z6468 u92 92) u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1629,(R u113 Z2947 113),Z4366⟩,⟨⟨(R u15 Z735 15),(R Z6786 u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u36 Z2035 36),(R u127 Z3258 127),Z5200⟩,⟨⟨Z1046,(R Z7201 u82 82),Z1046,Z1046⟩,(R u102 Z2388 102),Z3582,Z5415⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6188 u82 82) u92 92),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z7679 u92 92),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,(R Z2696 u100 100),Z4188⟩,⟨⟨(R Z536 u12 12),Z6568,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u36 Z1770 36),(R u63 Z3025 63),Z4552⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6866 u104 104),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u106 Z2170 106),(R u127 Z3293 127),Z5255⟩,⟨⟨(R u24 Z1087 24),(R (R Z7246 u82 82) u118 118),(R u24 Z1087 24),(R u24 Z1087 24)⟩,Z2478,Z3652,Z5824⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6228 u82 82) u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1502,Z7754,Z1502,Z1502⟩,(R Z2776 u38 38),Z4244⟩,⟨⟨(R u15 Z619 15),(R Z6624 u118 118),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u36 Z1826 36),Z3118,Z4720⟩,⟨⟨Z949,(R Z7018 u104 104),Z949,Z949⟩,Z2241,Z3375,Z5311⟩,⟨⟨Z1167,(R Z7278 u82 82),Z1167,Z1167⟩,(R u113 Z2531 113),Z3745,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6088,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1264 90),Z7392,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2570 113),Z3847⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z6344 u118 118),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,(R u63 (R u15 Z1563 15) 63),Z2880,Z4326⟩,⟨⟨Z697,(R Z6748 u82 82),Z697,Z697⟩,(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z3227 u118 118),Z5171⟩,⟨⟨Z985,(R Z7185 u82 82),Z985,Z985⟩,Z2345,Z3496,Z5370⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6148 u74 74),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1364,(R Z7639 u92 92),Z1364,Z1364⟩,(R u36 Z2664 36),Z3880⟩,⟨⟨(R u65 Z447 65),(R (R Z6488 u92 92) u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1659,(R (R Z2989 u26 26) u42 42),Z4460⟩,⟨⟨(R u79 Z749 79),(R Z6826 u92 92),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2083,Z3264,Z5205⟩,⟨⟨Z1071,(R (R (R Z7231 u82 82) u92 92) u104 104),Z1071,Z1071⟩,(R u63 (R u15 Z2411 15) 63),Z3596,Z5460⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z6198 u82 82),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1470,(R Z7703 u118 118),Z1470,Z1470⟩,Z2700,Z4194⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6580,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R Z1812 u100 100),(R u127 Z3063 127),Z4676⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6902 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2179 106),(R u127 Z3297 127),Z5265⟩,⟨⟨(R u24 Z1091 24),(R Z7252 u82 82),(R u24 Z1091 24),(R u24 Z1091 24)⟩,(R (R Z2505 u80 80) u104 104),Z3661,Z5834⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6242,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1510,(R Z7766 u118 118),Z1510,Z1510⟩,(R u63 Z2815 63),Z4254⟩,⟨⟨(R u79 Z645 79),(R Z6642 u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u36 Z1831 36),Z3124,Z5060⟩,⟨⟨Z966,(R Z7063 u74 74),Z966,Z966⟩,(R u36 Z2250 36),Z3415,Z5316⟩,⟨⟨(R Z1179 u88 88),(R Z7287 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2535 113),Z3760,(R Z5964 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6102 u74 74) u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1271 90),Z7450,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u49 Z2598 49),Z3860⟩,⟨⟨(R u79 Z346 79),Z6412,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u127 (R u79 Z1589 79) 127),(R (R (R Z2909 u88 88) u104 104) u118 118),Z4348⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z6754 u82 82),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z1978,(R u127 Z3249 127),Z5188⟩,⟨⟨(R u24 Z989 24),(R Z7191 u82 82),(R u24 Z989 24),(R u24 Z989 24)⟩,Z2352,Z3524,Z5394⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6168 u74 74),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1389 u92 92),(R Z7647 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2669,Z4130⟩,⟨⟨(R Z455 u74 74),Z6540,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u49 (R u1 Z1679 1) 49),(R u90 Z2995 90),Z4508⟩,⟨⟨(R u79 Z753 79),Z6843,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u106 Z2112 106),(R u63 Z3268 63),Z5214⟩,⟨⟨Z1076,(R (R (R Z7236 u82 82) u92 92) u118 118),Z1076,Z1076⟩,(R u127 (R u79 Z2437 79) 127),Z3618,Z5604⟩⟩,⟨⟨⟨Z194,(R (R Z6206 u82 82) u104 104),Z194,Z194⟩,⟨Z1481,Z7723,Z1481,Z1481⟩,(R u113 Z2738 113),Z4210⟩,⟨⟨(R u79 Z557 79),Z6592,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1817,Z3086,Z4686⟩,⟨⟨Z887,(R Z6914 u82 82),Z887,Z887⟩,Z2191,Z3316,Z5289⟩,⟨⟨Z1095,(R Z7260 u82 82),Z1095,Z1095⟩,(R u49 Z2518 49),Z3684,Z5857⟩⟩,⟨⟨⟨(R u102 (R u72 Z277 72) 102),Z6260,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R u90 Z1527 90),Z7784,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u127 Z2837 127),Z4271⟩,⟨⟨(R u79 Z656 79),Z6664,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u36 Z1836 36),(R u127 Z3154 127),Z5073⟩,⟨⟨(R u24 Z971 24),(R Z7132 u74 74),(R u24 Z971 24),(R u24 Z971 24)⟩,(R u76 Z2275 76),Z3427,Z5324⟩,⟨⟨(R u24 Z1186 24),(R Z7333 u92 92),(R u24 Z1186 24),(R u24 Z1186 24)⟩,Z2541,Z3764,(R Z6004 u104 104)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6112 u74 74),Z35,Z35⟩,⟨Z1287,(R (R Z7472 u104 104) u118 118),Z1287,Z1287⟩,(R u113 Z2623 113),Z3864⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z6444 u118 118),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,Z1606,(R u49 Z2920 49),Z4358⟩,⟨⟨(R u15 Z728 15),(R (R Z6762 u82 82) u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,(R Z2025 u104 104),(R u127 Z3254 127),Z5193⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z7197 u82 82),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R u102 Z2376 102),Z3561,Z5406⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6176 u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1399,(R Z7657 u92 92),Z1399,Z1399⟩,Z2688,Z4168⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z6556,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u113 (R u65 Z1705 65) 113),(R u106 Z3008 106),Z4540⟩,⟨⟨(R u15 Z761 15),Z6851,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u106 Z2163 106),(R u63 Z3272 63),Z5236⟩,⟨⟨(R u24 Z1080 24),(R Z7240 u82 82),(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2454,Z3635,Z5729⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6218 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1496,Z7738,Z1496,Z1496⟩,(R u113 Z2745 113),Z4236⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),(R Z6602 u104 104),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92)⟩,(R u36 Z1822 36),Z3096,Z4704⟩,⟨⟨Z938,(R Z6978 u92 92),Z938,Z938⟩,Z2236,Z3323,Z5304⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R Z7273 u82 82) u104 104),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,(R u113 Z2527 113),Z3704,Z5864⟩⟩,⟨⟨⟨(R u102 (R u72 Z286 72) 102),(R Z6286 u118 118),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1536,(R Z7824 u104 104),Z1536,Z1536⟩,(R u127 Z2850 127),Z4302⟩,⟨⟨(R u79 Z660 79),Z6680,(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1892 u38 38),Z3194,Z5116⟩,⟨⟨(R u24 Z976 24),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u24 Z976 24),(R u24 Z976 24)⟩,(R u106 (R u76 Z2284 76) 106),Z3456,Z5349⟩,⟨⟨(R u24 Z1193 24),(R Z7339 u92 92),(R u24 Z1193 24),(R u24 Z1193 24)⟩,(R u49 Z2545 49),Z3794,(R Z6034 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15474 ok15474)

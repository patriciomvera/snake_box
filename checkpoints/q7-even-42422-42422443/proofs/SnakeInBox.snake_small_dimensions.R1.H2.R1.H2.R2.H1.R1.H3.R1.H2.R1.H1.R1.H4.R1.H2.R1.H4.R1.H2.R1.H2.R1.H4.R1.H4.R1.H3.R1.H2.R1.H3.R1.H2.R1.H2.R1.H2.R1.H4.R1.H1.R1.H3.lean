import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s23812 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810737552788455440) (lf 90117) (lf 90117)) (node (lf 10920940896786378440740) (lf 810743596881182766) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 893003) (lf 1099005865245966440) (lf 893003) (lf 893003)) (node (lf 139104933028069) (lf 8560090982201348735014) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885787659) (lf 1135012670153392192) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 9150485880549023481910) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331868874) (lf 9002893888271801679880) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389566525) (lf 8707746009480191049784) (lf 8389566525) (lf 8389566525))) (node (node (lf 14161436819) (lf 837755296490520604) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 1117024657037197396) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906709733) (lf 8707773006888699510796) (lf 15906709733) (lf 15906709733)) (lf 3457297)) (node (node (lf 1269903) (lf 9298275991627431346204) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 909832139095752740) (lf 614467) (lf 614467)) (node (lf 139104396091627) (lf 1099005860212703252) (lf 139104396091627) (lf 139104396091627)) (lf 3424585))) (node (node (node (lf 1597579) (lf 981874339434151964) (lf 1597579) (lf 1597579)) (node (lf 1941675) (lf 1080959575597416494) (lf 1941675) (lf 1941675)) (node (lf 16174932169) (lf 801715503818244104) (lf 16174932169) (lf 16174932169)) (node (lf 16712130803) (lf 8560172046994641551398) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957195) (lf 1135026963804553306) (lf 1140957195) (lf 1140957195)) (node (lf 64325255864357) (lf 1116994970223018042) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256157) (lf 945832893064839180) (lf 6510256157) (lf 6510256157)) (node (lf 2105595) (lf 1062958370958917692) (lf 2105595) (lf 2105595))) (node (node (lf 1761431) (lf 6715425576528734748700) (lf 1761431) (lf 1761431)) (node (lf 67623924949035) (lf 860280996443275272) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040927463) (lf 1062939679260966932) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 12953329821) (lf 981883680853491752) (lf 12953329821) (lf 12953329821)) (node (lf 47834058006599) (lf 860285396771553322) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194343) (lf 7305712384087305895972) (lf 16175194343) (lf 16175194343)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 10939531304) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 9297996781644673400884) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 8560027915313891016712) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259417144) (lf 7305793452179133595690) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301985295) (lf 837748699420753936) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 105559559405632) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922144) (lf 7305658327697637818380) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067521) (lf 9002956971651933814852) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 7084387479601361141788) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 860288693293219852) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803303) (lf 909824986230177812) (lf 136905372803303) (lf 136905372803303)) (lf 3195187)) (node (node (lf 10773348927599102173218) (lf 1080966172666970152) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 57729259970569) (lf 1098983324385181746) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194349) (lf 945846087204700196) (lf 16175194349) (lf 16175194349)) (lf 3309933))) (node (node (node (lf 13355901063) (lf 864791194952532022) (lf 13355901063) (lf 13355901063)) (node (lf 92484965266054652776169490) (lf 1135006070466052148) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248573974) (lf 9002812823478508863496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 9002893911361545863218) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731940489) (lf 7084387473004291375120) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 109957605916744) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 8707691942095406694412) (lf 1990891) (lf 1990891)) (lf 3219847)) (node (node (lf 87971467575436) (lf 9150485866255372320796) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564855) (lf 105015708942356) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 134148203708436) (lf 16040960235) (lf 16040960235)) (lf 3375425)) (node (node (lf 127005875298439) (lf 119852807913512) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638012041) (lf 945863686705791044) (lf 15638012041) (lf 15638012041)) (node (lf 16443662515) (lf 9002920925262728740900) (lf 16443662515) (lf 16443662515)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 927831143100301328) (lf 155659) (lf 155659)) (node (lf 10994520702000933650442) (lf 7084387489496965791790) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 565261) (lf 6124949611188743929864) (lf 565261) (lf 565261)) (node (lf 1135043461982863588) (lf 7231952430489609371686) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 80396297311661228071944203) (lf 1080973872671359048) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339638579221) (lf 1116992771199860790) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510305365) (lf 8707773004689676255240) (lf 6510305365) (lf 6510305365)) (node (lf 1153060609606975724) (lf 8707773031077955321912) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182981046450943836164) (lf 981870486713860124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639157) (lf 1080983764853325914) (lf 12416639157) (lf 12416639157)) (node (lf 16443613413) (lf 8707908114877520871436) (lf 16443613413) (lf 16443613413)) (lf 3277077)) (node (node (lf 1564823) (lf 864786790262095912) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1098983323445657636) (lf 1663171) (lf 1663171)) (node (lf 16175177957) (lf 747687702123823140) (lf 16175177957) (lf 16175177957)) (lf 3490127))) (node (node (node (lf 872488965) (lf 1134996726765027356) (lf 872488965) (lf 872488965)) (node (lf 1941645) (lf 1116988373153349678) (lf 1941645) (lf 1941645)) (node (lf 13826064528) (lf 891787497707831304) (lf 13826064528) (lf 13826064528)) (node (lf 16577880279) (lf 9002902911963730853926) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940491) (lf 1135039058432458864) (lf 9731940491) (lf 9731940491)) (node (lf 64325524299797) (lf 1135009369001033786) (lf 64325524299797) (lf 64325524299797)) (node (lf 1024085) (lf 6125057699778824273932) (lf 1024085) (lf 1024085)) (node (lf 2056439) (lf 1044950569250865212) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 810733700471226396) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 882810539452432392) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 91263491948564) (lf 16040911015) (lf 16040911015)) (lf 3522857)) (node (node (lf 303139) (lf 837769590141796392) (lf 303139) (lf 303139)) (node (lf 113812943986823) (lf 945860936517435434) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943791) (lf 9002812838871671652388) (lf 16040943791) (lf 16040943791)) (lf 3539297))) (node (node (node (lf 882795696314450053) (lf 136350381572136) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1581231) (lf 864790090944610356) (lf 1581231) (lf 1581231)) (node (lf 5704933445) (lf 747672308961034248) (lf 5704933445) (lf 5704933445)) (node (lf 136905775554745) (lf 8707908131370195288106) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222795) (lf 79171279978512) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 963875879816708160) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 8707610877302113878028) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 8707908146763358076998) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 8855274910680699322396) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 891817738975625228) (lf 68723839311901) (lf 68723839311901)) (node (lf 9150666052579048063176) (lf 882806686598234132) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359031)) (node (node (lf 12148056197) (lf 927847081589604392) (lf 12148056197) (lf 12148056197)) (node (lf 1646791) (lf 1062954527768805432) (lf 1646791) (lf 1646791)) (node (lf 1974509) (lf 7305793448880598712356) (lf 1974509) (lf 1974509)) (lf 3457393))) (node (node (node (lf 22541129293831) (lf 1080963977066709046) (lf 22541129293831) (lf 22541129293831)) (node (lf 102816619602099) (lf 1116991671688233012) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430036119) (lf 8560117987306438590472) (lf 14430036119) (lf 14430036119)) (node (lf 16846315739) (lf 8707908135768241799218) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319057) (lf 864770298930003984) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651826838) (lf 963880277863219272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 945832893065166860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326211)) (node (node (lf 10738704524) (lf 1080949679992766492) (lf 10738704524) (lf 10738704524)) (node (lf 70922862567481) (lf 111063492804628) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040943819) (lf 1044942872669356052) (lf 16040943819) (lf 16040943819)) (lf 3506497)) (node (node (lf 1035927981061849222) (lf 138546787287080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181295691) (lf 1098986074036666436) (lf 7181295691) (lf 7181295691)) (node (lf 16846315699) (lf 8707908128071660404772) (lf 16846315699) (lf 16846315699)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 1134996725959720976) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 9297996778346138517550) (lf 12550791339) (lf 12550791339)) (node (lf 12322920488879339945998) (lf 7305541231908302716936) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135041812513980596) (lf 882796790993616934) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624254603) (lf 119859854393428) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299827) (lf 864793389479493690) (lf 64325524299827) (lf 64325524299827)) (node (lf 745557) (lf 9003074032256896827400) (lf 745557) (lf 745557)) (node (lf 139105000128748) (lf 8707908139066776682552) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10182981059645553156100) (lf 1134992876326158364) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622837) (lf 12818571284) (lf 16711622837) (lf 16711622837)) (node (lf 15369543845) (lf 801730896981164052) (lf 15369543845) (lf 15369543845)) (lf 3473695)) (node (node (lf 2214830097) (lf 95663954444328) (lf 2214830097) (lf 2214830097)) (node (lf 6778593349) (lf 860288695038050342) (lf 6778593349) (lf 6778593349)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999)) (lf 3293523))) (node (node (node (lf 1409392645) (lf 102265520603176) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810471) (lf 7084369478396991160372) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 1098953083653881864) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 9002956955159259398182) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 6641530507245635469328) (lf 10537246853) (lf 10537246853)) (node (lf 134702322573477) (lf 8043681241621995257920) (lf 134702322573477) (lf 134702322573477)) (node (lf 794719) (lf 7453223273088327909388) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 1099005860212703292) (lf 2023663) (lf 2023663))) (node (node (lf 1515681) (lf 9297969746852769595420) (lf 1515681) (lf 1515681)) (node (lf 1126004372998078634) (lf 1044940126038065160) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266164902) (lf 1062940778772611092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309867)) (node (node (lf 1351843) (lf 100062001020968) (lf 1351843) (lf 1351843)) (node (lf 8486466157489772093634) (lf 860288695843356722) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855513644349823500462) (lf 7453313358275015016484) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923))) (node (node (node (lf 4765048839) (lf 95668451147822) (lf 4765048839) (lf 4765048839)) (node (lf 1581201) (lf 900818887963639860) (lf 1581201) (lf 1581201)) (node (lf 46734814781461) (lf 9002758780282980319240) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641238713) (lf 891810587452342322) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892968591) (lf 783705506442493968) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 1080969471202164800) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925349) (lf 8560090967907697573900) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 8707908148962381332554) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 864776895999770652) (lf 1286173) (lf 1286173)) (node (lf 11658900734477227950108) (lf 1044940126306500620) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1117024664621465800) (lf 1044936275599491092) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3522871)) (node (node (lf 30239724216359) (lf 1080969471201902632) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 111057050353724) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679251) (lf 8707745998485074772004) (lf 7852679251) (lf 7852679251)) (lf 3178869))) (node (node (node (lf 9740205152082650513412) (lf 1080966176089964602) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133603213615283) (lf 837769591886659638) (lf 133603213615283) (lf 133603213615283)) (node (lf 2040009) (lf 891787497708158984) (lf 2040009) (lf 2040009)) (node (lf 16846119099) (lf 891813885987225656) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422740499) (lf 900799096754339856) (lf 3422740499) (lf 3422740499)) (node (lf 31339772813353) (lf 1135017065582428232) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047258181) (lf 7305793435686459179020) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 778273) (lf 981870487116922908) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 134153237331988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772246187) (lf 1062958370958917652) (lf 15772246187) (lf 15772246187)) (lf 3260741)) (node (node (lf 57727112241189) (lf 131948912312360) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509461643) (lf 1044946177043005514) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727597867093) (lf 765703200144965670) (lf 68727597867093) (lf 68727597867093)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 837759151358033948) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 900815588623450158) (lf 15772115115) (lf 15772115115)) (node (lf 13893197967) (lf 9002641686692668473352) (lf 13893197967) (lf 13893197967)) (node (lf 8121147447) (lf 1062940778772791334) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 981902377450422358) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286629) (lf 900822186498523194) (lf 33538930286629) (lf 33538930286629)) (node (lf 745501) (lf 828739301008375820) (lf 745501) (lf 745501)) (node (lf 1056879) (lf 1044942872669356092) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 783712103512260636) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 860264503768612872) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 891802890870751252) (lf 7047274535) (lf 7047274535)) (lf 3227941)) (node (node (lf 6509830161) (lf 864790088797028392) (lf 6509830161) (lf 6509830161)) (node (lf 109964384813188) (lf 945860936248999974) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584210991) (lf 765702100633337892) (lf 7584210991) (lf 7584210991)) (lf 3473751))) (node (node (node (lf 4630683653) (lf 109964249595944) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 7379535397975390371892) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 738665109706276872) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515496) (lf 9002812842170206535722) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3154255887) (lf 702640713149677584) (lf 3154255887) (lf 3154255887)) (node (lf 134152768102578) (lf 9298059838636526469184) (lf 134152768102578) (lf 134152768102578)) (node (lf 1827035) (lf 9002749775282748817420) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 9002902928456405270596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 8043600157037493141532) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026805) (lf 860277698176778252) (lf 35738222026805) (lf 35738222026805)) (node (lf 62129453998121) (lf 828760191729549332) (lf 62129453998121) (lf 62129453998121)) (lf 3457327)) (node (node (lf 1351717) (lf 900822184887795752) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 909832140035276850) (lf 1646665) (lf 1646665)) (node (lf 1657386792662171752) (lf 9002839860469435924516) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 981883685752750132) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 981883680853753908) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 8560054936911655288840) (lf 7852433429) (lf 7852433429)) (node (lf 9445854497302812360888) (lf 7305793456577180106802) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1224996691971784716) (lf 810727104206766096) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 9298239982621621616704) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 7231952416195958210572) (lf 1925351) (lf 1925351)) (lf 17248952513)) (node (node (lf 33537050976269) (lf 9150449837458353291292) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 105014366601236) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 108856349261844) (lf 7315742763) (lf 7315742763)) (lf 3391803)) (node (node (lf 88859811084653856798556166) (lf 109957605818408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 134153237332028) (lf 15638012101) (lf 15638012101)) (node (lf 7718199347) (lf 9002902910864219226148) (lf 7718199347) (lf 7718199347)) (lf 3342709))) (node (node (node (lf 13490069641) (lf 105559559241763) (lf 13490069641) (lf 13490069641)) (node (lf 6863008549520194945170) (lf 864791189650931766) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003407855819) (lf 7453367386077380771848) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 7305793459875714990136) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013723795) (lf 1116971880478933008) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 1135026961187029076) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315693605) (lf 9002893890470824935436) (lf 7315693605) (lf 7315693605)) (lf 3244301)) (node (node (lf 1319067) (lf 1116978477548699676) (lf 1319067) (lf 1319067)) (node (lf 17248559289) (lf 860288694903832612) (lf 17248559289) (lf 17248559289)) (node (lf 8389501035) (lf 1098989367538040852) (lf 8389501035) (lf 8389501035)) (lf 3211591)) (node (node (lf 31338833158153) (lf 1135043453861691432) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 1044950575089516626) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434528969722038816768052) (lf 6789203551122010554406) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 819744752043212816) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 6863008546213539004462) (lf 1400875) (lf 1400875)) (node (lf 614413) (lf 1099008064269221996) (lf 614413) (lf 614413)) (node (lf 139104933028021) (lf 8707664934791293583398) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5033271307) (lf 109956800512035) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 100062001266742) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 8707754990291166740488) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8389500989) (lf 9002893914660080746552) (lf 8389500989) (lf 8389500989))) (node (node (lf 945853788618670227) (lf 864776894657396764) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11511308765289750364200) (lf 1135039055815114836) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16443580645) (lf 8560235083095773691916) (lf 16443580645) (lf 16443580645)) (lf 3490065)) (node (node (lf 1564827) (lf 810743593928343592) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 945860936114782244) (lf 680003) (lf 680003)) (node (lf 16175177963) (lf 1099008059235991572) (lf 16175177963) (lf 16175177963)) (lf 3359055))) (node (node (node (lf 1335443) (lf 89620667432988) (lf 1335443) (lf 1335443)) (node (lf 11476967565) (lf 1116988373153251374) (lf 11476967565) (lf 11476967565)) (node (lf 13893181585) (lf 828737101985120264) (lf 13893181585) (lf 13893181585)) (node (lf 16712130791) (lf 8707745999584586399782) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946263563) (lf 131952334995552) (lf 1946263563) (lf 1946263563)) (node (lf 64325255864341) (lf 1135009369000935482) (lf 64325255864341) (lf 64325255864341)) (node (lf 1024097) (lf 1044912086343385100) (lf 1024097) (lf 1024097)) (node (lf 2105591) (lf 1098987168514752572) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 6862999529118679597084) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 860285394489851912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 1098968476816801812) (lf 15638257863) (lf 15638257863)) (lf 3211559)) (node (node (lf 1319057) (lf 98962489376808) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 93464864194602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194319) (lf 7453286336677250744356) (lf 16175194319) (lf 16175194319)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 13087014952) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 7379562419573154644020) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771729391762) (lf 8707601867903835865096) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710125199416) (lf 8560172049193664806954) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731956875) (lf 864770297587630096) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796951) (lf 1080969471202066496) (lf 31339772796951) (lf 31339772796951)) (node (lf 876645) (lf 7453232280287582666764) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 8707908145663846449220) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 7379535384781250838556) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 105012756185100) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835915977) (lf 1044932977064558612) (lf 136904835915977) (lf 136904835915977)) (lf 3227955)) (node (node (lf 10773348921001831055364) (lf 1116994970222805032) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477237857281671176) (lf 882810542673657912) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1974511) (lf 1044925280483246116) (lf 1974511) (lf 1974511)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 927841589735833654) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319406406334308386) (lf 963869282746941492) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14430134471) (lf 828737102253850632) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 9002902918560800620594) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731940489) (lf 837748701165731856) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1080973869248577608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925315) (lf 882782497342455820) (lf 1925315) (lf 1925315)) (lf 3260675)) (node (node (lf 10738704538) (lf 9298059818845317169180) (lf 10738704538) (lf 10738704538)) (node (lf 1564847) (lf 12818284564) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 891820483057057812) (lf 16846266603) (lf 16846266603)) (lf 3408193)) (node (node (lf 819750800901554310) (lf 6443139112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638012041) (lf 1044942878508122180) (lf 15638012041) (lf 15638012041)) (node (lf 16577880275) (lf 8560235096289913225252) (lf 16577880275) (lf 16577880275)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981874338628845584) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 837765193840148526) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7315431437) (lf 6789032397843495747592) (lf 7315431437) (lf 7315431437)) (node (lf 9298276040563618513076) (lf 8560118003799113007142) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9597722763) (lf 113260637192270) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 9298276005921082507318) (lf 64325255864371) (lf 64325255864371)) (node (lf 794715) (lf 9002956938666584981512) (lf 794715) (lf 794715)) (node (lf 1153060609606975724) (lf 9002920936257845018680) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182981059645553156114) (lf 85768349745180) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12953526455) (lf 1135026961187078234) (lf 12953526455) (lf 12953526455)) (node (lf 15906676933) (lf 9003056020057410568204) (lf 15906676933) (lf 15906676933)) (lf 3293461)) (node (node (lf 1564815) (lf 900815587817930792) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 860280998456541222) (lf 1728707) (lf 1728707)) (node (lf 16980517101) (lf 7231871364596804927524) (lf 16980517101) (lf 16980517101)) (lf 3162451))) (node (node (node (lf 1409359877) (lf 1135014318951071772) (lf 1409359877) (lf 1409359877)) (node (lf 129753781928076) (lf 1135002771931267118) (lf 129753781928076) (lf 129753781928076)) (node (lf 131955221397648) (lf 945830694041583624) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880247) (lf 8707773021182350671910) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 1135043456478969976) (lf 10537246859) (lf 10537246859)) (node (lf 64324987297813) (lf 9298239979323086733370) (lf 64324987297813) (lf 64324987297813)) (node (lf 696349) (lf 6789140486433576091660) (lf 696349) (lf 696349)) (node (lf 2056431) (lf 1062964968028782652) (lf 2056431) (lf 2056431))) (node (node (lf 1237129) (lf 8043591149838238384156) (lf 1237129) (lf 1237129)) (node (lf 138001260109979) (lf 891817738707189768) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 882796790993436692) (lf 16577781959) (lf 16577781959)) (lf 3162411)) (node (node (lf 319523) (lf 864791188308672552) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 1044940128319766570) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911055) (lf 828752495416639524) (lf 16040911055) (lf 16040911055)) (lf 3162467))) (node (node (node (lf 1105927) (lf 136352529055784) (lf 1105927) (lf 1105927)) (node (lf 1433745) (lf 8855301945472603127860) (lf 1433745) (lf 1433745)) (node (lf 7852433491) (lf 7231871349203642138632) (lf 7852433491) (lf 7852433491)) (node (lf 16712130745) (lf 828760191998033970) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892706443) (lf 1116971880478474256) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 981890278326222912) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 7231889365801174908940) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 9003056051943247773766) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 9150422815860589019164) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 909832137485139980) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117024664621465828) (lf 891813885987192852) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424567)) (node (node (lf 15369412773) (lf 105558753935400) (lf 15369412773) (lf 15369412773)) (node (lf 15638012103) (lf 1098983324787834936) (lf 15638012103) (lf 15638012103)) (node (lf 1974505) (lf 7453367401470543560740) (lf 1974505) (lf 1974505)) (lf 3482023))) (node (node (node (lf 40134926016521) (lf 1116992774085738550) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617462112403) (lf 1135006070466150452) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 8707691939896383438856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 9003056040948131495986) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 864770299735310352) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 981894676372734024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 1044912086343712780) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 270359) (lf 1116978477548601372) (lf 270359) (lf 270359)) (node (lf 70922862567457) (lf 115461539381268) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040943787) (lf 1062957271447273492) (lf 16040943787) (lf 16040943787)) (lf 3522881)) (node (node (lf 8486322024707295297670) (lf 117654187327528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107521035) (lf 1044943978019749958) (lf 6107521035) (lf 6107521035)) (node (lf 16309182643) (lf 9003056033251550101540) (lf 16309182643) (lf 16309182643)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 89620666974236) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 7379562416274619760686) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879339913230) (lf 7453115184498247565320) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135043461982748852) (lf 891803990382575654) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11476787339) (lf 10939531348) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 8855301948771138011194) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389353557) (lf 738667307118788620) (lf 8389353557) (lf 8389353557)) (node (lf 140754468897004) (lf 891820483057057852) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1237015) (lf 6862972507520915324956) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 105014367084580) (lf 16711688377) (lf 16711688377)) (node (lf 9003074085041038983332) (lf 828752495148040212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490079)) (node (node (lf 4362346525) (lf 1135002771930857512) (lf 4362346525) (lf 4362346525)) (node (lf 97926681115941660810297348) (lf 105014501015590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584211051) (lf 8707610890496253411364) (lf 7584211051) (lf 7584211051)) (lf 3342675))) (node (node (node (lf 2483134469) (lf 105564055535656) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810447) (lf 819754093865517108) (lf 61026049810447) (lf 61026049810447)) (node (lf 63227757764691) (lf 6125057697579801018376) (lf 63227757764691) (lf 63227757764691)) (node (lf 9150697582724241866934) (lf 8707908129171172032550) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702640716170477700) (lf 6862891436130552741904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025317) (lf 900825485033406528) (lf 134702591025317) (lf 134702591025317)) (node (lf 778331) (lf 7748371178268217606156) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 1099008059235991612) (lf 2023615) (lf 2023615))) (node (node (lf 1515657) (lf 6863008536317934354460) (lf 1515657) (lf 1515657)) (node (lf 1126004372998078618) (lf 1062954524547579912) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908841) (lf 1098969576328445972) (lf 1908841) (lf 1908841)) (lf 3326251)) (node (node (lf 1368227) (lf 1116992771199516712) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 105015306321970) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 7748461263454904713252) (lf 1974385) (lf 1974385)) (lf 3342691))) (node (node (node (lf 9597689991) (lf 819754099167117364) (lf 9597689991) (lf 9597689991)) (node (lf 1974465) (lf 8855337974269622157364) (lf 1974465) (lf 1974465)) (node (lf 64327135158293) (lf 765686707470549000) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114361) (lf 1044932977064640562) (lf 16712114361) (lf 16712114361))) (node (node (lf 7600842263877932630150) (lf 6715425569931664982032) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 1116998268757999680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 8707664920497642422284) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 9003056058540317540434) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537051025429) (lf 8043645193033766928412) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 1062954524816015372) (lf 1564735) (lf 1564735)) (node (lf 1117024664621449416) (lf 1062950674377408532) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3211577)) (node (node (lf 25841275035655) (lf 1116998268757737512) (lf 25841275035655) (lf 25841275035655)) (node (lf 1646789) (lf 115461539381308) (lf 1646789) (lf 1646789)) (node (lf 7852679219) (lf 9002893903664964468772) (lf 7852679219) (lf 7852679219)) (lf 3228021))) (node (node (node (lf 9740205152083120300036) (lf 1116994973108994106) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 133603213631667) (lf 9150422830154240180278) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644751560) (lf 1044909887320457224) (lf 16644751560) (lf 16644751560)) (node (lf 9298289549712696230074) (lf 1044936275599523896) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422773267) (lf 79171280338960) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136309) (lf 113256140800078) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047258149) (lf 7453367388276404027404) (lf 7047258149) (lf 7047258149)) (lf 3326217)) (node (node (lf 221207) (lf 8855419025868775440412) (lf 221207) (lf 221207)) (node (lf 11806492703664705601568) (lf 860278799299035172) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9224444023324234301610) (lf 1098987168514752532) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509)) (node (node (lf 31338833174537) (lf 136347495694376) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173398212802) (lf 1062960575552520266) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867061) (lf 7231889380094826070054) (lf 68727597867061) (lf 68727597867061)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 864780749122306076) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 900815589428756526) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 738665108095533064) (lf 16040714439) (lf 16040714439)) (node (lf 7986896951) (lf 1098969576328626214) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624500363) (lf 119857706958938) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286613) (lf 9150485882748046737466) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389353501) (lf 76969840640012) (lf 8389353501) (lf 8389353501)) (node (lf 1007727) (lf 1062957271447273532) (lf 1007727) (lf 1007727))) (node (node (lf 1237139) (lf 8855220867485170778140) (lf 1237139) (lf 1237139)) (node (lf 33539064422427) (lf 105012487421960) (lf 33539064422427) (lf 33539064422427)) (node (lf 7449927719) (lf 909817289648668692) (lf 7449927719) (lf 7449927719)) (lf 3260709)) (node (node (lf 6510092321) (lf 900818886352863272) (lf 6510092321) (lf 6510092321)) (node (lf 1026930679425286276) (lf 1044940128051331110) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927727) (lf 6789203550022498926628) (lf 7449927727) (lf 7449927727)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 10939433000) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 837768492375031860) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 7231862342004387381256) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950943288) (lf 828755793951522858) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301739535) (lf 9297861653864642740240) (lf 5301739535) (lf 5301739535)) (node (lf 134152566751396) (lf 927847082797678656) (lf 134152566751396) (lf 134152566751396)) (node (lf 1827031) (lf 6789149493632830849036) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 8560199085085080240196) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 819740900531290140) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 860278797688422412) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500509225) (lf 97860561813524) (lf 66527500509225) (lf 66527500509225)) (lf 3506479)) (node (node (lf 29139809902597) (lf 102260219002920) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729259987013) (lf 945860937054306354) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723052) (lf 882795691481989156) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309929))) (node (node (node (lf 11208351879) (lf 98966986031156) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 98962489638964) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 8707628889501600137224) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 7748515314347014651954) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784712) (lf 9297969740255699828752) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 9298276011418640646208) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 7305739392490930634764) (lf 1990887) (lf 1990887)) (lf 1157563659344281792)) (node (node (lf 1946329101) (lf 9298023790048298139676) (lf 1946329101) (lf 1946329101)) (node (lf 516143) (lf 105014500835348) (lf 516143) (lf 516143)) (node (lf 7449960491) (lf 111055640952852) (lf 7449960491) (lf 7449960491)) (lf 3244349)) (node (node (lf 88859811120682653817520134) (lf 1117002666804314152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 891820491177246788) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896691) (lf 7748542328248197529636) (lf 16577896691) (lf 16577896691)) (lf 3252619))) (node (node (node (lf 900799099506311300) (lf 105564055797824) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061901273753084066) (lf 7896071254737473241142) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120410684874907) (lf 7748515291257270468616) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558077) (lf 7453367412465659838520) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161207443) (lf 783712100156768284) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 131948912312404) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852564549) (lf 8560181039900245147660) (lf 7852564549) (lf 7852564549)) (lf 3293453)) (node (node (lf 1319055) (lf 1134992876326617116) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 105014366797860) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584194661) (lf 1044950569250865172) (lf 7584194661) (lf 7584194661)) (lf 3260743)) (node (node (lf 57728185999397) (lf 6862999539014284247086) (lf 57728185999397) (lf 57728185999397)) (node (lf 614469) (lf 1062964973599031378) (lf 614469) (lf 614469)) (node (lf 112434676543674628493180980) (lf 801731997163995174) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 10939531331))))) (node (node (node (node (node (lf 90119) (lf 837759150552727568) (lf 90119) (lf 90119)) (node (lf 32438747488267) (lf 819750795330633774) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315480589) (lf 630578715964833800) (lf 7315480589) (lf 7315480589)) (node (lf 136905641205941) (lf 9002812839971183280166) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2885902347) (lf 109962102210632) (lf 2885902347) (lf 2885902347)) (node (lf 33538930286643) (lf 1116992771199762486) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126021967331868826) (lf 9002902895471056437256) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067245805) (lf 8560181064089500958776) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801187861) (lf 900805692213231644) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308769138242388008) (lf 1135043453861691476) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15638241477) (lf 8707809035685718540300) (lf 15638241477) (lf 15638241477)) (lf 3522833)) (node (node (lf 1826971) (lf 819750793317302312) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 1044940127917113380) (lf 1614019) (lf 1614019)) (node (lf 16980484331) (lf 6567788577942053109796) (lf 16980484331) (lf 16980484331)) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 1080953531236483100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351821) (lf 1135002771931168814) (lf 1351821) (lf 1351821)) (node (lf 16174932113) (lf 74770817384456) (lf 16174932113) (lf 16174932113)) (node (lf 16712130775) (lf 9002893904764476096550) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946296333) (lf 138549404860512) (lf 1946296333) (lf 1946296333)) (node (lf 33538661720085) (lf 9298140900131284402234) (lf 33538661720085) (lf 33538661720085)) (node (lf 794653) (lf 1062926485121302540) (lf 794653) (lf 794653)) (node (lf 2105583) (lf 945866977925742652) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 7084360458003596869660) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 860288693024784392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 801731996492808212) (lf 15638257831) (lf 15638257831)) (lf 3326247)) (node (node (lf 1581217) (lf 1080962874132037672) (lf 1581217) (lf 1581217)) (node (lf 98531217821732469624815622) (lf 882810541734133802) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194287) (lf 8560090981101837107236) (lf 16175194287) (lf 16175194287)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 131952334995496) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 864790090139303988) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 9002749773083725561864) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554793) (lf 8707746001783609655338) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956871) (lf 900799095143464976) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 1116998268757901376) (lf 31339772698647) (lf 31339772698647)) (node (lf 942181) (lf 7748380185467472363532) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 9003056050843736145988) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 837755298235498524) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977629) (lf 882810539720867852) (lf 35738221977629) (lf 35738221977629)) (node (lf 136905372803301) (lf 1098976173398310932) (lf 136905372803301) (lf 136905372803301)) (lf 3277107)) (node (node (lf 88255274414891845003001860) (lf 1135009369000722472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 945860937456959544) (lf 13490512069) (lf 13490512069)) (node (lf 16175177961) (lf 1062939679261163556) (lf 16175177961) (lf 16175177961)) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 981884785264377910) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 981883681256456244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650899) (lf 7231952413996934955016) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 7748542335944778924082) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187981) (lf 9297996761853464100880) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 1117002666804412488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925283) (lf 891789696731414540) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 87971467575436) (lf 981870486714220572) (lf 87971467575436) (lf 87971467575436)) (node (lf 1581121) (lf 107764957872148) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 909834881834975252) (lf 15906726091) (lf 15906726091)) (lf 3440961)) (node (node (lf 1035927981531652258) (lf 131948912214056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 1062957277017636932) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 8707809048879858073636) (lf 16577880243) (lf 16577880243)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 89619862126608) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 837765194645454894) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 892941) (lf 630578718649188360) (lf 892941) (lf 892941)) (node (lf 1135043461982863540) (lf 8707691956389057855526) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10403029131) (lf 1080977171206242382) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 7379562422871689527354) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389402715) (lf 8707908112678497615880) (lf 8389402715) (lf 8389402715)) (node (lf 140754468946164) (lf 8707809059874974351416) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10182981059645083369476) (lf 1080949679992406044) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 1117024657037197408) (lf 16711622839) (lf 16711622839)) (node (lf 16443547845) (lf 9003074034455920082956) (lf 16443547845) (lf 16443547845)) (lf 3326229)) (node (node (lf 8191210140627507527822) (lf 927837185984806952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613893) (lf 860285396503117862) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 7453232293481722200100) (lf 16980484325) (lf 16980484325)) (lf 3195219))) (node (node (node (lf 2483101701) (lf 98966985670696) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 9298276001523035996206) (lf 1433647) (lf 1433647)) (node (lf 16107815056) (lf 1044909887320129544) (lf 16107815056) (lf 16107815056)) (node (lf 16577781975) (lf 9002920926362240368678) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940485) (lf 702640709391581200) (lf 9731940485) (lf 9731940485)) (node (lf 101716973740197) (lf 9298276008120105762874) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389304349) (lf 738667308729532428) (lf 8389304349) (lf 8389304349)) (node (lf 2056415) (lf 1098993765584617532) (lf 2056415) (lf 2056415))) (node (node (lf 1515671) (lf 810733701276532764) (lf 1515671) (lf 1515671)) (node (lf 138001260044443) (lf 909832137216704520) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 945847186716147732) (lf 16577781927) (lf 16577781927)) (lf 3244331)) (node (node (lf 352291) (lf 900819985864507432) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 1062954526829281322) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 7231952429390097743908) (lf 16040911023) (lf 16040911023)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 138549404860456) (lf 2617319431) (lf 2617319431)) (node (lf 1974447) (lf 9298023803242437673012) (lf 1974447) (lf 1974447)) (node (lf 5704933397) (lf 8560036922513145774088) (lf 5704933397) (lf 5704933397)) (node (lf 17249018101) (lf 9002839868166017318962) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222791) (lf 1134986279256391696) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 8855419045659984740416) (lf 65424633258007) (lf 65424633258007)) (node (lf 106994141370981130044981282) (lf 8560054939110678544396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 8707809069770579001418) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 9297996768450533867548) (lf 14698373275) (lf 14698373275)) (node (lf 11658630518499585720348) (lf 1004413776973873164) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1080992019110461640) (lf 909828284765110292) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473719)) (node (node (lf 1026919682161262724) (lf 963875879145439272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512009) (lf 107764957872188) (lf 13490512009) (lf 13490512009)) (node (lf 2105585) (lf 7748515306650433257508) (lf 2105585) (lf 2105585)) (lf 3506545))) (node (node (node (lf 9740061023700435124228) (lf 864793393975787578) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133602945179827) (lf 9298239976024551850036) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761481) (lf 9002839845076273135624) (lf 1761481) (lf 1761481)) (node (lf 16846250203) (lf 9003074055346641010738) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 9150449830861283524624) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1080973869248675912) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 1062926485121630220) (lf 7315726437) (lf 7315726437)) (lf 3178761)) (node (node (lf 270351) (lf 1134992876326518812) (lf 270351) (lf 270351)) (node (lf 11806208975238779568160) (lf 127556167467028) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250187) (lf 1098986069003108372) (lf 16846250187) (lf 16846250187)) (lf 3547567)) (node (node (lf 31338833174565) (lf 119853210615848) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181262859) (lf 1062958376529264710) (lf 7181262859) (lf 7181262859)) (node (lf 2007157) (lf 9003074047650059616292) (lf 2007157) (lf 2007157)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 810737553593761820) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 864786791604420654) (lf 15772016811) (lf 15772016811)) (node (lf 13893198023) (lf 8559919828922833928200) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 945847186716327974) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 13087014996) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 9150449853951027707962) (lf 64324987412517) (lf 64324987412517)) (node (lf 6107602973) (lf 747674506507747340) (lf 6107602973) (lf 6107602973)) (node (lf 1056891) (lf 909834881834975292) (lf 1056891) (lf 1056891))) (node (node (lf 3691175955) (lf 7084333436405832597532) (lf 3691175955) (lf 3691175955)) (node (lf 1116998273120780468) (lf 105014769737770) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892455) (lf 90163980304404) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 6509830173) (lf 819754091852234792) (lf 6509830173) (lf 6509830173)) (node (lf 125907571875973) (lf 882810541465698342) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584211047) (lf 9002758795676143108132) (lf 7584211047) (lf 7584211047)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 107215269134376) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 819754094670823476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 6567779555349635563528) (lf 63227757748243) (lf 63227757748243)) (node (lf 2039929) (lf 9003056034351061729318) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 7084252365015470014480) (lf 1171471) (lf 1171471)) (node (lf 101167217918116) (lf 8855337980866691924032) (lf 101167217918116) (lf 101167217918116)) (node (lf 778327) (lf 8560027917512914272268) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 7453376426261984362564) (lf 1958111) (lf 1958111))) (node (node (lf 101165808402568) (lf 7084369465202851627036) (lf 101165808402568) (lf 101165808402568)) (node (lf 1126004372998013082) (lf 1098983321566609416) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642313) (lf 882798990016725012) (lf 66528037642313) (lf 66528037642313)) (lf 3359023)) (node (node (lf 1400995) (lf 1135007169977434152) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 882810542271004722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577380161132323242088) (lf 8560118002699601379364) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539303))) (node (node (node (lf 10134560903) (lf 837768497676632116) (lf 10134560903) (lf 10134560903)) (node (lf 1974417) (lf 9298059832039456702516) (lf 1974417) (lf 1974417)) (node (lf 7852433477) (lf 7231889363602151653384) (lf 7852433477) (lf 7852433477)) (node (lf 17249018041) (lf 1062947375842558002) (lf 17249018041) (lf 17249018041))) (node (node (lf 1187857) (lf 7084360451406527102992) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1135012667535917120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 9002812825677532119052) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 9003074085033454960744) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537319477269) (lf 864776896805077020) (lf 33537319477269) (lf 33537319477269)) (node (lf 532543) (lf 1062972117002059788) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 1098979471933243412) (lf 1925227) (lf 1925227)) (lf 3277113)) (node (node (lf 30239724199943) (lf 1135012667535654952) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012101) (lf 127556167467068) (lf 15638012101) (lf 15638012101)) (node (lf 7986896947) (lf 8560181053094384680996) (lf 7986896947) (lf 7986896947)) (lf 3277173))) (node (node (node (lf 9731907717) (lf 1135009371618508858) (lf 9731907717) (lf 9731907717)) (node (lf 133602945163411) (lf 9297996782744185028662) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 1062924286098374664) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1062950674377441336) (lf 2072701) (lf 2072701))) (node (node (lf 5570256915) (lf 1116971880478834704) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558569) (lf 119853210615892) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852630117) (lf 8560172032700990390284) (lf 7852630117) (lf 7852630117)) (lf 3457291)) (node (node (lf 188431) (lf 9298140883638609985564) (lf 188431) (lf 188431)) (node (lf 11806492703664705568800) (lf 860280998322323492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941613) (lf 945866977925742612) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 57728185999399) (lf 138546787385384) (lf 57728185999399) (lf 57728185999399)) (node (lf 981897982089117834) (lf 1062972121162809418) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528305913909) (lf 7453250308979743342630) (lf 66528305913909) (lf 66528305913909)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 900809546141335580) (lf 1204363) (lf 1204363)) (node (lf 1400997) (lf 963865983540953134) (lf 1400997) (lf 1400997)) (node (lf 13893165199) (lf 747672307484491784) (lf 13893165199) (lf 13893165199)) (node (lf 7986798647) (lf 7453367402570055188518) (lf 7986798647) (lf 7986798647))) (node (node (lf 7453250302387237781643) (lf 119859854442586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 9298059835337991585850) (lf 64325524332597) (lf 64325524332597)) (node (lf 794709) (lf 882782497342128140) (lf 794709) (lf 794709)) (node (lf 974959) (lf 1098986069003108412) (lf 974959) (lf 974959))) (node (node (lf 1237127) (lf 9150368772665060474908) (lf 1237127) (lf 1237127)) (node (lf 67624059232299) (lf 860277697908342792) (lf 67624059232299) (lf 67624059232299)) (node (lf 6912794663) (lf 945846087204503572) (lf 6912794663) (lf 6912794663)) (lf 3309861)) (node (node (lf 1319069) (lf 98961684070440) (lf 1319069) (lf 1319069)) (node (lf 1026930679425286276) (lf 1062954526560845862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449731119) (lf 801730897652367396) (lf 7449731119) (lf 7449731119)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 117658683621416) (lf 9463472261) (lf 9463472261)) (node (lf 11745452175) (lf 837768493180338228) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 7305649318299359805448) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515448) (lf 882798990016872490) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154239499) (lf 810727101253877776) (lf 3154239499) (lf 3154239499)) (node (lf 134152768102564) (lf 963875879145603136) (lf 134152768102564) (lf 134152768102564)) (node (lf 1827023) (lf 747674507984289804) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 8707773037675025088580) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 9150404801462079504412) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 860280996711710732) (lf 68723839311931) (lf 68723839311931)) (node (lf 108807456308923179341512744) (lf 882803388063301652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522863)) (node (node (lf 55528894308389) (lf 981886979388424232) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 1044940128856637490) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723048) (lf 891802890870947876) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342697))) (node (node (node (lf 13355835527) (lf 1080962877555081268) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 1080962874132299828) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 6789203534629336137736) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 8560172053591711318066) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971768328) (lf 7084369458605781860368) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 927851480844189768) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 7453313345080875483148) (lf 1892547) (lf 1892547)) (lf 3162371)) (node (node (lf 4093878293) (lf 900805693018800156) (lf 4093878293) (lf 4093878293)) (node (lf 1581247) (lf 105014769303572) (lf 1581247) (lf 1581247)) (node (lf 8255266859) (lf 127550328635412) (lf 8255266859) (lf 8255266859)) (lf 3277117)) (node (node (lf 100617059360903) (lf 1135017065582231592) (lf 100617059360903) (lf 100617059360903)) (node (lf 1908937) (lf 909834889686761540) (lf 1908937) (lf 1908937)) (node (lf 16846332147) (lf 8560199067492894195748) (lf 16846332147) (lf 16846332147)) (lf 3375481))) (node (node (node (lf 1138699) (lf 1080969474624847936) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 864791190456238134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407855771) (lf 8560172030501967134728) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389566573) (lf 7748515317645549535288) (lf 8389566573) (lf 8389566573))) (node (node (lf 12013756563) (lf 810733698323644444) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 136347495694420) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564517) (lf 7748542315054057996300) (lf 7852564517) (lf 7852564517)) (lf 3375377)) (node (node (lf 1564833) (lf 9150666010240467468316) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 882810541331480612) (lf 565315) (lf 565315)) (node (lf 8389533805) (lf 1098993765584617492) (lf 8389533805) (lf 8389533805)) (lf 3293511)) (node (node (lf 57727112224777) (lf 7084360467899201519662) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315480645) (lf 1098993770618060882) (lf 7315480645) (lf 7315480645)) (node (lf 139104933028083) (lf 7231925408891845099558) (lf 139104933028083) (lf 139104933028083)) (lf 734172510832263184))))) (node (node (node (node (node (lf 155655) (lf 864780748316999696) (lf 155655) (lf 155655)) (node (lf 58827831894059) (lf 819750796135940142) (lf 58827831894059) (lf 58827831894059)) (node (lf 892997) (lf 6051162634893771505672) (lf 892997) (lf 892997)) (node (lf 139104664461493) (lf 828753594928267302) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5033517067) (lf 109962102308936) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579237) (lf 963870382258569270) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331803290) (lf 8560199052099731406856) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224719085) (lf 9002902921859335503928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182836931262867980292) (lf 85767544438812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719541) (lf 1080981565830070358) (lf 106115288719541) (lf 106115288719541)) (node (lf 15638241445) (lf 9002956940865608237068) (lf 15638241445) (lf 15638241445)) (lf 3178773)) (node (node (lf 1237135) (lf 837765192095219752) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 1062954526426628132) (lf 1630403) (lf 1630403)) (node (lf 139104396091621) (lf 6789149506826970382372) (lf 139104396091621) (lf 139104396091621)) (lf 3457359))) (node (node (node (lf 1089541) (lf 1116982328255512604) (lf 1089541) (lf 1089541)) (node (lf 1941669) (lf 1080959575597514798) (lf 1941669) (lf 1941669)) (node (lf 16107815112) (lf 882780298318872584) (lf 16107815112) (lf 16107815112)) (node (lf 16712130743) (lf 8560181054193896308774) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887580933094851559428) (lf 1117024659922944112) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299813) (lf 1116994970223116346) (lf 64325524299813) (lf 64325524299813)) (node (lf 8389402653) (lf 1098955282677137420) (lf 8389402653) (lf 8389402653)) (node (lf 2105535) (lf 1062960569982206012) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 7379508363183486566428) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 105012487749640) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 828753594659684372) (lf 16040911047) (lf 16040911047)) (lf 3424553)) (node (node (lf 1335331) (lf 1135006070465789992) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 891817740988891178) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 8707664933691781955620) (lf 16040943823) (lf 16040943823)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 131954482479144) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 7896071253637961613364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 6789149491433807593480) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 8560181056392919564330) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892722831) (lf 79170474672144) (lf 13892722831) (lf 13892722831)) (node (lf 65424767508519) (lf 1135012667535818816) (lf 65424767508519) (lf 65424767508519)) (node (lf 827459) (lf 8560036924712169029644) (lf 827459) (lf 827459)) (node (lf 8658034753) (lf 9003074065242245660740) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 837755299040804892) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311925) (lf 1004410478438940684) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835899593) (lf 101159096746004) (lf 136904835899593) (lf 136904835899593)) (lf 3309875)) (node (node (lf 10773348927598900822020) (lf 900825483422728232) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512069) (lf 1044940129259290680) (lf 13490512069) (lf 13490512069)) (node (lf 17248952557) (lf 1098968476816998436) (lf 17248952557) (lf 17248952557)) (lf 3441009))) (node (node (node (lf 1122313) (lf 100066497658934) (lf 1122313) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 1080962874132398132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134423) (lf 7305739390291907379208) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 9002920932959310135346) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187977) (lf 7379562399781945344016) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 1135017065582329928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 909804095509331980) (lf 1990819) (lf 1990819)) (lf 3293443)) (node (node (lf 10537353356) (lf 85768350105628) (lf 10537353356) (lf 10537353356)) (node (lf 35738222010401) (lf 108864469516308) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906726059) (lf 945863679390810132) (lf 15906726059) (lf 15906726059)) (lf 3473729)) (node (node (lf 1035923583015338118) (lf 136347495596072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 1062972120760156228) (lf 6107553867) (lf 6107553867)) (node (lf 16846315731) (lf 9002956954059747770404) (lf 16846315731) (lf 16846315731)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 1116982327450206224) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 9150422825756193669166) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 7231754255613330292744) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498612) (lf 9002839861568947552294) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11476770955) (lf 119857706909780) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834773) (lf 864793388674187322) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510305309) (lf 9003056017858387312648) (lf 6510305309) (lf 6510305309)) (node (lf 140754468946156) (lf 9002956965054864048184) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 83418980840616371454885892) (lf 1116978477548240924) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 1135043453861691488) (lf 12953526453) (lf 12953526453)) (node (lf 16443547813) (lf 747687700647411732) (lf 16443547813) (lf 16443547813)) (lf 3359007)) (node (node (lf 1318945) (lf 95663149137960) (lf 1318945) (lf 1318945)) (node (lf 5704851525) (lf 801731999512805414) (lf 5704851525) (lf 5704851525)) (node (lf 1135039063399416036) (lf 7748380198661611896868) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277139))) (node (node (node (lf 4630585349) (lf 100066497314856) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 6863008549512073887796) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107765904) (lf 1062924286098046984) (lf 16107765904) (lf 16107765904)) (node (lf 16577781943) (lf 8707809049979369701414) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537279629) (lf 6420169578360718196752) (lf 10537279629) (lf 10537279629)) (node (lf 134702591025331) (lf 900825484228100160) (lf 134702591025331) (lf 134702591025331)) (node (lf 1024029) (lf 7231862344203410636812) (lf 1024029) (lf 1024029)) (node (lf 2056383) (lf 1062977062656868412) (lf 2056383) (lf 2056383))) (node (node (lf 1319049) (lf 8855247889082935050268) (lf 1319049) (lf 1319049)) (node (lf 855786745484361882) (lf 945860934235734024) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15503777959) (lf 1044926379994693652) (lf 15503777959) (lf 15503777959)) (lf 3260715)) (node (node (lf 417827) (lf 100061195714600) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 1098983323848310826) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 7305739405685070168100) (lf 16040714415) (lf 16040714415)) (lf 3260771))) (node (node (node (lf 4764803079) (lf 95668451049518) (lf 4764803079) (lf 4764803079)) (node (lf 16174817455) (lf 900818887158333492) (lf 16174817455) (lf 16174817455)) (node (lf 64327135158341) (lf 8707610875103090622472) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114409) (lf 882803388063383602) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892706439) (lf 783705505637187600) (lf 13892706439) (lf 13892706439)) (node (lf 93694038668630720082395158) (lf 9298140903429819285568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 7231925394598193938444) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 9002956974950468698186) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 7379562406379015110684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900736126696767540) (lf 945860934504169484) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1117020816129425608) (lf 945857082320945172) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506487)) (node (node (lf 1368103) (lf 105559559241768) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 108858027065404) (lf 15638012103) (lf 15638012103)) (node (lf 1990771) (lf 8560172045895129923620) (lf 1990771) (lf 1990771)) (lf 3539313))) (node (node (node (lf 79791760605864921497911300) (lf 102265520914490) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816485367955) (lf 7084387493895012302902) (lf 102816485367955) (lf 102816485367955)) (node (lf 2040023) (lf 882780298319200264) (lf 2040023) (lf 2040023)) (node (lf 16846250171) (lf 882806686598266936) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 9298023783451228373008) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 1117002666804510792) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852597349) (lf 1098955282677465100) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 516129) (lf 963856088607408156) (lf 516129) (lf 516129)) (node (lf 11806492703664705601592) (lf 129755190755348) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250155) (lf 1044943972181000212) (lf 16846250155) (lf 16846250155)) (lf 3178821)) (node (node (lf 22542605918217) (lf 1080983764853276712) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174300683) (lf 1098987173548294214) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528306159701) (lf 6567806593440074252326) (lf 66528306159701) (lf 66528306159701)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 819744752848519196) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 864786792409727022) (lf 12550758539) (lf 12550758539)) (node (lf 16040714443) (lf 8707493781512778776584) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 1044926379994873894) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 138551552344148) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 9298023806540972556346) (lf 64324987412501) (lf 64324987412501)) (node (lf 1024091) (lf 801717702841499660) (lf 1024091) (lf 1024091)) (node (lf 1056887) (lf 945863679390810172) (lf 1056887) (lf 1056887))) (node (node (lf 3691175943) (lf 783712102706954268) (lf 3691175943) (lf 3691175943)) (node (lf 1531963) (lf 107764958093380) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 882795691481792532) (lf 7047274567) (lf 7047274567)) (lf 3195173)) (node (node (lf 4362346513) (lf 837768490630152232) (lf 4362346513) (lf 4362346513)) (node (lf 125357748953282) (lf 891817740720455718) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584211023) (lf 6789167521225479897124) (lf 7584211023) (lf 7584211023)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 109962102112296) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 7084387492795500675124) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 6789140484234552836104) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306077753) (lf 801734196187250730) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973575) (lf 702640712344371216) (lf 1140973575) (lf 1140973575)) (node (lf 1098979476296319140) (lf 9150485886046581620800) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778319) (lf 8707601870102859120652) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 8707755023276515573828) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 819740899725983772) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 105012755857420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642281) (lf 1098971775351734292) (lf 66528037642281) (lf 66528037642281)) (lf 3440943)) (node (node (lf 1466531) (lf 864793387331960872) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 891817741525762098) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242088) (lf 8707691955289546227748) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 864790095440904244) (lf 11208302727) (lf 11208302727)) (node (lf 131954281660560) (lf 927840485727911988) (lf 131954281660560) (lf 131954281660560)) (node (lf 5704818709) (lf 7305676339897124077576) (lf 5704818709) (lf 5704818709)) (node (lf 16712016057) (lf 1098976173398392882) (lf 16712016057) (lf 16712016057))) (node (node (lf 1224988445433233416) (lf 810727103401459728) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 9150666030031676768320) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 828739301277106188) (lf 1876131) (lf 1876131)) (lf 17249018049)) (node (node (lf 33537319477261) (lf 8855301932278463594524) (lf 33537319477261) (lf 33537319477261)) (node (lf 516155) (lf 1098983321835044876) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 107756703416340) (lf 7315742795) (lf 7315742795)) (lf 3359035)) (node (node (lf 56628540203047) (lf 109956800512040) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 129755190755388) (lf 13490495625) (lf 13490495625)) (node (lf 8255332403) (lf 8707755005684329529380) (lf 8255332403) (lf 8255332403)) (lf 3309941))) (node (node (node (lf 13490004101) (lf 981890282822516800) (lf 13490004101) (lf 13490004101)) (node (lf 133603213598867) (lf 7379562420672666271798) (lf 133603213598867) (lf 133603213598867)) (node (lf 6107586587) (lf 1098953083654209544) (lf 6107586587) (lf 6107586587)) (node (lf 68727732084845) (lf 1098979471933276216) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570453523) (lf 1134986279256752144) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 1080983764853276756) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 8707745985290935238668) (lf 7315693637) (lf 7315693637)) (lf 3178765)) (node (node (lf 86441664369572614215221262) (lf 1080949679992864796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 860285396368900132) (lf 12953526433) (lf 12953526433)) (node (lf 7584194667) (lf 1062960569982205972) (lf 7584194667) (lf 7584194667)) (lf 3162439)) (node (node (lf 57727112241161) (lf 1135039055815114792) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 1098989372571549770) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187077582389332) (lf 8707628905994274553894) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 89620667334684) (lf 1335435) (lf 1335435)) (node (lf 1400973) (lf 95663954755630) (lf 1400973) (lf 1400973)) (node (lf 8781650092016033906830) (lf 765686706262409224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 7748515307749944885286) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 1080983768276009050) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 102261024522298) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402709) (lf 909804095509004300) (lf 8389402709) (lf 8389402709)) (node (lf 115457138689183988937637950) (lf 1044943972181000252) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1499287) (lf 9297942725255005323292) (lf 1499287) (lf 1499287)) (node (lf 32439015923739) (lf 860278797419986952) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214782563847118569510) (lf 1044925280483049492) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3326245)) (node (node (lf 10805813393) (lf 963869282075574312) (lf 10805813393) (lf 10805813393)) (node (lf 125357547602052) (lf 1098983323579875366) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194347) (lf 7231925407792333471780) (lf 16175194347) (lf 16175194347)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 119857706909736) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 8855274923874838855732) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 7748371176069194350600) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872496543863466164280) (lf 1044928579018129450) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154239495) (lf 819734300642836496) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 981890277923520576) (lf 1499191) (lf 1499191)) (node (lf 8657838113) (lf 7231871351402665394188) (lf 8657838113) (lf 8657838113)) (node (lf 8658067553) (lf 8560235113882099269700) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 9297978754052024352796) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 860285394758287372) (lf 33539064504349) (lf 33539064504349)) (node (lf 108807751456828358694338600) (lf 891810587452260372) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162419)) (node (node (lf 10773132748219717271556) (lf 102261024309288) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57729259986953) (lf 1062954527366152242) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200706664) (lf 909817289648865316) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 837769597188259894) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 1116991671688134708) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 8707664918298619166728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 8707746006181656166450) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187983) (lf 9150404794865009737744) (lf 1187983) (lf 1187983)) (node (lf 135802102669479) (lf 981894675970031688) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892515) (lf 8560117989505461846028) (lf 1892515) (lf 1892515)) (lf 3187075)) (node (node (lf 4093878285) (lf 900805693824106524) (lf 4093878285) (lf 4093878285)) (node (lf 1564859) (lf 105015306240020) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 129749620326420) (lf 7181262891) (lf 7181262891)) (lf 3350935)) (node (node (lf 127005875364007) (lf 113256140750888) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646729) (lf 1004413780731969604) (lf 1646729) (lf 1646729)) (node (lf 16443662547) (lf 8707773020082839044132) (lf 16443662547) (lf 16443662547)) (lf 3424633))) (node (node (node (lf 1812045835) (lf 1116998271643877440) (lf 1812045835) (lf 1812045835)) (node (lf 8929061900174174208146) (lf 9150449851752004452406) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407790235) (lf 8707745983091911983112) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 8560172056890246201400) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 819740897712603164) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119913) (lf 138546787385428) (lf 66524279119913) (lf 66524279119913)) (node (lf 6778560549) (lf 8560199054298754662412) (lf 6778560549) (lf 6778560549)) (lf 3440913)) (node (node (lf 1269911) (lf 9298239962830412316700) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 891817740586237988) (lf 581699) (lf 581699)) (node (lf 13429788193594314408036) (lf 1062977062656868372) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342663)) (node (node (lf 57728185999369) (lf 810743596075876398) (lf 57728185999369) (lf 57728185999369)) (node (lf 5033730061) (lf 1062977068226936936) (lf 5033730061) (lf 5033730061)) (node (lf 139104664576181) (lf 7453286337776762372134) (lf 139104664576181) (lf 139104664576181)) (lf 89619861667856))))))
set_option maxRecDepth 524288 in
private def p23812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a371c6e300151b7636e800a86af06a427a8f0c86470d5c191432586ae0c9222fc4b508bd118625a8460882712dc209443d870610f2778c3851de13eb625c8fac9f430d7c7d0439d870a0e7277cc4b91df10dee1ae837a9f0706cc7c1439f870a0e7a7bdc35f1ef53d9e18787769e671b347994f4d8abe3d9a7a5c3891e953d0e2f58f4c9e6f0e2479b4f1189f23c42780c1b71e013bd61c48f4287370e141cd44bb808a3bba240c35f1de9091e1b18246839b06c40e6441f897a107a223c4b909010e5e1c2839687eb0e241fa43f387120fca172c36105c90ba61b082e885d70d84175443f871610fa19bc35f066d0cc61af8330865f0d7c19741e9836607a20f2c1b303c907ae0d981ea84f306dc13c427d836e09f2220c38b088d0ede1c5844083c706cc0f14387870e0eda235c4bb08d50b8e1b082e285cf0d841734281836e0a0213dc1b704f509fe0db827e843706d410d43b5870e0ed21d8c38707610ece1c383b287ef0e241fb43f987120fe2222c38b0889121625c8484890712e424144878972121a772c3891dc9387e1868e1e9f030e2c7c04f6583623d92795c1b71e553c1e1b08f069ddb01147764fc181da09947a9810e9f7f016c7a241e78a5e079a7dec03907253eee0878f5d07253ee626d860a8e4f1f84393474f8e9e1e6e3d3879a8e971f843a54fb7828205827dac1e303ca003426781cc9f671dcc3eb4fb181da3e4a712c159199134b66968e249f5f1c2c3eb45878a5a149432c45818b02161c2744fad82963be27d5c1b70cce198414040cd819a0324012439386fa0e4a00dc4dd00363d1270fc3610c4e047c17344438716110a696cfab1a5a116c70f4fab88a6113c6954fa988b6114c75f4fa782963e96061818c9f47068c09a4fa18cce0cc27bccf791b9a113468b44c1896213021cec04107393e7e2d0859f09d13e761b0811f05c53e6e3d087df8fc21f7a7ccc0af02cd3e567ca815d02be30127cbc5250a953e56612815b18193e4e1be8039021a3d741c944438bd6110a7c8c13f015605827c7c6d11c63162c3454e259a6638c42288e249d5b358475684511d39110e08084429f1b12ac24e897886670d7c1994f8b82f205fc09a47338ebe1cca1cfc047073d3e267be8f87833a05fc0b14f859efe3e0e02b81e89f0312e425d843e9eff14b429486b884cb06bc1324f7d833a04d2550c96b15420cec5624f7b8cce0cca7bcc45708923472797c6d11e5d0dee369837a9eef0e2c22147bb8a2e013c29f80710f761bc63ce86f09eeb047c1744f73836614940f2477786ba06941bd47358eee1cd27b8c0b904710cd61af83349edf0d7c33383349edb13c429f45ad8b5a16a42744d01835a02041074cf399e634041fd8cf69ed70f0427883929a031004679cd01080e33ca7b4c35f0bba17841984f67835a021c10747738f3a1dca7b2c511008e07327b1c0ef006e0aac2298efd1ec33bec086470b8f3a1c2a7afc1b7023a03e40f484db04f93d763ba870d8ebe1c327adc4070812305a339c4d109a619ca309c52f0c253d66369868e9eaf16641ad80b9046d3d5627c8559035a0204788820d0e561c527a9c73f0e0d3d46123809501a20fda7a7c08704191cfe3f4873e9e9b040422342d386b20b4a799c3551e65079e0d980630482079a7a5c09107e93d263f887348f071ddc3c14f478cc619842744f458366079a7a1c09107ed184e0d986129e830d741bd4f3f8a0619442a54f3d8cca1a3a79dc5990b793ce62cc81d104713cde04883f89e6b1da43d2c7a70f493cce0cd83749e630d7c3378f2f8b3e1ae2796c4b906be19c435c4f2b8bd6040413e41698bb613a4311860e82cf059c0bc81689e530a5c22d80ed021d3c9e27981c49e4b01bc791c7170ddf1fac3774f2181c602ca78fc04f00e11ede0d487150ede1edc0e283930bea14fa78ec6670d713c6e36886889e331efc38c4f17809601c278ac1fd03853c4e33e84590bf53c460d48033038d3c3e0d48f0d854e071a3dfc7db0f7d3c2e1538f098cfe17ea372c6e50faa17ea783c63102520b9a782c0e700f53c0e00b800f00f53c062f4867104fd3bfe22980ef021d3bf627e82ab038d3bee38d87098f861c221cdc04507353be633284849def0e242b8809b07ed3bd633783308d2712f42d7841e87330e141cc46918d221a843494ef38802372a392c11f061204d2375c6eb0e491df63ce877c8eef1fc43e246df8dbe1dda395c7e90e553bc6285839e8f1f1b943c747b98a2e0e8a370c6e10f711d1637287448ef31b843bc4741870a0e72391c7230fd61d02777c385073d3bb6282838507aa0e6a3a1ceed195e141465a47218fd21c82396c7430fb61cb2776c5070a2233d2775c7a30e031f2c3804ee9824a048c0124ee7823a046c0124a7f8172036a309c06303d10dce1aa83728c1b184c269860c936729fc17e82ef05f626ca53fcee714fe0bc44e94ee785e60bfc4d54ee5827e050c1fc4ee39dc63a242058e7a9dc710141ff8e809dbf3b7c7538ee188163a5276fc40507fe3a6a76ec407081233b20e1c1a903853b6e76e8edb1dbe371c1438e569dbb3b7414e8285053236a276fc28b0542367276dcedb1dbb3b7414882a71b353b766dc828d1c993b6e6d58e4b052a39da76cced91db600a40168c929db73b6460d803318093b660158031006e301a76bc19b06e1) (q (ReplayFast.packedGroup 6 0x3bec3ce4b9788ba118c5cb904d877e145c02783a4a09300dc822c10d1df607127b6c3bb0a2e3db2527c523070d01d61af8361149e2dcc03a8b8d04f63cac2f08b9916b61f545cf4921838e17e43da871a80eb293c5b9904d00ea2e4c1b0835d14620d7c517817d03060c6419d8b8b1242087c0b04a4f80ea0d7c1b0904f171a293c8248a2f043a2e4c18c8b8a949f413c5c68f65172a01d45cf8b5b149e00e422d90450ba609943a390518e160432827c35f06c209ec13c84d300220732822d045052e2e321edc3db20a1412e0208eeea013174c2fc4a4f86be0d8407580ed04f22e323a7c0d5201101d603a82ed149e2dcc82786352096195c099846f16b62e6c58f803709e607f43dd899f0c3e046481a874f08c101d682781890d4e05f435980750cb211c482a8b9520a204d282ac35d20962e4403a9053173e116c5ad5053933a0bd452250518a0a0e727f2c5cb04ad01d68258b91149e2dcc827818902fa2d6c09a864f08e22e6c0fd899d134601d422b8fe5172901d61ae89990d9a0d8c4c1806700ea22f43c48eeb206d293e827818902fa293c28781cd007e194c09a4a4f9eca2e54827904b173e2d6c22d90510cae2e6c0998471163e0f045275051a09e0624353817d0d66196428381cd007e04d2827d04b06c20d7452f831517220bdc17c8998a09b41145c6836106ba0a1c14a8b91208e2e7a825d045171a41245cf829716b541268228b8d06c20d745ad82891722411e3298314a08b0d7c1b0827b04f2134c2f0801116b607345cf82ab16e5410e1b083631fbf015c0f14fd38b3216ea3cfc6cb032e3f4a3cccfdf038517962f485e48f2b00dc0df47878dba1c1c08644118182104205dc0bb0f321e543c3879f08261a6481b504180e23c8c0e240c381860314012503f9f060d5281ec1390cba0c8a81dc6cd206d40e60cc900aa06f066426050358c3e046416a49e9894e27a2819c7a10f461f7c3e186410d3a16d2774cee9004a09ac1734f2f8a6e3cba818c12908d540be30b863c81f703fc07d818ca05b128c252848b12e940ae1eb9012a0530f842a850278946129424e896ca04b0d7c0a0818ca047050419a4fe382323f8a3b1c3250eb31d643b14f6b83363daa7fbc2ef11bd154e3d68ff68aa315442678552a043084419a4ff99ff2036280fc04d03b505ce0b98324a03b0b8c315827ea037096c191501987160e2424150178282058a7f1c61f05a51e167f18784a02b1b9c398501380820e62808c4d109c2183a807c7c30b7140360ce8164a01702ec06c50098b66095a803cfdf07254016090846aa007141c2a7500184223dba7ffc5991e721cd42dd4ffd827a04fc0124ffb828605927fcc7010de93fde3e285ba9feb05047b74a698d461aa43474a5f94be29a27f9c21b04553fc6360833d1fa53fbe1f384118b3a10422f2c5e50d713fb637087169fd73b9420f4fe98ade086a76bc0b90b323b5a7e2c3491f893f9e05c80d89fcb14343a04fe38f2e11827a8cf510b753f8602283989fa31b2c7e84fdf8e3e1dd27eeceeb09813f6e0c38134815b162427440a9815a02a40124fd98742187c08c84609faf047c1734fd581723f4e1b98f8301b13f467d38fcf8f9e16ea7e6c5251f97015c7a24fc98a4a3d127e3c50b072d3f1636083729f87050c24345bf8a5e0e1a2dcc5bf0d3216e27d3c1931f0b1b2c1b94f838e061da252fc49d14bd3dd60cd86cd06e63dc63b487a509813dae36683729ec700fc0e64f5f8f8616f23e7c76b0f9d3d4679484c09e9f3c3c03d4f2f8b2e16f2794c7a50f993c9e2ce82389e2714947c147338e661c42787c05300aa0632786c6e70e1d3c2e280854a9dfb05dc3d84ed781b216ec53fc7050f9d1fe608085eb04fd1ede27d87b68fef0d847ba47bb877e1eea3fac1b31f091fce1c48f508fe313d478947ef89fa3c2a3f6c4b91f4d1fae0178f6a8fd3198c79747e186b63dc23edc11f1ebd1f560d48f628f97157c7a747b986fe1ee23e4c0371df91e9e27e8f0e8f3b06a4793437580723ca2130c1af04c106fe0d481be86ab0d541ba423786b608da105c1ad0415083e0d6820e841b06b41064789832e29fa1d2c37f07490b561ac82d483b706ac0ed41d98356076211cc35b04710b461ac82d0859f0d64167423586b608d20e2c1a9038907060d481c0841306b410441c78352071a133c1af04cd098e0d782628edb0d5476b437186aa0dc21b7c35506dd0db61aa836c88770e0c21d43a386fe0e8a1d3c37f074d10de1c1843688730e0c21c4411896e10423b5c76d0ed51d463b687508e7b1db439e47298eda1ca2382c76d0e0905de3d381768ebf1e9c3c447038f4e1c0a005c75f00151c7e3af871e8de71d7c37946e78f3a1b9a37dc79d0df51e463ce879081131f2c04447c38f961f223c3c7cb0f0d1ce63e587388f2f1f843cb47818fc21e023acc7ed0eb11eb63f887ac8dd31fc437447958fe21e523abc7f10ead1d263f887488f6b1f0c3ea475d8f861d723aac7c30ea91d6e3ed875a8df31f6c37c47538fd61d4a389c7e90e251b763f486dc8f171fa43c5469f8fea1a7a3d9c7f90d3d1ec63fb869e8f5f1fcc34f47ad8fde1a7a28fc7b50a3d13363d784cc8f571eb426647138f561332388c7b309991c3e3d884cc82ef1c4c0bb46f58e2205da374c70f02ed022637a808880171ba400546e78dce) (ReplayFast.packedGroup 6 0x3c5c5f58bb717622e8483881ad16be2f0422d83930ede1b7c1d183a5081e11741fb8bb90abe021c38986dd086a2e5278bd04305da2fc2595c3bb07822caa5f1cbe3044e2ffa5f1c40717c52fae5f58be309f6300478b907183660d841b182b31f693c5e8218bf1831205f409a4beba08606cc0c4817d06c20d8c27884ef17d23ed415981348bdf2e342f78b19963213cc2788b7c96332f8c27f8b848bdf2e3403a85ef0e9e3c5c58c904316e62fac5f18b31077a013c01d836106c6078c0f287b7002e136428a8bbd06be0d8c10d8bab038e2f5438a83190e561b7c7a683a317e2103c1fb504189b2163a58cc075171a2dcc83f8075171a3c5c2f7874f163207f482187b716522c8c5dd8b1a963301d45c68f17163241c4594802d208141c68218074a08301d45c68f170bde1d3c0e0871d0de22dcc78f8bda9f63142430484e10b1d2c6603a8b8d1e2e17bc3a78b730076071438e877307262c6422b8b66963301d45c685ef0e9e3c5c01d81c50e3a1bc478f9043081208a458c4f6d9fa61cd43f04f178bde2df43a78b8516e62dfc1dd8b5908ae0d841b181e509b63c5a542c2f515093c5e1af83611f2603ac076828116ed3bd622d8fb0977703b422b8f92974f00dc0fc9040969311c452f474f850642343a78b7d20fa2ed23a7c74f050642345bb8b59051e2dea596c6dd0dee029a3a7c2830e9e2cb4146829316c52cb68468b731782421c5de8b2d03fa410c5914b2d8076070c1dd85090e3a1c5c3b986e107263db431a860f0bbe11245dd474f8506423414a82ab16bd17be78b85ef050642343a78b2d170a0a545de4b2d850642345968b77052e2d62596c283211a2dcc1b08363052a423c5db474f96fa0a545da45ef96e60d8c1ae85ef17b62f8c5be851720862ca402783bf03fa00b40e2871d0e2e1bc4370806f0e9e14f22f7cf1716e641c42e98ef50bde2dfc5f68b2d03fa2d22596cb7317da0ff48408b2d0ab241d45d345ef9dea17bc5c3908300760eec0fe907b08aa0e4a2f7cef50776145c2e981af06fa0d7c1b083630bde410c58e804f03c6079400b84d904362dd42ac83fd0e1e2e04842c77d210a0fda2f7c5d306be0d841b185ef03fa078c0f290432102005c26c855904362c82838d0710f6e2ef2838d0910f6f0d7c1b08363212a078a2f7c03b03520eec28b837d038a1edc38e87170ee61b841c98f6d0a7a17bc2bb87129e2f0d7c1b083631e2e41c48489093212b006414084db03c9424e1b0836303c542465b9836106c62ed45db8b77211f078c01d8057164607f45cd81c2a11b0d7c1b08363211709ec13c84db03d700640f5508986be0d845f4905d1769421e1af8361176e41745f7507fa0fe2f6c1df9086a0ff2dcc1dd83c120fd41c61af836117c62e146008bbd0076418c2f0827b05022fe414180eb16da11448384f179e2e2f8c77acb8517fe410c5988ef516a3102c5a84ef59dea0ff45f8408f811e086a77acb7317d60ef4027803b16e62fac1b0836303ca3bd43bf871f038e0a345ea4ef589b2145477a9085881e0e8a78bcf17210a421e8218b28a10b101c841d04316652cb68218b2ca1030ff41be9081035e1eac3bc8b7306c20d8c0f181e52086012c00b84d916562cb41fb83bb081e1ee2840cb7306c20d8c28a851703d6015c595507fa0862caa78bcf1703fa41fa78bcb7321022f6c5bf8bed16930f0401d8b7306c60d740e1871d0e2e1bc4370840b16923c5c2d980e504ad3c5e1b083630a7a145478b81eaa10341dc83fcb7d080e2e1a5cdc02f173541f61468bcca0f700b43cc5079a0d21faa83bc02d03862e6e1df804f173541d61af836320e715c404d821aa0d31dd437980709ee72e6c0e14b8d80ea0d841b18b8d099e079277dc70b021d2e7e26c83f6971b2e3403a4b9d8f1e1dea5cdcf2300e12e6679181c2972f12dc0608176972b3ddc5dd4b8d86c20d8c777800d03c52dce1b083630a5e018c0f54b5b86c20d8c7b94b3b806e0a7c77d4b1f8aca3cda03ac07516b524fe00b80b2873b105477b4075973a01d45cf845b08a62e545cc839d0e2a1b7c8348b9b127e134c1e983992056004458f8b971eed24fe5ce8075173e116c5ca83d987a60e5a03acb9d171a24fc5b9803700ea0a0c22b8b950a1a412c1ec871d0e16041c0ad84bb16752e765c6839d00ea0a0c49f8b73006e3d825c8c33b06922a8a1cec93f16e600dc0d480750506071c3e484eb09fe13cc5cf8b9517360e741eccb1f127e2dcc01b8075050641cc27984f917362e743ca81f9172219442e283d90aa141ce49f8b7300ea0a0c0e350719ec2071a837c50d097541b61ec8396a0d7177c3044b8d81de03b45cc9063171941a622d8b9520cf0f64832c505072d418e1af836120c304042f58280a0bf15942c7439d87aa0e725c9c7bf0afd00060008003041e1cb41334b8b86c60d747f2493f844a2d6c59d80750d5e0d7c353817d0306089c10e8b9d172605845c5815920be24fc5c882b3055a2e7c3458b8d0cfe0c644a6505f97262e7403a86af06be1a9c1ae894106322e341588b9f0d1619fc4ad493f972601d4357835f0d4e24fc17a890106320cf45c6905f122124fe5c980750d5e0d7c353836112660c6419e8b8d127e417e158868aa0bb178413d505b8676290282cc31920af156468046f98df21c6282ac92512460cf44984efb821a))) (q (ReplayFast.packedGroup 6 0x1f443e987730e261efc1c9851d0afe0ff41dc8b7f0b662e04072841508551f06270808f16ea156426984db20c62e0c22785d116f619fc52085488f2b1744597470fa0c60d7c1b0827904f603ac2f087948a930df403a81ab0f821f5c387857f0bee147428c85b30c6a2dfc5c283cb0a912cbe2288a418f2210f423a83fd1e6e2e023cacb8917062df45ac8b7b14821e5458dc229170d290635786a704521a2a263c4c7209d1e5622d803906be0d74154867f0c6e290452687d706763bea263c4c716360f448318795165e089459b4b2f85062cbc11280ef08b600e45a1863720a21f5a597c225169d131e2638b1f86be0d842f082b104f52c6e113822516a51e76156904e87a306241e884fb16fa1e561128b4487a30624831835f06c21e543ce85e1050209ec15880eb17060f445ac479d9712131e1128b5687a3114401c84f109ee1314263807503560d7c1b085e1050209ec00c828305622e1459c8b870ace2dd408687070f1610ec21e845d08ea2c7c5c080870dba01340288b1d16fe148c1e883868f2b09645be908905622fa20c4d06304b201d40c484ff09fa2f848448be905060abc5e18b6503da00dc3b787950e3a1c2c226810c83131e740c48b1b0076418c03a81ab165e2e2c5fc8b6b20c62fe422880ef007601d46008b5b178e2d840f6904496e3004400e80b296c30d7c1b08283053e09ec2f08bca966b0d244db4b2f97162db258dcb1b01ca2cda58dc075163607b406a879d0076418c14f81c50e3a1c2c3788b61166a2dc45ca845101c22cba5cac76f00ea00ec0f6829f20891dbe075876e96e3418c22d80e1175e2cba59ac075007607b414f81c50e3a1c2c8318ba896371e7401d818920c62c6c0728b4f166e2d0459a8b5b16ad2cd61558b9503892c6e03a81ef166a2cdc0708b1a966b01d401d906303562cd45a78b4116b62d5c5b5c2ab172a1f225adc35f06c22daa59ac07503de2cd41558b5a966b038459a4b6b8bc20abc13d4b3586c20d745928b3516621944157831496b701d40f7803b20c6071c0708b95165d1e76831825900ea2d145f08b65006e2d6c3ce8b71172a07140f78b6a972b114c0778f6096e3035412c8b5b006e01d48448be9055e2f0c0f681c50e3a1bc45b08b6b81c22ca25b0c04d00d92d6e14182ab21111e761148be5179a00dc8318be106be0d840e3871d0e361c2c3da863717d217841408011003a2fac07781068c6f114c2e88f088bdf09542a6408f86be0d8c0474189972a00ec03a81f120c60d7c1b085ef16d62cdc31b844f16e21784140827b0022006414182af0f3a1c5c370818920f62c6a0c4c18902fa019c09a463780760df403a81f10c6e2c6c02683c120f118de01d807503e20d7c1b0803d0c6e2dc42f0828104f60064141879d0e3a1dcc78f83928c6f418c5b585d10c6e04cc5ad4637807601d40f8879d0e361ed42fc863702662d822f7cb9500760df403a81f120c60d7c1b08bef0f3a1c7438d870b0ee61ed42f7845b0fd62ebc5978133021a2f1407586370502173c2fc4baf81de04322f7c03b00ea07c43ce871d0e16418c2f78ba9969e03bc228810c8bdf00ec03a81f10f3a1c743b9870b0bde087c1be906306be0d845d48baf01de11442f0810f0fd60a040a88b210022007479045ef807601d40f8879d20c60d7c1b08bdb0bde2ff400880190bc209ec1578bc520fa2cbc02683c1174d41f638b86e120f701d428c8f1f0a7a16cc838c0e307be10ba78fc3b91e2f038c03d4bdb8e3a1c2c03a851906be0d840778451021e05445ed8281002200745fbc0e501652f6e2e785e117b52fbe5ca803b00ea14640f8906306be0d841b18283055609e413d80eb003a173c27085e104362d5c5d78bfd08a2070c5edc37d00ea06ac38a878b0e2610f42ac855f08ea300c58f8bf6972b09645ca828321120aac5b24b95a0c62f841c18b4500ea14640f8825903560d7c1b08363172a09e413d908901d600745b285cf09c200dc229821b0f3a2e9438a878b0e2610f42ac855f08ea2f9458f8bdc972b01d40f881c1168a1c7438d870b0f6a2f6c594822917ca418c5f0835f06c22e545f485e116ca0a0401b801d01de00f4070810717d705440594bdb968a2f6c1148be48acf0d7c1b18567011d2f6e033871b0f6a2f6a5f1c5b301ca2eea5edc18902fa2e545f482af02692e568318be10ba22f345ca8b6497770d8c1ae8256972b114c3f74b8d877e3c7a5b9c5170a792d9e2ef8f7696b70a841558b60874b0c645d2407580ea2d6c1d24b2b89c2086a3b7c0ef0bdf0d7c1b09063050217845fe44358102020c5d2907517b90e965c680750bde3c5c5f18beb20862dcc0d9836106c63ed43db8283074a2ca45928b23165641c458d8ef516690e961af836306c2079426c81e3002e086c0d98fb50506145402587b71e2e2f8c5f58b73074a2f6c5e18bb5174a0dfc1df9071035e2d945f48bcd01da174c18c843504ce2f748428746874b2f8c5f5876f07491df63be870e8edf410c0c4817d026a2dcc8218b2b03660d8c1b08fb5050607940f18017009641c43b78b671dea2fba3b7c1af06fa0d7c26c8363043614545dd8b5d16c62dc418c85d3086a2da41fb840f0f72115434086e50ef510d62af87331e990e960178b7320862f8c595837d06be0d8c1b081e509b2078c00b821b0a2a136c00c804b0f6e) (q (ReplayFast.packedGroup 6 0x1e2c385843b1dfe11740ac89d7070e0efc6de478789d61c7e2e880ef0deb17e431a871f0ba203bc37a843a8e8703bc341c2ab0e85028607780a10d061d0e0fe90448d07028465b86830e851d6e16b81e88e871f6431b8cac8d07028407786828e1b199c34544398a32407a050c2ab055232b2005c4eb004e002c0508c188147145c1df853e814303bc65c81fd208a0a94677400b81de13ac013800b1bda32440fe80a1054a3aca050d0451bd9002e013800b188a02840778c451e221c74385810f02b231da050c2a518ed002e07784d309a213ac2678027001e0e0c05084051bc20fdc262840f1bb2145c1df804f0746220c3bf870d0016028c08440a181de009c008800f001a06a40fe81c316761c5438e878b0de23d841418293054a0284026804f0eb60e1c22e843908ea0fe420287428eb73a1c73181db1c511d0e7458e671c5a076e16b827c81431e2c39086df004e0044007800d07061b74041874304fa0afc05083bf1d460e1c22e843b0872132423a81db07f238b416b8e8a814302840374743801e003473383f907ee11d4207843908ba0e1c731867d877e1ee21f5c4eb0cfa0fac76a8deb1a161d0c1528eb08e8703bc0138f110e3a1c2c08781591d610fae07784d1099e009c007800d07d637a46468d0905561c7c2e880ef004e003c006843b087a117423a838707f23b24768804f01061e1a1f5c5d101de1344267875b0e86305415587950f0e24cc21e847507f20fac67f493385561c7a3cac0ef009e33ec1c3845d0e3e10ea3c3c2ab035203bc1c187868eb71f543ad82a91b851d6e3ea85d101de10146ee83f908ea10f438fc7930d071c34086467d9afe360468f8ca30d0619f237ac45d08e51a0e1538d5c8cfb174478885cf8e361ed433e85fa8acf1aa435185558c0e1a2a2a4c6312061131626884cf082a0ed400b83f687db00ec0e342c9838e0d443ad87188293085c0a4832e8003000426281c10e2a1cac39f82c88003098c00087450e3606fa181c037063203b4107872f0e561d1438a8267098a071a164c26304c2132c004820e83af03dc2ec843c810b15240c4808517662f345b1803b09fe0a4c07681c70e3a1c2c086845716c505565cb87b0817b142430840858a9206240428b45167e2cdc01d84ff051a071c38e870b01da057422b810e81130ff45a940858a920624044808503122ed4146807506be0d841b1821f12662e92047c2c1060502165b28037176a0a3458b822917ca13e40e387150e3a1c6c38c872b0e7e1c2c3df80bd0eba03b403a83190ab20214130820b03a2023a05ec21f17490216076807506a60c642ac820b041e099c1a7835104c215fc118822f010a17542eb86cb02aa0b2477e4089807613fc3ca8283056a0aec0e387150e3a1c643b987bf01122d7c05e84570726075c1148bbe83af194c1be855907fa2ee404881d707da182433a8be30afd0fb6268850307ee2ef420a83bb176d075e03a81ab0b9e138438983f70a3a10545db40bd974241d42b38b2e811300ec27f8283038e1c643df871b0eba1c5439f872b0e3e022422b80bd043e2d7205ec319017a082c10484cb02a7002413340bd86320df41148b6f0ab202f4107800904c102f603a81d705960b24117823106322c440d583530ab2083c38880850bae1a0c2bf834f06a21b2c0c98efc811f0a0c1af835d166a041a044c28309fe00ec4fd8a71038e03b4141837d00ea06ac1a9836106c60d7438a871d0e16043c0aa8153141e0cec53c8a150592097c0eb81d50e261b742aa83ed017a023c0448b150de9283e03a835f06c20d8c5074a7180ea0d7c1b0836314e127ee03a835f06c20d8c4fd8b5d14e30c64507ca71141607444dd479586be1e5459c8b5f051a28ec18c8a0e967313fc01d835f06ba0a9451d8a450676071c38e870b02211e563ca845716bd2cbe5df83fd17711e563ca8457141d2c4e38e870b020d29ce329860e945f194c3064a0f96ba27ee83a856716d20ff45b74795851a01d41af836106c624ca3b7c76b0fcd15260c48b7716fa2ce42a4876f16b22dec1478b7d00ea0d7c1b083630f2a2dd4499c3190fa727ec51781d1132d1dbe5ac8b7702fa060c15d81630bda2dec5bc86530fa601d41af836106c60c643b7891312660744480476f863201d41af836106c60d740aa81530ede280c5048a0f0596270e363863d0fce1dac1aa476f96f22c4c03a835f06c20d74117876f14de29cc363813306aa26a458e876503ee1f7c321476f80ea0d4c16481d102ee1da41af835d136e270c387c6c706a9152659c8b7705da2dec15a828500ea0b041af8361145e0c6410f8b74898f1344270860887a302e40cb8ff083130d7c1b0906303120f442638b7d16722e0c38782830a922e242f08b5905021dbc2288011003208a45ac8039170e0ff45c0810d0e121dc41c983b901ca2cbc03d8b1c965f0ee41de8b7f163710542144a4186862a3a3e9cb750f2b41d42b38b8107fa2e1a2a4c189098e2ce458d818920c6131c5c183d116721c3c1418b7d0a922d641af8361050203ac00c87950c6e2dea3cac039089e17441be87d10fae1ed43c5877308760e4c22e83b90fa61e5458d47d380ea06ac2aa84d9099a0e1c28e8b7e8f831b743834549963613840478b7509a6136c8318b83089e1744141837d00ea06ac2ac87c100062dec33f85fb0a92) (ReplayFast.packedGroup 6 0xa5c6d04cb79ba232dc1ff8dde980330046ef83fb1ba136360318f449ae310dc6224c85990a323c1dd8c8088d3018423483869a8335a422a8d809a37194c2894cb99b5a32e461b4cef9bd2375c1dd8dd08edb066c3b64ce7862e082a65cc3bd1b5d32c60158c3a995f1f743f387490ed60b540b5837099270efc1e08eb68edb1b347b8876c8ee31dc42604c058c321902600c4071de52ff67cd84c08f231e4432045b58b6a19043ef87c697df1e8c3e185b4848b09142d84beb99ce0ff46714be397c6372c2028cae97c7102c1fe8cb097b70ffc67647c18f82043a5e5c5d301da099a59cc0ed16711c4626984cf05ae1d6c00c828080db00b403644758e2211d2181c28f060518de27a86368e9f2c643a74bc78b323db25d3c29f174d2f160cb8fd48feb410c3fa47f386c61fca5c1c52117052ee601981c2838b00dc0e24b3789e22cda2e8c35f0ba10fa601883e8976f03047f74baf832e3f9a5d4c1b11f692e861ad8f388f5700b43d54b9d868640f23f5c1931f891f2e1be87ea8f9306b43e541a983521f223b6c6cd0ed92e663698f6690eb2e645ce8875067620a25cec33d069220625ccc86d11020d0c40d4b978102156410642878bc20abc307408f83da0a1c04742d38c320b4a5cac2110bed2e2e0a18484971301841d94b838ac214042744b818a4e0ed202ec05d03192dfe5bf8295052635ca5bfcd3f0556398a5bacb751cd60aac6a14b75852a0a4c6c04b6b87820ef47134b6996c201d45e38bab177a0c64160800096c301d40f881ed178d01b60f78b9900d92d7e2f2827e96bb101c2008e9496b30ce419d892c8b4f169c2744b4f83423d0259dc6c5205d2ce62e98264966f0eec7de45f98bf2259a0e2c29f03892cbe2878b2e966b414c5194a738a1e0acc5394b2f8566073258ac2d706292c4658981c694e300f478b4a0f85ae09f400c875a873f14441cf49fb8a1e0ac47b149338e421bb233ec8830cfa2d1a441c4bd0b921fbe072842c8fb3027c11547af8a22412a0ecc519009a07dc0ec47ab89e63c523cac4f3038514fe27883c103fa14fa3c9cfdd01b50fb627f83ec8f231f7c3d7478f897a0f4c07284288ee33e6c32046e58dca1dc23c6c4d103991e2e2f0827e8f0f12e425e83f507e6003c2688eee821b04343bfcfaf0bf51dee2f0861082133d7408447318e620d523bccf290b791d0e365836e8e633d7c3b347118bbe3e0233ec6830cf91bd61c58f428dd70aac0e24683897212f42b283f28cfb0fec2048b4c8bf325b424689648bef19c40a683348b7f018c2df45d18da23c722e7c0ed0ba60a5c08685779ea6099a23ac0fb1eed10f602881d88877195c2a7443984ce1cb482b4437886e0a5414b8c1a886f30841558c3487d7148c1da43e98552056477f43958cca111a0ebc56507ed03d62b883f880173fb40e14007808a0104023838d0a1a142c1ca8505000e003c013844d0016112c6c0407f870603d403f86dc8017002c2258c30814304c4096818c80171344275800b0142112c6918d7903fa0fdc0e1840f0e2a1b7c38f84151ae50286202844b1b05002e2258ca6800f009c008800f001a0fac00580a1000e32946498ca70ba2075c38d87b50fde326a0ebc3571935001e26884eb099e0e0c0038d831a4217440d481fd03ae35c41f4871503850fa628b86df0e261c7c1f4840f07ee35da0ebc1fd0ba20e1c22e81c308061c546bb878b08720fe2003c4d309a213ac26781d7000e348c21b8d19098a101468d44378ba20e0c28b83bf1106101468d83f907ee11d4207871f0ef61de43da878f0f5610dc2bc845d0bee18d4239400783fa070c38a86df000e10146bc83f7082a103c38f8d72800f001c20285d103fa070c38d87b50fde356a003c5d103fa070c38d87b50e2a1e2c36f83f907ee11d4207843d086e001c22e83870cfa11cc31a85f905060a8413e830d1a95075e26884eb08761c5478a8d11080a346c1fc83f7082a11d42078d1903ae145c1df804f0f1a1de41d1443b89a2133c1c1878b0aee348c68885d1035e03dc0eb843b08ea11741fc83871a363464041804f0db915de3c584d10aee35140eb840508ea0fe46bc457789d607f40e187170dc206a41c185d10b9e0a543418d3f0a2e0efc38985770a791a0e26284051a81173e2e881fd0b9e070a21cc475086d02866178c1b186230142e880a11e221c6c3da87ef184902861538c24801713ac0138011001e003400580a10faa310c60386371871028607784eb014210e434185d101de13ac3758711052e1bd4385815b1dfd1c4626887110f1a1de42028da307ee10542078da10e3f145c1df804f07451c4621e847507f210146d146f58fae1c7a375c5d101de369c14b86eb0fae1bd2375c0ef20a110e627584cf0e8610e40ff81f70dd636dc3ad8d928dd707dc0ff85d101de134427584cf0c6e1c443758d8905ae3d146d7822d04760e1c2628d9708ba36c40d687cb08761e443984711899e07a46c44637855218dc0ac87d70e163bfa375c3bf009e101437583f907ee11d4207843d173a1ee2375cdb105ae363221cc4cf09d61d0c2e880ef09a613441c1878705060aa4151827d08721dfc3c987bd087610f422e8475070e0fe46de8517077e013c1d1853d11060f9c38885771bbd10e615f86eb0872362416b8daa8f0f133c27587430ba203bc3c387d10fae)))) (q (q (ReplayFast.packedGroup 6 0x1ca122c9a9067623fa039c6ab0d4a01cc34740c5938e276c17b89ac80e701cc12885910aea15842c682450a42410c06284270b560af42ff84e9106e157c424424580e6108c15e85ff0346158435b86ab0d6a1a9435882210496037c2d88f7f0fee09145fe82b4848b3e2c19a40e9a00e415a039c6ab0d4a1a3c1888073084e163412880e502ce15d42c880c50d561a9434685ff1076169a062c8391096211c41a8bef108501ce07286ab0d4a01cc2aa868b045617fc15781b50ad6092c26e907909d2091429381b501ca068c0968f5f018a05247bd8145191a0092039c24b0846037c0748eff084603941e981670aea0ee412880e50506035435b85911e4611b409684750fda36d47bc80731f2a242c841890c991b0f4c02442458a520912604cc1503ea3022627cd87191a07d46274d8783fe07cc7194c43988638cc6f481ef1919310e6c38c4303e2313a6c3c1fd1b0d423620d8426a107420c8254f85a00e3e12843cad305f229f2842c9cf13620bdc4f95083833606544814c1198220eec60a4ecb87820ef47654b018a7614e458050078f9e414a7c9cdbb07fe36fa791c6ab0d4a1a323f6c6b70d56111c3f681d69d1f32d40f78cc69cb312244844e0f83f207bc7074e0b83e63652028c0511e19379e60481f11829375665a81f7195136d64f0848b13c501ce01680731e4606fa6c8c3ed09fe00ec8034d879b2607dc6f44d4f9a9235542278d4e989b03bc2288f92988f0af416b82ba9867361c6238c41186607d461b4c47988e07ec0f68c4c988f311c6344d879b0e07fc0f981f91b21361e6ea8d8703ee36d26eac1fd03de382a6e9c4f709e237a26e6c4f309f213fc7614dc98a523d12623c1f1188d322e645845b08a23a3a645ce8308a639f2615cc8b184e30ac2278c309917372422d845119153726640845318f5321e2288de696d7373c6c581f71875221e4438c73187207c46244887910e370c0fb8d88910f07bc0fe8e16910b373468b84531ba51486290881d8a0215322afc84110662fbc42243918d6240141c585a7110a221c250881c810f31f41fd8c8680db01b41df83c11d6a39646b18e931b92021c720406d80da3a646e78d691d76397472180878abe021a036c391077a2dac6ea804d00d940168028472a103275c4ec84a1120941fe4e7890b067626fa41dc83b10821284409507d938e1db44ec4fb58bd63ed2181c037184d01ce0168072810f021c18150798d561a94345855520f141ee35586a50d1d41e62ff85a689bb108c26e4121826a04842394f439e8625da31fc6c70c7e0d5282bc6cb06a92a1e30b8a86a0a71b2c2dd4f719ee23cca828c3bd19f5412e3648f50a08b12944ab45b78d9616da821c6a50d6240f63018658927324dc24489389e8712ac57d4dcb9b960cf41a489469b972aa419d897a97fb372c1404aad955a0cf41a4894a955b260419d8aac96771b145fe8b3a91df2384477409d82fe061c04e8ee681271adc35a856b04363d0c049818c99e733cc201840d08123af231fc76f0c7d3fde477834b11a923867fb88b5068623824adc33f0682256a459c345067222ca35ec6c70d791d3639c874ca06300f4059501f895e12642558af89fef0cf41a488b29fe31dbc8174fef8ac2163a7f3c48d12a53f766a38e4b052636aa7eac19b09813f162c684e88ee31b1430b87709f6b040422248d398da0ef474142f391a60bcc47648d39f6a0bf417b88d29f6b3fdc52f4faf9f5e0d1c1a488b09f5f22ec1a288da9f4b0ebc0324f818026007c05943a98752019249fc00d127d3db604085591e193d9e1dd8b728d7b1af456a4f61867e2a52546c33f1519372e35b86b501f2372a7a9cf531d213d7e35b86b51e423d0c7d24f5399be102c73f4f43812e3c8279cc4df09ca16c21b8c6c706e13ca64aa8a9106862b52549c33d12851a26307868894970ffc6b54a3f947e292c549833f12ad3c9636286c715a10316062806492e7129424589729e4315ac10d4b9b97361eaa565cac1092a2b2a092c0c5024a019278fc28f1c992b6656c895706862a4a78ece771a8e0a5c725494d86720d141a3894c950f18645434f17959240d453e4ef3868a0ce44a54a3f9de624bc19d8a3e9de70d1419c894889bb13747794f158ad20fda046c08d01160632788c00d001e034a784c5210a991a5e18486969dff136c27085b09df70b9c17281251e893bce27185b09dc706cc0db82e49d931aac352868a9d4714842a545a78b56169a745c6bd0be218f25edcea717b63a6a391c72304cd38b613682e69c530bdc602469784da3f5a321cdd5077a373a31fc6430d2e18fa713c1951169104e06081190742187c20943c38a760f0a6f0c6c50981377e00e801901a535c61348f06825304a41754d198f0a2dfc1df843696eb046422f478596ea34643c28dea886f10dc6b84785852e0aac6d244138f0a104a2dac6c30b692fbe29a819b17dd377636484c09bb312445654d1996ea347a5bfcb7f1a31375e1e083bf1b912fbe3648bef0981372e07e818c99bb3b8c6708cd907fa33726dec14d028a11126d8c02d0f560efc0278f249b5f04a41744da7991a3b0c1de8ec897272e4c38c443d8a3a10f26d1ced11a120ffc7614d1b8cae346a6d0c6570aa110de0dc843718620a4c6304d97806e070a2aac6ab0d4a1552179c8dd05e6235268ccdd91a32) (q (ReplayFast.packedGroup 6 0x8be27b84f109f63b52104c033038e1be405341d58a02163c26c84d10a95070626f84d70a95055e27184d50b1d03ce0da8db481e3189c173407f9ffa0582000cbcd06be0d8c13080f3050603c45be807506be0d840008319176a41840c48be1006601fc5f48b5b17862d940f6815901de2c4c0df407f81e2000418c8bb503122df4019836106be41845f087a70e3a1c2c1f48b64800303c45be835f06c200045da906103122f84019807f16b60e945b28be90e3a1c2c1f4407f86c20d7c0008bb520c22f841c180f116fa0624019843501e60a0c03a81ab162e0d4c5e181ed037e1c5438e871b0e561bec3ae8209041e08c4117855d0382075416382c50dce01fc07582810bc22fa41a6815702ee1ec41b4867b069d0d361a880a7069a19ec0cb8efc838303c45be8075178607b41af836113510006079828301e22df403a83670a7a2f0c0f682c10382130c000453d86ce03c45be83a5006602121d2c0f3050603c45be807506c60d740df81c70f4e07bc27c8b1917d22ca45f285c50ca2154403c825686cf03cc14180750e2a1cac39f83a506ce132c13382630012074410443678e2a0d9c1d2c72b01e2340404243678e2a1cfc079828300ea132c2ad855d0ab2098c165835d06be26dc5f28b1706a60d9c2e489c086cf1b2c2a940f381e22df403a835f06c20d8c0798367179a0a343e9436781e60d7c1b18bcd063209865d290730442087c5ee891317c903ce0788b7d06be0d845da908920c22f843ea8b6481e318dc5da853d162e01d41af835306c20d743ce8bc3058208945a28227043a0e945e68be5174a29bc142905906ce0da4118822f0e5e1d14130826301e603c42eb85d51df91e7631b8bb516ca03b43ce828305662fa42e98637176a089c10e8225074a2f945d2843916891e765b28637176a0d7c0be8183044a0e945e68161168a0a3c0ac89228a7b261c29e879d176914f65e68b6506be05f40c18363044a0e9429e8b44930f261c31b8bb5074b08741d28bcc8c6f06241138be50c6e2f324c3cbc306be0d841b1835d1406282417a89868c6f0d7c1b09061163e2f845f4863716c9244e2028b448a7b05840ac89128a23146429e44138b3a104a023c0470a2101460d580509fff142c82f40a389e607f43d58fed01453cd67918f3520ad067e0cf80af02c939060a58e409fe30f1c75f4fcf829a19c4199477786261dda3b7c76f0c753f1626b84e70c113afe28683969c83051c0124dd79d7e13a25c9c6690cda13a22e0c5c10d7109962ac8b93035107160fd81c480df17641324029805201ba620c67f09ea15fa602c03f00ae01ea394c1d1180a080439487e68b4f17f430085a6815b160c05640f5813603d261ec063187915162a2854109d130ee7208e43077e3152321cc3b1bae190a61ec52f076930ee6208c3b077630f27e1c5e504f5248627e89209f5335ac1fd8d768bc7179c2f186b88c5318a435c85e708d53dc629281e89ebf17742ed86b89e87065c3638ff106a93c9e28786108ae33cdc3378571066903060608f2695131b345444f398d962a22310c6230c4213a2794c5851f893c9636a85810c4217f432c4547861a1fda2a1c5430a8d3c8e36490368a8f151c7a347358a6e1b0c05c8f3b0e6a2e82778c3cd17dd3b4e34e85bc9d7f007c1fc4e8789f60dd42e9877e97732ee44eb4e5b8a561ae2344c4d109c21a2272cc4cf0399234e4698e868a2314443a04e2d8a6e1e12344c6630d11113e2278fa91a81374e29a89a49b6b06cc1234daf832e3e126c6c341068e2a3a6c3c5990b761cd411c4d1da07e036266dc11f026932362268ebe990f177c21f444f889e3b125fec18102c52fbe02c807a9773279c29a89e4970715b41f94b4f861e2d3a5c0c1a506f52b2e30186909513066c7b8436f8a8a15047a341118d963f3c1b7410b89fe1144077904880070444001810a950303bc0768e5a94170cf4480497f9372241419d89c692e7240c4ea8343136d254e19e897e9277372c7944939894212244a9491593da27d424d890a9097128472c484788b63642421c5390b7118de0188636907713fc6e946bd8d8a1af241cc6c31e4920de27c8bb88d2f18ac34b48358cca3f0a3f6c6311b5d173e2978d8c8b6b0d6c7ff45b199be336c1dd8cd8818b03142d882f9060229da2d8ca8105ea2ada2d5c41b170115ae18c85ce8abf14dc57e455580823bc2290c499094a2bd226ec09908f6053a00dc0e7003512fe5058a150676245a227ced308a236021c8c391190e348a1c8c44f08b634720b7ceb11c3607c46e3401b8b86006a043c2f7135d01ce29b85b480db421c17a83011511006e83d824b00e61adc35586b50d4a1584036801b084613742d88eff1e722e0c1138f7f1865006e036858d049601cc2908227084e30cc00d856a80db03940b78221044e0c242d5858d06223a8c03980d5211a109c20b86ab0d4a1ac434681670bfe0abc802839707220e2c03685a7010e3e5429c882482df03940d1824b084611b477f830906220bb42ba807304a21adc2c8812d1e46059c06f84750fda05bc7a188350abd05be2aa816d02de12fc0cd8195208a24e47ff8914906b03a436585bb03261f1c4bc893b0fbe14dc71445ab849614a22b5c5af0d6206cc6e485290b4e017c71645298a5207922afcacb12a91556825897280e71aac352868f044e) (ReplayFast.packedGroup 6 0x17cc6f3866082df135c273860b036e06c43b1816f115638b445447639bc220020b7c0f3036e06c40d9891502de17cc3b18e4710d53786079885d1bc2297a555c1b703662aaa73cc1b1036606d46f881ef1b31391e0e88d889c63050c5d24de7836e06d41a0834b1062322c4094de18e6a214a6e6cf81045536de42d86e704611e1642080f3036e06cc0e88aab10cd03ce3c2824b0f0a03cc126842c9b6b14dc2de4231836e06c41878b990461363e1848c07836e06cc7ce4bfd905a0bd44294bb5862221fa5bfc823067621ba589c807100a0cec3fe4ad99c1a3a440f88db68b6f16dc3e7874294df065c82b47e3a01e1f8a490c3010a6e1cc21d0c3a11bce301a0c3c187048d21461758314909f15d411540f381a216bc07947bb8b1608ac12a8f808f0b213c24e88508ebb06dc0d882ed056919ce0db84d709be394c72a85c50a9519c636c8f408cc306dc0d8875d1b8d193670d8dc703de31da324c14d0ce116a62d482468c230c4c187860c89ab135481d45978b5e3c522c0c4630b7d15162cb8730886f191c32686b883170aac0d48037162504263118530818f00e407781090725001e0518006815b010403d40a382f62ff2003c46f0b461b54068830d019e078c18880c70196062c25e80ad0842107420c85cb086e15142c0864b0d7214c47988b7d0cd6005432986350b92001c7c080b3008a089468d84e8800f29bc6798011004e011c1cb800704fa13ac051902d203e24b22c0c07b008200f45da45458ba219241c244378b461b540c584bd1b9a005418685a30b96106420e842101a2033c0f180c701961aa429885450cc2194c30880130b021a42051c4370f0a2dfc05187bb0cdf07dc6c74611816617245374545897a062c18683110daa168c7e185cb0832108405680d1019e078c0658187030236d433985c90a8a3d7c3084545802a19cc189831105da04cc1cb8b7d0206009433789210a8a24942538a4c9243296c4d1876d889e30ac0fb8d2c8cdf40b449d8cf316ba010c56c4545929a1db228ec0150cd619bc2a240518a3a014214ac2951241375624a84ad09422c2a334c343149902b600a84191b6a3754354866d0cd2151418680c7030211c42418f7700222dc41cc80150b46034406781e3083a14c40568cf29bab10640c084869ba306540c9819111d5373632586b88ce306dc0da8671066d36d60638f81036206d46a7c5c9045531a66348347068a25b2634ca61069224a2633c9e313d2241a398c6cb0e612ede5db8c6f077e3a625dbc3bd077631ca5a2c4fb07252276189837a912f0efc73c489598ce0eec6344891877a0f0474243698b320da482946d78dae3d02415c6cf20791d4e3a9871689c70f0472344d59dd61e2225bc62705d10e262fa82fd1e850e1636886671c610dce0a08ba4802b0dcc00a84a311290dce2548015871200544158bb7112d055e19d837282ab12dc0aa402196ba3a9c1fd8e9a802b0e240a884d50042138c00a815701662d141c2415784aa055c1c4c38911211bee36186fa9123353c448849d113936c617b8f329a9f122c24888949a0309a415a4179865e0cc40bc86a11e8105562ce8154996f199c3464b9d8d9616f23acc759173906160c286b88e5b189c17242678632099c3968f4c991705041974b458b92163a4a6cb4512992fa61f0854c898709a417282e30d52130a5f2c4ff03852f8e354868a97c309542134bdd833203620abc15701ca0e125e6c7630eb90e866ea81fd1d1d0e562ba85ba87170664825437b83420dea1c4c38907160e5205dc3a101763f625dbcbb7093a124444e4bc3889a11246134bb7828640625dac5c919e50e161c2838919e51a4e0688692974b06740b14b9f827a058a5bec5e7087d2d960ce902496a32f8c65b4b45869218da4a6c637129a416a594c19d1ff52c5e32686da95b3357c6e282ab1d65245648a82a70eb9245648a8d230522344248ac28f055236a2425c84b122911e635c84790989075e20a81d695570c2c7ce4a9796a22ffa537c39919e5259624584a5093a2592518c40b07fe2fca2b0c5610ac61ae23ccc4ff0f312826302851292a72b644a9894906922aaa4a9c33b12a5280e6e6883b1ba213b46e749c18bfa1804274479980761e641c940c986c6032404c818c930f0d2c54b470d8da61c324a0cd1f051e369245fc8c305ee22fa0a9c31902a6083a491c399000e0e5a489c2f914611f560cc8de0825318c409447d3834a336a3d8c41517111e9e32384728f3b0ccc839478381ce10ba262c5e308890ed626284150e8200340078b9f07691de620a83b48eef05342224763852a0a9c1558d3a8ebb1d7414982a51cad1d766b0828d1a89151e31385468e8b3e0c06b472f84d2387a37dc191014a3b5a37cc33b1f4d1b9e36b87768cf7134427086108ca307f46d84637a0aa25344ad89408baf035412b45d581222fda2aec5e50501156e269858e81bb08fc7a240d781ae05b406e453d8d861d943b387df0f863b4c32044c382fe0cca21ac33b1f4e04e43b143e98792107a1a9c6671eb108d62cc81d106a608d21d2c4cf09b618421b4c783176d0d9e0a18f3d0452059216ac16b01b105ce0b982d486a71d34168435186023cca1a7c599069b1b243bc8f2285cf354c2288e80858f322c6a742c589b2138413f8efa80df03dc03742618aca0fe2118cfc5056d))) (q (q (ReplayFast.packedGroup 6 0x6d40b78fa1100a06f44368197022a06ec418830106aa1da43818207836a05bc07981b10b1608ac04f8bae837b094c08a41bb82de06dc0da8fa10d8a21ba08ac231022a05de07981b7036a05bc7d0880510e220c4555885f0e6a1b9c439411582de02fc11886d3169e08c411c8115108a05dc555886882ef03cc0db81b10366096c0e88d85054a349208ac23102de02fc1bd823901e606dc0d881b309be04543ff8aab1006096c0e88d85054e381479f82331c01045605f816f04620684369836704720454555816b90ca122c4334115802a03cc05c84e709be135c2728dd702de02fc1bd82ed04b608d40b58115107e045e2458840822b096c079835b036e06c40d381b3036a07445d08b8f1bde36146ff87370e76081c102831b037a06ec1c0874b02ee0b4408b81150c3a186c786416b81e602e40b780bf06f60bb40b5825d03a22e843a682ce84bb1b9c424423581e616641ad86c30c3208d412f825d0f6605ac3a882d284bf03cc2598735107d08d6079865f063a08d441f425d8c321b0c07980b90b320d6c3d987ad0e0a1f147e9840d01b108e6079880110ba08c44168aab10a61cd43738a5e846303cc1168256832b1cd452f40bf836e06d40b78fa1017e0654118886f0ec6208a118c231032a213405f81b7036a05bc7d08871104a0cfc12e42318462147a119c5370dce203a118c19504a208a436484a509161ff42f98812832b0f8c42680bf036e06d40b78fa103622dfc0ca86cd046208ac2528239104908c60db81b502de3e8405f8b7f094a039405f81b7036a05bc7d0881906722054079884d104a16645bf8233162608a41188db11596209a119c0bf036e06d40b78fa104660b0c12f825310c2206c436833f10ae0c246038860858708cc05f81b7036a05bc7d0886f104621ec19f8db684bf08cc05f81b7036a05bc7d0825f0586123c58942c381e608b42eb425f817e06dc0da816f1f422aac42f8b99110108e607985990aea3d42119c1b502de02fc0db8fa10466206440b83391b1e2052119c1b502de02fc0db8fa106760d1442f8d8f10a902fe1ca80bf0466129440b4233817e06dc0da816f1f42192405f819509620c940b780f306b606dc0d881b3036a097c6fd831f04b608e42cc859d04660b341b28f6b0ed205dc1618e070f7603cc11681b310ba2234188884504ae070445384231c2e14ec44442cd82de213443e825d9732217211cc1b70366097c6fd825b064a0c8418f80f3017e0654258835b096a15fc11c873b059a05dc362825d0586094c7038bb510ad0b3639d873902ee0b3434f457f817e03cc05c848f094a1ff2247c251091d147e0d881b5104208aa25ac0bf0362007c0da80130bde05bc2ba858b094a12d212fc0bf01e6074443a4195833606640ca881b04a21ff212ec6cd0d8a1b2443e86e7114d02fe1ca8867064a03cc0db81b502de3e84437820510461d7c3c282070ff619d40d881b3045221040e88dfb1b12386412f825d04b602fc62480e11f0102fe27c80f303a2069c0fe802d038e1c5438c86dd0e261efc05f804f0b3618742bf8ba10e7a147a3c2c0f3036632f40e888408ebf05bc07981b1036a027c11585750b16228c0528599101a09447e8887a8b773bbc7084395872a208c2558892896b066c2dd80f2872b2aac0b780f3045a06c40da8875072a12d412b4395955603cc12a83950aea123c0cd84a50b7720942cc8f84891f129440d439584aa06c426b81b309be06d411580e1110e151c2a54325864a094c192816f01e60e544098841108a09442cc86c90ffe3d5c7a487c5091e16ec41f85750cca3d621cac325036e06d40b78fa1072a21bc411875f0ec70cfc5cc885a8ebf06cc0da87851be10e5619281b7036a05bc7d080f304a21d8c43888050b321b247ab8f490f8a0e543af476382de03cc0db81b3036a1b9c5cc8aab03821d8c43581d104b637ba435c1b510d6220443485371c7d220640b833f10a51d7e1928251036206d46e64325864a0f8e40d84a510f50c960da816f03621eec3af83250676204c19c88150362007c0da8013104a0f8c2ba85ef97ee08aa1f1c0f30b32208c0cd80e905ea363c40b43258ebe03cc0d881b3036a37c46cc83e31046210409c819303da07c41b687610ece1d5c3e1884d064a228c34a8f3a87c706d40d88d99036637c4079822d09ae137c426825710ea39e40f88c531c7e0f8c2f74875894a204a426c1b503621eec0b7475f836e06d40b78fa110de06dc0da816f1f4219262528818896b162c6e642318ece1f0c3b4870301e606c40da905304622eba1e8c4b5096622620b7c84d02de19242e483d08cc3039c44343d1836206d412a822b013e3e041e888a50ebe19821e8c09f09460f420b7c16f1102128c43d484d82de03cc11681b109ae13940da82570b1e20a6072822a9023047c175475f82de21d424584a31c622282330c6cd01e602bc5e2881087a303cc43783d1101910463b4875f082119260db81b50c920cbc0a08661114212644144821803e004c5fb481f9952056468747d9852634a2330c649036e06d419781410cc22084249881e8cc31924256849b111d05be128816e8c17096c6fd45f381e602e40d881b5045615d42da85f30c162aac40b460b83423fea2f9caab10c908c62ba87d882df094c27384d70dce08c455581c10c1605bc4268849105a) (ReplayFast.packedGroup 6 0x2aec50b8a7d08262b2200fc6c7003e0bdc30c8cae85971ac43528658858714945f44295805601c212fc5271cb5005600a89c084bb0054794425b802a2e4a11cc0151c8101fe00a807e846f00547fe4235802a150a119c01506dd08c600a8f24841300543104207802a169a04ec0150139030e00a80c2840b005477441d3802a16b2054c0150151071600a8f9e82d300540b441c1802a3d1a0dec0151dcd009600a80248377005427441b58ba60a520d3c405081638720cfc5370a79061603a8b8503ea2de20bbccbb03e2337a0b8c183030905be0cb835482db16645ce416b86ca253209dc19b1e69045e01d8be4822b1b347ea411186161f4a074c4f3038903361e283b4817f005411680f30199029e2ef847480e712ac290406f8672256a011c0cf0751007e3638e28802705bc011858b003e004c212880d04a621ec0cb80f3017221040d881b50456027c03980d9178a1bf438086991e921d9c3f0836d03a204ea00fc16f00461b442c58f3d036206d4115809f04a6004c212807300dd004e0118073017e05bc0d8801f09ca06d41fb883504aa162c129822b013e004c037c48b01e621dc40586cd1789004e011816f0b1602fc272801f07ee20d4445889b07ce01cc75384d700263bbc5ae4023833e045c08a80bf02de03cc1ad81b7036206cc0da8111015e05c411588350aea008c4198845105e20fc2cc86cb025205ac259865f107a05dc424402382de02fc08b8171106a02bc08880d5022a01cc0a880f309ce06dc01181b1036606d40d38df11bf6362465e82050066029c37b873f01d204a42208e150fb201ba074c117034e02fc05781b1036a08ac2ba8111033e03cc43088690d96361c0b680e8834f05bc05f811702e220d4057811100e606c426b8013034e32b46df81bb10ca0f9c7c9886308461d020ddc1b100e6045c0d9816b038219820d3c0f303a602fc08b80af036206d4115857502de05c441a8111033e035408a807302a2139c0db8023034e06cc0f681f1037604a40b58441038219cc7548e3f19d60e0c07b820500662cb20ddc0f310c221a42cc85b682d706cc2a34111822a03cc0dd8205022e035403980bf02a206dc0d884d70366004c057811103a237ec6c48cbd04b6082427f85ba822302fc08b80af036206d41158575057e067c03980f3106621142cc811105de05aa0ddc19f022e045403980bf02de03cc1ad81b7036606d46f88e371746074416582c1106621143a181710b321b2c3b088350f5a197c41f419f84a2045e08b816f017e08c41bd811500e603cc0db81b3108a0c3c42e81bb033e21a20ddcaab0461045e1188aab02de02fc118837b022e20bc1898073036206cc0e08133110d045e05f816f04621b4c0dd81bd169e03cc0b780bf022e20b439a889d14bd045e08a807301e606dc0d9825b1bf6074408b41bd817e05bc11881a10da60d9c1bd811500e603cc0db81b3107e0c3c0e8860b10b106ee08a80bf02de08c41bd807301e606dc0d987ff061e2aac4008803033f074430541778c2e154a08ac1b7036a05bc7d08115100a01cc0bb825310da20c40cb820704661c04439876706020dc20bbc1b5036e05bc7d0819f013e03cc08a8805017201cc438879f02ed067e0db81b502de3e8408a880500e603cc0d8822b0aea162c43885991b5e05de0bb886c822b3e6405f4113881a333a039c113017e05bc12a811500e605c441a80e9113e122c45140e9817e02bc0b78171106a06c40da822b0aea0944079859901d209740cf40e981e616642ba81b7036603a417682fb0471067e074825e82e302fc2728ee5033d01ce079811304a209540b8887d0b32045412e816d017e02bc0d881b5045615d40db81b303761b242da8861023e151c175887f0c2a01ca0ddc11304a221ea0b8c0f3033606ec2cc81708377044c12a88a282e30dac0b68115017e044c057816f036206d41158575036e3e8407985b502da03cc82987c51e9208dc1b5819b02e20d6c0db81b310de219c18e811f05d618542a94115817e044c057816f036206d4115857504aa09440db8fa101e6211441888330b320ce4416875d01d2066c420411382de03cc0db81b1036a04540dd8235022606f40cb83390b1608ac416809f175e1c043b382b505da0c441aa86c7109106f608981bd1065044e0de816f022a1b44089858b1e7a097e43b848b10f509760db81b103660bb47ce886105e20ad442b4113837606dc0d9833902260bb411ccf9d02d70bb40db81b1056a2ff209dc2ed02de1b440db81b30b923cf47ce816a822708d40798115036206d40898f330ed21c0c5d7809f1a9d044e11a80f302de04540d881b50226219c0e8858b0456027c5d781970dfa1c047a487670fc21a641aa4113822a06ec19c823502de1b442c58f3d022604ec44d4113836e06cc09483d1032e03cc05c816f06b606c40da858b0456027c42d8ff9036e06cc089830905c508d600a81bd037605bc08a86d101e6139c26b84e509be201c19c88010b163cf46eb880b0ffe08d40e88d8f100508d60db84d70366004c11c83191c0637fc1fe83e71bfa08d4404423989ae06cc0da80131bea37dc1f383fd101237cc11ac4210e8106ee0de81b7036a05bc7d081bb10e6201408a886d046705bc0db81b51f42081c3808767106208cc799886e846706dc0d982ed05ea1cb442f41bb836e)) (q (ReplayFast.packedGroup 6 0x2552432c97b15aa0d145354863958e0d2c4a845eb8bd636f43fc408793ce021c4e54277802609dc19a486181fa0632138c2710661217e203840916a5217648289dd0692271a42dc95905f224d242bcc65081631aa42ac85710a9216642c885b14920cfc548485b96b20d1451e485992aa2d644a3485792e60d2419d89c490ab2444505890290a712ac2578afe909b27d448589cf06920082199cf6114bd09de10c8277066519a63348a36909301bc4c3436f86de0d2419d8a9c908f271c50981d114ed08ce1198f1a908b211460983fd182d211620583ff1911210604b821a907f249c521834914a920f60b58972898b03ec26248358946127456348338da21a3a418c6430e6e0a94352482f89ce0a02416c5df0575209e17d830114bd20963338f1a8d731994272423184621ae2411c823104a370c0fc8c72904b07ec0ff8c38904739cc6d581fd18c520864108c7303e6385a410c1ff03ea3122229c45b08a63a5a40dcc251a5207bc68a462380ea188c0f981ed1639188e03a8b2503de2de2118c2310c4620aa40cc1cf03ca13fe03a84fe902f3a6463781f71c21205670481f718c9204e4ee89d9094e2412407c32b01fa0a02406c335028a186c198480b894e25723bec2690ef912664038498901312ac4854807894a1274483449993da1264485436b8cd60daa316c62d0a6120167048dad03e239fa401c1f503f6362a0bbc177195520061af818c86f726cc1bd47ff921e23fc17b89028ffb12244ba47fb83f63b423fac4cf09b618223f7c04f009a384a028c37f00a11fa64e387d99eea27623e9c9c7151227623e2cb8319e51ee63dc8bea8f7b266c4e382ef13591eee4fa8f7513a91ee62028ee08b4f386463a81f71d5d11f608f83610c6215242d384e501fe05fc235847d08890dee1bd8a5f0602244a3d9c9b513aa0bdc4fc47ad8c563f5a32ec9bf0cba27d23cfc6c30c811d76048841e89cf0d7c27284e70eb91e3e2538fe68f0f166c7bb46338afe183c26786328f0b175c0f141eb83d609f23bfc62b09c91dd63ba8c11078241423bec3091fad1dd66788cf5077e303a3b1cabf09162b023afc4570895040e08180248ebb19ac0dd4071926601c200ac01505951c1626c87048ea3166c3a6c0fb1eed1d0e5258d768e83327465283fd193d1cf622b84591d051cee57e8b05094e25aa39cc981093e25e239bc7371ad230b41de8d6e8e6f1cdc1e083bb18511cde61383bf1ac518ae317862b03751cb60de818c8e4715b4272470589c218ca37bc64b0caa139234ccceb0d32338a379c001164e0f045ea46ef8efe043a376cda7192631fc1dd8c8289c730ec37684e318ad1bb61dd83bd18b103a60748e748dd7082432c46a5976e1a9474946cb8a62070235cc6b90d5220aa074c0e91d5d1ae630186b58d9e1a2a356c6a90d421962352ce9f078231c234fce770556351a34cc3c1181909de13b81ba8d071a1c2bf467d883e10b2339c57f03751986095812f0319197e1518dc68c9308dc0c644fd89fa00dc3754629850609f2310c3270455186e29e827c8c2b11f40b8432d865a086a305c665029d14761af851d09c917ce0a280248bdf05ec7ed45e586c2047c0c645e38bee3ed218dcbcd063634522ecc3091ef902fe05f82468baf017c02d818c852b04042f581da81d3357c63a81ff05da3a8402783bf052a1bb437986ef0dbe1dd43de87170f724134074845d1b8a175c2078c75077e13c459b8b7308b611442d98eb31d56177c2168f7702363e8a2ebc39f1d350a5602781ff077e0a522e8c653099e183a2e3c4fb1f79170614b8b388b77116c1ba8f5d1689112e2258d7d08aa359a225c449089635b22dbc2ab108d0dee4d9899514be0bdc4cc405d86f6017212fc37b04bd0dae1bd836a886f0dec21b45b586f63f0a064c37b019115861bd856088f30dec23c44c586f613122d6c37b16c902861bd80a08abb0dec2ae45a786f618a22cec37b16bd02361bd808c8b370dec2f1457f86f63d7a2a9c37b1e9d150e1bd85d08a7b0dec2f2452786f6409207dc37b01f514861bd8f0e8a3f0dec3f444ff86f63dfa274c37b0fe9139e1bd8f3089cb0dec35c418d86f6063226bc4db09a6153225ec7170dc22dca25cc23b0455104e27d8412896b0c0455644b387ba154224dc4fb077a104a247c4db0c1d11d6016804d03de01c2212c1cd001a3d12209c2971de90c8619084a7091a24aa1f3c5250a990f8e2e28f0a87a30a5c74343a98a6a14e4487436f86de258a1d1c30115090e562e58f9686f70dec1d18403072a0ea433e43b58a160f621cac39506f71a0c1bd43a387520e8c5ef8bf50812220c5a643a9875212f41e98426872b0ea425e87ef07290ea625c84bd07520fcc1da85c9072a2fd43c783a2876b172420084bd09720ea41f983fb17ce1e3c1ca43a98b921ad4356837b0ae6087c1ca43a3880e10045ef4395872a2d542018bf4872b10342008b4c86f712e425e8f4b0f0e0dec5f3840d168d0dee203840916a90dc630f8fe306da11842ec8723087906165b0818486df2a4c4a7436d8c3e2dd21b5c5c70b81054e2e984f50cfe15642fd87d10e561cfc0a943678bee0a02192c4a3092e2992190c92d0936299218fc6c117890176030805c863b06747c581608637371c14b8d9c85a7093483942d18efa0e8a167c4df0a4a148c0328024859b) (ReplayFast.packedGroup 6 0x89c2e58c3302de10466278225081a07ca1f2c9e913c50ec60098a0b102505be2e480e90b9619c4238816f04aa0ec43e983e508210ec62e5852b02df08942e580e90c6a094c28c8c3300263e2c5f88895043e05bc00a88b51ede10dc83f8665151224e20b7cc6710aa17dc42540e98026282c2e5816f0ace094c2c583b90da203a412a80130852168c2cd868f14d21a443fb837b19e6181c36543a387621ffa043c3a3010d159e0b786d100261a64338873d0b16031442b87ed0fee18bc2b387a713f11b2e20a86ca8e7b17240b786d1084203a434786650cc6251234cc16f01d2162c2cd44c392060294461416f8b9205ba1d8c85b06020bd449e416f909a1f140b7825304aa0ee407485cb07621cf467984c3014a2c6c3ba44c390aa1ffc488890309860d1c47e43b187621a9434c84151dbd1f16426825301d2204c2108cf31dee27dc42a8f8b0f8921360b785cb01d215c60f9840d189d0f96214841519b90ec61dc87bb0d4a0ec41f29084854733fc1fe8cf482df166c074c5c9044a03a40b786d104a609543478a690fee0dec15a8b711f5505be07486d117e21a3c53486650eba26ca074c22504aa027c2e5825318663e2c0b7821f049a03a415185c30bde0c7c426841f0d4a21542fb8570909b105442687ed0fee18bc4d6484d909a1ecc1f2c4a70ffd03a62e582531f1630cc0b7821f0b8617345f8825508da10841e48b7113821e1c3fb86a9066a121442a8f4b16ba03a20b7c16f0b9630cc12685cb04aa027c12982a308220c7c20a89b2863f095421442a3938e21744ee88c5063e262a0b7c5cb1866094c04f8255049a10844c6884d07ca05ba145ca1705460a2c69d4a179ac20a2472b4a0b912a0c724fcc1c10d1527560de8064912b02c405581bd1ef92246376840d0ee9104620888911129274e2328478928b0fcc67945a1802a150a29fcb79051a2ec228cce6f1c0e318c7398dab0a321eac7f6853e8b3f15fc79340158026167c2d08014916b1ab478d451d8daa004c28e859c8ebb15a479b4127824e22d2045c08b0eb9233646488ad094e233245ac0cf1f49225e7d78ff7116920fe4a2883e8e7b230c456834911991af639e8d4908aa3552208ce7f112e31920b7c9d5094623244f9899113be273c35e841102dd263654489d3118626343ea4993894e264a4fac53d0afe0ae24eac9f5151227522cdc59b0812101c67047c58bee1f1419a49f79dba338c2068e9a93a30a441548d389367274420389b293b71aa429849d19d020fec74444e78026139c354902285cf0b9c74649cd9cfe31940fe8dac939309342e7498585ee26124e0c807210926367758bdd207202e44c649b5920e12944f149b3880239ea4d7c08d0165166e740840d19b110fe2cd843e935b095449f8386930f00341c3485790ae271c4cd82fd13b524e649c89ca930327cc4e782fd134525f611282bc829f00640a743b1987a0ec24bac0f904f925ce3cc8e6e85df26bc4e582ef133919c60d28670917f22fc4654857904e2adc17f8a42902b302c66f81fd195514ae7a981f3102a215c20581f71c191316262818c87631fb41d88b890a560ba22ebc5af01a2091a0f9c973181207fc0f98cc6829f005c0a785d685cb18ac172497399be302c0fb8cba92db0604123496381f20a024adcd2703de308a4a6ce0f1b711536291854c8d3f1a7c6d5493581f209fa423c5f71e6d0dbe1b78846868721544a989350a6e0d0a4a5c96715820cec54f4947a0ae0d5441c8b0c8ffb375424f87fc915728f419e8a6a868722ac54a834315b5218e6348863148925164a28ab90696253a442cab70a6e2ad2440c885110229045634945868e0d144b1434195220d0456a427184e2053a49ac85512a614dc5564933889a3a5a037c06f02d62a3a442cb9111010e461c88884925714dc633407380e6259a489c319132d0c6e48a831a921f21d46e148ab955a2562454c6870d0a1dfa1f6c2a507d9229e4e58a8913c522662678fb890c300e47dd40f981f221823afc5a10a61112e22584590ebd1d0e35986a70cb114d629a88988e831d043a1840508163592452c9991512268a30aca511512290a262c6150989200607e80f9100209ea451ca5f1146266c29b8a52914714ec6e948938ad20fe243dcd41112621ea35cc6d30d711c8e77f857e8ad315a439148a18ad215b437b400b89e6002a44fca5b14ba3ce4522489d899e410244dcb4108162f2229ac53b0a6a2b5a44cc53513a1224e22b8d408eff0d843bf401b80363fba447c32716560a02446c62f1f95222e250849f12c52226213841f110703d47e79072910325144b6833d12a121fe0be816087530ea44be853b121921f648689f7094e27c229ac5390a6a274a43dc4591d89156e270855a90ef14dc4a5487590ea0a941468d4290eb394c1498d5c90e7367c68b828f1b75147636a851c82a70a440a940c788a2031a03fc01300fd214e25288528b7700e42dd43d188b60f42138c66b04e1176608f85d890e31b4c65b480f8bd2203a394c013037513fe0e784fe86b70be4394415586b60552437c6c3206521b63618f2e840b3b8c102486b895225ea433d02710a6259a13bc2a5054e35520a2c14504ed0e8e1d18a7905f22b1205dc8c31356273405d89c890cb21944338347069224b2434cad509522b023afc44d0ebe3b02433ca490696))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c19581710319167e1ae835f02d5161636185370fc618ea24ccc8f03de38d2223c1fd03e23142208c77f0bce0a442cf8d8503ee369212ec1f1183905ae12e863702d621221d6c5cf03c614a402d841e84bb05ac334863683cf0ce44a14125921623244f889910df627ca00fc8110629006e00f86530035030e2088a5a8037007c284801b0c1e177c2ed860d0d0e1a142c282870026030c802842f025a079c12888508187007c284801b0c1e177c143860d0d0a1614009822901860d741288683085a105c223816700e7049403940c38bb6142418a88a9023e0bac120825708463bfa00dc01f0186187c239830f061204c47d88509002608a42ff86870932006c213816704ba092c05e83ad0c59030e187801f06120f2430f8509050e04cc098812d08da030c1258fb10933004c11086850bfe1a1c1c780c989fe0972061c2270452012428480130442095c06f8fb1003617fc3438fa102ce097405e85310d661d340648499024a030a3bfc8870bce178a3a7c47106291cf673383ff19a91bae6d28d8503ee30d22a6c5010a991b2e15282a71ad91b0662581f118f91a6647488b70676238a1c7c38f04ad1a365538ad3067625e20f3c61303ce1dfa317c49d1bb10cae0c6832b126904964b281248c1708a40b345e7851a0a9c63081fd1cd516262eb8256817f02fc12b448d9e022e2a208ca61091a29621b5cd8d158e0ce4551434794b61294494434186722a92123c24704ad09861308341068e0ce455443698b12415a1b3c48d15bd09864558a4882cb17dc7da8260803f08841138229003e059c22581650c5e0c6c139c49d095624b2130c331065e179c6de42398a6e2d220b2c30902ca0aea0adc2bb0629051e29b85b8824b1244255897080df25ec2498970803f056c0998221044e08a42ba806f028e09cc0988309025a059c02482bb0762007c12581250c261edc30581e503c61a8c26d8019200a0d9c211896506d1049600980c900e7259403940c98cca3be47d68447047206040eb8064803f088403782ed02b609cc4538309044e0aec1d8822902ce04b4098814704ae0d8c1c781cf0c2608fc050880f0d1a1a8c2358125019209845ca801f151223a45618ac5157a066429b8770803f2b0457e894b15f62a0c29b801e86d30da456042758a6e21ba139c22902ce219a0a5c7b70c15051e188806e824b095c208842c8187221c4b2894a80df056c0998221044e08a41768699062a01240b3806f03a20c6c58a89b50c3e18bc17681d102ce04c408f8013110e1b0409289650bee3be40a3844704fe0dac0618256824b2b041a2896681870d8413a82730186216405089650296111c11c81d702491b06333866512ca2162037c16700de296c53084a7125101be0b38c6706362c5430f806e8d33056c0998221044e08a417686550cae04c41868167113e0c6c34c868d0d561abc33385b48d33319c18d806f0e9e182c120823f01f2186a1b4cafb143e2bd41b48af2871f175c21641d1948a2a2452d406f910e01bc4328c690bee1e3c563415b861e056a0b2c3b10895056e2ba82510492056c18581d10dce0de41bb80130452059c22581650b1a1a3405e86a90d5607043328b7d08da118c2a8853082b71b9c124837904a20ddc0998221044e08a4185835d02b60e3c18d462f8c5e3ed20b2c65d02ca050c192c325093a29aa32ed02710a624b20e8ca3314b627fc4ce8a5d11ae07443648bc68c3f0f746d043e594ce24bc2538a6c82b7059c18d83b10c16112c1c28f9507ca187c1a5881b02b60aac0f78e1a8c5f17dc3fc461f95fe23dc5128b05160614dc1a7460b83ca1e1440784fe8bd326944d188bd13060e2e2cc838a89bb03fc26e45e3988a37ac0fb8d948b3f31141488c348b2f029406b45898f9e16e22c1cfb5172a1fe2220cd1f055237aa138c2710881159e4d184a511f9159650889c503a229d2295c80104f911161dc842e88530f7c3c144118bae184c34943b18bc641821c7c68d10e217a413d438592d625a449b8917116e1cd4483436b8aca1fcc064859682b734540ad8cac84333ed4416844482df0ffc2058ed081d309a43be86a9066102f60f284ff0cce073c03a81e503c61e1427f80170032182a05dcf5b18fe103460740158176162c07485cb017622d407485470852172c238867102de02f43de82ef06d60052104c28505322dda00ac5cb02de03a405d8015017a10dc3328f89093107ce4cb88fd0676266205ec411186502ee2e185cb04a610a40b780e90daa151c00980bb0b0616243758471017a08642bf8c3300020ec41c782ee8177004c50585cb01d211c4237824d04a60824214816f0a8e09542b380bb186620841128637112e02940f9436b871e000210ccbf10b3d02ee12a883d017508262e580e90412005429583848413004c50585cb06be10a407486d5002608642c185890dd608241b580bc8433170c10c45678f7a20fc410421986be10a42e580e90daa151c00985670d5a203410e82190a261baa2b3c5cb01d21b54129835f085205bc2a386470b3e3cb4619884b05dd14ae32385428853004c50585cb085203a411882cd98ce05562548853122102ee35280bb082a008205dc8550f7602ec4f589bf1362232432e82cd13be264448581390c3e04640cb86c102a902ee7ba80ba8a3332147658eb9077e3b12214c5cb1866) (q (ReplayFast.packedGroup 6 0x33ca094c22b012e060418a848f02aa04a444185cf1e8a107c2a480191e42177c3bb415b85662cbc539850f091e003427085e11e8a179a0aac1830cdd02a60938251015209542a882ed01be0284353835f0d5e1a2c81388670b1e05546e581d517a902a609380a9044a094402382550aa20bb4239842702b60ab42f583150a9210541b886a082b704cc09380a9044a0954213821d04a2011c17683a902b6113e0b284dd19e50ea612a85510df619f21b8c2a3114607541d487d282b709542a8815b089e15aa0adc44b0f75049e12a87e28153092c0c081a30306056c07c80a906120dc441440a997c2056c1288b150302068c0c180f9036e04cc23981270152188413f84e1108208aa0adc2550fc603940ad82550266092c12884730576154417683150252173c382865f0d3d1c162a881d511462454382415b87320e5c1258251001a133c2398f450252056a07dc183030203ea3ddcbb916021eea3ffc3d31fc11ee624e880881f703ec3dc47fd88ae24ca3edc47f07f11ef63f6854708e51ee63a68eff0f0d123e267848e8f6f11fc449478b881a33aa07ac14d01e91d8e77b8cf28e0b229468c907c8df71054350467d84aa1a9433e81d520f9137e14b8eb0813b04743d8838709be0272372c7f70d731a8c7a0422f845e1ae476284f51d851ae627684ef1d8d18ae546894e864f0c9c13c436f83da388210bc07506be0dbc315409b90ea25044874093842e026c04946a18f722f6a34fc77519ea328c685841319a117ce27d86e48ad717cc2b5840b199a342c0a98cd08ad739246848d7f1daa39a4018856a8d0f197c67a84071a11197e20684091d850a8e6d182a3080a197a33ecceb1d5e102c74c466f81f218843c5465f82de3aea2d6c5ad02c6060c09e893506120a0229cc4f309de13b46f645358a761ce20eac1d5151214e21d4c535068a0ea229cc5351109075632f853903a9197e29d853715d914e629c8aee8c6704fc7728705112518be35f84c08c5b1a2c4ed89f886430c84675462b97b22ecc2098b628c3f06a478c8c408c3734c42058c948be717cc74c45f9880e32422f9cec51cba390c0a98ec28bd331fc63c8405181d163e41a8868865f128c197458d8f7a186a2c5cd29052e37ea2c1c2910552349224bcaff092e2bd2208c66f187d0c8660681f71979057e1d0888708220c840af89308acf0df41bf8eb48ac7113473e455b88e218320f0c1e10409040e11b8102865f122c5674145828a2922037d01f00dd052619781490be514fe272853104b51206240850994b612a45354481893a128c530438f984a35740fe8d1481930324092c5c90f9d03262e48471090208840928fb1170203241c744818902142411084710c1e18342c58b810d0e095c1b1857f04820e3a240c5c908e20492192c32501850f9624584a315f10e2e24e849109522c2a064c1b301910826104853e86e3025c447424380b6090a195c5cb0c3d0b6e1ae86b885a304641b842a18d4618ca13dc37f05a101b603690848463004c118426d8c5e1d8a037c5f90ffa01ba0c3c26d0c560ba40e9818684ef0b1c22781f51a5909d65628a8915f909ce227839103fa30aa07ec27d04f603f47b741d5961a2a2456b418f831e0a840ea865f1a29075614e829b1a45063e34f82771b720aa468941258f9e04940bcc01307be282a0a2c19911a9049619582270442063c092850b02f2156c2c78fef028a0de424082db063609242ba86fb05da297c2f483e504ea1f520a2c1250a1605e42c785631fde3ffc0ea855b113a0cac113818f049209cc2b38edb028a0f5c088427387ae18b47df8c3282f3063c3e78b80824b0e2c0c782490aea04941c5855b113a006c1958221031e09240d28f410d461a8413981a506ba05e419a81811f1625d47e587f684e70e2c0ea855b113a006c1958227031e09241398edb04fe0f7c00c8f4518650e2e00d8b81031d0cae33e82270579049609288cd10fa0e2c3db418f844e1f3c15e818f102a3b6c216825701a21ffc28585831001063e2c687cf057a15d41108257102a3b6c21685830bae3e5c3ed83df1f1604d47b7818f057a0f4c403882310b228fc6ee87a30f8616e429b8ef30655201e403881b858e229a40ac7cf057a09ca408c9cd08122052403c807130116be2d7842c901b25cc6d548018896219a3ffcfef20be0fa23fcc1991c4d0a8614f829905423582145c28b1e39051613e814504f50be618082f911b909e607c82788823104444347f391de2384472833b11751f8e7e3801a8f9f19f421742db85b609ea240c56306be120440682db86c20b6c2b0467d87a6006a056c057015918b6316842e875b184c34983ac8487090c0f1462d878a19f22f3c62d0629076e00881db09b61d6a049c093083d131622c85e688cf119c23284c48f8b355c1558e9c8f7b0d7c13c47bb95c614dc57245e991b2236c25388b0868f2754012427594be09d412485e884e709cc1a347398e761ce425084ad161d1ede092899311f51e9e00781cc8df7297c500892d14ce1bec46c478f8d8a18f23c1c02f0072306a3bfc4ab093a257a391c0ab01620092064c6850d0e17fc064468385ae422a334c7230c1d18de51c8a430676249a316c62b003d05ae431816b02ca112a2f3c4551aad176e6b084571d390fa61f4842c866706040bd816086570ccc4ac42d985b2) (ReplayFast.packedGroup 6 0x1c5439080051c0a0f84073813320521534731843d045a0dc412b405f8b9200a438e86f1000a38142a48da900be10a4630405f878211d2014c5491b5200a466a8033063606fa014c0291cd615246d48eed022e3982014c5491b5213cc6cb8d448037013c1de80288013015c5384005803608b411d8e39015639ac292824d0496052473685590366318400285510862398431a8e570a9236a40168d4506360fb438a871d0e361cac38587550cae08341058e4d001207e4182833b020d00160558e6b0a4a006c126824b029239b40d98c610a9236a401684f9000a1cac38a831b038d00161dc80ab1cd6149400d824d0496052473681b318c208ec71c8559045a0834002805e8367006c0558e6b049a3c4c1f08e1f0aa10526064881c815707cc2a48da9015631840fe801b047638e4116824b0f561c5439587c91cce05240d98e6d01920adc76d899a836702ac630801b047638e411685491b521eac38a872b0f92399c0a481fd09e606ca0f9c5491b5202ac63081fd09e6006c11d8e39045a093412587ab0f9e1c54736872b0ab21f241068e67000a052418f41b38ab20834002831e82930f041df8e61019a398a055c01b0a9236a4126824b015639b409980c91c9a0adc76d81fb1146266c70f81188157006c1248057047638e411f822d036615246d48bc1026639340fd856b081a335472b82b71db605240f980ab033a08dc396456b8a9236a401e8cd51a8a0a7c7aa44bd89e607f43d583bf0979006e2e78e63003639ac2a48da90a0231840d98fcb099e3f7c26c81330f59140627983e383fa41da078c04f063d006e00d8cd5045239b47e4804b1f9a318429281e51c3e172c2a883b900bf15246d484f91a8a2e9c1958e4c80373f2402f800d0a4a07942068e6d0b8a0f8c28080f11dde006a2a5c03f1e0915261138e6d044a103466a443b87aa011a1e7c523079e10ea295c6a30db2007a286ccd307a232920b4c4e5086e40440b445038e8a29ba26ec9d11e3e35521f4c3e9085d0f664db8a89137d0b3e00a8256846b0ed434882078a1a0f620d0c24d043502be0b382290b96059c05786911776068400986450d9e10bc2168235040e13920d0c5cb02ce02bc05886910a0602ac2a88ea30a963e5c7c383e1059e058c0bd81a1048f087c12344d78d462f8a258c5cb07510bbe03c80c882ab0554177448f830621fa05fc21d017d068e36581a2890701340f7831e859f060409e82ce88ef0f7c2a9446b872e0e642678986888b123c2878672886314141f344279f52101c2008d64884700f4071855285b30b64295441b89a6133c50743ff807e2fba1d4c079085d0dc60d286d681a724d413f801d01a50cde2e980ed0ddd0cb672c8f44841f156410743278eb21faa044ca3101122d2a08cc9a3117a06644ca8067064e260c05c80db02321c044cf87a30faa11bc52f4327849a111209bceeb01ad046608c84b106b2066406d86ff0dfa1c043cb86e90f460db409b862f086211dc4d38ef913410c8629183cb0ef10c7e0168f7285e30c7c21342e38b9612ca14bc2971795049603c812480f7004400c807a81a7014c06942df8b9210ba12fc2df03c909462e4801a83d7184c1d689d308d5079e1ff8e2283ab102c19041a38f8a36ea072c4cf09a607aa03cc0e502ce01e20adc2e3111a3f5a06fc83f1ef6024a054c25f070d024e31b862b068a079a03cc0a9012601e41e980df01ca000442f82270c46057a06fc0a901260f4c00082550036039442f40a981260f4c072809307ba037c03c81a30496056c0af8c3319b602a20dac8450bd1056e113809300f2068c06f825108e2336c2cd80fb874612ac04340df81260f4c12a801b012611b423881a30846092c12880e501be028400980fb02b61d8c11540fb8d221b6c07d880082b70944125815a82533e6c3cf409d858226a2049c0930efe25742528ae08127039c04981a319b60272093c1fb03f231f2090c41702e102760af81a30126039c125825101be048412a80e51f462fc47c58785084e049c237809d044e07542b8859a813b2fc423786351db20124619809d09ae193c3a682bd089614ac0aa8cb9025206d44694217883e05c604c87db02e1075626b864f0e9a1a44400415f8f7226d204ec09d0f620884679412788de41940238ebf07320e5c09386ad05963e2c00684cf09a60e1c15e841f0a561e7468c8337134626640f98f748243039c04981a30241055659a82fb05e229e2094cdf903de3172093c0471866188c054cf8b0f09024e05483130622194c18686550cae04cc12a824b01ca037c0938129084e024c0aa80a102be075420b8cf283ab1954325841f0dee02643db415f882a33ca0aac6af209e0004345859f0de6085a049c2550152109c094813301be049c072824b06260c44329830d0caa192c32b812d05da068c11581550126057c0c686b720ea107a0afc22b03060c9c04b831b0d5614a479088a50d163f3c0af415584aa109c0d1841b012e0634357868b10ce167c2628bd8812f025c0b8856f065904a606f812701ca092c0548311061a068c023822b07320e5c00784d109a6086c2958fcf00e502a607280a904960944009815b04aa3afc00d822b034611cc094812d01be063435b8b5b20ea2224231848300e504a6128824b04aa02a475f801b034611cc009842702b608ac09482af1106))) (q (ReplayFast.packedGroup 6 0x18d480183d704623a7a086c1130ba6100400d802b05060bb4111845b0b763f041de835907fa04345d18bd1073a2f3a111c39f02e7338c1118e3c821b13d42e9802b035e0df422d83d106ea16ec7e086790cee1c1c384870b078215e439f84cd0fae0a5c30e90090f22190428d87dd0e921d5c0b9401b84ce0434099801b008e101c637410d84ce006c0238401022604cc15982ad021a3204205822518310436023828309ea19fc19b803908b6043219bc5d301da315418c8439044a303a156c2670036011c099812505660ab427d82231f290ab62fc8c8084cf006c02381130266049420082b3192231d463f826718b6143434083d084cf0acc09281331922100400d804718fe116c0898c7505060c6423a8297182e1d1c021870b06ea054413385d51911006e0898133024a100415983b9066e324463a82ad18b60c6414b87470ee6006c1cf8c7e855b0494099833718ea0ee420082ad056614341cf83e28a1b05641118c16866f0e7c1598133066e31dc08983b90802104c63743378772044c099840105060cdc2e984f50cfe1174112839f181e142e22c803088bb00e422d845c89f719fc27a811302660494200828308b213ea19bc1330566089460c840b073e3202018c03102b20cda1e5c5070a460f2c2a74113855a04940898e55073e101c7274113855a0acc0028681055a100409282b3000a0e7c0898e5f02ba1024112850c82270e7c2038225022513ee1e88337005631fc0a9821d18a913e62e98fc088a7114c75644f789ea13ec74d44ef80d630aa264c1930e1d11d60ac803101da174c18c8577021d11762f98b4487db13bc1f64401844a0e7c2008125194a049420084091ad50fb6340845507d910c64808877129110062038401044a0e7c64e4401873e0cac6b482ad1a7a117421882b30016100427a82311ac60dfc28b8475043a34d223ac1af0ab21ccc82c445d8566002c15682250ba6103464b4431844a15d41cf8740880308942008429873e355a200c40b19350fb62fd8fb30f950f8e6178c5f192216ec63f42dd85ba1e121d3c6c31b6906ee0dd81c10ac21a3a0d4c3e319460f5c0668cfb2056305402783d31d7e248c1cc83971a16340c007801109a2134c15583f71eee103c22e81a90e2a1c6c36f87b5074e13243f843d788020f5a086c0ed0ba604321f2c3d707fa10141128cf484cf0aa407685d304cd0f8e1cf8cb487af0f5c2068cfe87af1ffc2038eba87ab103c17843a58b8610ba150c6b105410e6e23883a886e312741f240dd80b60372168c3810acd09c60cd80790ff106de1689034830f06dc0c340ff81fe09c21b7cf33128d0a8635982a083433e3c412866303410c8635287e8860b194c18d42d989b61742107c20f0d8a1b1c559420f95de1b3455b40f186de373a005c0f11ada083c6c1800b08160ff46538d7920e230c41188d7305b236041ee83a885b303c46b682251a4607f45cd423187921054178420f80f2002c064842e822f11bc2df40f181e20f5483280f181e240ac61840f181e20ed46c140f19b020e7c69180f1194e0c8427683e281e3360408b82251a4613cc107839b07720f140788d72841f08a46c18d230f561c54395821f1a6e15646b081fd0462011426782d9041e311c15d81e50e2208b4673420f89a6083c20d8bf7000a322c18d891285b308a46c1897d031e1a442be89a6841f01f400e820f062e0c6413f8004822f3f8408b83c51ae5045e6c084bd044a348a005c00b1a46045c1128ca6822f17246c182d906e1002e2e48d8305b235b427b8305001630c42d981170e2e172c3708d811ece0e9411842d9801630c42d985cb1b020b6465382251a4608c425e83a5939235ca16cc5cb1b020b642e48d83001630c42d984bd064310142188d72860b10a42e48d83001630c40fe8d2306420e7c6b6400b860a0e9402c8d7307ae002a1d2c3a51ae6002c1eb83a51ae60fb4005443d807a3bc21d2c3cd060b404c6b68255071a002c6b98409194e00f45f7400b874a348c6b6803b060a360427985b3087a002c7b3443d860a36041d28d2303f604cc6aa4431819a35e2214c5cb1b0103c60fe80f087db010478243a5844e360c1128ca707be102c0238d6c864308942058ca6860b0f8425842d9873e348a118cd3304620c1465382d9015635b2182c231060a360c1908371881635b2190c0cd080a35e2182cd3305b20ed46b642d989e60f0424142b78a1641b212fc30105ea2a2a125c07904ad08ce52a84a314a108c62808d72841b05041af8553007a3eda0f9c47102820d7c03c842f05e207cc00380a084170e942c341f9900620120f9c19d028205841af847100f2004c7c880b1037a154c7be41d7903e36220dfc53d05b106ce4d1849d1339052635486a309fe097a083c2310026180c119405f8cc63fca00dc45b0b8d00160028e050a9236a400d81ed03e239341958e6a8053103c215401b803639b401484071cc100a60148cd500be398c055c3c51fc1017e0148cd51dda39ac2a48da9205614046304029805240ac6304029803639b42028e67019a017c731401b8036155463080291f8d017e2a48da90a02419c73540298a9236a41e283d51cc61404735401b803608a466a401b9cc2017c735801b01aa0f7416f401b80be39ac0558c61013e00a438e86f100361cf473181d7002e0c82055c5c90052) (q (ReplayFast.packedGroup 6 0xab60008786829f00040a742978002224a07cc00101f10a1600088a084cf00042b4426380021982128c0010ded08be000878480bb000402e4223800210da104c0010b6907c600084788143000405041e1800215720e1c0010b390236000808c835f00042bf41ab8002154a053c001014d0636000853c8313000429041858002147a0c1c00109c905f6000818c82e700043a8408388ae020a07ec0fd1f41058620f82f082a714b40f04113851e0a44005410f80020674324410b8bda1c32077c00100f204bc23b407f833a01fa06fc5df14e5027615280370591023e018841b039901d615d8031057100ce0478d570066419c6ae4033813a345406f8c25005a14cc1c7808f1aae00cc64d879500ea3f82019c0ef0b66027468a80df0a660e3c0198d5f106e0ea403ac71d0de2027468a80df184a00b4299838f011e355c1e2807481df00cc6af80ef1ab6042c2028c9a8217023c3ff8d5681df037c612809d1a2a023c6ab80cd097a356206fc08f2056355a04ec429011f00cc2038d5e810711540054075971a3562019c229193601d40418d5d044e34540428c25071e08a464d80330f561c743788b8d1ab20f147e34083856e08a464d80758812355a022c299050a0a6c6884027908e08aa00dc5a50b5d00060478001008e027400d808f0732000200dc10f01be006c06f810f000201040228027021616cc089800100ea06ac2e48b5317fe2ccc5b78c030a72013427e87150e2e1b8428883bf17da03345f9838101061b7407680ef177e418c5fd40df8aea0004047800f06be0d8c1cb84d10436037a085c11300ea07c40f78b3081bf0004022822a813b023c75f8000811f0f4c00040898c321e3a00dc5c9170d00060008067003601e40b9401b84a2006a000c01b044200041288b25010b039c01ac0c905bd0006044811305da061458c8001006a2f545c2803b03861c5439f808502262f540448b8505320bb40c2800120c62fe40858b6c810b0a645d582ed00ea2ef45b482c10632132c131403581120bb400d809d01aa05cc01a82ed06c20d7404282b506f50216176836106ba0dec064835f06c205bc15e4035813a022417680d502e6044c0c2800106be05f40c183610e8611c4042809f006a05840b784710c6a0bb40c1836106ba0ad404780df0412046204ec09d02260224042809f05da0614000817d03060d841ae807902c222fc831818506be0d841ae874320ba0a0c30187f316f62d8c0858bd2813b02240898085000200d404f82ed030a0d841ae809d056a0bcc31a8153011d05ce03a81cf06c60d74167415384120d7c0be818306ba0ad40b088590d321284458408f80ea2dec5d987950ea6023a04ec0e701390226113801b8226000400d8089044a2a5a044c00117fe102c042401b82a6044c000835f06c6006c044808480370d841ae8b1f02e6006c8234173843a08940b9821d044a062204ecb21164e027459141899136102c5eb8bad177e027618c807506be0d840fa809c82e701d41af836116862cfc59e8b4105820c640fa89a88113027c044822a82df178403d828082a7054c0c480850d4e1abc345807506be0d841b18225043a2d0c59f8b5316ae2cf433f83190ac90226839808882a7027c08980010d4e1abc345807506be0d740b7840b17fe2f5c0998bc903ea054a0b7c0010226102c04f86a70d5e1a2c03a835f06ba2ffc5998bd703ee054e247885482270d8c1ae80791fc9043e03c8bba817b1b4c1bb823b017904364848489121502ce0188f6480a30e0c07787c08087389470c40318656006e112811300a2174c0218401003600ac07681af026604941598283073e08bc01880b302b20434761816f08ea043c72287070dbe054c75b837f009e145c38f87c10e26103c1f78ef71d7905be200845900a1054e200804302b2014400d802b022603b40d78125050611d427c810f1c8a0afc384839d0c263af4711838101060134371410d81660564076845b10c211d437683c102de0e7472440b38ba634241f68cf68063010c028867f024a0acc1cf822f022604cc20082830166043443d8030821b19fc2e98cf508ba088c3ba40b38086014433f812505660e7c11781130ba6006c2008283043a02cc0868ccb08b2054a086c3c108b902ce33f850a80a304941598051044a0e7c68684091d8d01f6112816680a308941cf82b3080e103467c4043873e010c15981251d66101c74e404380860e7c03e840b01663a6428383cf0802044c00d8043073e049427b807d08163a4c0598e990a0e174c01580ed0cae087471e8559010201441ca8e1081671004089801b00860e7c092807d0816174c07681af016613dc015810d04623a4a086c37f009e145c10e8f6d1c7902ce2028e9480fb0e7c021812508123a6a021c12500860894676404382e604340a881130ba6100400d82830166195c1e5873f0b820afc21d802b01da06bc03e804304aa12ca059c7d10fe101f6671849b19c9010e02180b3127e01f40488f7105a21fbc36e4173873e044c20081730772104c13341738226100400d813302e6099c20983c1044708c41f2417389ea174c0d786a502e6104c74c8e93009e145c1ea827a82e715642098172821b0e7c08685590446099e1128ce2844713d408985d30802006c0d7828306fa116c1ba85bb0e0e1c2c1dc83c1077a1c4c3eb85152012) (ReplayFast.packedGroup 6 0x324115401d826e1f5200ac47105e211c47f080150c96170c00e86d5004e0adc02d40278b92009c11285cb0a2600742e180150c9604cc02a8471043e093401e86d500263cb416786830b660c6c11986ed0a321cdc352864309c6156430f405b800e107a02ac471004e00541768253044a087c2e185c90b96093401e801d0daa004c2d986750d6a199426b81331fc20adc1788a030a26107c31680cf03c60b5c18d86150dda146439b864304ca138a013c653002900861308325065e122c2518340802b1ffc11285c3007a172436a825500aa1084013801500f6151c010858d0c8e135c76d848080ab015402d405d8c961b5414281710832028201ec7ff062200f402dc01508e2009a01ec03d00ab0f7c178403d844a087c2e185cb062200742e486d504aa10840458fe1004e282400a8109206201ec273854702ed009e2e585cd049a009c32c86ad0c4e2062013cfe104aa170c2e6801d0b96093402d82f100aa009c313803c804f089410f85cd0b9207940f183ad09b200640138176807b172c12a85c30b9a0074126805b05e20154302808b044a094c0098d01007a107c0c0817b066e088201ec29702a600f405881611102127449d4055841619ec06e81e51e8a107c3138efb003224fc79b81f1091900862e585cd0cb2016c2e18183003a3f8400a87f7007a089453880ef00a6203c15a867b042e0bc200ec255002602ac0108011003a00645b8823700ba0f244e4801501c60152010c225022e0c4c0318061079216ac36a80a9015609541b581eb022e172432986910306030c176846f055a112c453812d00420b7c44340c38ca6172400982250a5e1d6c2c08d1b0382096c18d80c2822f0f241b580ab022e00520f5c6d5015215041f58657057e293c23480151e0e07aa031c36b01560c444e4801480c302ac02c8063002a0c4412a86d50b92018402c893f04a600867be81f30ffe0f24329846f04620e9434882ad089607e401041c58026071441740a98d521894054430380a6107a14bc18304b60a5a016c02d060501260588048871f01e445e4383978631ea1c0c4ff1e890ba62f082e90c0e0e0413f813d17490e060a08ff5043e4032174c167015e178430785e1055e0ba21aec3af07560bc20e9c013038903ce11680f303a502be0b380af00b60e6a174c19d14d23e1c05190171f1202341ae803d040a015c174437f9802109c152802086eb015c39281e486430134834415d823e043a08cc4c50bb503c608c899a81d703ac578895f095a2b82075c88b10162b9a02dc6530c02172436a8255002617f40e28375097608945018253049a1aa433282b70cce180c23880f1002a27240b080eb00b6078a075ce1f03863e240758093106205720b0c8230641057604986430e6e05740fa405b80b60582078c013007a3bc4538805701e10dd630080130bfa071411141bd83fa308a061c44b018501560ce846f00a9038e20e80a080bb038c00983cd007a06f4818805d05e10dae071843c86c7193c171436180f20e921afc0e718090cf603c88f2806b01e401a43238832098a16fc83f112e13bc43142c184922ea2110c0070bdd05de11285c302ed07e61b58a4514760cf453041f5806e2c420ddc1971a390176009841d00b2043a02ac05d0765010e02a804281af07d450c81bb00f2233c4c7806b143e07e450a8a89022a3dd417a82fb0f4628144ff87010c4e1df406b84bf013e059a0fcc6e7037507d623881bb8376285412981f48377287c54482ed03ea06ec3388a1483eb07d412541bb8376288a0faca1f144628844c7853700f2233c0cc81f503f227fc17f877108da28720fccb99094628920faca19144601e44678a1f0d8a40dc3d087a30f021c043e181f51442263c035884301ae102c1e141f5943e01e44678a230d8a40dc3d4876b04a628541a8898e83770c044c7417783c20ad2078ca690a6206ea070c139064501462e4842b044202442c44025810a0092021c0f1100900960998025044a1ebc2cd80250f5e089401f80e707be03bc781804309a2143c34381f519e60fe4772847b08fe34b42178f1b10cd010e01283df0a96012c073803f1de203bc07087af044a0734141821d00a21a1c0fa80430c3501460b3844e808713c40218cc519820eec62640438072102c0218df71c5e06b4040845100a1038601287af044a03840fa868681c3388c2068cbe804b04cc01280e1205603c60fc80f081c30094099902b10090096099805501c200f410f883b071a0f7c0778ef11e0640c40a8814306be3d2c1fc84070bae15b456c809104ae20cc1c580251f3a1fb437a817719de0d8a0bbc1ed03f638ca012c38d004a0552048c253085d0096073802507be0b7a012c13300aa04bc0124055812201540bb840b1bd207d46c94177996a07d4654409195b2102c0bb405583da07ec663840b1c65009601e802502560b02012c03d002604cc1b08091173e009402a80530312149c77282b509c20d721b1cd21018e37921b0c13306bf26cc600840707f61fea16ec5ed0d21000600082dc837700040dd435d8002258a1acc001088905a60008168866f000421140d38002034a054c001015106fe00081be83d700040f542f3800219a213cc00104f10b460008632859f000429f42c98002119a160c001135d0afe000851c8577000421f42b780021d72159c00113e9)))) (q (q (ReplayFast.packedGroup 6 0x40ac2d1819d00b6004c02c80cf031207ac0908153004a13442b6846502d2206a004c3df04aa02b40368009010901b6036807707be067412a820c80ef067402d825500ee093409c8fcb09b609fc069842100f501de03b805b04aa093c1bd811f02e20f7c03d4077833a016c12a8077023e3e740b8807b01f210846ef407784a60dea036c3df0325016e02d806d033a0d7c2e48255049a00241068fcb0456403426c884080db016c02b8013049a3f2c7ef84cf09b21eb413580770e4601fa02dc3df0b9600fc12a819d041a0af415a87bd04aa05ba01fc12306be016c4fd8f9d007e3c14029825507fe09341128253025e019c2e685c3004a0424078805500da1b140cc815a81e3094c023812b0b9204dc078412b818a1f4a078c8a70b621034173405b84aa0ffc112825306be06ac7b28f6309a6016c3de825500f617241bd827d0152297c07886150a7616c473f840b1d21016e12a807b02561b5425b82cb00b6163405480f104ee05540e841ab83960ae401f812f04aa06ac1ff807b044a08741af81bb101e3e3c0f0875f0b9a170c15981c483c3095403d812f0d461ac40f08fb70bee01ba0ddc35f0f79064e2e58123a0561b5400a8255074a0bc42e4806704a6093403d8cf3083211bc13182ad02421aa4313864709d2112c012812282fb1af45b3809c82b713043d1870101b602e44c2898882af40440ad4097814a402a000c001012e05f205ac6c705da03ac0ab819d02862ca42f2809f016a06ea0abc15715c2124c5754157893e0d9a06ac19302ad031606282ed10ae11cc3f680d50bb200240b340d5841e031442b82ed08e635c411b82130676035418087e8846f26e41808a9a842724141808960841f09544738ab30332083c26087a30e02031442b84a5129e176403380db0172093450940d584262b92022c0d5008a00a4152828f1b3508ce229803283db07b4628405b80f6016a0eac97f200221720dac1d5102d03b61f983f509a21e9a040c1f70369013e02780ed0101052e16b837706f2052a040c081202a2e5a113c3b9096101462cd82ef00f2166c2e48051044e0216042859a844f166c113881102bd071e01681c68463382c4a64221844208c400582a7183508c615282a918890886019864d055630e210dcc21183e0c6401942178c1241ac2ee848500dd027604e8028806f00dc68b421395de12844b0418594d20612105cafb040a12944b4420595f638c42458af683f31a5434d85bc80a32074292805083e702bc2e4869083e308442eb41eb83023faa0f2c2af145d000e22b8002837f0ddc0df41e393ca27c40f1848913dd078e0f18e311219078e4f284a113e103a610880e883b72bf418089e2837b23d44748301118d04e609c8fde836f11b422141a983523422047c031011e00340ed41b180ce007207bcfe306da03dc0db40a981520a2a073d02701cd062e24c85e282ff04140144179860214dc49083550d3a1dba0afc15f02f2278c2458e3113c105e60af849d092238c44f640c981921a420bbc76b0df1058e3d988ff069226aa013c213011a009a048c19d0122058a066c309040902460a1826c80fb1e6c381845f02ea0b52032c7f503d1012603e80a302f204cc04883d300920f24096830b061e06747c8825300f2004c293817d021e04f40a18065019a10b412483ad02ee3cda066c079004e033411d817682f305e4048417b82f6002c01982911a8505ee0bd8e53055200120bdc28f09bd05de26c81e506161ae4162417380f210b20b8d01d0fed037619f80dc800305fc00040a9815213720b0c26702e100ee30582e8805b00ec016415b83620d620acc181042d054e0a182d0829f0d941b7412184ce048209cc11f02b504de16481728247263c4e589e309aa231a08bc1171ad211246bd411788ae3232084c9f3093a279a077c5ed12f9039e429886b10cd038e810821112d9037609c901a8087172402140d580663f7414f82891b39024603c8090819f016418140cd8492086c01340c38b7229fc2cb40bf84e237444aa40ab87720ea2054c29d0536002a04ec4570ac500e601d8782806f00e401b8cb080c70f1c7f0806281170a94153800a80c70f1c7e3808b00c6027468280cd08063b3204ec3c71245022e1e3846308d5018e1e39013078e0e5c2678399001a0e1c23189231fc23fc40318d07019a10147674063878e3f844918397099e0e64006838708c6018c67480cd080a3a92031c3c71fc2248c1cb84cf073200341c3846300c6328420280cd1ae9018e7f883c7008e3f844918397099e0e64006838708c6018c76c83570e321efc00884d309d603340458557188216cc1d4408b8cfe33f40ac809d062e062c0768e6504fe0a0418482bc80c732cc06684051bb5015645f82f900a901860a781e880b711bc7bb4055919623b417a88de807b039c01f85070b960f841618f09205201ec37380be805300a41138d53007a103464c40298052352401e8409193100a601e8c991a26016c6a984051a9a03346a580290b66172c6a8902b097a308a014c05b1aa6344c01e8c9900aa01842028d4d019a352c41b87150dbe419c6a8902b1846194438f80d50051018603185cb00c1018e6a8902b0379018628283e707b6256a02dcfc700ab00f464c83d30812352201ec7ff1a9208a42038d5280330edc37a82bb0032048c6e482ea804f) (q (ReplayFast.packedGroup 6 0x2400a8041007a003400e89cf049a17342e58042803b019c12685cd0b96010c0b88121003a0422021c5a30006172402185cf02723f7c7e582e109b205641918b5103f60a8a006c067001204cc0c980c500a605a401e8015001a010400f805f06021b3402584c10f521dac3d18701049a02dc02a812301aa047c680838e816f13542cb88fa80bf297c084800300be340412685cb1fbe010a02fc10900061ce436882270086093415e805f0701014e0c9800900a625e425581da80a70c040af403f816e036a00acf0505e20054029803f019e098a01fc03d007d033e07a82d2807f000c6a740158b46033a004c0150011000e00180e71c6200fa08ec09303fa0092048c09112a9040e1ef803c80b7040c632805b076a31aa02dc10318ca016c1cf8c3680b7040c632805b0ffe302a02dc05b043e10346054103820600d46354103871a101c63240bb817607fc02840b983fa3882057c3d70352100c76840ab869a377434e81288147292405184a51249028e52480ab14860514238846d14be291c52286c50c2e13043d087df015e0bb4745902f149a17b405140af8156290c05783df063902be04f80ab148611c452f8a49025e06c40ce8135023a046c0d540ab825e02ac0358998815702bc055812f017209344fe40af949202bc0a28793025d02be36286bf14be293400cc0a3073617f430081d3044602bc00c40978322025a07ec1f70641017e342805e81f317240d040a3806a1a4203cc1870305015e36a852a8037006c0968075033a17342e1818d014616b200dc24b00ea04b41888035033a015c34885ad0db6006c0c6405781a205ca010c3a9002b094c1b98167174a000c09e8143002a01e42e581ab049a03e407e80570b9e1ffc01086a481fb2e940518015061a059c178813d0b4606ac07e815b083d03f65d280a302ce02c4178813d027e105407e401582ce00541268253062a2e9409e816703560bc4081815b86ba11ca081c36102ce2e9409e81ab016204fc051819d03d613641ba80fd826606ca07cc01500ed02fe7b480fc8097056c138804b017d03ce373824a8113077c125405980b236ea03fc1cf0bad01ee19d8f7480f30c2403d40398482092a01bcb990006087c12581030c0e17fc001860300f22e6412580f3047e11cc09983630612061409880a70142073c10f82af00fe0ee4092803120de17b41768a6902c21aec01b8143011209c454484c10f421f7c01c8f8d158902260448f8d15f90226543863d0fba1f9c3a4876b1e2e13244e1804b832e034a01ccb3b011229ea01bc1251406027c1768f3709b207a4030804b006e0f644538f79063e0e0c22b821a806f00e4102849d006d00e61368a8901f23de408b853703fa00e207cca89067a09d40cf8a6e8073140c07c4037840a1244584402d807200b401b41038bae05ca03fc667043e0cc203cc00308da0ea203bc07700fd000603c80008027004c08141bb80f206f2013c079004d032603c80c88367004c1a340bf80f202fa0d5c0130e450576009815c803701e400d418980f2091a0c2c07907d1051603c81448307004c172417f80f20e120b8c0790985015603c805482df01e43f9416980f23c0a0adc0791ba1055603c88b282a701e4788415180f224fa0a4c0130381050603c88d6825f01e446a412b80f22362091c0791159048603c88c2823f01e4460410f80f222ba083c07911a103e603c88f881e301e446340eb80f223da070c0791191034e03c88b8818301e447540ad98660d8c0568c6d03da3112056ce0f046100fe1c58371092d00f601e8133007e0ea2043c087114d024e0568c6f01260ed463a40938126103460640b580f20f4c21740ad8126102460640938ffe31bc203822918e90216149803280b7027c0dc884e800308ec0a48257060e0ddc1bc82430a52000200fc2fb05fa0422001c5c9106606143328f370006007c004805b0ffe26ca00fc5c9003d01ce2f7841e80071724001801f9066006633280728007172483d86910b96089400a88330cca061479b8a690da2004c0a8803b1f0e028c12680b1046a094c501808500fe007c5d2810f1392015c23e801906fe000a042c1330b921a4414185cb20f6089411a8a03014600ec0a888330cca061479b86d1033a04dc001cc01084e071c0fa871d15021c2c001407f84a60c5203bc0770b92094c559807f15721b4479e848b156101fe12980771566127c557407780ee01fc03c830d06122bbc52888f105e2168c0428af10da22b841c48ae90c62060c332849115d502161868aef00f223c433a80b480ef01ec1b280930c6a0314042807f00f21fdc7eb88f1039e09640cb870f0ec23d243ab895f015a2b740608076815b168c2578af10da2150c0c18a990cb60cec070409380f6021403f8fd704b22bbc4ec895f0126294417d895f02fe2b82049c5c90e5e2a64193810715e10216313863108e501ee08f807a80ff2a2403f836505da03140f985cb0c4e20ac2d080931ee901fe075811f15120bb403dc0091ef901de1268a1a80db13cc2768dc480b70bb47c4405980b21ffc6564059876a10346e2402580b200942038e9880b300d47574025804a0ed475740258ffe1e2a004c19d001205040c483df14e23eda004c67100120f7c17885a30326095403d805b205617342e581c31f3a0094538854b008601140d9402580da) (ReplayFast.packedGroup 6 0x41c02880c900a2014c06d80a50a6e00d4033801d00aa028c19f83531419028e01a802506c61a42033c0510146019c0888a070c3200d40298b99061e28ac2be858501de338206dc05105fe00745cc8055895e28aa029c05500a60142051c05101460154029c4a50092014a051c5370d8600d4028804901b6041c48c80a30b2e28ac37f86fd0e062e645c087df0eae1f3400e82ed061616f40fc8a070d3a037431d810b1419036e028804901b603ae252810e81b701440248199094a128c48f80d997020bb405540d79a3e34bc0f78c2c81a3007418d8f2b00d103365c08111020603347e586e71132018a066c1a50dc9032602489188187264402880d70092128447d40c181e62bfc1a780ea8073035c57e803906b62a0a05bc109007e007c54488a70bea0382054c21d047630ca01ec6970392072c066872907e200f2048c08b088101f61dc804080df049c4e6405f842202da02ec21f00af175c00b403f81aa017c060803f0322024201fc05f0122017c02e815f15a62b0443c80c100820ee40548ac90c2e015c20780c3074e051c2c9859500de1f943cd8703007e15ec052807d01b210cc0ba811e80df017c0af805d15a6010456080a91592185c04c853700dd030e30b80990a6e1f1c3ef806f8c7217b42f880c915a9015e06080571575017e24e826d094a38c44a8405d818601bc02f8e3100b9030e02f84a101e502a62368040814715f4061409f8622007202ec05d091203ca04bc379037d0256054806a80ff0a7c0194045856a011400e406b80ea0072034c391011608ca031c18f057a007202bc09714fe21b200ec0690282018c028806900ae01ac3738a5f003a2e041858a330e6a267200ec01d00d22982035c06300d2035a00ec049003a129c03540638492018a035c0691251018e03180a3003a066452f848100ae007403486c9006a1a442f68179133901a624e801c80c70064240403f80d200fa02bc01d00ae028c02484a50129015e02b8a5f003a04543d4876b06a203b202bc01d00c6006402b4063893e03ca00ec06b14d6018c00e82ed1701018e031850880d712a452d40638146007400c882713450076031812b13460104035801d0246028c0cb823906d1007604f80630256268c035821d0246028c0288a6f0eca1d9c39387c300fe297c00c801c80ff027c0dc8063134614dc436820100fe295a04fc9a3013e048c035409f80820f240958063014629bc3b4870301a2140c04f859702ce24b2068c12b00c6268c0518a6f0ed21c0c3b08f490ece1f0c0978a010eca1d2c0cb807102721cc42a2859114ae034409081cf0252036c07c81eb2019048603180a30256268c53787650e9604840cf8a5e82430484035413980d6018c29b81f714be0486186846f024228d2097c5990f1205b40fb87e0825324b405180631346175c0f88203147a216421a88870a6607e2091c06302560924189830b02522802035c063025601c402d81231402166403580a3032e29bc39887611e921f840fb89a280d7048c500807100b6018c09589a300d6294408884710253065451a4123849201c402d80630256028c53789a300d6067c5a48a50824340d4531407187be0102026c1d9009a01c208fc27b08c1045e10e8014813b3de408b81fb013903e610a85a881c3273c4f58f4301c100e62af80f28007000c01c40898006022205ac00301690006001800081eb000c58b40f38006082a076c00303c5039e001843081b7000c0c440d580060e6a067c00305e5032e001817e818b000c0a740bb80060d0a05bc00312a502be0018a3e8133000c41c4095800624ba03bc003160d01ce001897680df000c4ab40638006299a02fc00315a101760018acc80af000c53640558006289a029c00312350146001824a808f1c34369830b0411010e00180f28083000c1d4403d829215cc394401d800629ac2be8a66802f000c0b940158a1e3da430480190a1e00541588fa0802b3da4307400d8bc6111c0c54009834e079c7154007835e055c00c8f268007000c2e4800919e6018c00680b3000e172c00480030b92170c1e98ebf05e2107c0658333002a01dc11580f9008202ba00ac0630012170c1e982f1083e003475f80030666060405980151f1e121c037400788e2003400480030b920bc42e18007083e018c67940158b860bc400480030b9200540318075083e08ac06583291fd1005600483d300c61a4c178400d801200341e98003001217246798063002a002417885a300e5003e6618cc907fa32fa004c5cb007a003c210800900060c7401e8017001e108402385c91d7e0af40c786910cb9005e00784210012010c00b8253007a000c028800f084200f40048003018a0c7400c801d1025010e20a800e807b003c01e85a300b900f601e800e808314d40af403d883200f400185c90142033c115403d8b96003c2108009082a011c0188077002f000c2e48890801f000c77b800f1a9d004602c8dc1189a00ca007c03d00620044126804107ee003c00b832c808313642688424802300f4018824d002202540a9878d07ed004601e803101da010478a83f709a2138433681cd002209440508143029a09fc02b85c90d12039a020c03d0132028201ec39f02be172c00a801d8006172405d8686802b0f7c004400d8b92000c679400980060054020813300a2094c09982f10326))) (q (q (ReplayFast.packedGroup 6 0x25e47a1896e800f00040028283044a1ffc0168a03002a0ee418d81b700d2001c3488862800f002c012802100b1001601380b3001e0de400a8001050611c40af80050a1e001c12480cf082e0022002c001001e009c238815f061602cc1418015000a06dc3b682490086032c00d834b005e3b24023402f81e6030429b8b04804f003c001c001050600541858003004e07941a9905c804f00340af40038006057a007c015001e087402b8050801f0f4c00a846d08e20004005800f016d00860498d8901fa0e4a004c2a30102002200dc1b50b4d00160bd801b02260014154858303ee308200dc09303ee162c70d400d8016221c0488221001a07dc1548d0e8007002c443809b0dd60a3c00140198016221c02c8093005e006200ac01500020a0c00d830b0581005600d808f043a000406a803f050602cc176802101be0054013815510b204ec0574027807e028c04588a680430a0c348817b02d6046439d892b01e5006e00082830036009c18d865300020a0c00d8027063611b40104027829608fc120809680430c2c1bb82a10c220b6405e80bf20f60b6c030401b80020a0c3a782d7060a002c00082830e9e0b5c028823b007e0f4c18d809b10e618347d0801b080e371200dc339068a039a000c01d02660c3c0004003983607dc6874001803a0c440008021003a009c18882ed000617b401f80630211000e00e8311003600060008027003a00c4184807d0212014411680030ffe00b400c82cd00a641ec33380e2800708b41158ed90422014c00c40018016009c00e803105da0004001803f00a20c24188812d026208fc03e80a1097201bc3ff808d0066006c01b80f5026e3de2019c7d3021208b401f846d0066012c06280530eca2a2418b87970e9627ac07b89b0804f0104028802700ba059c013805100ba002c00e8031004e221c621846d062201f4098805105da08ac108823d006a1a442f680a7009a13b4208806503ee306c626805e80cb002c0eb8d0f018e017e05a8b6a809b002c025803f1a3e18fc6f1844d154100d6025803f017605bc49d8aad0156017a013c12d0262014400e8031004e11b4188807d0612073c0008613047e090425c80a1006a006c01b8082806b002c00e80310ffe00fc176804b011603143b28727040200cc01a803700ea110c1394035801602ec0b28f788067002c00e80591b8a00441fe80ff08f636fa007cc43001e2daa008c00b004a01b4008401980160094049804d1b11002e01a8019001606e4022401980ce027c033801d0032002c032806b0ffe01fc03881b91886101c019406b85c601ac103807a80cb06e4033801d000208ac005806500ea007401b8049061201440018613047e0284041c4c703d6005a032c1b900ce0074000822b02a201ec01b830900c901fe1b1807480f70074005807480d701c40dc8c430742102c019406780ce0066005801906c601ec035401980320074187807d00fe0074187803f06220424176800b00ea17b4031c46d1512038200cc00b0032018c43a850100820f2472882a51a7d01ee0058bcc80cf002c5e6801906c607f443a4063851a021200cc00b00e2024c152828d1841002e05a800b06c60cac0dc8062801f102c1d0400b80f60074033800f049200640418b15010e0a9c152800a810f01c408e408380f6006400e80710372221c15280710372035a00cc00f049201ec00e80670372020c18a8f2b0e9e006432980690042319a041c067001e092403d801d05da0c3403e87d308da02da03dc00f049200fc03881b900ce0abc176807b01060c4400d808704e6022e079804b018a067c13a4087820208645ca90608107019c14182af05ae00cc03e80831b2101ee0078249007e01f403782af05da1f4c0db844a80df03b417680f10276278a033c0670506003c038807b010e02a403e83b100de06e404e8d90810f01ec0078249007e01c47c58f8900fa021c04581b708da11c408480a300a609bc800817d05ee058a029c03f048a2154029907e811700fc0ea87d8810f09244eb8471010d01ee1418071037201ec0378f8900fa364404e81b70efd01ee134800f049200fc0388f8b1f1201ec03e9081036e0b340518ef9021a0cec24a89bc80f700fc4dd890700f6278a007c0a50186003c02880ad06c6022a056c1b9014a030c00780c9003a01c405682a501ae057a056c0710372221c0af408b83720c2c0684033806607bc05c403380e21b02007c0a500a2052c061801d00e206e405683630116003c03e80330f3216dc32640ad814a01440a580c3003a049403881b9140601f405682a501b21e6406bc0d703fa097206cc0711a56120c61340ad80e206e404988870f3202b2064c01d052a0b5c0728069050e00643bd40c3814a0c3c02840ad89063842052c0a500e206e403180510bda3e2c0d2822f015a057a033c071003a019c02d8029054a39bc01283c10372208c22b880c814b01c4088805081471ff4019406f80e206e4037407f85da1f4a007c1b903450026004800e80cf0a6403f40558492010e02180c280a7066c01a861905ee0b744e140438086128c02886e700a628a2021c05300aa010c514405580a6014402a8b8106261294024891c80ab014c02886e71459002e329800a80a7015425180510092014c252891e80a7014402a80530a6e019c0cc80d880cf014402480ea80ab) (ReplayFast.packedGroup 4 0x46141855a801f08b4065400d85720072004c22d045d001e5cc801c800b072c00e4003800e000c002801c8007000c1ef800d00a217bc0e5821d1f12001c00480f900f203ea004c3d307be000c0068051044a08747c48007048203ec07481dd011227dc004801714d200f2006c00b07a6014400183df000e001401f8f8907723e2c02281b7002200348008f7903b603cc0dd8aa11e460c043d4890702ee26ea006c005003a00fc0048d0107460d2412f87b2801300fc25a8854800f001c00e800307be3e242368029007e012c0628a89016e00240828073033e25e2003c00307be016c014802b07a611b41418007044a0874028822d007e3e241e48a89001200342f681170562003c66b8e3b1cea39bc7388e4b035a0df4027400f807e2a2402580c50eca1f7c3468099205e01dc0cf907e801b02540db82c6801300fc04589e2800f002c00183b9140636b40148045189a06dc6d94005803e00fa001c04100030f7c000804900050006003800100060a0c0028225001228bc01d819d025a023423680171c62008c64380b100250026238846d001a02da002c0b10009001e0b38002800b01443a7823f03ba0572001c007000a08940014007800a0894000801507720bb42368471000e17b4025803f00a20314116876900321e941a2811501a6)) (q (ReplayFast.packedGroup 2 0x4d40088009023602546198629002608743358334800b0f7c001805500021b9c0d28f8b000e336c0af80091866001410b8003000206947a0805502be336c7c580090d76001c373800d036e0f4c13b800f0016129c017400185de0002001c47105de000a00ac283045a0332005c22d001600e2009c28304f1) (ReplayFast.packedGroup 0 0x2083dd000601241ef8005000601540008015034a3e2c2f78b8102be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23812 : (runProg 6 (evenMask 217) (s23812,get4 s23812 0) p23812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h46 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108 h112
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23812 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3994,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z992 u24 24),(R Z5427 u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u46 (R u38 Z1932 38) 46),Z6706,(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨Z3002,Z7329,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z200 1),Z4550,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,Z5615,Z1287,Z1287⟩,⟨(R Z2342 u110 110),Z6847,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u46 Z3196 46),Z7650,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5061 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z5850 u106 106),Z1412,Z1412⟩,⟨(R u113 Z2568 113),Z7014,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3395⟩,⟨⟨(R u79 Z748 79),Z5192,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6202,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2781,(R Z7171 u74 74),Z2781,Z2781⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4170,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5491 u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2062 104),(R Z6735 u74 74),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3045 127),Z7359,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u38 Z251 38),Z4706,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1303,(R Z5691 u106 106),Z1303,Z1303⟩,⟨(R u46 Z2361 46),(R Z6895 u74 74),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3248 127),(R Z7703 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5102,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1465,Z5970,Z1465,Z1465⟩,⟨(R u113 Z2621 113),(R Z7051 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨(R u79 Z787 79),(R Z5230 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1770,Z6298,Z1770,Z1770⟩,⟨(R u127 Z2837 127),Z7218,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4238 u84 84) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),Z5531,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),Z6761,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3096 u44 44),Z7444,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4772 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R (R Z5734 u106 106) u112 112),Z1343,Z1343⟩,⟨(R (R Z2479 u40 40) u44 44),Z6923,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3268 63),Z7758,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5127,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,Z6054,Z1507,Z1507⟩,⟨Z2678,(R Z7099 u74 74),Z2678,Z2678⟩,Z3555⟩,⟨⟨(R Z886 u22 22),(R Z5255 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1834,Z6446,Z1834,Z1834⟩,⟨(R u88 Z2889 88),(R Z7242 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4426,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1256,(R Z5571 u106 106),Z1256,Z1256⟩,⟨(R Z2214 u44 44),Z6817,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z7596,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4838,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1382,(R (R Z5770 u106 106) u112 112),Z1382,Z1382⟩,⟨(R u113 Z2534 113),Z6980,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3320⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z5155,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6122 u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z7127 u74 74) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3614⟩,⟨⟨Z963,(R (R Z5293 u84 84) u106 106),Z963,Z963⟩,⟨(R u104 Z1863 104),Z6546,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2947 113),Z7271,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4018,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1044 u22 22),Z5443,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6715,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R Z3012 u106 106),Z7333,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z218,Z4578,Z218,Z218⟩,⟨Z1291,(R Z5648 u112 112),Z1291,Z1291⟩,⟨(R u46 Z2349 46),Z6861,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3224 u110 110),Z7665,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z481 u12 12),(R Z5068 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1423 76),(R Z5863 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2572 113),Z7034,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3417⟩,⟨⟨(R u79 Z752 79),(R Z5211 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6230,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2792 86),(R Z7177 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4186,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5504 u112 112),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6739 u74 74),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u127 Z3056 127),Z7369,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4726,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1307,(R Z5704 u112 112),Z1307,Z1307⟩,⟨(R u46 (R u38 Z2365 38) 46),Z6901,(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨(R u127 Z3253 127),(R Z7720 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5108 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z5990,Z1491,Z1491⟩,⟨(R u113 Z2633 113),(R (R Z7057 u74 74) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3515⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5235 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1798,Z6326,Z1798,Z1798⟩,⟨(R u127 Z2847 127),Z7226,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4246 u84 84),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5538 u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u46 Z2141 46),(R Z6768 u94 94),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3101,Z7486,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4780 u84 84) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,(R Z5739 u112 112),Z1355,Z1355⟩,⟨(R u49 Z2515 49),Z6930,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),Z7794,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5135,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,Z6066,Z1516,Z1516⟩,⟨Z2694,(R Z7108 u74 74),Z2694,Z2694⟩,Z3572⟩,⟨⟨(R u86 Z907 86),(R Z5260 u84 84),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6486,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7248,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3829⟩⟩,⟨⟨⟨Z147,Z4458,Z147,Z147⟩,⟨Z1262,(R Z5582 u112 112),Z1262,Z1262⟩,⟨(R u108 Z2224 108),Z6826,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3162 127),Z7630,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4852 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1392,(R Z5775 u112 112),Z1392,Z1392⟩,⟨(R u113 Z2540 113),(R Z6986 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3327⟩,⟨⟨(R (R (R Z723 u74 74) u94 94) u110 110),(R Z5175 u106 106),(R (R (R Z723 u74 74) u94 94) u110 110),(R (R (R Z723 u74 74) u94 94) u110 110)⟩,⟨Z1619,(R Z6138 u74 74),Z1619,Z1619⟩,⟨(R u113 Z2738 113),(R Z7134 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3618⟩,⟨⟨(R Z967 u84 84),(R (R Z5297 u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1874 38),Z6566,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2956 113),Z7290,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1051 86),Z5453,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2001 u40 40),Z6722,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3016 u106 106),(R Z7343 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4656 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1295,(R Z5659 u112 112),Z1295,Z1295⟩,⟨(R u46 (R u38 Z2353 38) 46),Z6883,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R (R Z3228 u94 94) u110 110),Z7685,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R Z485 u12 12),(R Z5072 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1436 76),(R Z5883 u74 74),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2577 113),(R Z7040 u74 74),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3464⟩,⟨⟨(R u15 Z760 15),(R (R Z5218 u84 84) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1724 38),Z6246,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2806,Z7185,Z2806,Z2806⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4206 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,Z5510,Z1142,Z1142⟩,⟨Z2083,(R Z6747 u74 74),Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z7387,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4754,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1323,Z5712,Z1323,Z1323⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6909,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7731 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5114,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R Z1495 u94 94),Z6018,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2645,(R Z7066 u74 74),Z2645,Z2645⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5243 u84 84) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1812,Z6402,Z1812,Z1812⟩,⟨Z2855,Z7230,Z2855,Z2855⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4354 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5547 u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2145,Z6778,Z2145,Z2145⟩,⟨Z3112,(R Z7579 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z346 79),(R Z4809 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1363,(R Z5747 u112 112),Z1363,Z1363⟩,⟨(R u113 Z2526 113),Z6968,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),Z7815,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R Z5141 u106 106),Z671,Z671⟩,⟨(R Z1525 u22 22),Z6090,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2698 u84 84),(R Z7115 u74 74),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3579⟩,⟨⟨Z922,(R Z5265 u84 84),Z922,Z922⟩,⟨Z1854,(R Z6503 u94 94),Z1854,Z1854⟩,⟨(R u49 Z2920 49),Z7255,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4502,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1268,(R Z5591 u106 106),Z1268,Z1268⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6830 u94 94),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u127 Z3166 127),(R Z7634 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4864 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1396,(R Z5785 u112 112),Z1396,Z1396⟩,⟨(R u49 Z2544 49),Z6992,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3357⟩,⟨⟨(R u15 Z730 15),(R Z5183 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,(R Z6166 u74 74),Z1629,Z1629⟩,⟨(R u113 Z2745 113),(R Z7143 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩,⟨⟨Z974,(R (R Z5307 u84 84) u112 112),Z974,Z974⟩,⟨Z1913,Z6618,Z1913,Z1913⟩,⟨Z2977,(R Z7296 u94 94),Z2977,Z2977⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),(R Z5466 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z2007 104),Z6730,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3025 63),(R Z7351 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4674,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1299,(R Z5668 u112 112),Z1299,Z1299⟩,⟨(R u46 (R u38 Z2357 38) 46),(R Z6889 u74 74),(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u63 Z3234 63),(R Z7694 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5098 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z5954,Z1452,Z1452⟩,⟨(R u49 Z2598 49),(R Z7044 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3491⟩,⟨⟨(R u15 Z767 15),(R Z5224 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6270,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u63 Z2815 63),(R Z7191 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4216 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),Z5522,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,(R Z6753 u94 94),Z2105,Z2105⟩,⟨(R Z3092 u44 44),Z7422,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4764 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5716,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6916,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7740,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5122,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1501,Z6034,Z1501,Z1501⟩,⟨Z2666,(R Z7095 u74 74),Z2666,Z2666⟩,Z3540⟩,⟨⟨Z864,(R Z5248 u84 84),Z864,Z864⟩,⟨Z1818,Z6418,Z1818,Z1818⟩,⟨(R (R Z2882 u24 24) u40 40),Z7237,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4402,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R Z5567 u106 106),Z1235,Z1235⟩,⟨(R u46 Z2155 46),Z6790,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z3119,Z7588,Z3119,Z3119⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4822 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,Z5751,Z1370,Z1370⟩,⟨(R u113 Z2530 113),Z6972,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z688,Z5146,Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6102 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z7119 u74 74) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3591⟩,⟨⟨Z940,(R (R Z5273 u84 84) u112 112),Z940,Z940⟩,⟨(R u108 Z1858 108),(R Z6530 u94 94),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2932 49),Z7264,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4537 u112 112),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1282,(R Z5601 u106 106),Z1282,Z1282⟩,⟨Z2338,Z6840,Z2338,Z2338⟩,⟨Z3188,Z7643,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z446 65),(R Z4899 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5846 u106 106),Z1403,Z1403⟩,⟨(R u49 Z2548 49),Z7000,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3375⟩,⟨⟨(R u79 Z742 79),(R Z5188 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1650 88),Z6186,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u38 Z2761 38),(R Z7151 u74 74),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3644⟩,⟨⟨Z984,(R Z5312 u84 84),Z984,Z984⟩,⟨(R Z1922 u102 102),Z6662,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2989,Z7320,Z2989,Z2989⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5431,Z1023,Z1023⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6710,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3004,Z7330,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z201 1),(R Z4561 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R (R Z5634 u106 106) u112 112),Z1288,Z1288⟩,⟨(R Z2343 u110 110),Z6854,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u46 Z3197 46),Z7651,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R Z455 u74 74),(R Z5062 u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1418 u12 12),(R Z5851 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2569 113),Z7024,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3397⟩,⟨⟨(R u79 Z749 79),(R Z5208 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6210,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u86 Z2783 86),(R Z7172 u74 74),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4174 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1108 86),(R Z5492 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 Z2063 104),(R Z6736 u74 74),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3049 127),Z7360,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4710 u112 112),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1304,(R Z5692 u106 106),Z1304,Z1304⟩,⟨(R u46 (R u38 Z2362 38) 46),(R Z6898 u74 74),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u127 Z3249 127),(R Z7704 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5103,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5978,Z1470,Z1470⟩,⟨(R u113 Z2623 113),(R Z7052 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3500⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5231 u84 84) u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1788,(R Z6307 u94 94),Z1788,Z1788⟩,⟨(R u127 Z2840 127),Z7219,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4240 u84 84) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5532,Z1167,Z1167⟩,⟨(R Z2133 u106 106),Z6762,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3097 u44 44),Z7450,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4773 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1344,(R Z5735 u106 106),Z1344,Z1344⟩,⟨(R u49 Z2510 49),Z6924,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7766,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5128,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z6058 u94 94),Z1510,Z1510⟩,⟨Z2681,(R Z7104 u74 74),Z2681,Z2681⟩,Z3557⟩,⟨⟨(R Z887 u22 22),(R Z5256 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6454,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7245 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4438,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1257,(R Z5573 u112 112),Z1257,Z1257⟩,⟨(R u108 Z2217 108),(R Z6818 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),Z7604,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4842 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1388,(R Z5771 u106 106),Z1388,Z1388⟩,⟨(R u113 Z2535 113),(R Z6982 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3323⟩,⟨⟨(R (R (R Z720 u74 74) u94 94) u110 110),Z5156,(R (R (R Z720 u74 74) u94 94) u110 110),(R (R (R Z720 u74 74) u94 94) u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6126 u74 74) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R Z7128 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3615⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5294 u84 84) u106 106) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1864 108),Z6558,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2952 113),Z7280,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R Z5447 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z1943 38),Z6719,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3013,Z7340,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z221 65),(R Z4634 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,Z5652,Z1292,Z1292⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6873,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R Z3225 u94 94),Z7666,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5069 u84 84) u112 112),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5865 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2573 113),Z7035,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3418⟩,⟨⟨(R u79 Z754 79),(R Z5212 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6234,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2794 86),Z7178,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4188,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5505 u112 112),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6742 u74 74),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3057 127),Z7375,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4730,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1308,Z5706,Z1308,Z1308⟩,⟨(R u46 (R u38 Z2366 38) 46),Z6905,(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨(R u127 Z3254 127),(R Z7721 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5110,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1492,Z5994,Z1492,Z1492⟩,⟨(R u113 Z2634 113),(R Z7058 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5236 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1800,Z6338,Z1800,Z1800⟩,⟨(R u127 Z2849 127),(R Z7227 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩⟩,⟨⟨⟨Z88,(R Z4248 u84 84),Z88,Z88⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5539,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u46 Z2142 46),Z6769,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u108 Z3107 108),(R Z7567 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4782 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,(R Z5743 u112 112),Z1356,Z1356⟩,⟨(R u49 Z2518 49),Z6936,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z7795,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5136,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,Z6070,Z1519,Z1519⟩,⟨(R Z2695 u84 84),(R Z7109 u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3575⟩,⟨⟨(R u86 Z908 86),(R (R Z5261 u84 84) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u104 Z1850 104),Z6490,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7249,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3830⟩⟩,⟨⟨⟨Z160,Z4462,Z160,Z160⟩,⟨Z1264,(R Z5583 u112 112),Z1264,Z1264⟩,⟨Z2241,Z6827,Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z7631,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R Z4855 u112 112),Z406,Z406⟩,⟨Z1393,(R Z5779 u112 112),Z1393,Z1393⟩,⟨Z2541,(R Z6989 u94 94),Z2541,Z2541⟩,Z3328⟩,⟨⟨(R u15 Z727 15),(R Z5176 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1622,(R Z6146 u74 74),Z1622,Z1622⟩,⟨(R u113 Z2739 113),(R Z7135 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3619⟩,⟨⟨Z969,(R (R Z5299 u84 84) u112 112),Z969,Z969⟩,⟨(R u38 Z1880 38),Z6590,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2958 113),Z7291,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4122 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1052 86),Z5454,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2002 u40 40),Z6723,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3017 u106 106),(R Z7344 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4658 u106 106) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,Z5660,Z1296,Z1296⟩,⟨(R u46 Z2354 46),(R Z6884 u74 74),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z7688 u94 94),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z512,Z5090,Z512,Z512⟩,⟨(R u76 Z1439 76),Z5887,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2593,(R Z7041 u74 74),Z2593,Z2593⟩,Z3465⟩,⟨⟨(R u15 Z761 15),(R Z5221 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1736,(R Z6250 u94 94),Z1736,Z1736⟩,⟨(R u63 Z2808 63),Z7186,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4210 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,(R Z5514 u106 106),Z1145,Z1145⟩,⟨Z2086,Z6748,Z2086,Z2086⟩,⟨Z3068,Z7395,Z3068,Z3068⟩⟩,⟨⟨(R Z295 u102 102),Z4756,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1329,(R Z5713 u112 112),Z1329,Z1329⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6911,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7732 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5115,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1496 u94 94),Z6022,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2647,(R Z7067 u74 74),Z2647,Z2647⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5245 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,(R Z6406 u94 94),Z1813,Z1813⟩,⟨Z2859,Z7232,Z2859,Z2859⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4370,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5548,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2146,(R Z6782 u94 94),Z2146,Z2146⟩,⟨(R u108 Z3113 108),(R Z7585 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z349,Z4813,Z349,Z349⟩,⟨Z1364,(R Z5748 u112 112),Z1364,Z1364⟩,⟨(R u113 Z2527 113),Z6969,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),Z7841,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z677,Z5143,Z677,Z677⟩,⟨Z1553,Z6094,Z1553,Z1553⟩,⟨(R Z2699 u84 84),(R Z7116 u74 74),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3582⟩,⟨⟨Z923,(R Z5266 u84 84),Z923,Z923⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6510 u94 94),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u49 Z2921 49),Z7256,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3845⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4506,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1274,Z5596,Z1274,Z1274⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R Z6836 u94 94),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨Z3175,(R Z7640 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4885 u106 106) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1398,(R (R Z5819 u106 106) u112 112),Z1398,Z1398⟩,⟨(R u49 Z2545 49),Z6993,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3359⟩,⟨⟨(R u15 Z731 15),Z5184,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),Z6170,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2750,(R Z7144 u74 74),Z2750,Z2750⟩,Z3639⟩,⟨⟨Z978,(R (R Z5308 u84 84) u112 112),Z978,Z978⟩,⟨(R Z1918 u102 102),Z6622,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2978,Z7297,Z2978,Z2978⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,(R Z5469 u112 112),Z1075,Z1075⟩,⟨(R u104 Z2009 104),(R Z6731 u74 74),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3031 63),(R Z7352 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4694 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1300,Z5670,Z1300,Z1300⟩,⟨(R u46 Z2358 46),(R (R Z6890 u74 74) u94 94),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3238 63),(R Z7695 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5099,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1455,(R Z5958 u74 74),Z1455,Z1455⟩,⟨(R u49 Z2607 49),(R Z7045 u74 74),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3493⟩,⟨⟨(R u15 Z768 15),(R Z5225 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1761 u102 102),Z6282,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2824 63),Z7215,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4226 u84 84) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1156 88),(R Z5525 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,Z6754,Z2107,Z2107⟩,⟨Z3093,(R Z7423 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z309 15),Z4767,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5728 u112 112),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6920,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7745,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),(R Z5123 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,Z6038,Z1503,Z1503⟩,⟨Z2667,(R (R Z7096 u74 74) u94 94),Z2667,Z2667⟩,Z3542⟩,⟨⟨Z878,(R (R Z5251 u84 84) u106 106),Z878,Z878⟩,⟨Z1821,Z6426,Z1821,Z1821⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7238 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4406 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z5568 u106 106) u112 112),Z1236,Z1236⟩,⟨Z2156,Z6791,Z2156,Z2156⟩,⟨Z3124,Z7591,Z3124,Z3124⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4825,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,Z5752,Z1371,Z1371⟩,⟨(R u113 Z2531 113),Z6973,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u46 Z689 46),Z5147,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6106 u74 74),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2713 49),(R (R Z7120 u74 74) u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3601⟩,⟨⟨Z941,(R Z5275 u84 84),Z941,Z941⟩,⟨Z1860,Z6534,Z1860,Z1860⟩,⟨(R u113 Z2940 113),Z7266,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3854⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4538 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1283,Z5602,Z1283,Z1283⟩,⟨Z2339,Z6842,Z2339,Z2339⟩,⟨Z3190,Z7644,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z447 65),(R Z5058 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,(R (R Z5847 u106 106) u112 112),Z1405,Z1405⟩,⟨(R u49 Z2549 49),Z7006,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3378⟩,⟨⟨(R u79 Z744 79),(R Z5189 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1655 u94 94),(R Z6190 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u38 Z2765 38),(R Z7160 u74 74),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3647⟩,⟨⟨Z985,Z5419,Z985,Z985⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6666,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z2990,(R Z7321 u94 94),Z2990,Z2990⟩,(R Z3959 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4002,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1037,(R Z5436 u106 106),Z1037,Z1037⟩,⟨(R u38 Z1934 38),(R Z6713 u74 74),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3006,Z7331,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z211 1),(R Z4562 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1289,(R Z5636 u106 106),Z1289,Z1289⟩,⟨(R Z2344 u110 110),Z6855,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3208,Z7657,Z3208,Z3208⟩⟩,⟨⟨Z478,(R Z5063 u84 84),Z478,Z478⟩,⟨(R Z1420 u12 12),(R Z5852 u106 106),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u113 Z2570 113),Z7025,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3399⟩,⟨⟨(R u79 Z750 79),(R Z5209 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6222,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u86 Z2788 86),Z7175,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4178,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5493 u106 106),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 Z2066 104),(R (R Z6737 u74 74) u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3050 127),Z7361,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4718 u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1305,Z5701,Z1305,Z1305⟩,⟨(R u46 (R u38 Z2363 38) 46),(R Z6899 u74 74),(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u127 Z3250 127),(R Z7706 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5104,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5982,Z1471,Z1471⟩,⟨(R u113 Z2624 113),(R Z7055 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3506⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5232 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1789,Z6310,Z1789,Z1789⟩,⟨(R u127 Z2841 127),Z7224,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4242 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R Z5535 u106 106),Z1168,Z1168⟩,⟨(R Z2134 u106 106),Z6763,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3099,Z7451,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z331 79),(R Z4774 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1349,(R Z5736 u106 106),Z1349,Z1349⟩,⟨(R u49 Z2511 49),Z6926,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),Z7767,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5131 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1512,Z6062,Z1512,Z1512⟩,⟨Z2684,(R Z7106 u74 74),Z2684,Z2684⟩,Z3559⟩,⟨⟨Z888,(R Z5257 u84 84),Z888,Z888⟩,⟨(R u104 Z1845 104),Z6470,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u88 Z2898 88),(R Z7246 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3826⟩⟩,⟨⟨⟨Z139,Z4450,Z139,Z139⟩,⟨Z1259,(R Z5577 u112 112),Z1259,Z1259⟩,⟨(R u108 Z2218 108),Z6819,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),Z7606,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4848,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1389,(R Z5772 u106 106),Z1389,Z1389⟩,⟨(R u113 Z2536 113),(R Z6983 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3324⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z5173 u106 106),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1606,(R Z6130 u74 74),Z1606,Z1606⟩,⟨(R u113 Z2732 113),(R Z7129 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3616⟩,⟨⟨(R Z965 u84 84),(R (R Z5295 u84 84) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,Z6562,Z1871,Z1871⟩,⟨(R u113 Z2953 113),Z7281,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4034 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z5450 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u46 (R u38 Z1944 38) 46),(R Z6720 u94 94),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R Z3014 u106 106),Z7341,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z225 65),Z4638,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1293,Z5653,Z1293,Z1293⟩,⟨(R u46 Z2351 46),Z6881,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R (R Z3226 u94 94) u110 110),Z7676,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R Z483 u12 12),(R Z5070 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5869 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2575 113),Z7036,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3420⟩,⟨⟨(R u79 Z757 79),(R Z5214 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R u86 Z2797 86),Z7180,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4198 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z5508,Z1129,Z1129⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6745 u74 74),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3061 127),Z7376,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4751 u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1316,Z5707,Z1316,Z1316⟩,⟨(R u46 Z2367 46),(R Z6906 u94 94),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3255 127),(R Z7722 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5111 u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1493,Z5998,Z1493,Z1493⟩,⟨(R u113 Z2635 113),(R Z7062 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5237 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z6342,Z1808,Z1808⟩,⟨(R u127 Z2850 127),Z7228,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4250 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5541,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u46 Z2143 46),Z6776,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u108 Z3109 108),Z7577,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4783 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1357,Z5744,Z1357,Z1357⟩,⟨(R u49 Z2524 49),Z6943,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z7806,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5137,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1521 u22 22),Z6072,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2696 u84 84),(R Z7110 u74 74),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3577⟩,⟨⟨(R Z914 u84 84),(R Z5262 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1851 104),(R Z6494 u94 94),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7251,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3831⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4470,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1265,Z5585,Z1265,Z1265⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6828,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u127 Z3164 127),Z7632,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4857,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z5783 u112 112),Z1394,Z1394⟩,⟨(R u49 Z2542 49),(R Z6990 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3351⟩,⟨⟨(R u15 Z728 15),(R Z5177 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1627 u24 24),(R Z6158 u74 74),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2743 113),(R Z7136 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3620⟩,⟨⟨Z972,(R (R Z5303 u84 84) u112 112),Z972,Z972⟩,⟨(R u38 Z1881 38),Z6594,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2965,Z7292,Z2965,Z2965⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1053 86),(R Z5457 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 Z2004 104),Z6728,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3018,(R Z7347 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4660 u106 106) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,Z5661,Z1297,Z1297⟩,⟨(R u46 Z2355 46),(R Z6885 u74 74),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u63 Z3232 63),(R Z7689 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z524 15),Z5091,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1442 u84 84),Z5895,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2594,(R (R Z7042 u74 74) u94 94),Z2594,Z2594⟩,Z3488⟩,⟨⟨(R u15 Z762 15),(R Z5222 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1754,Z6254,Z1754,Z1754⟩,⟨(R u63 Z2811 63),Z7187,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4212 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1151 u24 24),(R Z5517 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2099,Z6751,Z2099,Z2099⟩,⟨Z3071,Z7396,Z3071,Z3071⟩⟩,⟨⟨Z300,Z4757,Z300,Z300⟩,⟨(R (R Z1335 u74 74) u94 94),Z5714,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6914,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7733,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z5116,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R Z1497 u94 94),Z6026,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2664,(R Z7072 u74 74),Z2664,Z2664⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5246 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,Z6410,Z1814,Z1814⟩,⟨(R Z2880 u40 40),Z7235,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4374,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5550,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u46 Z2153 46),Z6783,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u108 Z3116 108),(R Z7586 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z353,Z4815,Z353,Z353⟩,⟨Z1366,(R Z5749 u112 112),Z1366,Z1366⟩,⟨(R u113 Z2528 113),Z6970,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z7852,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z683,(R Z5144 u112 112),Z683,Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6096,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R Z7117 u74 74),Z2700,Z2700⟩,Z3585⟩,⟨⟨Z934,(R Z5267 u84 84),Z934,Z934⟩,⟨(R u104 Z1856 104),(R Z6522 u94 94),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2927 49),Z7262,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4510,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1277,Z5597,Z1277,Z1277⟩,⟨Z2295,(R Z6837 u94 94),Z2295,Z2295⟩,⟨Z3177,(R Z7641 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z424 1),(R Z4887 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1399,(R (R Z5843 u106 106) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2546 49),Z6998,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3366⟩,⟨⟨(R u15 Z735 15),Z5186,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),Z6174,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2753,(R Z7146 u74 74),Z2753,Z2753⟩,Z3641⟩,⟨⟨Z979,(R (R Z5309 u84 84) u112 112),Z979,Z979⟩,⟨(R Z1919 u102 102),Z6624,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2981,Z7299,Z2981,Z2981⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4150,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5488 u106 106),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 Z2010 104),(R Z6732 u74 74),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3036 63),Z7354,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z244,(R Z4696 u112 112),Z244,Z244⟩,⟨Z1301,Z5671,Z1301,Z1301⟩,⟨(R u46 (R u38 Z2359 38) 46),(R Z6891 u74 74),(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u63 Z3241 63),(R Z7696 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5100,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1456,Z5962,Z1456,Z1456⟩,⟨(R u49 Z2610 49),(R Z7047 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3495⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5228 u84 84) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1762 u106 106),Z6286,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2826 63),(R Z7216 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4230 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1158 88),(R Z5528 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,Z6755,Z2108,Z2108⟩,⟨(R Z3094 u44 44),(R Z7434 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4770 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5732 u106 106),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6921 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z7746,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z5125,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,Z6042,Z1504,Z1504⟩,⟨Z2670,(R Z7097 u74 74),Z2670,Z2670⟩,Z3543⟩,⟨⟨Z879,(R Z5253 u84 84),Z879,Z879⟩,⟨Z1822,Z6438,Z1822,Z1822⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7239 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4410,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,(R Z5569 u106 106),Z1247,Z1247⟩,⟨Z2189,Z6806,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7594,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4827,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,(R Z5764 u112 112),Z1375,Z1375⟩,⟨(R u113 Z2532 113),Z6974,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3317⟩,⟨⟨(R u46 Z690 46),(R Z5150 u106 106),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6110 u74 74),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2718 49),(R (R Z7125 u74 74) u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3602⟩,⟨⟨Z960,(R Z5276 u84 84),Z960,Z960⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6538,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2943 113),Z7269,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3858⟩⟩,⟨⟨⟨Z194,Z4542,Z194,Z194⟩,⟨Z1285,(R Z5604 u112 112),Z1285,Z1285⟩,⟨Z2340,Z6845,Z2340,Z2340⟩,⟨(R u46 Z3194 46),Z7646,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5059 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R (R Z5848 u106 106) u112 112),Z1407,Z1407⟩,⟨(R u49 Z2550 49),Z7010,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3392⟩,⟨⟨(R u79 Z745 79),Z5190,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6194,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2767 38),(R Z7162 u74 74),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3649⟩,⟨⟨Z986,Z5420,Z986,Z986⟩,⟨(R u38 Z1930 38),Z6670,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2992,Z7322,Z2992,Z2992⟩,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,(R Z5439 u112 112),Z1038,Z1038⟩,⟨(R u46 (R u38 Z1941 38) 46),Z6714,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨Z3009,(R Z7332 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z213 1),(R Z4574 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1290,(R Z5639 u112 112),Z1290,Z1290⟩,⟨(R Z2345 u110 110),Z6860,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3214,Z7659,Z3214,Z3214⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5066 u84 84) u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1421,(R Z5857 u112 112),Z1421,Z1421⟩,⟨(R u113 Z2571 113),Z7026,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3412⟩,⟨⟨(R u79 Z751 79),(R Z5210 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6226,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2790,Z7176,Z2790,Z2790⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z4182,Z35,Z35⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5503 u112 112),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6738 u74 74),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u127 Z3051 127),Z7367,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4722,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1306,(R Z5703 u112 112),Z1306,Z1306⟩,⟨(R u46 Z2364 46),(R Z6900 u74 74),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3252 127),(R Z7710 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5105,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5986 u94 94),Z1490,Z1490⟩,⟨(R u113 Z2632 113),(R Z7056 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3510⟩,⟨⟨Z811,(R Z5234 u84 84),Z811,Z811⟩,⟨Z1791,Z6314,Z1791,Z1791⟩,⟨(R u127 Z2846 127),Z7225,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4244 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,Z5536,Z1181,Z1181⟩,⟨Z2135,Z6767,Z2135,Z2135⟩,⟨(R u108 Z3100 108),Z7458,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4777 u84 84) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1350,(R Z5737 u106 106),Z1350,Z1350⟩,⟨(R u49 Z2512 49),Z6929,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3271 63),Z7768,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5134 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1513,Z6064,Z1513,Z1513⟩,⟨Z2687,(R (R Z7107 u74 74) u94 94),Z2687,Z2687⟩,Z3560⟩,⟨⟨(R Z889 u22 22),(R Z5258 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u108 Z1846 108),Z6482,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u88 Z2900 88),(R Z7247 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3828⟩⟩,⟨⟨⟨Z141,(R Z4454 u112 112),Z141,Z141⟩,⟨Z1260,(R Z5581 u112 112),Z1260,Z1260⟩,⟨(R u108 Z2219 108),Z6820,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),Z7611,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4849,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1390,(R Z5773 u106 106),Z1390,Z1390⟩,⟨(R u113 Z2538 113),(R Z6984 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3325⟩,⟨⟨(R (R (R Z722 u74 74) u94 94) u110 110),(R (R Z5174 u106 106) u112 112),(R (R (R Z722 u74 74) u94 94) u110 110),(R (R (R Z722 u74 74) u94 94) u110 110)⟩,⟨Z1618,(R Z6134 u74 74),Z1618,Z1618⟩,⟨(R u113 Z2733 113),(R Z7131 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3617⟩,⟨⟨(R Z966 u84 84),(R (R Z5296 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1873 38),Z6564,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2955 113),Z7282,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),Z5452,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1977,Z6721,Z1977,Z1977⟩,⟨(R Z3015 u106 106),Z7342,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4654 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1294,(R Z5656 u106 106),Z1294,Z1294⟩,⟨(R u46 Z2352 46),Z6882,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R (R Z3227 u94 94) u110 110),Z7677,(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z484,(R Z5071 u84 84),Z484,Z484⟩,⟨(R u76 Z1432 76),(R Z5871 u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2576 113),(R Z7037 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3460⟩,⟨⟨Z758,(R (R Z5215 u84 84) u106 106),Z758,Z758⟩,⟨(R u38 Z1723 38),Z6243,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2800 u102 102),Z7182,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4202 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,Z5509,Z1141,Z1141⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6746 u74 74),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u127 Z3062 127),Z7386,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4753,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1318,(R Z5710 u106 106),Z1318,Z1318⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6907,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u127 Z3256 127),(R Z7730 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z5112,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R Z1494 u94 94),Z6006,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2636 113),(R Z7065 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5240 u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,Z6346,Z1809,Z1809⟩,⟨(R u127 Z2852 127),Z7229,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4342 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1217 88),(R Z5544 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2144,Z6777,Z2144,Z2144⟩,⟨(R u108 Z3111 108),(R Z7578 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4806 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1362,Z5746,Z1362,Z1362⟩,⟨(R u113 Z2525 113),Z6961,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z7807,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,Z5138,Z669,Z669⟩,⟨(R Z1522 u22 22),Z6078,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2697 u84 84),(R Z7112 u74 74),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3578⟩,⟨⟨Z917,(R (R Z5264 u84 84) u112 112),Z917,Z917⟩,⟨(R u108 Z1852 108),(R Z6499 u94 94),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2912,Z7254,Z2912,Z2912⟩,Z3832⟩⟩,⟨⟨⟨Z164,(R Z4498 u112 112),Z164,Z164⟩,⟨Z1267,Z5587,Z1267,Z1267⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6829 u94 94),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3165 127),(R Z7633 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4858,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,(R Z5784 u112 112),Z1395,Z1395⟩,⟨(R u49 Z2543 49),(R Z6991 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3352⟩,⟨⟨(R u15 Z729 15),(R Z5179 u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1628 u24 24),(R Z6162 u74 74),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2744 113),(R Z7142 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3632⟩,⟨⟨Z973,(R Z5304 u84 84),Z973,Z973⟩,⟨Z1887,Z6598,Z1887,Z1887⟩,⟨Z2968,Z7294,Z2968,Z2968⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1057 86),(R Z5460 u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z2006 104),Z6729,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3024 63),(R Z7350 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4672 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,Z5662,Z1298,Z1298⟩,⟨(R u46 (R u38 Z2356 38) 46),(R Z6888 u74 74),(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u63 Z3233 63),(R Z7691 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z5095 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1447,Z5915,Z1447,Z1447⟩,⟨(R u49 Z2597 49),(R Z7043 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3489⟩,⟨⟨(R u15 Z766 15),(R Z5223 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6258,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u63 Z2814 63),Z7190,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4214 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),Z5521,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,Z6752,Z2104,Z2104⟩,⟨Z3086,(R Z7412 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z305 15),(R Z4761 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1336 u94 94),Z5715,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6915,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7739,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,(R Z5120 u106 106),Z618,Z618⟩,⟨Z1499,(R Z6030 u74 74),Z1499,Z1499⟩,⟨Z2665,(R Z7081 u74 74),Z2665,Z2665⟩,Z3539⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5247 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,Z6414,Z1815,Z1815⟩,⟨(R Z2881 u24 24),Z7236,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4378,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5562 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u46 Z2154 46),Z6784,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u108 Z3117 108),(R Z7587 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4819 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,Z5750,Z1369,Z1369⟩,⟨(R u113 Z2529 113),(R Z6971 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z685,Z5145,Z685,Z685⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6098,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R (R Z7118 u74 74) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩,⟨⟨Z935,(R (R Z5270 u84 84) u106 106),Z935,Z935⟩,⟨(R u104 Z1857 104),(R Z6526 u94 94),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2930 49),Z7263,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4534,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1280,Z5598,Z1280,Z1280⟩,⟨(R u46 Z2302 46),(R Z6838 u94 94),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3182,(R Z7642 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z426 1),(R Z4888 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R Z5844 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2547 49),Z6999,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3372⟩,⟨⟨(R u15 Z741 15),(R Z5187 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1649 88),Z6182,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u38 Z2756 38),(R Z7150 u74 74),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3642⟩,⟨⟨Z980,(R Z5311 u84 84),Z980,Z980⟩,⟨(R Z1920 u102 102),Z6626,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2986,Z7305,Z2986,Z2986⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4162 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5490 u106 106) u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2029,(R Z6733 u74 74),Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z7356,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,Z4698,Z247,Z247⟩,⟨Z1302,(R (R Z5689 u106 106) u112 112),Z1302,Z1302⟩,⟨(R u46 Z2360 46),(R Z6893 u74 74),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u63 Z3247 63),(R Z7702 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5101,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1464,Z5966,Z1464,Z1464⟩,⟨Z2619,(R Z7050 u74 74),Z2619,Z2619⟩,Z3496⟩,⟨⟨(R u79 Z786 79),(R Z5229 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6290,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2834 127),Z7217,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4234 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1161 88),Z5529,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),Z6758,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3095 u44 44),(R Z7441 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4771 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1341,(R Z5733 u106 106),Z1341,Z1341⟩,⟨(R u46 Z2470 46),Z6922,(R u46 Z2470 46),(R u46 Z2470 46)⟩,⟨(R u63 Z3267 63),Z7756,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5126,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,Z6050,Z1506,Z1506⟩,⟨Z2671,(R Z7098 u74 74),Z2671,Z2671⟩,Z3553⟩,⟨⟨(R Z885 u22 22),(R (R Z5254 u84 84) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1828,Z6442,Z1828,Z1828⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7240 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4422,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,(R Z5570 u106 106),Z1248,Z1248⟩,⟨(R Z2212 u44 44),Z6816,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z7595,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4836,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1376,(R Z5769 u106 106),Z1376,Z1376⟩,⟨(R u113 Z2533 113),Z6979,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3318⟩,⟨⟨(R u46 Z691 46),(R Z5153 u112 112),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6118 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z7126 u74 74) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3613⟩,⟨⟨Z961,(R (R Z5288 u84 84) u112 112),Z961,Z961⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6540,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u113 Z2946 113),Z7270,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4546,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1286,Z5606,Z1286,Z1286⟩,⟨Z2341,Z6846,Z2341,Z2341⟩,⟨Z3195,Z7649,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),(R Z5060 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1409,(R (R Z5849 u106 106) u112 112),Z1409,Z1409⟩,⟨(R u49 Z2551 49),Z7013,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3394⟩,⟨⟨(R u79 Z747 79),Z5191,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6198,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2775 u22 22),(R Z7170 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3651⟩,⟨⟨Z990,(R Z5424 u106 106),Z990,Z990⟩,⟨(R u38 Z1931 38),Z6702,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2998,Z7324,Z2998,Z2998⟩,(R Z3982 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23812 ok23812)

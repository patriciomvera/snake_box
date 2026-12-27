import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s33853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457359) (lf 1098997065730392076) (lf 90117)) (node (lf 12953329809) (lf 1135043458626453624) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056095482002) (lf 8265069182209072152622) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 111057050353700) (lf 16846332147) (lf 16846332147))) (node (node (lf 92918464454789) (lf 3408255) (lf 120960775323684) (lf 92918464454789)) (node (lf 164933992267812) (lf 1134992876326060056) (lf 164933992267812) (lf 164933992267812)) (node (lf 104576584825608357357961242) (lf 8265069192104676802624) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283609) (lf 16375513183) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1812111379) (lf 864780749122306076) (lf 14765719644) (lf 1812111379)) (node (lf 12550758555) (lf 1135043453861691416) (lf 12550758555) (lf 12550758555)) (node (lf 1585337444088922144) (lf 860268901815189512) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105583) (lf 1062960569982378058) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 981884785264377910) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519692063694914) (lf 1134992876326748188) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121032807) (lf 118756651819020) (lf 8121032807) (lf 8121032807)) (node (lf 3440927) (lf 9127264264) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597575) (lf 3440987) (lf 120956211920916) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 7895963147455695224848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 134705007206611) (lf 7084387493895012302902) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 129757338239012) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624369291) (lf 878301992559493136) (lf 1062940778772758566) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1116988373152940056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555816989) (lf 9150593972437638709312) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 107764957872184) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190542357) (lf 819747502097350696) (lf 7453376426261984362564) (lf 46731190542357)) (node (lf 516151) (lf 783712104586002460) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 882810539452432392) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 127558315868264) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832345243) (lf 1116999922454822970) (lf 14832345243) (lf 14832345243)) (node (lf 15906463941) (lf 7084387486198430908456) (lf 15906463941) (lf 15906463941)) (node (lf 7315742795) (lf 12819005460) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 7453376393276635529224) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 1098997066267262996) (lf 4630683653)) (node (lf 57727112241189) (lf 9297978747454954586128) (lf 57727112241189) (lf 57727112241189)) (node (lf 9003002018649834291348) (lf 954863184077553718) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549845) (lf 1062940778773078054) (lf 16980549845) (lf 16980549845))) (node (node (lf 1140973579) (lf 1134996725959720976) (lf 11945836594) (lf 1140973579)) (node (lf 16376021140) (lf 954868679756480536) (lf 16376021140) (lf 16376021140)) (node (lf 123709890977949) (lf 1117005965339525198) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227619436) (lf 134153237332024) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3691192343) (lf 1116985077504344104) (lf 8117477228414757322822) (lf 3691192343)) (node (lf 680003) (lf 7600923335263932383260) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1044957718224109576) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 1099008064269221996) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 981897981551394894) (lf 778267) (lf 778267)) (node (lf 12322920488879339946054) (lf 8265069178910537269288) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584194667) (lf 1004418175557320724) (lf 7584194667) (lf 7584194667)) (node (lf 3440955) (lf 747674506507878412) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 13288128548) (lf 10134560903)) (node (lf 1400875) (lf 8265123208911926280208) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 9150449853951027707962) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 13288333382) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 117660831105048) (lf 14497120324) (lf 13892968591)) (node (lf 66524816023607) (lf 116555749425176) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 9298167937122211463254) (lf 16980353181) (lf 16980353181)) (node (lf 16980549853) (lf 1099000917779185732) (lf 16980549853) (lf 16980549853))) (node (node (lf 10330428900450345598984) (lf 981891932828155950) (lf 1044953874899468370) (lf 10330428900450345598984)) (node (lf 118211393151111) (lf 8265096193911231774748) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 14966423564) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 8117233999950018412552) (lf 3490065) (lf 3490065))) (node (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 102158438020456222141603906) (lf 1134999473396514856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1076488969238724782) (lf 122606955348004) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3342661) (lf 14496661516) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3195219) (lf 945837291111481364) (lf 155655)) (node (lf 303139) (lf 954842291477086224) (lf 303139) (lf 303139)) (node (lf 51132995624981) (lf 8265096203806836424750) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 122609640030244) (lf 16577880243) (lf 16577880243))) (node (node (lf 92368171745412) (lf 107212852977692) (lf 1062977062656868388) (lf 92368171745412)) (node (lf 61026049777679) (lf 954855485616750616) (lf 61026049777679) (lf 61026049777679)) (node (lf 138003407855819) (lf 7896161332227578953792) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284712) (lf 882803389875388466) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 954848888546943004) (lf 127558113624156) (lf 10134659219)) (node (lf 1581243) (lf 7084306414808068325404) (lf 1581243) (lf 1581243)) (node (lf 17248821465) (lf 74773166325768) (lf 17248821465) (lf 17248821465)) (node (lf 2056431) (lf 122610043732050) (lf 2056431) (lf 2056431))) (node (node (lf 51129237069845) (lf 1116999922186387510) (lf 51129237069845) (lf 51129237069845)) (node (lf 99740291233317385788735498) (lf 7822203205952626606120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642281) (lf 1044912086343999500) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 14496628744) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3244381) (lf 882786895388934164) (lf 1335443)) (node (lf 100616656707719) (lf 9150341744470226436112) (lf 100616656707719) (lf 100616656707719)) (node (lf 134705007239381) (lf 9150422830154240180278) (lf 134705007239381) (lf 134705007239381)) (node (lf 16712114419) (lf 14966636582) (lf 16712114419) (lf 16712114419))) (node (node (lf 1946263563) (lf 878307490117713936) (lf 108863060230186) (lf 1946263563)) (node (lf 11289920815357025861650) (lf 981884780365135896) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057749) (lf 9298276011418640646208) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 108858027065400) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981044251920580612) (lf 864783498371137576) (lf 8560181070686570725444) (lf 10182981044251920580612)) (node (lf 1564855) (lf 7600878299267658596380) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1004411577682149384) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 134154915668084) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813389) (lf 963877535526600768) (lf 10805813389) (lf 10805813389)) (node (lf 1941701) (lf 9150422822457658785832) (lf 1941701) (lf 1941701)) (node (lf 7181262891) (lf 1004400583371014164) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 8560199052099731406856) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 909818389160312868) (lf 13221568645)) (node (lf 31338833158153) (lf 7896071233846752313360) (lf 31338833158153) (lf 31338833158153)) (node (lf 12618104422856248573974) (lf 9298122883533751631926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 1004418177033715754) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 107213658325016) (lf 129754318340146) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 105560632983576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 9150566961834990714964) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025498824900700) (lf 909834883244310596) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12282159251) (lf 819750800632234030) (lf 8560235114981610897478) (lf 12282159251)) (node (lf 1728707) (lf 8265006121918684200988) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1099000913752653832) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 6124949611188743929864) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16040714443) (lf 954855487496159272) (lf 16040714443) (lf 16040714443)) (node (lf 16980484325) (lf 990873288258060308) (lf 16980484325) (lf 16980484325)) (node (lf 3350935) (lf 91268860657676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 14764703780) (lf 13355835527)) (node (lf 129205167055019) (lf 9298167898639304491024) (lf 129205167055019) (lf 129205167055019)) (node (lf 136903762043093) (lf 8265105217603160948794) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528440295481) (lf 1769663) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224988445433233416) (lf 10939662360) (lf 134153572876356) (lf 1224988445433233416)) (node (lf 35737953443865) (lf 117655261069336) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 9298167939321234718810) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 990900782491205702) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 107214061568046) (lf 1044956074325377116) (lf 6107144219)) (node (lf 1035945575395639430) (lf 8043744272225569259548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 76972189745164) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 882780298319003656) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 1008926176385433690) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222074355730) (lf 7822239238048180518958) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200723052) (lf 1826852) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260743) (lf 134149814779916) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 93468420816916) (lf 1106053)) (node (lf 1400995) (lf 1134986279256260624) (lf 1400995) (lf 1400995)) (node (lf 64327672045637) (lf 8265105211006091182126) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 120959097602084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 107212047581200) (lf 107763280150566) (lf 5033271307)) (node (lf 96218744414351) (lf 1116985074618007576) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 9150539929242110165056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410180968664) (lf 1004418177570586674) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 134155988795496) (lf 12013723795)) (node (lf 16980074653) (lf 8264898035527627112476) (lf 16980074653) (lf 16980074653)) (node (lf 942181) (lf 1004396184519131144) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 1044957723190165586) (lf 2023647) (lf 2023647))) (node (node (lf 10478164982626875818004) (lf 927843788759089210) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14698504331) (lf 6863008542915004121128) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899561) (lf 1098983321835044876) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162407) (lf 134149546344456) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3375457) (lf 972885281584218132) (lf 872488965)) (node (lf 6715398561535624495238) (lf 8264925050528321617936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134704738771093) (lf 8265006136212335362102) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028069) (lf 1004410480183771174) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887580933094851559428) (lf 963859940119330832) (lf 127554758180906) (lf 9887580933094851559428)) (node (lf 12550824083) (lf 1135007169977434136) (lf 12550824083) (lf 12550824083)) (node (lf 12839492374438441861204) (lf 9150539936938691559502) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9298289549712696230074) (lf 14497079352) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108525670547) (lf 954870334661230632) (lf 1044953873959944260) (lf 117108525670547)) (node (lf 1441187619047669792) (lf 819740901605031964) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990851) (lf 945830694914506760) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 1062970471157170268) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832345229) (lf 105564055928896) (lf 14832345229) (lf 14832345229)) (node (lf 1941645) (lf 8043645199630836695080) (lf 1941645) (lf 1941645)) (node (lf 15906726059) (lf 1004410478975811604) (lf 15906726059) (lf 15906726059)) (node (lf 3195187) (lf 1062968268442927112) (lf 3195187) (lf 3195187)))) (node (node (node (lf 882786900221427845) (lf 3482023) (lf 1044926379994693668) (lf 882786900221427845)) (node (lf 10920940896786378440712) (lf 9150512881256066826256) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804250415303) (lf 9298167919530025418806) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 1062972119015325738) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 102265520603160) (lf 14093533240) (lf 9731956875)) (node (lf 135801968418983) (lf 963883575726948376) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218709) (lf 9298167936022699835476) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599021) (lf 118760409915460) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429905047) (lf 878307492130979886) (lf 8560280150977884684358) (lf 14429905047)) (node (lf 14295801989) (lf 7822347314543632957468) (lf 14295801989) (lf 14295801989)) (node (lf 15638241477) (lf 105012755988492) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 7305541231908302716936) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 1008922871206674467) (lf 1564833) (lf 1564833)) (node (lf 1843407) (lf 963862686750916648) (lf 1843407) (lf 1843407)) (node (lf 7584210991) (lf 1044957719029415956) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 93467883945996) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 3391869) (lf 127550328602660) (lf 1122313)) (node (lf 1053944579064422562) (lf 837755296490422296) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 123159866687700) (lf 9150593969139103825978) (lf 123159866687700) (lf 123159866687700)) (node (lf 13872528070710259515448) (lf 14764728412) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956877) (lf 756694358065217564) (lf 127556637229126) (lf 9731956877)) (node (lf 11511308769138242404392) (lf 119854284357656) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827035) (lf 1135030259722092640) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 1062958370959122502) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 1135014320159031342) (lf 1099005866923688040) (lf 10537361555)) (node (lf 7047012361) (lf 8265123215508996046876) (lf 7047012361) (lf 7047012361)) (node (lf 16040911047) (lf 891789698409218060) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 1062924286098178056) (lf 3473689) (lf 3473689))) (node (node (lf 4362346521) (lf 1135026965952036954) (lf 4362346521) (lf 4362346521)) (node (lf 120410819158163) (lf 7600923345159537033262) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986913395) (lf 14965735460) (lf 7986913395) (lf 7986913395)) (node (lf 3162443) (lf 972885281047347212) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 108861583835156) (lf 1597573)) (node (lf 30239724216359) (lf 8264843985735028801552) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510599237843) (lf 9150593962542034059310) (lf 121510599237843) (lf 121510599237843)) (node (lf 112434676557187077582389332) (lf 127550328922148) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10403029131) (lf 878294295977984016) (lf 909818389160460326) (lf 10403029131)) (node (lf 855780147877691534) (lf 927837185984806936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 9150548936441364922432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 1044932977064927282) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 107212853608476) (lf 1098993765584617528) (lf 14161436819)) (node (lf 2072733) (lf 7084333436405832597532) (lf 2072733) (lf 2072733)) (node (lf 1892581) (lf 1004400582565707784) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 1099000918718709842) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 981891933633462330) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663173) (lf 8264961092519480180776) (lf 1663173) (lf 1663173)) (node (lf 1117020816129425576) (lf 122605478903828) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326247) (lf 7748515291257270468616) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 972886381095862292) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7822239221555506102288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117540287063797563540) (lf 8265069186607118663734) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114405) (lf 118758396649510) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537279629) (lf 1008913528579162128) (lf 8707746001783609655338) (lf 10537279629)) (node (lf 1466517) (lf 102262098051096) (lf 1466517) (lf 1466517)) (node (lf 12839492374438441811996) (lf 9298140911126400680014) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889558125) (lf 127558314950712) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14295474325) (lf 1008898686447255592) (lf 9003002007648207601732) (lf 14295474325)) (node (lf 1597507) (lf 7822257242551085383708) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 122610043125768) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 1062977062656868447) (lf 17249018049) (lf 17249018049))) (node (node (lf 270351) (lf 954876381639639118) (lf 270351) (lf 270351)) (node (lf 1062970471896088716) (lf 9298023796645367906344) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846250155) (lf 909808494965243924) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 666609713080860684) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 882798990016725028) (lf 4764803079)) (node (lf 127554691580040) (lf 9150539902853831098384) (lf 127554691580040) (lf 127554691580040)) (node (lf 118211661586583) (lf 7600923351756606799930) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 13154902084) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 113262784528408) (lf 15838576696) (lf 11745222795)) (node (lf 1107989974220062870) (lf 1117005965339246616) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139103322218653) (lf 8265123247394833252438) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050869) (lf 1044942872669577284) (lf 17249050869) (lf 17249050869))) (node (node (lf 31338296188949) (lf 954870335063883822) (lf 1098997069891141706) (lf 31338296188949)) (node (lf 5839118407) (lf 927827292662120476) (lf 5839118407) (lf 5839118407)) (node (lf 1099008067021611204) (lf 765688908842614796) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326221) (lf 81372987424776) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 1117009268907638868) (lf 1564827) (lf 1564827)) (node (lf 15034073232) (lf 1008898683024703528) (lf 15034073232) (lf 15034073232)) (node (lf 16040943791) (lf 1099000914557960212) (lf 16040943791) (lf 16040943791)) (node (lf 3178821) (lf 107761535320076) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2751602697) (lf 3506557) (lf 1098986069003108388) (lf 2751602697)) (node (lf 2885984269) (lf 981870486713761816) (lf 2885984269) (lf 2885984269)) (node (lf 136354476007636) (lf 9298276008120105762874) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905775554793) (lf 15839256684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805715085) (lf 819744752848519196) (lf 129755928952906) (lf 10805715085)) (node (lf 11585104751532957843482) (lf 1117015860944044056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585337444088922204) (lf 127558314950719) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 909407) (lf 122610043666506) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 9003074085033454960744) (lf 12550627475)) (node (lf 180326886834184) (lf 1008892085954936860) (lf 180326886834184) (lf 180326886834184)) (node (lf 15503777959) (lf 945860934504169484) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 8560036922513145774088) (lf 3473693) (lf 3473693))) (node (node (lf 6510092321) (lf 1117015865977405536) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056162730178) (lf 864786793483468846) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896979) (lf 108864469516324) (lf 7986896979) (lf 7986896979)) (node (lf 3293515) (lf 8117513225325939146764) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 9003001976861882023948) (lf 155653)) (node (lf 15100813457) (lf 702640708586242064) (lf 15100813457) (lf 15100813457)) (node (lf 1744981) (lf 9150512897748741242926) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 122609103093796) (lf 16443662547) (lf 16443662547))) (node (node (lf 756683911430455428) (lf 3441023) (lf 127557845188644) (lf 756683911430455428)) (node (lf 164933992267788) (lf 819747494782369816) (lf 164933992267788) (lf 164933992267788)) (node (lf 104576584825608357357895706) (lf 927847083871420480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238745) (lf 16376389748) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3422724115) (lf 878307490923020316) (lf 15571026024) (lf 3422724115)) (node (lf 16845856939) (lf 6420223628153316507676) (lf 16845856939) (lf 16845856939)) (node (lf 15101305049) (lf 666607518017028104) (lf 15101305049) (lf 15101305049)) (node (lf 2105567) (lf 1062972121162809418) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 981891933365026870) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175256455500754599946) (lf 9298275991627431346204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584161893) (lf 122610043158540) (lf 7584161893) (lf 7584161893)) (node (lf 3473695) (lf 107761266884616) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204363) (lf 3490139) (lf 127553281785876) (lf 1204363)) (node (lf 100617059377319) (lf 8043537100045640073232) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704470319301) (lf 7822257256844736544822) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250566740) (lf 134153237332004) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624500363) (lf 837759150552727568) (lf 1044953871946678310) (lf 13624500363)) (node (lf 1466419) (lf 864791188308672536) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 9298167925027583557696) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 107758515421240) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182728842672787832836) (lf 878301994170105896) (lf 7748524331441874059332) (lf 10182728842672787832836)) (node (lf 516143) (lf 9297942725255005323292) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 882780300131205128) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 129756868477023) (lf 8658067521) (lf 8658067521))) (node (node (lf 88521223348365) (lf 1135014320964337722) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713357) (lf 7822257249148155150376) (lf 13624713357) (lf 13624713357)) (node (lf 7315742763) (lf 9932890132) (lf 7315742763) (lf 7315742763)) (node (lf 3522861) (lf 7748524298456525225992) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 8560280123490093989908) (lf 4630814725)) (node (lf 31338833174537) (lf 837748703044780048) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761367) (lf 9150539923744552026166) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 1099000915765919782) (lf 16443547861) (lf 16443547861))) (node (node (lf 1140973575) (lf 1135014318145765392) (lf 107764085456946) (lf 1140973575)) (node (lf 1499191) (lf 963875879145439256) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1135020364117442638) (lf 14832853205) (lf 14832853205)) (node (lf 14020102025499227619420) (lf 134155384815672) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838675991) (lf 1116999921246863400) (lf 8560199086184591867974) (lf 5838675991)) (node (lf 1614019) (lf 7822284264148849655836) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1062924286098661384) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 1099008066416705644) (lf 3195139) (lf 3195139))) (node (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 12322920488879339945998) (lf 927833889731887144) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389533805) (lf 118760074805268) (lf 8389533805) (lf 8389533805)) (node (lf 3473723) (lf 9395535884) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 13556596772) (lf 11208302727)) (node (lf 3959808043) (lf 981863891120898064) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061472918) (lf 8265069188806141919290) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9150697582724241866934) (lf 14966898758) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 119859854393368) (lf 120959433146436) (lf 1187857)) (node (lf 31339772715033) (lf 1117009263874179096) (lf 31339772715033) (lf 31339772715033)) (node (lf 9298167940976811344028) (lf 1117010363386036310) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980484317) (lf 909835982755938374) (lf 16980484317) (lf 16980484317))) (node (node (lf 1269787) (lf 1008901984982138926) (lf 1098997070428012626) (lf 1269787)) (node (lf 1035945575865442498) (lf 954848890426392604) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274535) (lf 860285394758287372) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 747672307484622856) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627507527822) (lf 117660831318102) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102157552558725185994768402) (lf 9298275998224501112872) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242088) (lf 516132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162439) (lf 120955675049996) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 990873288056274964) (lf 155659)) (node (lf 319523) (lf 1008885487810838544) (lf 319523) (lf 319523)) (node (lf 64327135158341) (lf 954858786031042606) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 14497079332) (lf 16846315731) (lf 16846315731))) (node (node (lf 92368641532038) (lf 107214597963811) (lf 1099008059235991588) (lf 92368641532038)) (node (lf 11142328850567594852390) (lf 981877083783626776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410684874907) (lf 8043735284817523802176) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284696) (lf 1004410480989077554) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094675) (lf 954848888547205148) (lf 129757136912476) (lf 10403094675)) (node (lf 16980123835) (lf 7600815248872875294748) (lf 16980123835) (lf 16980123835)) (node (lf 15101272225) (lf 122604673597448) (lf 15101272225) (lf 15101272225)) (node (lf 2056415) (lf 990907379560972370) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 1135014320695902262) (lf 51129237020685) (lf 51129237020685)) (node (lf 14698537163) (lf 8264925063722461151272) (lf 14698537163) (lf 14698537163)) (node (lf 7584161833) (lf 1044957718492545036) (lf 7584161833) (lf 7584161833)) (node (lf 3260709) (lf 120955406614536) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3277149) (lf 945837291111645204) (lf 1597587)) (node (lf 127005875314855) (lf 9297915697060171284496) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510599237781) (lf 9297996782744185028662) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576213) (lf 1004400584578973734) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140957189) (lf 927831143100301328) (lf 115460130095146) (lf 1140957189)) (node (lf 12550856883) (lf 1008906378532012056) (lf 12550856883) (lf 12550856883)) (node (lf 53332555767837) (lf 8043735292514105196622) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 122608834625592) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 878307491728326696) (lf 8117477227315245695044) (lf 10182981046450943836164)) (node (lf 1564847) (lf 7822239228152575868956) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 909801897895477256) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 134155385634932) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832378013) (lf 981891934036115520) (lf 14832378013) (lf 14832378013)) (node (lf 1613965) (lf 7600923341861002149928) (lf 1613965) (lf 1613965)) (node (lf 16040960235) (lf 105013293023252) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 8117513223126915891208) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 945847186716147748) (lf 10000375941)) (node (lf 57728185999397) (lf 8265006115321614434320) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311441748167) (lf 8265123229802647207990) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 990896932791222314) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239495) (lf 95668450738200) (lf 13153894456) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 1116998268757737496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 9298140914424935563348) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 1004413780731969604) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642899) (lf 878301994572759086) (lf 1044953874094161990) (lf 14429642899)) (node (lf 1613893) (lf 864776897878818844) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 860268902083624972) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 76974940848136) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 963886879429279828) (lf 1319067) (lf 1319067)) (node (lf 16040714439) (lf 9150539916047970631720) (lf 16040714439) (lf 16040714439)) (node (lf 138554371817700) (lf 1004423673115541524) (lf 138554371817700) (lf 138554371817700)) (node (lf 3375425) (lf 747674507715854348) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 15570108452) (lf 11208417415)) (node (lf 129204361715851) (lf 756690501989793816) (lf 129204361715851) (lf 129204361715851)) (node (lf 136904298930391) (lf 8265123232001670463546) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926621122617) (lf 1769567) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1224996691971784716) (lf 13087146008) (lf 115462009143366) (lf 1224996691971784716)) (node (lf 66524816023593) (lf 1117010363385823256) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 1135026961187209306) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 990900776048754758) (lf 1056879) (lf 1056879))) (node (node (lf 3959644171) (lf 1116988376039227438) (lf 1062970472834891868) (lf 3959644171)) (node (lf 8486466157489704943750) (lf 8265105201110486532124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 122604942196748) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 118756382900232) (lf 3326229) (lf 3326229))) (node (node (lf 4362346525) (lf 119859854573658) (lf 4362346525) (lf 4362346525)) (node (lf 120410953392339) (lf 9150404811357684154414) (lf 120410953392339) (lf 120410953392339)) (node (lf 1657395039200723048) (lf 105015306240036) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3375433) (lf 8707664920497642422284) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 9002776801278559600660) (lf 1138821)) (node (lf 1466531) (lf 6198808649475800924176) (lf 1466531) (lf 1466531)) (node (lf 51132995510293) (lf 9150548926545760272430) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 120952655151140) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 734172510832263184) (lf 120957419880486) (lf 2885804043)) (node (lf 131403384971431) (lf 1134999473395925016) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 9298113881832055013440) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 118760075051058) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 981870486713819164) (lf 134156257230956) (lf 14161207443)) (node (lf 1581213) (lf 756690506821730332) (lf 1581213) (lf 1581213)) (node (lf 942183) (lf 12818907144) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 1062964968028889170) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875817996) (lf 927848738104918074) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15772246155) (lf 7084369471799921393704) (lf 15772246155) (lf 15772246155)) (node (lf 136355080093924) (lf 1099000914021089292) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211559) (lf 7305712368694143107080) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 8117450179329202356244) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 783705507516235792) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134705007206597) (lf 864791191529979958) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 1004411579695415334) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731940491) (lf 963877532305375248) (lf 129753781469226) (lf 9731940491)) (node (lf 16308986035) (lf 864793387331960856) (lf 16308986035) (lf 16308986035)) (node (lf 12839366271999406669852) (lf 9298113889528636407886) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 14967046200) (lf 2072701) (lf 2072701))) (node (node (lf 14295408787) (lf 963862690173468712) (lf 1062968272469459012) (lf 14295408787)) (node (lf 11806492703664705568800) (lf 9150404801462079504412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 1004418174752014344) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 1062970465587028060) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117288054694580748428) (lf 107215269527616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14832672909) (lf 8265006128515753967656) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 891817739512496148) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 8560280116893024223240) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3506545) (lf 1062940778772611108) (lf 1105927)) (node (lf 128104447402121) (lf 8043735258429244735504) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311441649815) (lf 1116992771199991862) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 1098983323848310826) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 107214866432024) (lf 1769528) (lf 9731956871)) (node (lf 855784546461073558) (lf 981897974504865816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709890928797) (lf 1117009263874408532) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599005) (lf 122610043617348) (lf 16980599005) (lf 16980599005))) (node (node (lf 963870385950048390) (lf 927837191689322542) (lf 9003002008747719229510) (lf 963870385950048390)) (node (lf 15369543813) (lf 7896134290838605381660) (lf 15369543813) (lf 15369543813)) (node (lf 16443613413) (lf 76972189581324) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 8707493781512778776584) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 1008922871206674499) (lf 1826977) (lf 1826977)) (node (lf 1695889) (lf 8265123222106065813544) (lf 1695889) (lf 1695889)) (node (lf 7449960495) (lf 1062930883168428052) (lf 7449960495) (lf 7449960495)) (node (lf 3506497) (lf 7231889365801174908940) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1677795335) (lf 3416479) (lf 129749620293668) (lf 1677795335)) (node (lf 1053937981793255562) (lf 864776894657298456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1117015867454570708) (lf 9298167921729048674362) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 13872496543863466164280) (lf 14967079004) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956873) (lf 878294296783290396) (lf 129755660517446) (lf 9731956873)) (node (lf 11511308765289750265880) (lf 1117012562409111576) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827031) (lf 9298276029010826690656) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 1099000917913403462) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 878304194132918326) (lf 1099008065946943596) (lf 10537361547)) (node (lf 7046995977) (lf 981870488190664732) (lf 7046995977) (lf 7046995977)) (node (lf 16040911015) (lf 909832137485139980) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 1098953083654012936) (lf 3490073) (lf 3490073))) (node (node (lf 6509830169) (lf 123152819290147) (lf 6509830169) (lf 6509830169)) (node (lf 133605361377491) (lf 7822284274044454305838) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255348851) (lf 107764957872164) (lf 8255348851) (lf 8255348851)) (node (lf 3195211) (lf 8707745985290935238668) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 111060607123476) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 702640714223419408) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 119311307530437) (lf 9298167915131978907694) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724936103172250681444) (lf 127558314950692) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476770955) (lf 783715955024183312) (lf 945847186716295206) (lf 11476770955)) (node (lf 1071961176664260774) (lf 954858784151683096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 8265123235300205346880) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1044957721042681906) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 1116999920441557020) (lf 127557845188664) (lf 7748434236364146507923)) (node (lf 138551351525532) (lf 7600842270470639566876) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925349) (lf 105012487716872) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 120960775348316) (lf 2105473) (lf 2105473))) (node (node (lf 10537361557) (lf 1008908582051905594) (lf 10537361557) (lf 10537361557)) (node (lf 1810635) (lf 819747498674798632) (lf 1810635) (lf 1810635)) (node (lf 136355080093864) (lf 747678908379611156) (lf 136355080093864) (lf 136355080093864)) (node (lf 3424553) (lf 972885280778911752) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8117459186528457113620) (lf 2483134469)) (node (lf 1384489) (lf 8043600150440423374864) (lf 1384489) (lf 1384489)) (node (lf 9003002018649834406036) (lf 9150512902146787754038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114389) (lf 122610043371558) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537246853) (lf 89619862257680) (lf 9002893906963499352106) (lf 10537246853)) (node (lf 2007219) (lf 1116994970222805016) (lf 2007219) (lf 2007219)) (node (lf 123709890978005) (lf 1008919573745631310) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889558109) (lf 129755190755384) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14295408773) (lf 1008913530189774888) (lf 8707908145663846449220) (lf 14295408773)) (node (lf 565315) (lf 8264979100320919928860) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 990896930509520904) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 1062977070374420584) (lf 17248821441) (lf 17248821441))) (node (node (lf 778273) (lf 954876383787122766) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 7822347321140702724136) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 1004413777510744084) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 81373255860236) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 11945787428) (lf 2617368583)) (node (lf 127554691580040) (lf 9298113855443775946768) (lf 127554691580040) (lf 127554691580040)) (node (lf 135804116066455) (lf 7822284280641524072506) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 13154115652) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 116559171977240) (lf 16375513144) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1135020364117164056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353237) (lf 9298140915524447191126) (lf 16980353237) (lf 16980353237)) (node (lf 17249050861) (lf 1044957722250641476) (lf 17249050861) (lf 17249050861))) (node (node (lf 31337759285257) (lf 963865988708352046) (lf 9003002010946742485066) (lf 31337759285257)) (node (lf 6912860231) (lf 9298086840443081441308) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 1004396184787566604) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 666607515399782408) (lf 3375377) (lf 3375377))) (node (node (lf 1826971) (lf 1135023667417153620) (lf 1826971) (lf 1826971)) (node (lf 1728595) (lf 9150593959243499175976) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 91265840758820) (lf 16040911055) (lf 16040911055)) (node (lf 3227973) (lf 108861046964236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2751668233) (lf 3539325) (lf 118761349333028) (lf 2751668233)) (node (lf 7315218469) (lf 1008892084880637976) (lf 7315218469) (lf 7315218469)) (node (lf 1794139) (lf 7822347334334842257472) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 15838576735) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10805715081) (lf 878301993364799516) (lf 120960372670546) (lf 10805715081)) (node (lf 12550824107) (lf 1135030259721961496) (lf 12550824107) (lf 12550824107)) (node (lf 1585320401457348640) (lf 860264503768612872) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 115457138689183988937637950) (lf 990902975072010314) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 954863187500105782) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 9150593952646429409308) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 945832893937762316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 8707610875103090622472) (lf 3490077) (lf 3490077))) (node (node (lf 10805813393) (lf 1135030264486920288) (lf 10805813393) (lf 10805813393)) (node (lf 8043744303020015894674) (lf 9150449847353957941294) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332403) (lf 108858027065380) (lf 8255332403) (lf 8255332403)) (node (lf 3342667) (lf 9002956940865608237068) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3539279) (lf 8707908114877520871436) (lf 286725)) (node (lf 15101075617) (lf 819734300642705424) (lf 15101075617) (lf 15101075617)) (node (lf 51132995625029) (lf 9298086850338686091310) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 115461539381284) (lf 16443662515) (lf 16443662515))) (node (node (lf 79174032212100) (lf 3506559) (lf 134154915053604) (lf 79174032212100)) (node (lf 164933992218636) (lf 837761893560287256) (lf 164933992218636) (lf 164933992218636)) (node (lf 121510733439179) (lf 9150512907644345892928) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185305) (lf 105015306289202) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570207763) (lf 927831143905607708) (lf 15839461484) (lf 5570207763)) (node (lf 138001260109995) (lf 6715371533333206204444) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890961569) (lf 1004384089891045384) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105535) (lf 1099000918181838922) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 1008913531129298998) (lf 1286173) (lf 1286173)) (node (lf 12175328513094792527882) (lf 7084333443002902364200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121032805) (lf 990896930777956364) (lf 8121032805) (lf 8121032805)) (node (lf 3490079) (lf 108860778528776) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3539291) (lf 129752305074196) (lf 1335435)) (node (lf 96218610196615) (lf 8264898028930557345808) (lf 96218610196615) (lf 96218610196615)) (node (lf 117112149942421) (lf 8264979114614571089974) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 134155384815652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7453250302387237781643) (lf 878304191582781456) (lf 11408965674) (lf 7453250302387237781643)) (node (lf 11289668611578869858322) (lf 927841584031383576) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398294557) (lf 1116998268758130752) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 122608700391480) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 837761900606865448) (lf 972886384317087812) (lf 83418980732527781374738436)) (node (lf 1581247) (lf 6863008536317934354460) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1004410478170505224) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 129757339123820) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813397) (lf 927848738507571264) (lf 10805813397) (lf 10805813397)) (node (lf 15906463885) (lf 8264979106917989695528) (lf 15906463885) (lf 15906463885)) (node (lf 7449960523) (lf 14966489108) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 972886380290555912) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 11140382756) (lf 9463472261)) (node (lf 57728185999399) (lf 7600923328666862616592) (lf 57728185999399) (lf 57728185999399)) (node (lf 12617996332616565440534) (lf 9298113876334496874550) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513108) (lf 12819185706) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3154255887) (lf 107212852920344) (lf 115460666966066) (lf 3154255887)) (node (lf 31339772796967) (lf 981890277923356696) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766869) (lf 963886876006727764) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020102025499227553884) (lf 891820484734795844) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838659603) (lf 1134999476013858856) (lf 972892981521170502) (lf 5838659603)) (node (lf 1630403) (lf 7896071240443822080028) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1062972116733624328) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 5460866824533992112136) (lf 3219847) (lf 3219847))) (node (node (lf 516111) (lf 113262784806990) (lf 516111) (lf 516111)) (node (lf 12322920488879339913230) (lf 9150512894450206359592) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389501029) (lf 118757188689940) (lf 8389501029) (lf 8389501029)) (node (lf 3506491) (lf 801717702841630732) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 14093533220) (lf 13355786375)) (node (lf 32438747488267) (lf 9298140877041540218896) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798001593970114710) (lf 8265096210403906191418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 13556768842) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 123156241842200) (lf 127556503011396) (lf 10035172900632860393480)) (node (lf 66524279136297) (lf 1135023662652096536) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 1008926170815397978) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 1004418178912763974) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946378251) (lf 1008913530592428078) (lf 8560280157574954451026) (lf 1946378251)) (node (lf 963883583311200390) (lf 9150539909450900865052) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927719) (lf 801717705861644300) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 9127100424) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 1117010368419266646) (lf 1318945) (lf 1318945)) (node (lf 102158438002440724053245970) (lf 7084369475098456277038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242088) (lf 1564708) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211591) (lf 127552744914956) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 1098959680723779604) (lf 286739)) (node (lf 417827) (lf 79172353589264) (lf 417827) (lf 417827)) (node (lf 46734814781461) (lf 9150539919346505515054) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 14496292900) (lf 16846315699) (lf 16846315699))) (node (node (lf 92368641532036) (lf 107215269134371) (lf 93469628776486) (lf 92368641532036)) (node (lf 11142328850567594852366) (lf 1008898681950502936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407855771) (lf 8265096213702441074752) (lf 138003407855771) (lf 138003407855771)) (node (lf 1121531563521933528) (lf 1004411580500721714) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013707411) (lf 954870333855924252) (lf 134155183489116) (lf 12013707411)) (node (lf 1532061) (lf 7822176177757792567324) (lf 1532061) (lf 1532061)) (node (lf 9445746397716005191840) (lf 747672311309844488) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056383) (lf 990907373118521426) (lf 2056383) (lf 2056383))) (node (node (lf 10477894764999764770828) (lf 864793393975787578) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15772278987) (lf 783718701655769128) (lf 15772278987) (lf 15772278987)) (node (lf 8121032745) (lf 1062926485121916940) (lf 8121032745) (lf 8121032745)) (node (lf 3309861) (lf 127552476479496) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3342685) (lf 1098959680723943444) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 134704738771141) (lf 7600923349557583544374) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549875) (lf 122606687027238) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946296333) (lf 927848735286345744) (lf 14496907306) (lf 1946296333)) (node (lf 12282388627) (lf 100063074762776) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057693) (lf 8265096221399022469198) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 122609103093816) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187332) (lf 927833893154439208) (lf 972892981386952772) (lf 10182981046451145187332)) (node (lf 1581121) (lf 8043600157037493141532) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1004413776705437704) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 1044956066809110620) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537312397) (lf 1008911880586788928) (lf 10537312397) (lf 10537312397)) (node (lf 1941725) (lf 7822284270745919422504) (lf 1941725) (lf 1941725)) (node (lf 16846266603) (lf 122605479067668) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 8560235080896750436360) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 118758396182564) (lf 13221601413)) (node (lf 57727112224777) (lf 864770300809052176) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804250415315) (lf 1008906379606097974) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798647) (lf 990885382885965866) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301723143) (lf 107214061027352) (lf 13288128568) (lf 5301723143)) (node (lf 93696104730988573316399126) (lf 1135012667535654936) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053766813) (lf 1008922872280514644) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 945863680263340100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 837765199141748782) (lf 1062968272603676742) (lf 12282159239)) (node (lf 11953940565910645915652) (lf 9150449837458353291292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 666609717040283660) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 630578718380752904) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 963886881576763476) (lf 1319063) (lf 1319063)) (node (lf 13893165199) (lf 9298113868637915480104) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 1044940126843371540) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 8707610877302113878028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 15838576676) (lf 13355901063)) (node (lf 129205167022219) (lf 783712100156669976) (lf 129205167022219) (lf 129205167022219)) (node (lf 136904298930389) (lf 981886980865081402) (lf 136904298930389) (lf 136904298930389)) (node (lf 66528306077753) (lf 1827032) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971784712) (lf 136352529055768) (lf 14497136710) (lf 1224996691971784712)) (node (lf 66524816023577) (lf 1135024762163740696) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 9298276025712291807322) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 1044943972181205062) (lf 1056863) (lf 1056863))) (node (node (lf 6107127819) (lf 1116999921649516590) (lf 1098999269853921372) (lf 6107127819)) (node (lf 7047012421) (lf 963856089681149980) (lf 7047012421) (lf 7047012421)) (node (lf 15638257863) (lf 882782499154460684) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 990866690986508296) (lf 3375385) (lf 3375385))) (node (node (lf 6509830173) (lf 1117012562409111587) (lf 6509830173) (lf 6509830173)) (node (lf 133605092925651) (lf 7822257252446690033710) (lf 133605092925651) (lf 133605092925651)) (node (lf 1657395039200706664) (lf 122607492284452) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3424585) (lf 1044912086343680012) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 9932570644) (lf 1204357)) (node (lf 10773348921001831055364) (lf 7084252365015470014480) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672045589) (lf 8265123225404600696878) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 122610311200804) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 878287698908119056) (lf 127554489745446) (lf 5033517067)) (node (lf 131403384971407) (lf 819750793317302296) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 8265105220901695832128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615731) (lf 122610043469874) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 945863679390810168) (lf 12013756563)) (node (lf 2072769) (lf 9150341751067296202780) (lf 2072769) (lf 2072769)) (node (lf 942187) (lf 9127583752) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 1062972121699680338) (lf 1958111) (lf 1958111))) (node (node (lf 10478164980977407000588) (lf 954870335869190202) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 129207314800843) (lf 7822239234749645635624) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425576) (lf 105013292859412) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260711) (lf 1044909887320424456) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 8560172037099036901396) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 9150368766067990708240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134704470204565) (lf 9150449851752004452406) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 945847187588923430) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321394720901) (lf 981874338628845584) (lf 134151828045866) (lf 86321394720901)) (node (lf 16308920467) (lf 954865381221548056) (lf 16308920467) (lf 16308920467)) (node (lf 12839492374438441861148) (lf 8265105228598277226574) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732084829) (lf 120952655151160) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537312389) (lf 963877533915988008) (lf 1098997069488488516) (lf 10537312389)) (node (lf 1441222253865320480) (lf 9297978754052024352796) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8929278100447367282850) (lf 118760074706952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 1098999263142838335) (lf 17249050817) (lf 17249050817))) (node (node (lf 270363) (lf 1116999922857476160) (lf 270363) (lf 270363)) (node (lf 15906414733) (lf 864783494948585512) (lf 15906414733) (lf 15906414733)) (node (lf 16040943787) (lf 891794096455729172) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 9003001974662858768392) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1098969576328445988) (lf 1006706695)) (node (lf 11342758024) (lf 8265096187314162008080) (lf 11342758024) (lf 11342758024)) (node (lf 135804250415255) (lf 1135007169977909302) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 1564728) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 105564055535640) (lf 14764703800) (lf 11745239183)) (node (lf 1107989974220161190) (lf 1008919572671741976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 1135023662652325972) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 990899676335603775) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13745439023113) (lf 927848737299611694) (lf 9003074066341757288518) (lf 13745439023113)) (node (lf 1026937276495052932) (lf 8043708243428550230044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 122604942032908) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 9002641686692668473352) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 1008922877850550356) (lf 1269911) (lf 1269911)) (node (lf 15101190289) (lf 981877085260431400) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 1062972117538930708) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 97865930522636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 118760409694244) (lf 22541666230281)) (node (lf 1053944578863022218) (lf 927827290380009496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136354006221012) (lf 1116994970223247418) (lf 136354006221012) (lf 136354006221012)) (node (lf 13872528070710259417144) (lf 15570108479) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 88520417976457) (lf 783715955829489692) (lf 134153707094086) (lf 88520417976457)) (node (lf 1531963) (lf 1135026961187029016) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1135043453861691504) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 945866978798223434) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 878307492667850806) (lf 9003056064037875679324) (lf 12550643867)) (node (lf 180326886850628) (lf 9150566931048665137180) (lf 180326886850628) (lf 180326886850628)) (node (lf 16577781959) (lf 909804096918732812) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 91268592222216) (lf 3375389) (lf 3375389))) (node (node (lf 4362346513) (lf 123152819290179) (lf 4362346513) (lf 4362346513)) (node (lf 120410953375891) (lf 7896071250339426730030) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 107758515421220) (lf 7852679251) (lf 7852679251)) (node (lf 3244363) (lf 8117459182130410602508) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 115458653700116) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 7084306408210998558736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134704738771155) (lf 1116988373153480750) (lf 134704738771155) (lf 134704738771155)) (node (lf 13724936103172250681428) (lf 129755190755364) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11476787339) (lf 878297594512916496) (lf 990883183661088806) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1008901980485435416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555817045) (lf 981890279399964736) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 1062972119552196658) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1044956066809086008) (lf 1220629)) (node (lf 532543) (lf 7822203199355556839452) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 74773166489608) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 122610312216668) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 1008913531397734458) (lf 121506572230805) (lf 121506572230805)) (node (lf 1941707) (lf 9150404808059149271080) (lf 1941707) (lf 1941707)) (node (lf 136355080077480) (lf 1004393986301149204) (lf 136355080077480) (lf 136355080077480)) (node (lf 3375405) (lf 8117450172732132589576) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 972892978165727252) (lf 4630618117)) (node (lf 31338833174565) (lf 8264961079325340647440) (lf 31338833174565) (lf 31338833174565)) (node (lf 9002984002601856041108) (lf 9298086854736732602422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 990883183862710310) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 702640716170477700) (lf 107212048302096) (lf 9002956957358282653738) (lf 702640716170477700)) (node (lf 16443138197) (lf 1135009369000722456) (lf 16443138197) (lf 16443138197)) (node (lf 15101305051) (lf 9150593980134220103758) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 129749620613176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 954848892909928580) (lf 92369916395560) (lf 9003056050843736145988) (lf 954848892909928580)) (node (lf 581699) (lf 837755300114546716) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 990866691188293640) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344150720) (lf 1099005860212703295) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 61028197556295) (lf 7896134297435675148328) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 945860935041040404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 7748299120674179547148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 458788) (lf 4765048839)) (node (lf 127554691580040) (lf 8265105194513416765456) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061571270) (lf 8265006138411358617658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 14966882372) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 116561319460888) (lf 108864805060676) (lf 11745222791)) (node (lf 35737953558569) (lf 981901273039798296) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832803997) (lf 1008923971792142422) (lf 14832803997) (lf 14832803997)) (node (lf 17249050845) (lf 1062957271447494724) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330320810210796666888) (lf 963877534318641198) (lf 9003056054142271029322) (lf 10330320810210796666888)) (node (lf 98531217821735768159698950) (lf 7896161312436369653788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 12818939916) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 7231790284410349322248) (lf 3440913) (lf 3440913))) (node (node (lf 1237135) (lf 981902377450422358) (lf 1237135) (lf 1237135)) (node (lf 50033618231379) (lf 9298167911833444024360) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 122606686879780) (lf 16040911023) (lf 16040911023)) (node (lf 3260741) (lf 111060070252556) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 990907372917112868) (lf 79790579942186610048679940)) (node (lf 7315218445) (lf 85769423388696) (lf 7315218445) (lf 7315218445)) (node (lf 51133398278219) (lf 7896134310629814681664) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456473) (lf 15839518828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 129756465823826) (lf 720655664502898824)) (node (lf 12550824091) (lf 136347495825432) (lf 12550824091) (lf 12550824091)) (node (lf 12987084341976450695200) (lf 630578720997998600) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 1044946171204460618) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 954870335600754742) (lf 12550627467) (lf 12550627467)) (node (lf 58829979639883) (lf 9298167905236374257692) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 1004418175020449804) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 93467615510536) (lf 3522845) (lf 3522845))) (node (node (lf 12953329821) (lf 136352529055856) (lf 12953329821) (lf 12953329821)) (node (lf 8929188018558074372242) (lf 9298023799943902789678) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 122608834625572) (lf 7718199347) (lf 7718199347)) (node (lf 3359055) (lf 990910674673303564) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 548869) (lf 3162451) (lf 9932406804) (lf 548869)) (node (lf 1008911880453062800) (lf 864770297587499024) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 64327672045651) (lf 7896161322331974303790) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 115455096930340) (lf 16577880275) (lf 16577880275))) (node (node (lf 756683911430455428) (lf 3539327) (lf 1098999263142838308) (lf 756683911430455428)) (node (lf 1433647) (lf 864783491727163416) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 9298086860234290741312) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360920) (lf 122607492333618) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 16376332404) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 6862945485923151052828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 105012487553032) (lf 15101304993) (lf 15101304993)) (node (lf 2056439) (lf 118761350226002) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 107214598438966) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519691862294538) (lf 7600842277067709333544) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121098345) (lf 990868890211549196) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 115457848393736) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3178845) (lf 134150351650836) (lf 1597579)) (node (lf 127005338443943) (lf 756683909751963664) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510599237829) (lf 837769593765707830) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905641320661) (lf 12819152934) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1155085) (lf 864780748316999696) (lf 107763548586026) (lf 1155085)) (node (lf 11289920813158002606098) (lf 954863182198259736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605853) (lf 1135012667536048192) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 108864469516344) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145187346) (lf 878304193193394216) (lf 8117459212916736180292) (lf 10182981046451145187346)) (node (lf 1564859) (lf 7084369465202851627036) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 891787499385962504) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 134154915053631) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 954870336271843392) (lf 121506840682645) (lf 121506840682645)) (node (lf 1810629) (lf 837761897184313384) (lf 1810629) (lf 1810629)) (node (lf 8255266891) (lf 860285395295158292) (lf 8255266891) (lf 8255266891)) (node (lf 3408175) (lf 8117459179931387346952) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 91263223513124) (lf 10000343173)) (node (lf 57727112241161) (lf 7822284257551779889168) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248672278) (lf 8265105215404137693238) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 11409285162) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 92369915805720) (lf 120958225186866) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 1008911876090232856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733455517) (lf 8265123246295321624660) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020088513050675347548) (lf 1004411581708681284) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5838921751) (lf 1135014319756378152) (lf 8117513257211776352326) (lf 5838921751)) (node (lf 1663171) (lf 8043645193033766928412) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1098983321566609416) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 630578717038575624) (lf 3260675) (lf 3260675))) (node (node (lf 778255) (lf 1117005970372755534) (lf 778255) (lf 778255)) (node (lf 13893198023) (lf 8265096200508301541416) (lf 13893198023) (lf 13893198023)) (node (lf 16980484331) (lf 122610043224084) (lf 16980484331) (lf 16980484331)) (node (lf 3522875) (lf 882782497342259212) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 1769508) (lf 11208351879)) (node (lf 102816082649227) (lf 1008885488885170192) (lf 102816082649227) (lf 102816082649227)) (node (lf 123709622509781) (lf 954865383100809274) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528440393785) (lf 14094426194) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10035172900632860393480) (lf 123158389325848) (lf 129755526299716) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 1008923970718318616) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 9150593986731289870426) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 122610043633734) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 95668451278894) (lf 9003056058540317540434) (lf 3959660571)) (node (lf 1035941177349128326) (lf 9298113862040845713436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 105012756152332) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 74770549080072) (lf 3277077) (lf 3277077))) (node (node (lf 2214830105) (lf 1135024766928781398) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020455122562727954) (lf 7600878309163263246382) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657386792662171752) (lf 778276) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227975) (lf 129751768203276) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 747678905762365460) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1116971880478343184) (lf 1368227) (lf 1368227)) (node (lf 64327135158293) (lf 9298113871936450363438) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 14967046180) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 89619861536784) (lf 11140530214) (lf 1138699)) (node (lf 11142328850567594819598) (lf 92366493253656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407790235) (lf 954868681635692608) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410315186392) (lf 945860937054306354) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161191059) (lf 963859940924637212) (lf 129757942218856) (lf 14161191059)) (node (lf 2072763) (lf 8043537106642709839900) (lf 2072763) (lf 2072763)) (node (lf 843877) (lf 1004393985495842824) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 1044950569250971730) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 878307492936286266) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15772377291) (lf 9297942731852075089960) (lf 15772377291) (lf 15772377291)) (node (lf 136904835915945) (lf 1062972117002059788) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326245) (lf 129751499767816) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7748515297854340235284) (lf 1089541)) (node (lf 127005875364007) (lf 7822203192758487072784) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311307415701) (lf 7822284278442500816950) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662549) (lf 882796792805621798) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946263557) (lf 954870333050617872) (lf 120957688315946) (lf 1946263557)) (node (lf 16308953267) (lf 1116992771199516696) (lf 16308953267) (lf 16308953267)) (node (lf 68725718556701) (lf 954876378217087054) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 122609640030264) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 927848736896958504) (lf 8117513256112264724548) (lf 10537312403)) (node (lf 70922862534689) (lf 8264961085922410414108) (lf 70922862534689) (lf 70922862534689)) (node (lf 1925283) (lf 945860934235734024) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 1044957723861254236) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832345237) (lf 1008913531800387648) (lf 14832345237) (lf 14832345237)) (node (lf 1810573) (lf 7896071247040891846696) (lf 1810573) (lf 1810573)) (node (lf 15906726091) (lf 882786897200971796) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 1044953869933412360) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 990883183660941348) (lf 13221666949)) (node (lf 57728185999369) (lf 9150449830861283524624) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311441748119) (lf 9150593966940080570422) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1044957720505810986) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 107214597963800) (lf 13556596792) (lf 5301985295)) (node (lf 100617327796375) (lf 954876376337989656) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 9150593983432754987092) (lf 15101305045) (lf 15101305045)) (node (lf 16980599029) (lf 1004418178778546244) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642887) (lf 864786796906020910) (lf 1098997069622706246) (lf 14429642887)) (node (lf 15369674949) (lf 9298023790048298139676) (lf 15369674949) (lf 15369674949)) (node (lf 16443580645) (lf 1004384090159480844) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 7231754255613330292744) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 981901280086278228) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 8265105207707556298792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1044916484390510612) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 9002758782482003574796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 16375513124) (lf 13356032135)) (node (lf 837765199679471754) (lf 819740897712504856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1117015867454570708) (lf 1008908578629353530) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 13872528070710259515496) (lf 14765514844) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224996691971768328) (lf 138551552344088) (lf 120959567364166) (lf 1224996691971768328)) (node (lf 66524279021593) (lf 1008926169741606936) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 1117015860944175200) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 1044957722384859206) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 1135002774548742190) (lf 1062977069904658536) (lf 6107389979)) (node (lf 4765294601) (lf 9298122869240100470812) (lf 4765294601) (lf 4765294601)) (node (lf 15638257831) (lf 891817738975625228) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 1044909887320260616) (lf 3424537) (lf 3424537))) (node (node (lf 2214797329) (lf 1117012567442522202) (lf 2214797329) (lf 2214797329)) (node (lf 133605361361107) (lf 8264979110216524578862) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 12818251812) (lf 1990771) (lf 1990771)) (node (lf 3457353) (lf 1062926485121597452) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 107762072190996) (lf 1335429)) (node (lf 1368103) (lf 7822122127965194256400) (lf 1368103) (lf 1368103)) (node (lf 64327135043605) (lf 1008901981559586862) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 127556167467044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722763) (lf 756694357259911184) (lf 129753513033766) (lf 9597722763)) (node (lf 131403384938639) (lf 864786790262095896) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 963875880890449984) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615723) (lf 990889780932476978) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 1098986069003108408) (lf 14161240211)) (node (lf 16980123805) (lf 9297915703657241051164) (lf 16980123805) (lf 16980123805)) (node (lf 106994141370981130044981282) (lf 14966390792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 1098993770618060882) (lf 1958079) (lf 1958079))) (node (node (lf 10478164982626875768844) (lf 963877535123947578) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8634058124478159274122) (lf 7896026211044618059816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108541542568) (lf 81370236092436) (lf 128108541542568) (lf 128108541542568)) (node (lf 3309863) (lf 1062924286098341896) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 7748524305053594992660) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 7084369458605781860368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9003002018649834406084) (lf 9298023804341949300790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 1004418176765280294) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731940485) (lf 981891930814890000) (lf 1062942977796014122) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 1008908577555300376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492372788973043740) (lf 8265123242996786741326) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732019293) (lf 127550328922168) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 117108525670533) (lf 981891932425502760) (lf 8560280149878373056580) (lf 117108525670533)) (node (lf 140750441922720) (lf 7084387479601361141788) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876069) (lf 118756383383560) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 1098999268176199772) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 1135014321366990912) (lf 270359) (lf 270359)) (node (lf 15906611341) (lf 9150449844055423057960) (lf 15906611341) (lf 15906611341)) (node (lf 16846250187) (lf 1004411578487455764) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 8707908112678497615880) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 11408850980) (lf 2617319431)) (node (lf 15570641062) (lf 954842293356625936) (lf 15570641062) (lf 15570641062)) (node (lf 135804116164807) (lf 9298276005921082507318) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 1826872) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 107215269134360) (lf 15570108472) (lf 13892722831)) (node (lf 1107989974220161174) (lf 113257214492696) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 9298276022413756923988) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719069) (lf 990899676537126980) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759301653) (lf 954858789453594670) (lf 8117513259410799607882) (lf 31337759301653)) (node (lf 1630279) (lf 8265069172313467502620) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 860280996711710732) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 666607514057605128) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 116561319690324) (lf 1269903) (lf 1269903)) (node (lf 1843345) (lf 9298140890235679752232) (lf 1843345) (lf 1843345)) (node (lf 16040943823) (lf 1098983322371915796) (lf 16040943823) (lf 16040943823)) (node (lf 3547567) (lf 9395699724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677860873) (lf 3473789) (lf 1062957271447273508) (lf 1677860873)) (node (lf 8633913991695749628042) (lf 954848888546885656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136354476007638) (lf 1135009369001164858) (lf 136354476007638) (lf 136354476007638)) (node (lf 13872528070710125199416) (lf 15570821224) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731940489) (lf 878297595318222876) (lf 127556905664586) (lf 9731940489)) (node (lf 11585104751532957909018) (lf 123152819290136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 14967046207) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 118760812568650) (lf 974943) (lf 974943))) (node (node (lf 14698127515) (lf 927841589735833654) (lf 9003074078436385194076) (lf 14698127515)) (node (lf 180326886850568) (lf 9298140883638609985564) (lf 180326886850568) (lf 180326886850568)) (node (lf 16577781927) (lf 1004413776973873164) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 747672308692598792) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 123158389456992) (lf 6509830161) (lf 6509830161)) (node (lf 133605361344659) (lf 8265006131814288850990) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 122608700391460) (lf 7852679219) (lf 7852679219)) (node (lf 3260747) (lf 972892977628856332) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 14496727060) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7822176171160722800656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311307530389) (lf 1135002771931398190) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724918087124272316500) (lf 129749620613156) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476885643) (lf 819744752043212816) (lf 1044926379994841126) (lf 11476885643)) (node (lf 1071961176664227982) (lf 95665028186136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057755) (lf 1008911877164236864) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 1099000916571226162) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944596496403) (lf 878297596123529256) (lf 1062977062656868408) (lf 15944596496403)) (node (lf 516155) (lf 8264925057125391384604) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 122604673761288) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 127557845188703) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361549) (lf 107214866874426) (lf 10537361549) (lf 10537361549)) (node (lf 1663117) (lf 9297978760649094119464) (lf 1663117) (lf 1663117)) (node (lf 1925227) (lf 860280997248581652) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 8560172030501967134728) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 1062968269248233492) (lf 2483200005)) (node (lf 22542605918217) (lf 9150404794865009737744) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002017000365523092) (lf 8265096208204882935862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549861) (lf 1044926379995160614) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 8707908131370195288106) (lf 1171471)) (node (lf 2007189) (lf 927847081589604376) (lf 2007189) (lf 2007189)) (node (lf 139103322218715) (lf 9298167932724164952142) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 129757338239032) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 107213658914856) (lf 9003074065242245660740) (lf 1237015)) (node (lf 614467) (lf 9150422815860589019164) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1044909887320743944) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 1099005867393450088) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 981897979403911246) (lf 221199) (lf 221199)) (node (lf 43435743043599) (lf 8043708250025619996712) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 945837291984273428) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 8117234002149041668108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 13153894436) (lf 9597689991)) (node (lf 15570641032) (lf 9150548910053085855760) (lf 15570641032) (lf 15570641032)) (node (lf 8191327264458147414166) (lf 864793390553235514) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 13289119814) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 117658683621400) (lf 115461874925636) (lf 13892706439)) (node (lf 35737953558553) (lf 1008922871206674456) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053717661) (lf 9150593984532266614870) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549869) (lf 1098986074036666436) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330428900450345598996) (lf 981880387217866798) (lf 9003074068540780544074) (lf 10330428900450345598996)) (node (lf 127008023109831) (lf 8043735265026314502172) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986815079) (lf 9396019212) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 7748299118475156291592) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 981902379597906006) (lf 1826967) (lf 1826967)) (node (lf 63228026183699) (lf 1116985074618597416) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040714415) (lf 105014769303588) (lf 16040714415) (lf 16040714415)) (node (lf 3293509) (lf 115458116829196) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 1098993765584617508) (lf 92918464454791)) (node (lf 7315169293) (lf 1116978477548142616) (lf 7315169293) (lf 7315169293)) (node (lf 67626072694859) (lf 8043708263219759530048) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283625) (lf 16376127604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 878304192388087836) (lf 134154512400466) (lf 1204243)) (node (lf 16845856947) (lf 138546787516440) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450695200) (lf 1004379691844468744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 1044957722653294666) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 14698111115) (lf 14698111115)) (node (lf 50033081278475) (lf 1116978477548830748) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584161895) (lf 118760074739724) (lf 7584161895) (lf 7584161895)) (node (lf 3359007) (lf 8707628889501600137224) (lf 3359007) (lf 3359007))) (node (node (lf 15100813469) (lf 138551552344176) (lf 15100813469) (lf 15100813469)) (node (lf 8929206032956583854226) (lf 7822347324439237607470) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 111063492804644) (lf 16577896691) (lf 16577896691)) (node (lf 3440975) (lf 1044953870201847820) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p33853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e140e447838f0607223c0c78703911dfe3c081c88e9f1dfc0e4400f8e9e003a3a5c74b001d1d1e3a3800e8e871d0c007473f8e7e003a17bc31f05ed0be618f82f8890313a4240444789d6111a222c4eb088911262758448878313b41e043c589da0f121c1c33f07050e1e19f838687030cfc1c043e786820f9a933c4e709f913e627384f889f7139c27d526583f240f21aac34306a90cde1028336a447083c9114c35842230d2915c3492455498e0fb84fea2f71cbc8bd51eb8c1e47aa8dac33b2369472603291c8a3ab0c7c8ea52618aa2466a14dc32b05350a8619582a0879f13d41e7426f842209ba139c21104e509c61088270892313c42484397868e0e5a16ac32905a90b6619482d885b70ca416d43f986920fe2183c327060d08de10782368467083c1194239841e08e213ac21104e9460e04e918288030d2420043fb86920fea118c20f04610da61a2836888cb13cc232446389e6118a230c4f308c10b4e19482d285af0ca416b42b784260ada13bc21104ed0dae1a2836a86cf0d141b34363868a0d8a1b2c34506c90ffe1a483fe88bb13cc22e445f89e6117a286c4ef0a1912662788498892b13c424a449389e2124a24bc4f1092d493e1a2924ea4430d24910520f8422483a8d8c4f3236146fe19491bea4bf02fc05380fca4bb215c30f525b82be496641a876f90ca1dba92bc26320ad1e6e432879a8f6f21943db52558c3e494e3ef885aa4a31da442d45778aee15bc34442978e320a5c0f1524f80de15e41b5524d81ba0364016512d8a4e008411a503d89ce1cbc27e5031a07a103c2059030a07b40f420b912c87fb0d241fe524b895648e2924c1eb248f059c0c8524582fe03440f152418e4e13ac91b83dd103a207c43f88731062205492084fca487059c275923707ba207440f887f10e61dd440a8191248306dc223523f8e4e12ac541923d83da48ee41e81910efb1f5c3be523983f248ba91bc16f0d3a0f74240450189ce14021aac04906a92e4e41a886390ca218a541c4e703da12ac27e492b92562e4c54382e115052e4e17682e7172524ae17782e505d62a8a464d23711920bb4495523785de0bac46b52358ade1652916c6ff0e0e1b921fec60f07f92e765ce922ca4670d241a1843ca46343a4813840d21fd0ff608c83fc9287250c4da82e911d948be273872f09fa475c8c64c35868e16ec29a4b9d986a0ba416f8b9c986b2edc1718c34a45b2abc54882dd159548ae08783fea45300640108082a44f487c911522589e613bc239522380c608da910c4f109e60fe290fc5770ae61c62153c20d054d48761a4810f07f9486e1a483fc8eab20bc3aa5219925e236417489a4a42f011c044521585b205340445213868a15b41b3519d841e15bc11947a5a33a1e92908c0c5051d483e2dd80a304e90a7e195829ea41b082c02b8220a4170a6c904c5dd0bb214d28a5d14b22620dc4892514b86e60dbc8a543378e760cda903c3c9072d481638386fd0d1d480e01e92018a860d323efc82f0fbd1da64178768a3ff0bbc30f51fd8676062c8da91cf23f71f843b5c7c90ed53ed67d58fb508163e728fcc5230a4a1ac28c7c579231d47de2e88323018a0a328fac87110e6212a8f9c721066b0c740fc8334a3e317442e185e8a3df1c8c19944ff89ce1cac27f51eda3c21cc438c47af90d61eba83cd0790a92151489f5079a0ee150483c51eb82321002164c321059145ee18e917aa3d313cc8ca802d02e2078a8f3c87f0f49063e27384ff031e4796419877790e61dda8f1c5eb233a1ff28f0c6a10d3e14d211ac20f0469463e107918ea3bf0c9439c8336a3bb0c9419b51db82d2120a8ecc5d10bd5475e3e98839907620e28eac69d02de0bda8e9c4f1064e1abc38c51d181aa080407e51cf882e040c09551cd8a7e0852348c09f0a52149c291827702f200b2346c6910dfe1a328e5c81310fe1db28e4c51f0a320d9a8e3c6bd082a18828e2c0bd0332068c0f151c38602078a8e0c1a901ea02f23a4c74910b218828dfc66102a20b5a3f8c7f110d61f628dec01b002602128ddc7f110d61e228dcc01b002646de07b8084a36b151c0208417069946ce2078105025546c6330815108c146be0f681c909fa1dfc43f8830a35b0d042fa810507cd46ae3c58767908e1d9a8d4c6790cfe1c628d3c6750ee620ec43351a5839e073414f870f05b11ed619081410c960b2c33a87b510fe2182046c09b0179022e04680110115468e2c991a18cfa1a1438c486d821604240f147998f5e21ac42b429d86560a72003c4f50bbe0f3a000c007000221b23a8c7510f31467e37d85eb10fa467643f8848901b215c3f1c86b0fe11d063a087e28fcb1d2440647458e8a1f92436c5a107091ec63fa885f10151e4e3c9886d0f611fe6436879285330cac14c474d8e9a1fe28cdc42f23311e464358790a3330d0c1aa5197906e1d7e428875e816b07ec05a81b2a32b052c0a7802ca32705340a4802ca3230314076518f80de08da0e2c1c5037e1a6c17c86c50f7a21fc437518d863a0cd28c5c07f010200b28c4c0ad01c9461e7e8827f216546167e1906d04fa415a8c1c20f052209ba8c0c27f1fd145fe3818701068a0d1c1e74fa586da0dcc7d2517d8e0a1c0c7dcc06700d6078a7a2d17d1e8a00c401a8fb89e8b45f47ab803b1e8945f60198039007e3d1a8bdc1f90665) (ReplayFast.packedGroup 6 0x1a643625389808e02129c3c14905a54e164008836a70705c409881b2a70312a40f9937ca6ff0544231537da4ce49b4361537b818e03146015379880210fa9bbc0771f1d4dd611292f8838b098c0e2537384c24a0a938c72124e14dc6926829ea6df0d241a38492a6db1c2414f536b87d6054a9b4c0e1053d4d6613191f726b20be29b3c64f05914d961c8936382fe125a9b0c71f03d2170c0569210a6074c0c3ff48058f022012942d28501d94d7e8ee86ff0e024d4a9aec87b03254d6e3bd87c4a6b31efc3d352d582ce1a6c96a8192a4df1dbc3bf51cd8b861c84931926f106e1bc48e6408d809602329abc87b0d854d5602580bca6a3088c14d82990e1e4d429a9c223053e4d460ee82d8a69f15e40378368a5070384941534d80e24d2e10b857d04b94d26023922700594d1e9369266a68b1dbc3e78332a68715d41b45341886a466296bc27304de16ec96b533f903e20ca99ed18d03261dec3e9533b818e03aa99cc5cf018e484299bc8131062140299ac17102e6462a999c7a50bd14cc60b8817300594cbe0a081608f071d7c3c153278ba20314418883723ce1d7c42791f7264e03aa996c6590e314cae2ea83c28c13182438c53298baa0a32993c27d0bd14c963e988390a014c8e0328084a64303142e89210a63f1c8c8c6531d906a4c6e3f6837690e720dc427875f1062479c06285d123b221cc12380eca633059c98bc69b05f14c562d88270a627155c8cc53118e464c3e8c686c5261b21643e6530b8f9212023f7c7ef106d4c2613182f8a60f0fc4016530590864c0e40b8448a60301dc07645ed817e06fc2f652c382ee4b0a97fc11d02b94a5e94b85e8a5fb140492c8160817702ec09b81b2a4df1cac9379262a5f702b497852d98e5a4b6297cc299053e176413a52f78ede1d7297ac07701de4bce8cb8500a5e3031413180eb23ee479c3ad52ef86664bb694a8160a5d7033c1e252e9895a4aaa973c6af09314b96090815ea55707b40569263255620dc0df875f01d54b8e1ac92e18c9e051c22452a98b9e4aa296fc0c7078a0dc42f552dda31a4ad407552db8ba24b6695c92990bd14b5e0c08496a5ab1b1443dc77d10f54b4e0b7869d05f11de60c9877901d54b460318234a59f09cc18352cda56a4632965c14302c14b260bb8496a58f173c1e152c580f203b2241c169094e1a6424152c38716125a955c1ed25554abe95783c2a5231a6c46485d104c621248f387bd25220a320e2c69b0d8a071443792c1a3ce0a3295fc38b257b06043578496a57704840c845ed85f2098414e45e78bda1bac2f352b983d64ade396918ca56b1d843e952b381aa0a72142d18d050a1e843e852b18e5e4632957c37b077118f62e4863d0dc94ab60c59022a557498c8f2d1e503254aa606383c2a54f173c94b85eaa54b153c2cc52a3909e17aa950c16703254a7e3518496a53b173c1ac83c4a5371b9c8c652998faa215294bd2890a014a563b987d2a5270d641bb5291837e0be2947c1690d320f74240528d8b9e17aa945d267251320e442952878ec603b2942c7fd0eb54a0e2ef829ca5031754147527f81da1d8c2f5527d81de1de63af8778a4f71f943ee525d900e497293cc699090149de2e785e2a4eb47d4362527390b221f2938d26724df1b14936c859106549ae8cb80eca4d30c9419b5245908220c2921c74f1061490603a80ad01dd48de0fe91dca44f017c03081e28e971d2c3c245958a9a165290ac1c91089484607585e90ec71d8c42a520b908e145a903c0c701d9480682f854720dd47f639091f1895a499a8f7c40b202d476e7f2910f04fa42c28e7c1432321473642785e8a38f1f1c41e51c584c20be214bc32b052d47062529242a35f012c8e251a5868e481a8c8c4e7235d46263249240973b0ca490a49438656482a495c20f244d063e0f6818e89fb1c9c27e48c98e3e47c2443c541238d1ed617387b4910b07a48c4488389e24912440c4e9246d21fe464894290e70c8c908487192562e72435c31d23dd219619d920090bf01048fe485189d2476a0e8c1d1234920ee10491cc905f01148e048238082473a152c20d05490a36191828c87130cfc1c447d783ea4642165c3210595087e105821e8437082c10d421d84160872110c20b04410a3e191828e870b0cfc1c242cd86420b32163c321058d0a2e191828a842b082410a42a9841a0aa2199c31d06650cc618e8330869b0cec1a643e586820f921aec33d06b90f861a083e087d30d041f443e386820f8a241c4e909050f0e27683c28f031f5c3c047d58fae1f523e3c7d70f8d1ee63eb87b88f471f5c3d147638fae1d8a0e4c83b03911dee41d877a900720ec40147c99076208a3b0c83b0ec11dce41d8772801f1f24007478f8f921e3a3acc7c90eb11d2e417874a8eaf20bc3ab480f905e203a427c851109d200642888008fdf21443f747ab90a21eaa3d0c8510f41205e43288168fdb21943f6485990e621c240fc873103d1efe43987be8f3f21cc3cf484190fe21023a7c87f0e9d207643f881c902721fc40947fd90fe1ff23dec87f0f79211e42388589057211c41547bb908e1eea414c85f10511fd642f87f48f0f21ac3c3473f90d61cfa403c86b100d1bee44386fa90fb220437d4845910a1bea421c8830df5210643e86fa8a2f210c28b483f9082145a3c3c83f0a2d1e1642285168393)) (q (ReplayFast.packedGroup 6 0x1bfc18482750a4614b461e91df0a3648d42d8887d167e2e4243ec87d03da080418491dd0e36477c2ce848704d6029c18a8a93150a12b496a487d84d6026c243820101aa2af48ee830904ea477c28d92350b62483c18986fd0e36139c1308315166a436459f8b17160e2c4c18f869b1752212c1e98c29161619a42e7887c987b01140318b25244530a61008313090e2c4c8ee871b07a6178c2e78b0a97531a6c3df885905f21b149d881630936125c5874b35962a2cfc86c459d966a09ac04d859d06122cc613a85b121b12aee3bb883324cd167613580b916622aec0f9826b04c2029c184859c966b2cc455d81f304020354135809b157a121c13080a723ba1ce4189830904ea146c2d89235166a2cfc2cec5c316fe31d4256931902ce167259fd06d0496443a59ac72117522c545ef84ad0b864b52598cabb04020354135809b157a0a4c24382610422199459f91dd0dfe0c2413a85230a3614b491a8b31045a2cd25c8cf8121ae093482e4b318402477439081f3042e029c11b922322fa058c2808835106220cc3db87bd0eee4fa45c88b3105de162403d8f9497232e44582816718511ee60f987b896632cc4615c4ad032530a698b8b90967f02e41354abb84d62cfc05c8aba8f7314049f487b910792cfe100871b23b92aee10080d504d6026c55e8293042e084455d822d23ba1bfc18482750a5a2cd605b8b25a32600b415682d6957b0c2497c4abb890e09ac04d80a7062a0354100830925f209d49078293231e148c28d852b0b720f3c11b9223075e4774184801d056e00440f9873922fa058c0c18491157a0b0408e813d083e2aec280883510661edc3bb93e9031a2cd255ec1f30c8a10741f58abb0a0220d43f687b727d22e7c61e8c490b1a01ec9494abb97c601ec7c44a7584ea14b4108802d27964f82243c20123ba1ce4135809b01aa1c0414f8227061209d428d84870b26097a3dac4a7094a3342243c0f704d50b360f6816909424794933426b862a0354100832523a201c49de8261090e4d7c8ee83370e361bf438087030e720c4c184829f042e094c13582cd07e229d45408aff157a07b42c381670a024f9c41888370f7a213c3da4a7583e631ac2808b351856315441888370b0e059c3de884f27ce1ed617c86f10bc50fc66788afb27b63142166c3f1059a2cbc53d93db16f10b3603884e70f6a0c7c34d8abb14de29f42c3864b0b86443c1d683d3059a29d453c85cf24e64ec255dc1f318d61404598883707a6161c2e1884f24ee2ca23dacb2518d629c21f8c07107e22cfc61481ed24ce20cc41b8859109e2aec37887b518f231ac2c38ab898f3161c6134c6b85ce4f023dad3e70bc62ae43da8c26985331bc55b93db18492cfe24d84ad094e0b3463543f184c21a6c98c87c10f7a1dbc4378abb095a0fc255dc6c50d864f9433693e687e301c424d84a7059a2bbc62581e705ce4cba166d20f010201fc10893e1092e0d249e5809f231509ae040807f04c208441358c7119de33cc5bd89f90d364c642e187bd10de1b1424d84a7095e339c66793e126ca4c1a135c26b157629fc57e8b010d3607b425693dc84d7483c040807f04c2084403881f3059a2e0c62b8c79140205040b38501106a20c43b787bd02ba0be409093b919ae4f849b583f104d6462a166c1f3059a2cfc5bf869b0b86140493888310936127c3de8b7505f2058c24b42cd83e612b48fe8835106220cc3b787b70f7a216498c8c751852170c9eb814102ba49c4309811d0dde0b0415182cca7d30b9c0a0864b05954f9e7f2827f20d54f967eb827f20b94f8e2c38bd8a743059c34d93a0a7b7161c3da4487a3a24f1406a8701053e08049de93db064a0804381831306124f8c90793cb00c64f1c044801304ea148c29585b1046e0ee42618487243605440f153e3a796018c044801304ea060c291852b03c608dc0a88400a7b70f4c8e893c501aa08049ed53e1a41e084424c809f02f609d4296802ca7bf161c5f153dd8b8649c29edc7390e020a7c031873b0dfe4ef40448013061209d429185b1046e0d9c9ea847727b3419c882827f1fc14f5e2e186c8a7ab054423253d3893e2a029e8c69924e14f3e0f98160a79b192433853c182824f029e5c1170226078a9e4c58b06ed4f1e0248088a6d7483c13a8023013e220c9b58498a78b08048ee53c38026006c04453c18e4e4bf60f992fc8f43035410093bd014e0c54679830906262dec1308c7102ce1a6c17c87c30f420a0c2e18ceea77f080406a93bd853a1c048ee53bb9f1e0dbc8794175864e05d40f153b98d3a1a6c67653b782ee0e3c24b53b580ee4cba9d9cb01093e2bca9c1c4a9247102ee26e80bb270600b29d8c72b0b861a6424f86c4a75f09e46f25367828e4d9a9d6c1a510d94ea617c93a923194ac6131869d02de4ac49d5c2f927531efc3e653a78b6209ca9d2c5d104c60a0c3ce87a123ce1f4414681b9256d4e8e0fc92b0a7431ef417c539f84c60a0c3ce87a123ce1f4414686eb23194e760568fc2a6b71a749ac459da6b6064a2cdc59b0a3216729cdd1fd2733465c0755397a04206b47f153398e5607dc99c422d81ba08b414f47838f0603aa979c1f725e603b29cac04501794e4e1f58460a4fb49f40c6524389ce050c9218500a6d3177c9b453918532077416d538f80ee05829c6c5b904e917b62ef85eca717) (q (ReplayFast.packedGroup 6 0x33ea713c5ef0c3d33ee2de857d042e0c9c1948e271b2218141b982b719f6005400e82570111389e02185bd048220ec9fc8e272856005400e8e5f06e634ba72fc57d0b7a085c07b8257010d389e3c687df1a4310341a64d1ba80a1e32683c2bb1dbd2066048847d070d16f6683834b1a42389c40c85bd1a35206671388191a4209e47224d079cb2341c713941506da397a68dce27103234846ab827b1a3516f61da83a30b7a346a6fcc045236d34ee20e868e9a0f341c73b4d219bf234ec6904df99bf2354470e8e8f04fa377a747c8191c4d385e03193889bf334ec1d48df29a77341c71394151c2e0db46fc4d079a0e3792690c3ab1be5341e683854b0a8a346e71388191cb239e472283b504f23572683c3291c4e0cac8ce82531a0e348411d8d1b0429348601f94191a01346e7478d071c4e0ca4195856f04720074008919d04a61e343ef8d1b1a0200fc6904d358c06486a690cd470a9e34ec6909199085a34d269dcd01069a100c209840d1a7650ac9fe4d1b9c4e50547538e271a0e3a3c3c68d1b06520caca0c856f0472004472c87690aa2466476084031e52370c211815b1d423c1a760c403085a106c6eb8f1702b63a8608281289a370ca4195856f04720044760854f1a363a848cc842d1d613a3e68383291c4e0cac8ce823b1dd2506410a8d071dd21e343ef8e8f1c4e50548da836f1b653a3e3c588471cb2389c194832b0ade08e400885512332100c2a883291c4e0cac2b78239003a004419391990b26199430f85ef056e3a3a774cd071c4e0ca4195856f047200448ce823b04a6340401f82150f121e343c588070ed21f7c42391b51a421544a1991990806106c2138d2f1a7617d408291b30c42129c1f34d078652389c195919d04a6344ca178d070a920ca4713832b233a08ec01a82151a0e00d4930942f0a92389c194832b0ade08e400e8011282a1e343ef8e5906de0d34201841128523ba2a19c3291c4e0cac8ce82531a6949861948e27065615bc11c801124c250c61d48e0b87564f62683ce2706520cac2b782390022467412994151bf2341c6f992611c1550be15f8e7ea85b1a0c2c9542b864e0ca49fc82b70c0a3c5a9fecd351a5e0b042a786e127f9341e1b78d069bd7040c0828deb27f23812a07c4770bea199430f4ea786de397a68dc329065646741298d1b282a0dbc7534819864e0ca41958271281e09ba400c801103150a60d7813c821b0c9c194810d056d509e07b9388a84b08e4031825ea847211c30f54219a8e19b468d541f88621a3aa0ec09b04ed16f638683270e2e0ca4195941d0a4616f411c801b04dd5076193832b04f609c4722541b8fc21e3c41d4e93806a20ea747c5f70bea3a4c20d8e8ea83300d40198d94a82f13b406781c8940b28141708a06a7bb040c9ee541586520caca09c57900de08e2a08c03f02b64f72a07c523003608e2a06c44b281701941b454098a0611c2a03c1b1063550163ef834ca80701948db54018f16211c30d4be597ca0b9c54b53ff876a06ca9fec68327f7180c32253f9864e0ca49fbc1190c1e0ada9fac50308f14fc69f88c36a7e7013c93053f185ce2b329f7cca505ce30ca9f6c32706564f828ffc32706564c523d9c5f702064fb415387b30f5e1da442b91ff02514fb617182e50252494430f5341809e4d029f5c55123314f8604d826ea7bb04a48d5883aa7b700fc09491ab04294f5e225921ca783112c9dec56d06d14ee62fe810707c94e862ab842d06a94d062ab9340a6fb187c9b5c8470f154cee0279198a657155c1aa53178bee187a983c55106a94b76194832b00c608c296ac5d10bd14ad618f869b108149de39681f525b91836108820f053518263068608a4e71a6c362411b856a046c30182c0a3cb1924337517d819e4caa878c1810d5e125263cc72126f9315639b868a98930344069802c987b134c614c73714e92cc695a8332957b059c34d82f6950b197c16d4a7583fe14323d0c4cf0a191e7639784868b3b07dc99d448783ee14021f8c64f028e0b2a19bc20123bd0a0e1319318845b080406a822d277909ae0a18649088d08b610080d5062a09ac8ef859d07ae0a0c05b80b9066e026c55e829304220c2413a852d07e208b48ee86ff16490fc610b85c307e10cde04d8abd0526085c8ef80a7064a33bc6788b7915ee0c240f3826104ea31bc2dc931902ce1f043e287b70ef64fa40c98c4d094e08b467284f114e90a0e1eb83150402477c2ce828319de33c457b871d066d0a0e141879d0e3e0cde2ce820123be0354135809b157a0a4c10b848704c20844053832523ba0cdc37f86fd0e060c4c18487a104ea148c28d852d187a48d45428b11174a079c98c92d50f82129c3db8bd327d202dc5cc822d14e92a161778b908f3b0a0c2ce848704d6026c10091df062a0c9419b8cf317ba0c241778b3087e30f5c679872507e10a0e2ce8315064a0a0c19b8afa85071674130826b014e0c9419b831306120a0c53d8ab727421e7243ed0f106de43922cec20123be1674243831510fa2a145d4ca930b862a3a59fc4ad17992a1643e826b0422026c243820101aa2af48ee86ff061209d4291852d187a477c28d923506261674130831517222cfc2e18a8514f92cfe5808aff0b123e3459ac24920d52a160f691fd0b8620c49d08ab890fb09ac108809b090e080406a8abd23ba) (ReplayFast.packedGroup 6 0x138c6e881851045500e79f84f309e20d248f58e9b27fb17dc31052259e7e151c1a687d9100e17d41f381051ba24ff479787030e221a24790842b24494ff6381871127fa3c843449224a7fb3cfc1ed849b069610dc2a3834d0bea1f7442393f989de13cc9e9c61f0cca11da9d9c7f110c94ca602b873e9dd3105c2058ee91ba104963b58124a61f1af466552a387f64884930c0150a3a4662211c4231bd546de2ab842d26753dfe27984f51b991d263a487dc9e9f10946f74f4188360d5279bc52b08013cc627884f51e53028c2dd839695532aa47908f0b080610ac21384190852374476d8f111e7e04146a5c0411a9646d278bc01b01793c2e7908f0789de13cc2384ee99bde3c4276fc3a71db5032606480cd0e7d3b0642c86c09d774c343604eb989e613c46eb4ea189e613c427a836306ca148c00d83969d1f04a4742d2510c4139de16b82d9055e2bd61158534955313bc381871115521a242798e6695533cbc27784f1155239dc53cca791d0a2bbc2568af49d0b12842538afa9cef13bc27986411ced2aa675c8aa91e5d39de31a84731e412aa60ef84ef0e2213c418c82bb06260b5c73b8aef15522b1457a82e109522bcc31d8adc9cef13bc2788e7715f62b1c55584a305c22b7c31d8af89cef127c24e8acd15622b94170863b2765399e23b8f209cbf1a2423b4d4b9a961f8272ac0cf2651394e6eb843e9c9738449334e239c0a0cca70ec72b24c6384694485ea9c0b4a8c3e84dff80c602226f9c10f080137be27984f11bbd37ae30192209bbf043c1fd4dd7869247aa6e6c06506c9136639984d914e9370e32481430e520bb419987cf0ede205c43181611b7b11246d5c3710ce92d7e5b3849f16bd369e3918699261d17ee2fd869b05513686107825689fb139c254861709fa2e4c3384a7994f24f4c53d4d9588460d526c8d3cb083a486a6c2c05d043935fe13c8f7e8a2b14541f34d7985f6483a6b9c6a3092135be18782749acf05dc24c4d6388f219542384d57812216841c247f986e245323a1c7f90e8535464088d4b8ed604a26a3c66127a9308e01d80351e9d144e93d834c890b1e343ef82a58086152c1a640539cb2014c6f2854b0086100c6a341b18e520ccc086ccfb0ce1014e0298e58812715242fb8215054e1ebc3c440539bca04342de80430a96024c6b18d4b020606c46ab8d67058a08f410a87890f221ebc15385130bde17f410f8d7900a601746b78d7f064e0cac22583692436148c0118276836306c46b385bd058a308a132d31f04371d3c3e541b18206152c021840d0826105c6bc8d851afe36443018d670b7a0b1411e82150f121e443d787e3054e0a9428a85130436087c132805300ba35bc225836507f20eec23d8485071235ca049c0931aa2368420984171b2a06c47374d95864e0c9418d8d950dc21b7c13d8f309b3f07ac99e4d95864a0c9c18d8f370dc609ec7a04d51a7da0c9c1928d9f0826105c7258e5303621b8418d409381264fb472240938582024c6d385bd18460b146d540938a96010c2de8327064a09ec6a8810318460b1475d86df0125308e19383290656308c1318be89aa3152c02185bd1cbe3a12697c1070bfa0f9a683d41710890bce16282f299f71f544344767808a500a049c31b030a016e09587670fba0d32007c20b0126016c0074abd821e04f23d8c51b0eab14ac322460588fa0f9a1d2c7510fc1043630287550c0a37cc67d8d51074a04346ca8041064e0ca415b80ff27f2381420585f51a0e187c8da87e10ed604ac09481e7157a37ba1d2d3f91c0a102c2fa852b1d1e377c6978e1d1b7a0e921dbc73f0ec90e961db83a51c2237fc04a85a908fa0f9c3d883869b7b37ac6de4d2f9a5e36f615c8d949a5f4fe4702840b0bea3b0442d86210d660c9c19286bd280e3842683cec110b533ee3028cfb0a8e37ca67dc6050eab0aec71146058c0a152c2a48d068c0b396415c8cfb0eaa34bc73b86050cca4fe46de8417236a1f74423861f0bea399a6dec04327f236f46a3c34d0fc21e3c0218d47042936f62068f070d063c5a302d3f91b7a100c2068413082e3c5c785854f0c0a1b843224dbd9a8e346e0218d1a9a8f3a842de4d2f9b9a36ac9fc8dbd008616f411e82150f1a1f7c6978dd708160d32697c3270652181415b8015003a34bc3418dc29a5f16f410b8329064a21c4610c08504a91d5672c8043057233ec9fc85bd1caa08f43aa8dcd1b7a352c6108dd70816346a610c5bd042e0ca41928dc30d0603dc6a347558b7a395411e80e31cb2010c9fc82150f1a1d5403e8edf1842103407b8d2e984316f40218e5e957b184c9fc82a3064e0ca419282e705da30846178167087e126c0c987750f7a0bdc55e85f30c413b7e2de8043047a08543c6878b108e1da43c4880727f235e4082840d025635fc15d8d910bea0f941f3861f0c42110c253866508ee140c6c24ec18fbe46d2753c54d0b2501f602b815b00f93a8611e8e54952b0b841768a949d1f0c9c195941c9cbf08f468dcd1b0429351e12a887099f74fe42de82411cb2010c67d82bd021a17bc41d878b108e397c74783731a5e351ca10840b0c3d397e6bc8d911cbe359a747c57d0b7a085c12b8d009cbf102c6d9c66d0c3d340607b808a99f7396467d8d4b1b660dcc6804db3808a0db4a018db299f7396402185bd048220ec3c687df236a)))) (q (q (ReplayFast.packedGroup 6 0x1294947539984a64e62114c14d04513c863308f209b2b155c6ca4c238086308a9eac41f27ad4ede26593b6a7a707ac98f51fd83da47f2961c4cb2585480e19d9202987b11b461e40c9881e03229e6d2f904dd4dfe330937ea733153c3419234a67b15a42b5871885e708f417942c98c960b2299bd267270a0f12987c04901094c1603d82e3279d4bce293851f0b250fce35383f2a5bf01b41b252a383aa07340d943f382ee0fcc2658494a4c316ac2a68534a49f137426583fea44b15c41b3522180d2078a114c22905b12cd61278b34a3d707ec06981e29e7f158c10e4d138b7a08fc6894f3b89ea035c0f14f2f83e2057a790d3d502a2107423148e18942499a46fc8df11c214d278ec1eb03ea07c4501480b9052202a788c1f903e22be2785c5cf018e1f4c3e887611006213c96f80ec8baf175c29a4eff818a4e649314eef83da1cbc99e4ee98b861c7c2f44edf818e173c1e24edb840a1cec2864e93813609d2746c7010e121b92731c63b0d19389e0b48e269c5b220499f84fa9c5707b40c84e2783da064a6bbc2e105be2be23c2c7272799032601f80c88e8f17dc153426b8e4e07cc99b826a8abf157c0e981db0afa1e146bb84231c4e360c7848145023a0e9c0d9857d028a3c740c584f309e213d41cc87471df1389e1d58d768c0b04143024d778f0a35dc2af4e15900e0f926f7c1ad011937ae08281031d21362e27984f10c0610026a0c06301092d7e5af8b608f0b1e1472e842d1e0d343e6aa818b1c29206639382cc8a2b11f428a88188f0b0db42afc55f09e613d43c2455f9db6157c7168deb1a8217d47318d0f006a093429f84ef09e6100c6c582150f16211c9e94deb8afa37ac15f88049bd73b7c7318d0f049a3a34a088e268abf157c6a08deb083a362a2afc4f309e20d248f58e2b1bde3a4c201841707f64884930855e9d27398c687824d1d261e2c4238d8b0bee14fc9fc4def8afa20146f78d8a8abf13cc27a855e9dbf100c76dcf071b153a6e20e8dea9d1b04140818e8d1c5a183c7154e639efe398a746c4f309e203fc08284011c59399e0d693549ca3103c30f4e4f81ee4e52715c4f309ea38aa71dd36b042938c601f81289c573a349278e2a9c5b13cc27a8e37249e3b92687c4f309ea34a49278d0e9c4f13cc27a8eab249e38b270dc24d1d251d4e3c887529be7026c1394d4f80c64f1a402c00f028a353c40283ab1b6135de1b68ed29ab7356c7988d769ba33c0c23e8f1499d733ac5c04dcb84fa3782402c80506da36da0a2c145001e372c7508e629b970e641b68e5c99d733ac2508cf099ef09fc13c8e50828b05146f483ad199309fc73e4b6596ca02b452c49ed8b6209d2421c2c51c611e166ee924f1bf91ad60fc872f0666475c93243df8e7e0f7c3c34145801e210c0a28dcb1b761ad46d887851b6e20167bf83731a091e161b68db08d6b37640078dc70a761ad46e085f5080e20146db85610f09201627984f506c6156c3c2c00d075216846ea46b589e613c420d92a28b0300548cc4145908639cc35a88050b021e147a7800f0e061c4434384e509e233dc7958f0908fa27b46f981448b0339cc42186b5100a3d3c0078cc91ba23cac29d8f090bea100c0078581001a37ce2d083a91e493746795870b0e0613c4784840708fa0ea4372930f1e4936966d28f2a9993199427784f3085e11ba402cef90f0b10bc783474d900a0f0a35ac8431ba2332230cc0c725e5003623e833f10321fdc3a687e50f0a00341f3455f9c62493c7634145880e11f42fa853b067e20643fb874d108e1f943c2861907c20f9c2ae855f0ac21ad435d81452609374638187110d1233e2664ced30e22210c38186871ce6003c7958cc91b4b19b47594d8b89e613d471d924f1dcd350627984f51c86493c7794cc999923caa697c4f309e237ca664c03d0a7a13bc2788411069a1f744238d2f086e3324667849f0c4534be208853d09e613c40878e27080133e627784f308ed2da62aa9198955316c42e54913a51217a2421c2bf1b49208e23e8d2e801f003c7858f21104313bc279863b08ed0e863378863108503262fa8e852365003e064800f07563b6a064c00f1db603247908f7f1dde362c27784f303a6076c27884f508e2109c20d842f1e5e3c446e881b303160e8477f874788fa2d541ac8b6887433cc41d08e4f04fa3cea064c0c91dfe003c1cc8eda8193362c6a08031001e3b6c0648f3f1552074c0ed84f1067e02444108f2f1e423c1c20d842f1e2237440d985f508fa04140c5891307ce01cc3f287469043003c76f40c988063c2a007cf3f001e100c774400f801e010c70d400f9e7e151c1a687dd108e003c2fa80c90c3d17ee5c98674819313bc27986651ccd003e0648f3f0a8e0d343ee88470fb21ebc3f08aa919f213cc27284f11e220d248f58e9b001e37446f78f20801f17dc3b585470676208c08186210c3e079c0b485fb05520a9c25384810282208441287b70f8e1e049f4800f2631032679f8547069a1f7442387e10ed61f643d7833b155233e427984f1244a3c441a491eb1d3608342fb94031e5e3c846f78dd11046040c30f81e703120a9c06484ad0c41032627784f309ca13c427a8cd9196e051c13580c9102e1dfa6f7c41f1bdd500e79f87dd108e1f843b5854728061acca0284191e41501627984f1069247ac74d84ef1bde) (ReplayFast.packedGroup 6 0x556e2528c9aaab3153c2ed55578aa2176aaaac57106c551660e69458aa931464aa451d58242323a59bcb3723aa2d1aaa9c06f24495546387846517260d242eb4677a69a19daaa7cac703ce2d22aa6c54d0bb5552e38b87090e2a1c0499e85db2a93146c2f0551f8a4e547aa9cc7170e121c543809538aa8f33bca2d8ca4a27344e48ba836d22a555162c38fb322a20dbc89b55438132025c0f15541809a02f2a5ec7170e2a0a4c14a94bca3871c5c38a953529ee470aa9fc06906cd54f62da8272aa77027c0f15539a43e08e2a9bc5690ae60972a26c02302794e0634d93809b7b0bb46de48e189ce51344704c2b894205a48c84abb895a2aec61555358b6a09c23a8c75110b94dd600d80dd25f12e4e5c98464856b14cc29882b505664dd401655338c5a184291fc121247d1ee617387b8aa63235c1738974aa5f22841738890a72308441078213272154b62b8946caa530d64a948500aa5715a42cb5529a70a4baaa93c01f06cd54961078254a90b149429585e09b7b050c32481f10e5221aca4287cf102e218c6de54fda44a1192a72c3590889053616b82d5029a08d25c9d4fd08c51ee60f994e517261c9c3dc5523827e1192a90c46d2a1318ec62a503986b2542481c551f8a5a1782a8ec3ef0716124227ec1f309f9546e2d585caaa33083c10982d4aa2f16d46f955158ee6219ca89c5870ce9176e2b485928baf176c2eb55118e1e053aa87c71d0c2e19c2a86c4ab024213ec92cd25902b9542e38b871510da04f2a84c5032075541e10291de8c5f060418d445d844611720a7c469029d0fb6384870f07da18bc30855018b0e5402a20c223294d4d7e025813c8f271e4c15444618446097222ec2af05a9053e1f6846108ba053c1b3534d86920d1422e41d1a6be088c0e847b98f7231ac9a69440aa0b0abc16b550390064a72a80c2e1288153fe25e8490a9fb0fb423c54fb818e4c0a8a1c211041e50d233bd19508c519ce33b86e90ce544867d0914306e64482a7cc4c9092d48ee0f684ab2475052e231814b08b953de04e8272a9eb0754232530582824c12a79c0cf2607051c981487b90f60642a78c2ed10d54d1e9a39272a6070d643279302a9db11dca768478a9df106c23254ed87d6351aa75c12103294b260bb84cb092d133626692c8a9d320c43de8282a9cf0bec13854e58e4e140291dd23b09f5538e15591bea9c3051c22351c18242470291ed23d24cd537e3938bdea9bb0c2415b82c0a873161ca1c54db83961252981d3030789536638787010d11314e17682df18a5535e39482ed290951861769460a397050ca6191cb02c1535625686b4a9a707cca19414b82960ffaa68c22304ad533e0a092fca987050ca6154cd994e4f4464e42c982820b22a65c1ed2541532624b849102f6486aa63c58703da50caa62c54d04bd530e1ac94c18c921122a5fc72b0a01452e39584f89f37452c7cd54bda8ca078aa5dc043069952e616082b1063552de4368152a96b07cc2e69432a967192c1738674a8671caca1985008ab3190c2ac54b1822a078aa57c47907d611daa56c44308ed52ae2b3835ca95306040bc83fea94f054416c54a588d61a3aa51c0430429528600e8084a93f0dec1e04d858ace36129aec30904e14abe41c880309f2140424d81b9255d46ee0f5886aa29b207c3e6513382d24d749c543c39f6244cc1b7914c832f0f0c8dd8386832b06540da8196a93b119c76d549ba4d20f62a4cc69b095a49c2a4bc36701ba0a62a0bd47d00de505aa4ac2fb0635524e23c847708321192a48c1792315523e17d82c0a91b0bbc564548b80d608daa44ca8f176a0b7c5cd548787ae11daa42c1f125dd51be04c946ea9070184232548189921b923d1c7a310a951fe0c08306a8fb01bc11a547b99f60cca8d3c64b234e4ed2a2fc0d928bd3e960f8833319f619d27cdcfaf1f4a3e6aa32c1d728ca0a62a3cc06d08a60da27dac0771f6951de5ec9457176951d63258141242951ce393947183e6140278bc0111e2d51be0cf80bca8db0f2c0378366a6374c6c3ff546b86b24a4c22488130fd551a615c91bea8cf1c0438786390b221a223f7c7ef0a015196180809f25f1518e1808274a8c307c4a2b45fb83f217eaa2fc09b0531496e92d8500a8bb0d64224545b83f2515aa23d44728b3077407e54578e5e4c948bd545588da0f62a29c3af0dc951463369172a89f140c1ec544d8d3a4912a25c0230179512626d86e48bf717ec28054478a36146438b942901fa3cec06a85e0a88b10a423c5443907213e2a20c64b0ce950fe0329212a87b0354a1dc1fb017203f2a1cc7250c96178c33a943790c62132a1ac0d5053150ce41b884f0bc550be5da8bdf05da2a3aa15c2930bc10ede1db812aa853072c0eb80fca843050c97e541d80ca0d9aa0cc5f702060aa2a0bc5df244950561e985e0a8230f2c912540783f603f2a02c1030e8d3a6e14982709b233a6c6c8524383e6490a97ac1ef25e949060f49240a34b16cc8d24db38a7636ca716c49d1c5934860208d2080fb090c03e44fd8e3a13f29e8c49f27a14f7601f93dca7cf4f9c8874c2b83da30aa9c0c72127014ed60f793b4a5b71cb496d492ba5ba24aa930c56924c123860f688e09dff07dc77f4e278942389aa01c03f042918162048604a7f300f41a647b589421ed231ec4db0c7948be0fb922ea51f)) (q (ReplayFast.packedGroup 6 0x103c20b90deab7317d431055ad9f1e51b67b2827b1ef9514ea3683b102361c2438094530b3555ceab98470a8db0ec418a811b0e121c0438783d72a9e0ebc1d586e510fa18d415d857128da11e416a95ab90e2434aabbc5692aeb15342cb530b9a8e11da86ec571282e4c2a43ec87d1f1a3e141b68f8290fb21f41b8837321b94c2ea1a85e09c971cac725460f97b248e45da411ba616046c30793d8aa6f3e24870836f21d952c67f090bf84fe419a552c2e115493d4e13c90be9aff3d4c6bf8f70a61703dc08d83af0c1e1d2c98552f9852654f23a5c7010e1e56323a1c2132aed183e08d954f07ae08ec35987090e021c3cad59537010211e423886650c6a519cac883190dca0d542b48253061e529ca5882870bbe450c06a92f9286a50740478023004e483c09e92090c1e17bc3a195532aea542c3a595ad1b0a1e5c3ca87df108e480c30d9230ab5b09fc822474b86763f0c7dd8fdd1fbe3f2410480430b42041402e85670e95542e830827f1fb51d0e879906d1fce425c87e9025067a082401d805d1b0a04143a154b18102046caa783d301e603eca42950b2962559aa9bd5ab0e02046caa783d70e120f4c23c86350dca0e9ca9b95acaaeb437487490911b0a15043a8861aaa6f54dc12a9575052656ce9dd95b52b6656de7a5827d1ef956d682f8fd904f2429aad6d5ab0e021c2408d83d72a9e11e431a86e5099254dc1e99459290a56b423855b386de3f6c13e90a8ab5f09f47eb55ad8e1e55d4ab9c465245655ccab355ab82361c2438095ab28a718d4a2955ab82360f5caccd54f08f1183e26495670c1e0ffaac3c60f2ae555a62a28214aacf1b8416055538a8641e2aa7c7090e0251263209448aa67432c866836f1f014eee9dd90e6a6171c24380930b0dc9547e853827b20bd53be830827b21514e162258470a617556412f4cfbab0e33ea977c72b1c21447e3968e05257135de9c2917c985b0b9c6164b3388f253bc23b4a6fa23e09fc83847c394de2cca3d5c7c30f56395267dd5612a9d313e3948cfb06652e4e9e583fa94df0bb45374b3784c63952472d4bf0b0e38422eec5870bd50fb60fc81f111c90a8e6bb8c4f05da2aaa08dc701278a0f5ca8f80d5023601c4151802707da5644129830f25f10fb62df85cd2b5a009c187831925f2561c11192ef056b54c4ab442a3aa3e177c2ee811b283a03ec03f807101aa0eb48a185c907ae1c049e285bf0e121734387920908ba18b418c830f056a5644345857d04a650d497c94bd00464d9409f815308d2113ca9982a307da47542f3884d10921dbc3de8b37172655840f38ac6972750cc6468ac7024205721f6d58726150ad63848701075a1724a8f9143241218b418c870f08ba177c2ee811b283a03ec1d8839d07520f5c9e285bf0b9a553415a81d5092e2e4cacc956307da11e25c9d54d0c5a2e4cad483ed88ee113c1f682b9087d2e4eac385bf0b9a11e4ab395b2856b177c2ee941d0e1e52f45c9411baa3e03541d8839d07520eb48a185c907ae1c049e285bf0e121734a1d942928b203f424b81e52aa615f4aa68635061e046c15a95aa82371c2424b85ab0b7e046c052955d8526095240dc7c710354756ada8ac923aa2d2a985d58b2b6611a4ac995ae82371c3c73b92090afa1c242e692f9044a046c028811d02760ae430883db2b6656d4a1985e71692326c62e88532aba05a434e930aab6b2d2c6478c9d193e05a491d55b3ab16564c666945716f2339425290d4aaa7177c2e4870f2b2209641499553014a56cc904834908ca11dc7cd55b3861e177c2d5870f04ea4be4aa98b93972656c623b95a6ab5f515c66e8cbb06b24332ad6d5991366161cad5c8d71366534c4d742b5ab1627dc48c89eb094248e208dc7090e1e482401682b50c22043c08d55a9a206559e876836d21c1547e38085ab0e2e1c2438a83d3290a547cab385e124c2487c12b55a79fc2419c13c90acaa671c243879532ab4b1cb4199556b9fca19b47f45531aad60bb4a9855a38206024aad0c72d0bd147be8f7901cab3f07c40ae5457989a0b7c57b52efa8ae4bbc4fc94391309558e86991030cda441a977ccef189a2bdcab1814125dd5676131828aab37083c12d559995963294650959783e64a5e3959296ab2b07e4ac9c72f0a02475c9d155918e021c3cac7c6350d11563631a868aab171cb42f29589a5324ada73bd5191ced2bd6a8c8151294e541457a5587aac207c40f58a7aab0b1a640b484a7090121ee43d86c496672ccc16f8a7ea96352c415b51c7a3fa471c98c4c4f9aee313aab4d56911d9560e26286e4ab03185c2548c7899f733ec339557f82d2490aabec05d043d4aee25792baa3e31c748f8557b80ee161c324814328d552762758649242945de25d949ca2e745cc2819176942b07c40f38a14aaf307e42805577a96200b2abad553283a0952ab9c11907fd55c625f86e4a95754fc2324a3780ba52aa507c045010928165078a0505da0b9c51b4a0f949e283c16f8a3e8bf71ca42fd556f821e10daab6c2af0c2129be53982e114dd55aea9882e1119d55a64da82df13114d1e2569346a9631c5c38a8111296152460be94908fdf1fbc1bb55678a5214bc2f055658e520cca163c141058d558e3938729193d4fbe55682e11591314e62993ee9f4b1ca47d2556183f207b40f98a72aabf08a4592555d991a) (q (ReplayFast.packedGroup 6 0xe0ab0fc18b2c36202c259561d831612cab0dc4e909d604141f156198706585e3f18826ac2b043c0165613839a117ab08c5fd054d583e2d08386ac1b0ca432b8718ac1301bcb04560b8caa1a227dccfb9047158262bc8366ac0f1974231538d86064e32b02d60505352d6e1ac8cb88c170d645ad46078c16181c38c560581b209d2300c56f046d17fe30085ff0e3154760f480ad03254b16353951c8d7f1a6425186bea50307d49624eb3819e4a02758ceb31d62078aa89c72f03f20ccc3e788630c92544ab01c6530ca214d2b00c72d0fae1d8c8ec55ff8666070c3e7876f271d4d160fa82df268a4ed291bc739246d57f62e785e8966307d4598527f83ea031c39685cf24fd2cc659880eca983050ca6055fba4d211da9c7c1ef271d4a5694a95a4abf31cac24355f78e621b92afac6f50bd557ce22c806d06d157c632a8462a20701349f550a39f12440c1b990e0a09b428c826824b048a4112af7c3632aaa57b62ba8718abd7033c14755e9a67a164aaf3d5cf0b3557962b78254abc717d400655e186de43a2aefd0d521b21af486d55dda69e0a7c2ef9554abb741841b88f64abb31834016924d00c60a7aaebc20f054157561a383430771574e6718359198145d60fa918ca2cf161c2e8943723c945760fa872d1e1646323d2d15d22ea11f48b3428f8ba217a43d2828e8bbb1c942ee55d187ba0d648a34123807e08548d581228eab154c3aa85caab9f0954ae6c56f0b25572e29285929f1b3e3487055278a52549aae4c5cf20554b3696680eeab8f1494a9f528ba516438c88684172041571620990deab871a6c0da55bf8a32148c2e550a3a1ae428c82e5437a86e17aaaccd0e306e63e2a9d4d0e321f6103481052498b5a172a472c72511c91e9e08e9248836b098c39685d1036a0a340dc81bf275106d63d391e70f7e1f2c17c81b5256d157e2af800e825b152c206810527b5049e0968003024d56462b68596aaa715a4a1652ada55a3f92a82c2e905ba2aaaa53c72b0e42329a5a3c4ab093a2d1aa41cca3094e326aa3ecce519e2129c5bc544197ba129c58854178b16179a9dbcfe504f242c2064c549019101f6019807ca56307e49585189893a46223a5c5b50e954bbe2df9552942b07bc50a52eb8cb6541222ec65b08b9480632b944085930b9c16451878baa4baa74dc5b51d35133635184cc90ff1984a53474d8af251f21efc6ab276d0d061a083de8c1f13b43a64573a1ae56fc865411b80ca520a07ac11b0c1e4f0c8c380f50ae644147f0827d061e21fc85640f587ae03d243fc5b504e903d62b9860f10fe046c9e19047061e03d42b485970a36425613a90b6a0b34bbca5f5051a7ca436207ac7090e0215cc18786e50632046c30795a127861c5c38a804501ea02242649058a09b425411e906a90ff5644acc857387ae21fc08d860f062a03dc07d83a92aee56442df870f21a615cc4388b9d05b2011c0ea904d0dc606cc90045738ae6505cad4487f87ae046cabb90510c1e0c5443f55c18c8210fa43fd5772b2216ac387957310e221fc23b94a7237e0abc2b985c90a6956fe1b690cca0a3046cac885bf062a435c1eb85cd063233ec82895478b1a162caa350a38482423a826d0a30496091482650a3a10608f485155bb85d20bac571525983e64962ad0c015003a0222844c5690aa2165a82cc183244d3f4e7e9827f04fa41627e9cfd304f63f1a802c2510f361f3a7a9d0891ea64012ab9c017003e0222aa7c065278d51de0329224a8a715a42f05447991a2d0c2508c8aa8574dac311529982c24a54198523183aa1252414c34d0fb712c4110c8290fb5017602e8220a3df56ec8f79230a5174a2c8138411202d4a2e20a841321d1461e07b860ea1bb4424877836d21c542de8c2929892271cac489914aa14307cc46b50738ae608ca816cc3105c62b1a814c72b251617a23a5c5732855183e1eb902d0c1e40a4ac885690236165c28e851b0e96514ca2c90b707a6437438087090c6a1b9438790a0a053046c2cd8b908c1f0c54816945302361c2438085cd28b241cc31a95910e960c6437285690b2e126c28d851d288e183c0f29029230a42de38487010c6a0c3c372870f2a6a09d42ef801b244a4286aa784c92ae541ce08d859b28a640b49f393d9062a40b408d90730936183c2c38bb724722f6a839c7090e021b9432084789ef701ec5644f719ef641cc85b8f709ef7428485b823d1ef542867cb823f214142de124824320a53fbe8398fef04f242da8c2d18504f6461a94ccfe720da09e48595087861e54d2816c3d7205940ae81592b6a05b0c6408d95772b220c5481685bf210e3d8c900c5cd285e33ec8145087823655dc1d4907da1ae432c1b98f80a0e301ec0b05051a05251da6e1c1f11b85411e320863508f140b61d4811b0ae6505cabb887ca0574a64ad05029a0524a5c5885029a52e4b645d9500b9f86401c7cac18b20d13de683e900b081e421a7bad029205a102c8154f6f84923dd27b1d0471eee3dbc7b182451ecd3dde7bb824b047a3de27bbcf771f29411e823824f048609248285047a13e411c1239070a13f093411f909ea233444c20b90249eef09047bb4abd883e2af288bd2010a92152c8745115a22a105c2069118a22b445c2079114ab7b42b413d91049f1b441c20b901e97232e4459acb351f1a092c7b255bba462) (ReplayFast.packedGroup 6 0x1a4c35b849111860c2c45b869d114944a61a1834506924544894840522915b7e44a96ad116d5b3eb5a83132d9d5b76b6e89f90e5627f2b6ec7250e4e27dab6dc9ff13922804477957b13cd4d36234934cadb30d0c1a4813908713fbe2e18feead9f5ad40138019017a5b3ab6bc343069218ec21b56d591f6351c48856d3804e14b438486a504ea0a726b9c347069235cab68c5cf252d5b3e1a183470772147c29696cd862a172ab65d6cb094e12b44f456cb922e127c48a56c3ad8612bc25689d4ad87243425489169ebb3d74486477d904a1df4b61534d8caa4d32b64c3450692192c32489751a8e26a2b63c139087d5b163208436ad874aec46b56c189825ab2b5fc8e513695ad645496b500ee235ab5ac8a92d6a26cab5ed29d13515ad68b289a5018e5ad44d781f701da5aee3af88372bf15ad68b289a50b9e031cb5a80ed0eb61d843fe8853253a17744d489b52d731954235934cad6f58f44d556b583de235ab59c47d1f5958f61a383490d4658f2b58c4cb2d5945962ef9164ad5f263c34c92e7135545961a2834701c20f3a821c34306923eac897840f20653eae1a283491f560db48a3840d20753eae8b2840d20853e6639796a49ebb231401083430032225404280771ebe3d747ce840d1ec13d7620484051eb93d7e1a183491ebe3eac2098f98ad5b05dc9b756ab86860d1489b8f9d06e2449ab54c345068e17342e783cf13755a861a28347018a031cb5056a7868a0d240a081432d45001e0708006ad4b45d43e98839090d5a8e4be8d4713995a864dd800712b159be233966ea93f0d64a2e84450a021bd41ed883109261ff4a4f569f85de0bac566569d80ca5a44b4c569b89b610fab4cd369244a0a7ab4bc71909125a2ab4ac5532ced5a4e1558ff2ad230f4cb04568f83e607e4564568d8c721a32b45c60707fd0b6e15582daad13172c85b531ba636461ab43c72b0b0e1fbab42c1ed094248f2938c4ad03da49c2b41c7310d121a3c3198470ad030f4c6e6567fab7e0f4ca0e567d8aea1954a05567b8b5616b438c567982820b9c9e75677a41214d42d8829caceb16ac2d892b2a8a3180c1ff46318c4a18c429a5001a8a245ba7fbcff7081640021b5c5750caa0daab39c4db08812b062d89672855317dc15441c5838a2b02b39c9ed04e2027414f51fba3f6049a9e4c0d5053d4c7698e94bea3eb52fc41a87ed279117968fa85e4ace3444c7f4827d216959be26887330a1959b61e39608acd7149428e8592acd3018c1298088accf1da409352cd83ea02b4966566585ce50e2899c4a722654cbe16f932eac2b10449fc55f587ae0212996c4f326594eae292851d0b314ce62e19028a5d30bf415b528598a62bf2077c0472c2903a607481b901dd49de39287cf0fa2218c42795f50ce92ad619081410f01236e3918169094e367a39dc0c724ed0e3e0fa80c7250a3b7a102d2b902ce4eaa0e2cae1038a28241898a77071e2a6c1028adf25d22b9488a8ab4840b081439d91df15c50e3e0e28a09062629dc39d8ae3071e2b9497488da871f1cec571838f11b7541c56f438f8e762b8c39c831314ee0c9446d88dd2cca126c2508add09e21a8c99c86e50c62189490487190caa580c1c794c8a6730c4c53b966509422b7435184f1038a2824056873b15c61ce419288db11ba16fc2e385c92672580c56785df0e3159960e28a0906264aac53b4ab586162ad239dc1c514122b841898a772cca2b7c974873aaccb07145048ae1062629dc05681e907a22b3c06385cf01d61d8c2ee5663818a03aab30d5bf0b291e8e14087a30bc907160e2873b862a2b920e2cae10b860c4c53b871f045a4f1454d873b0ba22b7c18484ad038a2ad2960c1b925822122a9dc26f013a54ea7c0c23d047e3e027b7cf6f211d597e31a868c9c2317443958e112bf14bee39593272bf144560f492fa9eeb44547ba565dab0e351ab08c1072c21024e0838092acb7173c98155d78b1e164429a54b7a96e078a8bcc5430a7a151c8bc548d85d652328a7cafd05d23292892d14f224942e6291851b0b2541de10895d69fe7195c16b4fd39fa642e483b82791fe559660f881f5141553ce2ea94f2acaf10fc238565589e613d4b254d4f84a6353a71dc5491c7656e28a7d14f08164512b29c105081e0f9e2fa83e6aca312b40f68c78a3af57e48eb95a4ac9f128c440481f839a4772240c6e90dce0f742238481102b207c40a46378c6e189c29a564d857646fab25c56d06c55926264936482f705fc0bd530d8d864c34ab24395ac7614d41ca8496ac8f3c4c2068edcac8b15b4a055457a8ae327a9abc4af26ae4aeab21c54f0c89590676e93a11a8505ee0bd802cac7f2bbc8d3c2e7234d32ae2678caaa5cf0604973563d89921242b1dc6a70d5614d2b1cc40308f158de27684e909ce32dc2338caaac6b005c014813ca89b004ca2646598ad6196429a563388223c6ab18c047264558ae0c587f71ae320ac259480f809a46622d4c80f10b50e266bd962b1ae233f42929630812b13b427480950b520e22b18d40d1b01585eb1296172c4d58be3c78e1aac5b007409e562189da13a4b10562b9af635346b893d51b01589e27484e72c4d58a627484eb0bea0f82405c4e909d617d4203962910160f82b14c4e909ce1af420384b0ac4f1af4258562589da13a42d08380ac47092ca0156218122))))) (q (q (q (ReplayFast.packedGroup 6 0x31c4574ff793b2134c48d4ff589ba136c48e4ff1a2ca25624cbc99725ce277a77fc6990e461b0a76ad269031d38ae0568d9e9a4356f483349b783b61c62289c0430a96144a411cff71fe1144e2898822936b152ca5149b3a946102c9be49af8cae0b524d5c0cd12b126a63f88d56934f0d0c1a295a8934b0d0c1a28349224a0db48b0840b22e10fa627584e907d10bce33282f2931f021448149758e422aea4a8c93506b224ba489c2550b2d240e1a183452a6d235e2e885cf138e22a68b2896c8e6b0d1c1a486fd0e6a12444f8488d8e0e1bf434548518e6256323bec5672af90e961d28d848aff0d0c1a49031226a4104206916289ff262c6a389e689c7126c256849f2dbd0efe2df9184868302b4b31418f831e26dcb5b80cd12a20d044d280cf0baa0efc4d784e3120607b42738323068a0d240b484a109f620c43fe91870e9e0d6409f89a908ca26cc32a96be86830f4c1a044e38682138c0c789b709fe03344a880cf0baa063c4db83bf135e0d048e689b30b7e1cac131933305190efe1eb8341831e26dc0668951064622a406289b3077e029c2bf8d73135613a442889af0682240c0f4816907a203ac3c189a50eb61df43fe96bc868321444d783bf014e26cc454818f136e03344a8831106824bc44c74851831e26dc2bf8d7313560efc05380cd1366254445480c503ee3bfc07584a10eb6240c8f391f704c613fa2bfc3bf014e26cc45480cd12a2126c2bf8eff135d0efe1df80cd1152063c4db89510042009c296801904e602b448188d7010a0c4403b898f0b07098c7be43bf831e26dc1df89af097e26ac1a383490b063f7423e8fde8b070efc4d78fe30aff063c26a89b6877f0efc45480cd136607dc4a8849b0e564c9c93144ff8622263a1dfc8a903ee03344a889b30ba257542df9296831f063c2e189b286ff510c422418f831e26ca1bed44310f1063e1be80cd12a217440c7891312050df61be89af21420df44d7818f12065ab44d5849f019a25442e8902886fb03344a8834109fe235c4d9871f06fa16fc1eb88a925aa214c3b0930086fb063c48189b30e3e135c1a080cd12a257541eb80a71152170c990434191ae07bc1df418f86fe26bc0c781e9077d063e1a0818f136a1c742c1837d019a254419196c906fe26bc42886fb02ce15fa428c4ed07a226921a0c3410b060d241a3898f25ce26ac0b4818f136a1c74b6480cd12a20c8c1be84e90df615fe27f87810efa15fc4d4477d868a0d246a389750282235a2c1c34706921a6cb57437f86fa063c4da871d2d9203344a88323068e0d2427381ed095a499c4188839108a4ad4b57437d819a25442e889b2831f13fc0c789af0e420df41bf89ab269a26a40668951064630ac2bfc14311ad13fe0668951018a033c45484e387a626921bfc37d269a26a40c789af095a1c84066895106460d141a3834925ce130c4c7849126de059c38481d7079e269406791cf11ad0df60c789af134e0df41a4834725ce263c0b388d7024248ea1bec9a7031e26bc25681ed030a1acc015834300320d141a489ab09c60df44d48d4712ea235c09e8141024240ec819836f2a190df625681ed0e424a3c99f9266831f5ae44d4837d134e12bc1bf89ab031e0efe1eb88a886ff06141be89a72d7226a40158019068a0f4425e89a511ae04f4090835920750df623684cf2dad063e0b481e90efa4a3a066c0cd212a44c411689b7031e263c34d89b31206170c93883d7135d0d060f388d6831f033484a9131045a26dc4d9871f06920d1c97389ab1206129c2e1938b10f220e41eb91fd135d033684a80cd0e6a4f12066d6b7031e0eb4898890309fe26bc0c79165134a05a425081ed0b7e13b41a18345069213ec418883d10a226cc2e7872b286615fc2c180cd225e3b54893847f077e0d6442087811352191ca9140cd90a20df41bf84a103da13ec41a876f111a0d141a4837306da451c99b83b1038603347fa88d702ba02bc69083410fb1214625081ed09f620c440e85bf06860d141a3912b228221441b686f1286626ca27fc3d72129063e84a83d7031d12fe25f8d72831f44c448189af06860d2427f89a709b657546b980a7135612840b489b30e56063c08e95c089ff13fc8988903212a0354b6980a7135e0d1c1a483af1366124439582cd135513fe4d79131120612ac0f695d5099226cc4d584ff02d220cc3bb88d7024238aab5ac4711ac61192489c49b09ae244c4d751cd86860d1c05c84e1077144c6013852d22620c3413a5131a12a4acc28f852d01ea172c05c90b6a12b5ad4b679095062a44c424d8313123a246493491cd122d5b9618988faa12b5ad4b729094adcf238c97388d2a12b06140138019017a147c2969094adcb0c54b5a56e3868a0d240a081432dc32614a1ccd4713c144c6a1c88b92262135c44a5131a262009c00c8185017a147c29686b3212b172c18480270a5a4252a1cc8bd062622540f6849b0e56499c419877710b25b844528349068e4b9c45b816903da126c0c893b128715b8639581ed0936059c0c892732873230c26d88af02422242939c5c324e545a64508d471165454639384f8a2630c54461486186860d248b49161080a44c2185c8bd0b0e22b42e784ed068a0d2489483591166351c450864b0642161c3928021068600641a28347069254bc4488085287252ccaa288611082) (ReplayFast.packedGroup 6 0x214481846702c619d41a183492d8204e426984c7087e161439a81ef0e7f0f44456473587a22362362c02100320214481846702c6043433a840306860d247fb88ed123622fc09c81ef0b0a10fa33ac71f0e3a27f22fcc8bf138e03144544585ad82131c2fc858481cf1d6c07345858c2616143e688590d820f442e189c48c2b13ac27489de8bf30c3489345d38b0e469a2c2c313231a063a263c02100320214979828986860d141a4828906720d64263855d0ba601dc45e8585117d174e1a18345069223b447585858b0e551423e91488abb0d141a48fa708fa3e8a263c8b713d6238cabd89ee867314c428f852d0686149c1a2834911be279445989e313be01dc2c396b32a890a26298851f0a5a149c1a3828906b2237c4f288b313c601dc2c38fa885130d0c1a283472241087603b81ef23960bb476a410d80aa04344fd816387ae230c1e8821d08ce5b6a086c055021a239c4fc828911720ce44b283d31386033c2ea816286731c741a283470692459406689c3055213b43e587cd10b227dc819833913d24b9c2618491133a4dbc38392b503aa119432489e08673129c2e1938a85130a240b182c9a06627da154c2ed2375058e38e81e72dc642841a2834706920aa44f484c326de12440b181d50e0e1a4c232949d13c10aa638e81e72dc642841a2834909d21a640b481c928ea21144c2864928710a2606380c52061087648180210a3e14b400c80850b96064607b93d8821b06140138019021a0f5c05e410d8a3e14b42e58343068e133c1dc4057868e0d24b73405580ae161402a810d043a0a24066818f095a1c840f6926710621ef40c8896106120a0c4cc4191895a1c840f6926710661ddc1a18349098610fc9b7811d02c60642144c4ad0e4207b493388330eee0d0c1a3834929aa0bb44f792e7098626843d3843e843b12b439081ed24ce20f43ea821d27a6063a10ec309095a1c840f692671066216434c86c502d22aec41887bd276209f498c899e82db0d141a489791a8e26f20b5c345069245a202bc58500aa12b439081ed24ce20cc3bb810d00ae238c34c84ad0e4207b4933883310b21b142e188ea80af0d0c1a3834925ce130c469843f02ce04740c84055821a0d0c1a4805502da231202ac10d06860d2402a816d1235015602a876f106a51ca02ac585021a0d0c1a2834900aa351c02b816d09ee24440a193cf00e211dc48140578b0a147c013852d05da03340c7831311ee246418488ff04ee172c13185c32165015602a82e72dca0ad202ac1f30e420d0c1a48057087e126c933883510c60154b3c84dd11f5015e08e813902be050447d405583e61c84273833906860d243db805502d60a240a0864b059252cc9f4815f0ce20834081853b048e158c02b811d006646cc21f876509361e443d7878724ce3cfc10e88310ba64ad2144c343069223ec0b6c13909ba10fa0b5c5f90c2a19c202ac7b703e60d0c1a2834900aa057c0a088fb027201ce817836f206d01560f9872109ce100c19c834306920474019843f0936499c418883d00aa040409587650f5e05ac39a816f02da087444580730e7d087632582c9055219c20b5c339068e0d2497384c711fe222447d816b26524fa202ac81d093600cc2018347069249e439a92e7098e23fc63c88fb256a19d41648ab527d20a242ae810300aa091c10e812b0ed21e5a39ac343068a0d244c194b306e20dcc89145858e6a3fd41a383490b0a05a40b389f125ce268a2c2c8ef03e6280439387350936499c41a88630f6e1dbc086840306860d141a4917f023a047c91991cf0886351c4c582e7059259e4a5985850f0a17dc1b883730c42448c70a8856a39f13dc23b517f83e61c9c24d923c8e6b23bc27f8a0103e6043427b8343068a0d2421b843f023a51cc41a876f02be0b9c985898a89ff0d141a48143028213fa086c613021a23bc500873528e620d443191cf0f091cd60868a010e4e23bc0f986130a3e009c296891d0e6a126c2149267106a218c3c282ed019a09cc2e58d208e6b1c9c0f984e7068a0d2491d80cd031e25c4191926310ce1e14173898b1a8e279c0a1947310621cd461580bf018a033c46189c922fe4f1239ac32313e21cd49b793c502c6230c062874ea4c720e4a3947858e4e0d141a48784a4771c9c0f9834506920bb4a3d87858ce21e148fbc64b09fd04368fb923b021945862c389869dff0d141a4894b1a8e2572491c345069224d46a3892298f30d141a486490c965b52086c61318f21c8427b84e7068a0d1c1a484ad2d96231448d92e726de12440f988ff02c607540eb87070d261c2418f83cf08ca241c48881430c92341c47b80cd29e20bb40864d078baa341a63ccc79031e0d1c1a491610d261a6c34c84910612266263cc347069207e49328c79106620f4349869910b21f542488eff11c548ee309849b2472126c0c784c322c20c2489351f78c261374b5691f7093e27bc4719461230947de8fb9265230947deb568721106620f442c87d523ee07cc8c28effa9e23bfc4f751f7ad5a238c34c86c2a39f0bb48c2c313031d458e4ef8d4713054586b288c7903e623128a0c317031d44c639b850ca25f1cbc39189fa81af035c1e751278d361a644cc50a1863a0c8c0668964a12b0d648c3504193d24b9c4ce503b84e642da24cc49913d140ce2e785d12063270c8b28964a053)) (q (ReplayFast.packedGroup 6 0x110c3928587234e05b227cc45f06fe0a2402a802106860d1427c89bb094a13544e292f30b0e551489b93891f5513e61e8837e89bf0a2402a8345069219a222fc28913d61c9402a89cf06fe0d141a483d709aa0f4445b92f31382161c894835913be351c4c191a711c50dfe1448055068a0d1c1a496dd09be275c4fb89eb231212744f18d47130e0dfc2e6860f019a25a42ea89c5079e077423c845e86ff0d141a4918913c6351c4c3864b0d3a139c24e831f06fd137eb6e805509be273c4f484f9138245941e989610f2e22da27cc4e7063e0d141a484f9122a07b40b38a83107a1f5495c80cd12c2033c4719243156a458a27cd141066b55e441e87d50669137eb6e831f051213a434e84df021a40cc420884909f117e61ee94e089f340cc2ee44dfadba0a2402a84df09f20f4c2fc85cf0ba226ec4aa9189093a03340b6860f85c21ad22fcd6dd051201541a283490bf2183c334c6490c965a8a307c69d09d20c7c42088e110622434abc91408bf35b7426f84f90abb0a2402a92f308f2240c07b93d90b0e0eb443044f98d3a13a418f828900aa22bc8c4849d02d6192c27c88411062454227cc5cf0ba222b48b2889c89bf05bc34e84e9063e0a2402a81f72bf220c426f86491c5a13e226fd5f9106213a41448055068a0d2426f89cd1a8e25f432584f99082173c2e88ff11375137eafc883109d2127426f84f90c9621042e785d1137a45944ae44f9abf220c40fb855d1082387433491d70f2e033477f44dfabf220f441881f7068a0d2426f855d1082191c232813f0f02031406384f88abb173c2e884f982da459477f44dfabf220c40fb864b108217342e785d109be033417091d689bf57e441e81f7068a0d1c4aa83cf017e2ad446644d1868a0d24324864b22c50a2614489f913fa137c4b684d10f2e22fa268c4df12da13e441b884f1062479c26889ef13fa235c14496dd13f20f4c4e385e91caa16fc2e1827d14020b348e6891a89bf0a2427c96dd13fa235c41b884f0bd227f427c883d0faa03342e18a0109be4ae448d44df89c2137a27cc28913f201544ec84d113de1274b6e84f889bf0a244fc805513b213444f7849d2dba13e426f8837109e16fc4fe88d705125b742f444df851227e402a89d909a227bc24e89fd06860d1c1dc80a70172452c45f883703ee1d7c075859d0bf1134626896b11235134614489f92c7a28041a4834725ce26844fe96dd03da170c9a343398e424994936938a856b015423c428980aa2764298851f25e60a243228a01056a27bcb60891b095e12f4015834300320d1489c813d20850ad61448a010a62147c02a864525e627640108343068a0d2425188ed056a44e482183d727123ed445f42b58042006428195f512050a261e889c709aa12fc97989fd11ae008400c834506920f5c15a80851312351c14442b591da00841a18019068a0f5c45f808500ee0ad47ce8fa706da3eca15ac3d7117e07bc0638141064212fc4f784e900aa2764252891b062226840b7860f0e9e11f43b692ff1ebd015602a84c5067227bc27488ed0e6a22fc0f782b5019a063c4b68323018a19c44fc89a308ce279403b814301da1d6c3a78169062e246a15ac33911da1cd445f81ef056a271c8b2896d13fa4adc03b87d30ec21f5a15ac3390e6a22fc06384d1056a27e2268c3390e6a22fc4768055098a27bc0108019068a0d1c39984d112322794042807706b215747d042b5863a0cb419c88ed00aa13144f7834506921cbca2d82b51a8e137c4f2957f12351cd619c83d70ce227e2339c0f5279119c619c88ed03e619c4ac9818e8ce30c5402a45fb80ee228219ccabb11720d141a487351a8e0ce43b9832d056a0d141a48d470e4e0d0cabc883510c619c4309843f023a17ec467950111d517ee0fc83450692351c393925b027e050423291610c8e17ea338c6710ce6192c8b04735867201541a1834908ee136cb6243398a5a149c39a80550a3e14c439984d11232237c4f185870672008400c95f48673015439984d112324bcc26283d7068e22cc19c80771f51268e268834306925b1248cc3450692119cb09850c8ee71cd402a8345069204344f08d47130a239c17396dd13ee137c48b951511ce079c1a283491a8e26140a080550686057c08e86412d35035e1a2834701ad1cd622180550c821cd402a83430692136c23b84368e6b110c3b9805509a21cd23b9c05502861dcca6b89188ee701544d1876d0ee6219c40994c10c92246439482ed1b55268e02a864102860d0c1a489a315763cbc08e969a9577246402a49a385da24624ccc0c7018a241c8b288f692330c540c744c5898a35ca26fc4df06860d2432096c68e6b35cc010801907ae021497982890e6922e626d805491531c948b3488b86da405a444c345069219248fb47a7a14a417413d90d88f2f07dc97d4785868e0d2442092b50d324102362c5310a3e14b429383450692192432588df1a8e233a33ad0a520ba09e47eb45858e425a92269c1f90e424c948f944c78baa54a210ec58b23b1058e08690a12066161c1d0410d868a0d24324864b2dc1015602a8163021a245c09c89f7206627ec4fc871d21420d0c1a283490b0e1374b6c96ad087e11dc4f486131a8e13a434c83a10c9626120b1c3d7021a008400c80851206119c3628163118a2254488821d07a2241a0b1c0210032) (q (ReplayFast.packedGroup 6 0x1c7434c85310a3e015432283230c2e043425184ff07421afc43784fd05520ef4420864b059245b426f857e85930a24298851f00aa19141918617021a128c1d083ad22e504361d083230512185c38e830b09b213b4298851f00aa19140b18345068e0d244ce90a1021a4b9c4f484a30d7e11cc4378785077a0b241d6915e87430c2c1918163068e0d2427c84a3208213e419184a30d6e12bc14486170e3a136427685310a3e0154322816325e6175426889eb0b9e161c79e83a08bab0d1c1a492e72d8223fa27cc3230512185c27c85310a3e01543228021068600641a283d725e6021489c8503120515fe14483470692140c97991610f4915761a38349132d13fe79385031e6913f61a1834506924494281915289f30c8c14486170e3a0c2c26c84ed02c60d1c1a4899d2142043497389e90d321b0c43a886f10c61e14a8785d512ca033417688e689bf0d141a48d4700aa11d2239d153075a4552185c2890e4e13fc27c832309524544419885906161bbc361430b868a0d241858d4705120c8c27c84a922a220d443184ff0e4e13dc298851f00aa19141a1866f0afa11cc27e430b85120c8c27c816309be25cc18588d289bf0a2419184f90952454441a886310721c9c26c84ed02c6137c190864b0616543c17080cd0aba211434c80568abb175446644df86920d1c973898309fe0a2439384f9064612a426f915089ff0a24191861709f30c8c27b84d9077627fc2ae83d889b30c8c14484d909fe185c4e484f913f513fe26c83230a62147c02a864506860ad497984fd934a44d227cd165051225c41e988c313fe161c70844df90661a6435a44d9864614c428f80550c8a058c144834706920f444e292f31392264c2c3861725ce45c44e085030f490c8e0b1828900aa0d1c1a484df132a276c973871d139e13a434c832309b226ec8b2895913ae174427c44d9851201544ed871d06920d1c0b1899525ce273c34c805506460d241a38163132a4b9c4e784e909be0a2433489d686470c7419189aa86ff1f648da437d8646341a185c64b09f90b261a18347069244ac8ab840b22b50aa61a3915b0a0645620b1c16300aa0d141a4845f1a8e0f5c154873511b90aa60b182a907ae0d141a4845f1a8e5b04144837f1daa1a6c1969531059207d40f888908593185c38e8333261a1f3c251886309a2543a154c0550056006409e82a900aa2434298851f0616191414483430692231416488fb05ce3dd2164c2a90a62147c02a830b0c8a24342bf83450692351c23a416382c60aa4144837f122e015448684ff019a009c17a852d04ee185c298851f06161914015834300320d2416490bd2176103409e901285930aa4144837f122e015448684ff019a098c47b416380aa1364b5682c902c62752164c4d92d5a0dfc144805506fa273c24f82c912fa183c8c2437d85120dfc38e869b0c2e12a41be44fd85ce13f226cc49b05120dfc38e869b063e015426582c90ce2137c4ea897d09ce1362338c4cb05120dfc33881628d6b2164361467189361a6c30b871d06fb0df436144ff8d3607e4ac0416386fe0a2434d89e909d227dc30b871d02c5136626c89bb28861f4c42285d50ce22562164c28906fe1c7434d831f00aa0d141a48d470c2a0b2426f89d5139e05bc26c89bb28861f143e988450baa2564066917b05d60be4498826126a113668b283d312b222bc4eb95f90ba24912164c3450692351c30a828906fe1c7434d831f09b2278408689e92c9e1f24164884489b30dfc1448617068a0d246a382c30e3a1a6c26c89df02de560436181f910de03343de93091dfd1366144918906fe0a2430b938111c50dfe154830b051201541a2834913b624741bf8d4713ce117c4fd91892d6227c222fc3d708bd0dfe18582a9123a5ac4185898b0552247414489f109fe1ad44b884d902de13a41bf8889063e1bec3e393088d6b22248b280cd13920b8435a87cb066607c447746b589d20dfc18f88410b9e27fa338c0cd05c245ea1bfc34706921a4c34e8d6713e10aa602a830b0512059c15489db06fe27ec91f88ee89b317444ff437f85120c2c15484d906fe13fe39289fe89b30d1c1a486930d3a53fc4f8437f86160aa41bf83d113910dfe18582a913fe0c2c154837f07ae230a1bfc4ed05120c2c1548889063e173c0b381e9018e485427f88ee8553061418f828900aa0d141a383490d361c74154849b2d86129c25783d7139e137c45789d726de12441e881d503ae1c1c4dd96a12d52119427688452a062732154c37f00aa23741bf84df05121c7434d8167063e01540f396a70552256426c89bb0ce20f4c06288ae8ce346441e889d489b313b468342a980aa5a9c0f3828922ca03344dd82ed0d6a0aa427689d50fa607241eb902886ff0a2438e869b030a0c2c17a86170d86594443787bd06360cb4066926905062592185d63d06fe0f5c185845f80aa008400c8475131d0c2e1bf831f08be1a7426c92f309aa05bc2748289068a0d242218d470ce20c2c39ac28900aa22bc4eb897d0ba71c942e9430b8042006404283bb063e1cd445e830b02d654bc2c3818f0c963e9239ac0c703de01dc362898702820b9c93793b48d8b0d0c1a283490b0e55147cf84051f5919c6274828911d61b1439286698b9e13e62c3919e89b30dfc1eb84f907a20a2402a8907115a136423a88d9138a) (ReplayFast.packedGroup 6 0x4d34013852d04ea0cdc0c7830b2d061c3c9594311804e14b413a8055066e063c18893512b2626744b295c313f50ad61a28349056a11c46a38311930a134c4c5430b80aa4d3426296830cae25cc4a589852562260a15ac05504ef358c0b6426587ae035a0b6c7312b1d05ae05682631fa1058e7c08f6e81af00ac010851f0a4e006404280d702c644b40b585971ec505ae013852d04ee008400c8085124e226448f80770b05058e06b8021003202148b280cd065a0b7c1749219124622641ac8077068a3e1206bc021003202140158163019a0b7c06b82b50bf5035e06691650042006404283450692035c0b5830b02da351c0638264861703348b2897f137a278c93f857d08c1035e066916501ae22944c98359071e267a06bc0cd03e20c748b2830b12f2228406380d701d90c2e0108019010a0ad6111825482c7058c0108019010a0ad448180550d0608ec02a866506860d247c38f831f223d9488b82c98bea26ca15ac0210032021412f4289ab6e35fa0b1c16300ee22720b1c077004e00ac2968277114a098c1a1834521520dbc85340d783e201543ad875f106e1e744c296b912fe13ac0a1874f02de059c4c196c111f500ae02b82df01ae00ac0b188a104ca252c14489850e5e17ec24391970fad0a2602b82df00560154b5c897f02c617ec1a4834725ce260c0108019010a240c236897d07ba3e1a132d16512f2261c45081f10e5a09944c28487106e1d7c2fd80ec84cb228402a96b912fe17ec1ac838e82c70d241a392e700ae0b7c015898301ae261c1e9897903e201540b189852d7225fc0a18359253a1ffc40b8289088a54841854163a97e20f43ea92b68057099402a80d700ae0ba418e8349068e4b9c1a2969305560c3c09f81dd135e0ad4111802b02c644bc18883cf061a0b22188c0552d26075415580270a5a0c8a164c9c1138630ac483416387ae1cfa015c26500aa195c187969300ae0ba406b82b502c654841a283491a8e00ac1eb830d112900ae09f8349068e4b9c30a81f1063a00ac0b4874f0efe1dd440b82c907ae4aec45742c993ce276c1ee94e4805700ac00c8185027a0d241a392e705ea0d144f8855d139e12bc090903882c7015415589af04460c3c1a283491a8e07c41a392e705ea44bc0b1896113d2131c2ae416380aa0c3cb49813f06920d1c97383451a8e18540f882c913f60c340b1891685930c3c8978334856b0154b49813f061e0d2418e834725ce24dc44c89470e460f5c49d8c2b061a23ca132c055068a0d246a3805705d20d1c97380e304ca0eec15a82ab061e26bc1118937126a48a44a389030b0a24ec236893112a201dc1ee8fa2856b09941a4834725ce0d146a3861500aa035c02b81f105ea5a4c187813f056a15744f38163061a244215ac055055626bc10b830f056a44bc16484871062479c759858512e10b2602a830f225e0aac4d7821712ca3acc8f387cb22e90ad607180550cae0d241a392e7004200641a29521056a25844ac83dd010a01dc1ac8fa2856b015432b9521055626bc10b9693027e0c3c1a4834725ce3acc3d491e7102e1f2c8ba86e90e46111c4f883dd13b5099606b805700aa009c1a283472d260aac0ea81dd135e099415a83ce84cb0154b49813f061e0d241a392e7068a351c30a81f1138227240b1830d120d058e18e816904c9035e02b82e903e20b7c02a80d722ca058c0638979125e088c15589ae82c7058c02b82df11420b241eb898486170f744be42c982c6015c16f89870e5a07c4280883d0faa4ae48f988fb0622262a144c0550c8e1954a2e897e82c7015c16f81f105d2035c02a82ab061e26bc111894711321c8c1a48055055626bc111834725ce24dc1878947127e0f5c49d8501106621649d840d782c60a2418780d6851302fc02a80270a5a0d141a380c5018e2554b4982ab0741035e0b180d702c602fc02a80270a5a0d141a3828906162274b4982ab05920e860ea83cf06471c24967430b80aa058c32b8349068e4b9c1a283d3059225544b289611dfe54844ac835909460f748a28503228d0b2639180550cae06fc1a4834725ce033c4e189c102da54844dd84a307ba49e441282a98faa463206bc055004e25c446180cf2d260aac4e481d501ae26ba144c2890551035e06b82b58e124be418342a989c648e2144c349068e4b9c154828912c10aa60678349068e4b9c1e989c10513127c91c41639296031406788a107a625e2086c65705b101ce19b805480af0c240c74055a5e6269c15a810d02c601540158021003201cc46e88d300ae0c441eb84d5027a231497984a5010a3eacb55407387ae043426a845f004200640428073068a0d246a3810d097e0a2402a802b25e61cd41648311027a0aa4090830b13d622f425280771ec10c2e1a183450b0e551420290348593058c144899f05922292039c10d02c60a2402a802100320f5c26a92f3010a01cc1888995133e229446982c980ee1b12039c45f0042006408683d7010a4bcc26a83450692351c0b1828900aa00ac1a1813d055201cc46e805711d61294aa242a98056006409e8f5c80e71cd41a1834506923d7c0908072821b0c2c08689fb05120d141a4845f1a8e23bc1eb89ff1316174c461410d8646058c08684f9095e1754154810d074213640b18289068a0d244f5845f0b9e351c02b966513050aa614484d909da)))) (q (q (ReplayFast.packedGroup 6 0x2b44514339a32e1c8428040298672083c108943500510f162c485ea80530ce41e2802907b1126639191748903031c5984473895a48e222fc1f105d2015a1eec07900f6223a1eac1f52b910f1607085df20ed00a619c820f0422450c306936905321c3c9c8802909ae007c91280bf0e02148400b8a75078a4664042887d005714841078529122500a619c860d0e1e4e44108820f0532073c0eb80bf0e121c049b491430a6600a400f8521004a14bc00b83d507ba0e5c25e84950a1a486c225839908d6176c01543dd8672450c306820f26d2084414c80bf039e1c3c9c883d503ba075c38485330052007c1ee849707fe117c23988ab1176227cb2d88b088e70ce43068211041e0a640e783dd003e450c9b4870903ae504424b80bf0e1e4e441ea8213060e173423984eb093207a42628977137226444df83210c9e051c0b384a50d3a120490a44c58a6600a41ff9303130225ec25295d0897f20544404499920a4c0c47c44738672450c306820f26d2084414c80bf039e1c3c9c883d507ba1c240eb801f03ba14cc014849707fe117c4e5890f13ba129423980ad1fc511ce19c9143004a005c05e44618a4214bc2e5445f8e1e53f21eec3af04220eb485b43d58e021e841e2c5cd003e1484107801708da119c2ed80851ec60964499892d2606248219cc33911ea0f744a783c512c60f5c44d80ad12ce1cec1e88952878b11cc1ee9593129d0ce618c896f07ba253c22f896306724e0c4ab433988be258c4b783d512be0f7419c84cb02ee253c3918473231a1f4c41c83c5027206cc0fd84871135117e24c896e87ab0ce44b783c50a4214bc294821107aa127c251896312ae30f44b385cb12d6164c2e185871ea50f564b783dd129e11cc1ea8da6867325bc1ee88f506360b2419c896307ba253c391895f02d2129c715845e86730f744a788f512de0c6c164895f094e11842df833888c30f1410890b6878b11cc1ee84bf078a1184164831a878b12fc47a83dd129e0f143bb87cd2572259a1e2c017004a12fc05e83d712c623d41d880a707ba253c713895f0d460b24264894d299612ac4ab8641078a1b9225fc319017225bc24c896307ba253c391889b22ea1f4c41c95f912cd126623983dd129e0f444b389530b865722239c3dd129e07c4465446192de257c1ea83dd129e1c8c1d880a7003e005c89988f50172226c465808526ed117e1eb889a87bb232c230896b062a0c4c4b788f503ce0f7441991f124d2258a1eec46112d60c544b7871d0612253434d831311ea117c4a488cb05ce0f743df885926321b0413d905c88c30cdc44d820f12ce117c4a482130a420094297801708c20c5491b896f0b9623d405e85c3015a3f341628fea88c3259c19b8521004a14bc1088017062a48dc4b785cb017a3fba22fc213041e0b5416986ff103d111e38f85c30d810f761ee831311e90f761ee831512dd0f760c28309129a0f7446581e708be255c230811d08e6491c3bd8879088e259a239c49b095a258c2368eda88c3184c10982c088bf184c10984032c6a0b02223c71f24e50f76309896b0c2e255c465896b07ba12b4253896312be0f5c1e891771136259c4a9957b12b50f760f3896b0e3a0c244a6869b02ce084c160811d10f60f562e189668593060416443c587ae258c398896b28c2232a1dec6c90dce1b1a1d0c3590ffa204c1e286f528b90e3e2b7825324450d26225934e868f11a4af843458cf61a0438c4343a84e03dc8dc806100be46ba043c049010d0cd625284af095633a2188c1ed03d607a452542c9842608443578306832707ac0f488a6831f0544330949326fd01ce0ad8f8880af1cb4711405583e24a54797401980e6015c00c8343068a15cc1a1801921960d24868823b00aa199434190db222e0b2482e40d78fa20cc2066c36f1a3d015e00c90d2804f094c2cb40218c9e17e200cc0cd00ae035c28f852d0b96009c010834300320d1404288ef11d6170c9dd405780aa5ae406b8057004e14c428f852d0a4e0f5446c88df11de23ac2e785c31dd240ac42981b92a05035e06b802711d5035e02b872d031e07d406b84bf06220cd43e9877b0ec2064c481807101da4b344cc419380ae07d4013805508da238c46e88c5015a05a42528192866b015c39691748647140c1dc4311897e0154b5c80e3004e14c4010851f0a5a149c00c8c3d010a238c46f831111b9035e02b81f52b26035a18bc3cf07b10c461ee8343068a0d247c390eb06de437a0c7c18f019909962be887c831f009c1eb8890819b033406bc02711cd0336aca8057804e23ac0c78055066e224406688cd00ae234c88a9291118a0c5c47740738042147c1a1852700320d142cb808910f900ae042887c804f035c1eb80d70056009c039818f03e2564c039818f0e5a40cc132857d056b38148c6426586860d1443e402b81ae01cc4fb8265004e035c0c782e9127e07cc1a283491a8e278c3978255044600aa132c265031e0b7c4c3426580e6035a015c969098e0f4c4e240278032008404480d700aa0cdc0c781f105be00ac013852d04ea099415a82530622564c4fb4311a86a015419b818f03e20c44ac989648623015419b818f068e0d24185899d130a06d408686930d3a075424c430b83e2564a15ac0190042022402a8337031e269c15a830b00aa0cdc0c7831113ee134c4ff430b80aa) (ReplayFast.packedGroup 6 0x46d43ec87af020623aa3a3c1df0e223ae416b838f0f5a100c6d68dd91b5236742a382c50e8e52ec6cc47478bee13cc27887d90fba1e443d788470efa1d1c30f823b01fe19949d58400819b39743d6849b11c210fc46f88e7019a0dbc68240cd819a3ae4476810306de3462476c8ef11da1eb420187650fb204a48da815b1a9123be3d684031a323a7c0ad8d4a91db1ebc3d6840311da23ae2fb88eb280923b61b78d4891d7151c8da8d4b0fba0b9ca1148e791ce010401b8d0491cf36c40198d2491c738c415d8dea91c339b43418cf891bf59546fe96551d8e1eb4201854b1a3639b4b2a8eab0f5a126c0ef84f30e2213c411d823d049238cc6949399071e018c16b92171ca523166f48e29047a231246ece0f0f5a10d43d68403090a3b4a457c1e103be074c0ed88ae91b3352435e8d4491af15bc2cb48d3875606ca305c4f309ea182c5b748d19e6e0e5a467c3a907563c9413f8d82919b127c58748cb8b621b7c2e5452f89361eb429785ef08063cac76987c51c1d23163d68403222e37a468d8e5c9187583c00583e6918315249fe47498f5a1d246ea842f1e491d263d687030e16126c37284f309e213d4460842f0836376435e874916b6336a3a4cdc108fa1d246dd48c18e061c2c24d86e51e5613c427a86bd1b8e3d3c4608b5b0c9e1d261d18748918313cc2788cdb0732193a45fc359197d22de2fa85f7116e38222d1c5a10b46380c7988de0917b0eac6c948bb89e613c474e8dd71e2922e63d6811d007e08543c588471172106c6c148b98f5a100c24d84ef09e610eca078d7c916f3ae46f648b58482346a459c78f136922c629e8041069922be7588d3902b6371a242c4851369229e008962c91470dcc00748939a1e3662442c0c70b9e170c90847c58a8e4954a5d47ad9e0e39b210dc31d018e12640fa821a8f27294c2548a648e931e4c3a48f3119ee372c71047499ba209fc3a447939b1e35546be827b08fa356a3a4ce0308fa3822327cef908fa3c22297c4411a5e10da27cc53b0a7e389226fceb91d15136626d86332459039e0f780e689a3135c61444498c9e4d9c26884490bfa1e4c6c244d18c9e5382252c4f101ea18d439886a30dca1c641eec5c70b922052164c6390c5214d211fd25d2771064e082840d07c9058e2a384110d7a1d2443240838326148429782110106029cb444083810608fc1ee8025041e084400b88d1061a02f47e18fc9047a19d2041c3dd059208ec00f820f002e01d404181631ec908fe1ee80290476007c1088017047e098c26c423f80520844252823f24ad1296014820f0422098c84642c9894a064c4608029004a084400b826311460b241868309116a224c05e88a70d32129c1df84d0894b0f7411d801f041e084400b84de8327064c1ee823b0052007c1078211002e0c3c18c888511f9064e1ee8025041e005c0c28315061e02f40c987ad02ce13e445184a50f8a4e747e4875f047a035a3d6c3dd047600a400f820f0422005c18787ad1146221613184de8f5b0c5418787ad0ec200940c28017017a00a4108816b0f8b00a40628025030a005c05e83dd041e12949ce8885047e3f223d6c025030a005c05e83dd0052083c3e987ad018a4e7405688af1f92263411e83308f5b1f4c3e28029114e228c94d93088dd7098c06287ad0fa60a343759174915f00a413187ad0f8a22b614686f126110f761ee801f041e005c6104897815a4e6a1eec029112e03144568945118e07bc1ee80ed0ec2214c464893c915b225c01480250422005c1878319124a02f40b588f087bb0f7444b8077118d22ae3519480914b1954345477983d202b43bc48a18e5617aa132c36704c9227e2e880c526c122763bb951c8f57098c3d58282913715342e5489980da488244ac1fb01721374448c81f036516ee05185bb04e5223e1e88bbc911318d423a488199022fdc61894f31929039e063814300ee0e84073487b8976119c28681cd272515c60f78077250e1772013c56f004d12fe2b895ec804312fc0104019803259da43ac0192d2918c600c863090c300649b840ef803203ba422c0192bad18de00c8636872b00641ca4841803258ea32cc0190cb105ee00c817a904b0064aec481f80324cc240ac0192c051d0e00c87429027006473b47ff80322bd23e3c01929211f0e00c93348f7f0064aaf45d78032175a3d4c01924c11e9600c8c488f43006459240bb803202ea3cec01924111e1600c93488f0300644a14775803247b23b9c01923d11d3e00c91e08e7f00648c9473580324652397c019231500b600c802c8a6b006429a46fb8b0e479237ac35926351bbe0f892988dcf07644db46c983da5262363c1ed12e9144e20285128d8b1a8cac146bf818e4a0235bc54f2aa5149e2938f768abb52f42ae414f8ca2053a35ac72f2af119c66898de48cd30454974464b8d4653e230bc5472c29185629f96228c1f07e4b2c45fb83ea56922fcc72f294d179626192c48bab026c9c6458380320a1c014924c8aff0cb43e1455d8b6a470a298c5252a21053e292814e8a5b173ca6945298c063642293c249213d090e0b1904520ba090c7b2451f827206ca26fd05709be423227fc16f26b513f62be805689f326340b3890089c7084c10789ae89bf08fc26cc0831ef90fb61f689ad03e62352262c71f098913460f59310898b17949c544a591fa)) (q (ReplayFast.packedGroup 6 0x36ca007c00f075e39ca066c00f075a39ca064c4332655024e2a988ca801f03243d680cd086a024c2af800f080604a46f88ea50a7e22d2094c093019a157c06487ad0862003c12288dc819b032409484ef09e611dc049800f1b4a14bc4678e0e819303340648eb9058103363d68821028a024c007855f048a201406687ad080613cc27a88af03a63b4c11e88b1058a1f643c8877d1b9a3b9a0e9c0930e22077c2af821705b2108c04987030e221a3c40280cd028a126c0e981db09e20eac1cc81b31b06193c0c58b7505ce2cb20a2c093001e1eb4201849b028a3a9429e81e10882157c45a8df083c313bc279847701261eb438187110c761a220a2c0930f5a1c0c27784f30e2205140f081df03a6076c75840cd8126033440282470f5a13bc2788641027229e2066c093048e157c00780cd048214fc3d6840328064f6c3c680ff0ed2362c47142478126003c066853f0f5a100c24d82471cae092c153811d27ba10fc68d84de854f024c4028093001e033472b824b048e1c4438186890a7e1eb420184ef09e2346c770866d027229fc57984a115f1091e0668247075635ac1d4827f1d7d091e0498247100a1eb400780cd0a7e100c125861527ba4f6c3c6878b020a1da44238127031622f445c866d076a188c35e88ba848f1eb4066842f119d05162168e5e819b091c0668093001e1eb42018d0b1be237dc1538e25075622dc6aa8145031636ccb33885a854f4e8470742478126003c0668d0b1efe0db46fe423d8f5a126c21c8eb91d29033604980cd100a13bc09484f308ee024c066800f100a08f427c81290f5a100c27784f11b4a2bcc57c8e0f1e56127ca158e1a847b024c00787ad0abe10c412388dc8253024c3d687030e22507c34440cd81261eb43818711023a033411e81291a761a22094c11d019a08f475c81d303be00cc049800f0f5a100c0f084ef09e6076c23b8e951d62040c09483730ed23b4c42d84231e5617dc6d9423d81261eb406488a31d9e10b478440cd80e20474049800f0f5a0f6c064855f048e033423e823d0c76024c00784ef09e611dc75083711dcd08f604987ad11463b2c216864e819b024c2af821709e2097454540c981261eb424d870309de13cc388868908ee10ea049c0930752032473687ad012610bc11e80cd054e3512066c0cd1cda1eb4049842f047a0cf41c783e506fa0e646dd43e5812603246968f310746344413e8cfe86fb056c1cc8eac867b08f40648e6d0f5a024c217842d11b20a9c35e8ec302b63762153cdd502b63afa11ece6d0f5a024c21687030e16126c37281d3085e13bc0ed84f111a629e2066ce6d0f5a024c21780c9083610b4b2a849b0e161c0c27984f51dca37047578d3302b6033419e86e515b60d6457640cd9cda1eb4049842f0836370475780c91a66056c2168f1903a6126c27781db09e21acc35e8a7927fe3c52064ce6d0f5a024c20d80c91c12032406682a7071e0df2064c7ad1cda024c1a89669083610bc2169655080603247558ef31b6e3b94719803f019a08f471d40c98f5a024c1a8966907ca0cf41f380cd01920a9a1f3c03f0e22077c16c8e6d0f5a024c20d842d08063abc78c8e371e2a152411e86bd042a1e243c6878b0f221da4423877d0c42188c460827b0bde0b9c7488e491c620bec07f82b687cb1eb47368093085a0cf43a440c9871e39b43d68093085a1c0c385849b0b7e1b940648f05074609fc6c940c9820a1eb420184ef09ea17d4064888710ae201c1f383e5094222fa1c7ce6d0f5a024c21687030e16126c2df86e5085e595427984f109ea11f465c8cdb06b23bcc6db85f50c0a16a4443437d9cda1eb4049842d0e061c2c24d82a70b7e1b940668e6d0f5a024c21796550936074c0ed8dfd1c060e8c0d988930c150a9e04983a9054d0cf61d48092854f033473687ad012610bc21684031e8637542fa8e210a920324adc818b10ae363c40383a30c0a3c0a0abc7e3100e1452066ce6d0f5a024c21683a91d061af473e40939cda13bc066809309e611dc33287ad0862055c770841f1d9e17d42018df70a92187c42b87af05723a940ef871105ae3a2c1c788432c21024e73687ad019a10c40ab8ee1083e3b3c2fa8ea5080613bc2788d25027237dc01a85490492062410a86b30f1629e442382b90c3e3a2c1738092831300d41248e3a82af03340c480472cd2055c06682a7116e151c73684ef09e611dc33288df0f5a100c6ee861f0ace082c45b8547067a215c42d87870fbe168c30b8e2107623552153ce6d0f5a10c4712418982ae237c1b78d0a82af1eb4201854b1a36055c11d82491a2e39b43d680cd0862011c6ff88c482af033473687ad08623b0c20f8eaf0bea100c27784f308ee19943e28df0819b237c3d6849b11c210fc75c8e5d019a1d1c02081571d863a1c2fb885f02c635ac1d88ebe82af1d1c02081df0e223ae416b838f0f5a100c0ab8e9f1c860b140c4834d0a9638920c4c10309e613c43ec87910f5e1df4153823b0bde5684200415783be1c4475c82d7071e39b43d6840309e613c42a391b50fba211c473815701fe100429285ef0a3a187c33285990476346c6f641578f5a100c8da87dd108e1f843b5854700821c540f084ef09e6139427884f51a9604ac0ab81590316062423b86650c3e188c14f85f30be21aec35e86c7226630541be8cb691cf) (q (ReplayFast.packedGroup 6 0x1c9c38e8cf0932f151c2a592ef211524fe2a786cf09f11aa618386a9127d26562b784e49327240c9e449918a9a3a9cadf86db0da213e2096c15b0259263e155831a931b1954428498b81a202ea4c4cceb095a127c5b949878e1e1c0434549858d521ab44224133826600b24c1c6a9060d2436486855e905f029c8de882f1cce014a417c04528de46f44174687902a1a1a4c0d1bd2a7925fe2f982c892fb49ec0c9497b84c6317a4bcc5f30b9525de2bb86890cae08e24b7c5b912dd25d69fb843e8ab3156423a49738d5e51fa0bcc17903c6044418349138036244a4b8d1bf269d25be181827092db13cc90d496b860e0c6a4b4c1fb036524c6369893092cf53241fc41238a7e048a4b2c65b0479258e033823692c3148c9114825803620924afc00f06c9257603b8a268603149490d41a18602483c18d81a10771256e32b816c92b31cc426f4957809e466a4aac2c90d11254e1d68eda92a30b7c5cf47158a961c524a7d48f13d925365238a0905be28e2412c01110491976996865d0a69252e9f88ca8920b30c44828ca0929301dc56347938f26127424f8a5a928f07cc50349118a16140c233891088ab11d4285845503c52516279843e928718c4a6c493f8d5a14d249dd20f077123ce4798fb0926f13cc49ac3e7243524c636e823c925f136c1dc492d991e2b8416f8c408cbf12fc1b3465b8cbe196c29a492b9082249e0bd8496924b155c31d8354924714ac15b45b78b6e08f2417c82f071e283a490d25928e1247e1eb891d88f24f62134c28700520bec134891b85920b0211fc5f7080e08fa48ccac10535245e2d88534922b0c3c56049138046054a488c1e308ea168c0a983e7087d243e1438029065609d439a890d8602078a483c6d10db608f2482c2e7158d240e07a951a88b701b422d48f58be6172c07a88f4920321fc23b469186ca5074229869103c523fe39787a5014923f65f582df154123ee742812a91f3205434448f78af61d3a05ec099017923d646e85ca91e7056c81f42d1842e16f421982d10be614d2478c15b14f1209600e882491df1c1c37e868891db0194b04969891d7081c0f148df8a9a16c446f48e3881a1212470c15303c5237e2e5832b052615bc2c988dd902a0a9a44ac0492645210e2b68ea68f5b52143d447158826346a1c9d1bd04bd003698387ad0c760eac3a387ad001a0cdc03f858f0752210c08e930700920b0410988950e2a0c6c17d82b105661f1c3d2802d108a0e4c05247158aa21c5439886378e9e1b921a3c5cf223d00361d593070e8e1eb4a1f8049010a01841a380830b1e0ea46a7855107320f64a2a8737001a18da46cc8410dcd1c6638c906e9197525416047ad8f5a555c6a793c90756232c1d483d70aa2164c29190b704e20c9c18783030e7a10d23d6c3ab0aa2164c29183a90e8e46f481d87ad07b1234e831906920ca1d247e148cfa21643e47f3874921f9232eaab83a91a9e526c9e483ab0aa2164c291935d216d231639a8464918705ec24a48bf8da210d245ec0f5054d22ee19b859a9173210424845178a2e4fda457c8af00c2021245bcc5327de4a1245acc8505be30ea457c10d05b215ac2c9470d8e1a125a451d4ef21e5226683490af04f6442a449c5492805221e1d583a920a11dd685b8775241d21b62d894e690874c1c1d483ab104210bc9ec47199fd209fc889400d8b3e14ac31d84cf0a1a072c00e8403111a125c200800d0e32542c2b3904504fe3f2238cd0970ace43ca006c719108643f488990f922163f9c2fa85490019210e104827f23023f747ef833f1fc518de31b81e0907f304c64c960119c520868038fbb100b09fc81247ad8106094c9838049010a46f400e805f104a0a6438785692aae16d4236863718a91e6607a831a8f0b418485482791fb51df61ac90ec8eeb43c4794451f8a3e0c6a00fc1d9003a007c00d830f094a060a373c5b7072d123624686e689b3136415347659082125a3a4c105031600e40ab876502551d1e9e38049211215442cb83a90756007c031801d10c2148c00d903a8e3341bc831906d208a41a4832820b067d145e95e8dd6867f15042d0833f08fa17d441f85170fea1f94461471589b64c1a22dc45b26851c466bb91fc8e171744ace40db81b603441ec467783e601ec8fa45fb80ea07bc17492ed0bf5196632c86768e071534ac846bb8e661354286464f8b060a82035c06b00ce078a305c41f2455064e2fa81928c1300e40c591b282932a140a48400833306640f14607813e078a302cfe51fb20dcc1b68f4b28ee3f6a2ffd5cb0c89003e0078898897f003c25f4343801e0d0a1a2c00f068917ce007967a8be3003cb4b45a9801e5a2a2d1c00f296d166600791a08abf003ca9d452f801e2e4a27cc00f2bd113d6007954289e7003c30344f1801e17fa277c00f2bdd13960078fb889bf003cb06443b801e47aa21ac00f267910ce00786088847003c9d64175801e05d21f3c00f27950f960078784871f003c9134297801e0a5a1bec00f243d0cf6007892a854f003c3ba4247801e46a2122c00f23450906007886c847b003c38c41e3801e078a0f0c8150d15077e007889906cd061e007820f0d961b542e3921f0a69040608081870255076e41584b0819b0bb4a89400f819a003c6f48cc91ac1074e292851d0b2d05160b49684825317dc16294050f32) (ReplayFast.packedGroup 6 0x7a24ac841092925f631d844092cb06a40cf81e2822b2eb4a2d8bc68223044408a48bf85c6315a382c7130e0a1a222c6c58d117d25862a985f30d96172a4aad017080a40724a8c48d161d250695691088ec7481c3b195fc92730bec85b491b8e621a2247cc56f279116de2d985b691cf0ca432b85f28b1b163462a8ca4917f31545da46618e6223e216ec97d20c90686194896481770ba416e8ab0803f246c00f408992a22a0a00fc0bb009237fc330808900c2043400f80490112018404590b713ba06823d0c41711cd02eead093c32ae6022c33088bf003e02ec34188c701f642dc4ee827513560f94a4740bb8f4256849e195730116198445f801f01f602ec85b89dd172a4f9c1b681a103aa01840a983e508d2113c22988210ca6103487541a181e603ec57c890d13562584a3240bb811603ec9e195730cc222fc00f895b0cae30ec008804707ae06840ea815108e218ec05d88b88343256c1948af9034242da499d283241e001a3d0c01f20a11b8e32b87a0819b010c0664661917e007c04586612a9e4f1c0309051157621c2330c08b20a221c41e983d708ee21fc0a886612c12524ca7686e3216d24a6a17948d229d246e00f808b278608b4184826f216d231e291851b0b2d22fe00f93d89173263c160486180ca50423acc30d040d1b8e79483b88cd316ec85b43ef87de22e2329ca0116b630bc17181c4805f441c87084112201007e017801f0a9a022c48185970ca656fc302c9c3120d007e017808b2b4203ec07986050c6a256c398816d2c161c4c32888e10cd2485c3718319003d1816017808b01f6477c9e19573075216fcadf967f07ae0eb4302904d0eb250d44308573147256545c28bb5150e1744acb48618652195c5ce82d912aa011c0ea92a30dfa0c1a302d3c32ae6022c96e80631bfe488c11a8605008e59d4167891a8eb316c49d382c929b24f22302c063244608d44aa96930e0227b495943258a3a172a017c071005e0c94045822d062a080493493c506120c4c37f96612b7e4c54968904d07520eb44e095a72b6a271c3028b3f0806011c2428bbd1f2a3f0a302cb11162a2c146358a6a867b1e7414f40cd807a3f0a017c08b07ae022c614802f10e23f5c82e80cd01ea0c3c36886db067a2b0413c90a4819b417401d96612b7e435c911853f209a09e441d90a50f1a2aa43ef8555219658e41a6402f81160ca401786db0b92171c57988bf10c2196c330904d118e24a449c89411266033449e402f811630a4017831b29c6521a017d5bf2cc2118404580e3185206141e9830d075203cc23b93c308f2198443f964d13da100c09c89eb25a2445c14e802f2b6a2ef41a687e10ed61d64095800b0162181262ac58b0b0e2eda629c1f103d629f2624cca70d92317a55dc3d7157530a62cd83a9185130ee6ff8b9c985356ac0458c2910fe5a04ad44c2981165a44ad44c21a1a23f5c86790d50e924052579c0f5120d262627b8988830f17240c3421b89da086a00ccc15003121d660a887490c31bfc57941018072040237dc7250df51836306886097d71cb45f547ff8cc21ffa3c0cc150f0126663928998982b450c041437d842e0df2609c1e726ad2fae2c5928c8f4354643d04bcb883a4fea317c62f060d2ef6803901104f23eea5cad05f21ce09fc7ec46698cd20b025c9c2ed161124165e58bad05da2a22151c2a312092dde57d82df18a12dce16f8c3e96df18c43454115822a078a500ca0115112d6e17482dd154d2cfe9e195a1011211dc1c7811b295e060a541ca83159925464a88a9290d71c8c75d886a965b13cc45c4b2581021cbc39a83e708c92c3e1f385a895f303ec07981e28cbb197411e4af585820c3c15b4af3841e1c1c32d833c95db079c9724adb825e04d4016476d828605841d0876c957711dc3308b32954319842374233842e08cc1bec5bd06f92a2e85383731ef905ee0bd84928e1b0764386474988121d22542cb3f16191cfe0ea80a50e7d255632b85f312a92a0e5dc82e3186d262e21d898a94cb2b7456f849f15c9294e0a086ee93bf0d8c4ef865512fd28e65468bb305be2e62500cbad05be2e524ffc241027923861c788e093fb12ac2548b16903f19840a8951925d614d20bec0a5103e05f418d49fba196433c86a90c121a2144c82e49f99fd241bc13c90b493ef06b44b5449d893a2dda183c31b05560c1a0c7c18f08ed25ae15c896a93d737fc4f549f18a32149432249ef85de0ba45a649eba7861cfc16c49e98b7209c24f3c5b9047927967a68f6704fe3e5a4f1cbdd13c356545dc49df91de582c27749dd9aba39e413f8de493b7420c1278f6a8ff33ec43fc916e93b30dcc7c749d7aa3e439a451c8a32776547c1b7946c85b7054433082da93ab3f947ec836d1fb5273e7b2906106de417a4e6c3a910f9272e835906106da417a469c8d3200d270e8ff89c29117408c4459018939310fc23c49c788f2569a4e2d6070471270e72293af1ab9270643f95b0937f4294ad790d8937b010480349bb861e27b2297d45507b211ac29749b983de28624dbc4f51ccd26cea268e668a5f0e74285864b0a5d26ae04f9462934f01dc514429b86560a7c14d859901b24e324d2d36907b1268e20b8d4a928b13c44a249a1804609ba417c3ab105d26564ca8254933f027c13a48bf917e59824cec54d12f122fe45f85949333)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fc1b449478122583a2c6c58d2a8e251a6e3d65d237d26564ca825e9b83582443e4997932e41e26a8cd51235936ee2f089069b6f5524a954db38d06166a354c2bb0d5136c6aad8b489b5b29fc2324539a2f214e489e8541227514e629c853b227d314681183731eb129469dd8d050d7a29425cec4a11ddd25869a782a1173a5552050c1170141234638386fd12c10286050848b11a12cbe6288b2f094e312a491c2fb1246539a6d5c71b0a1936a6878920f04ea1aac24849eb8b0e49da4a3d45b13d512e60c584b88c1f183c4a34da58c1e36940f78a4a9417079c5054da58c1e251c5634d9da76e41aa6ccc22326d119762e3865c83cb07940d98cfa928f07dc4a34d8f8822101487f4d2da1d2405c86195a320bd32d678e8a72954b2a9455f4b1189ce13ac2768cb493fb27f45888bdc9a271cd4af84cff86fa08e216bc65705ad33b611e857b108130b687d840b221925fe33f867912fd124e1d6839d09252d7ea82902c93bb1cfc08648b5985a22d2442c71f11090cf660a833c843b1cac10e499989ee26624e1c7371a25245e4e189dc852b16d414a49118422245a224c46d1221051e0a3844893bf549c4ef417d803605f2348c0650d21115622a8d62921f243c13948ff810223fa49fc6d9127d0cfe203833e85a3084c16845ff8a9e17fa252c4c90949294e16f8a52893b2d7c24e8d2c96f7211c30e47938f26147490e4b7599da2dec5c1849f16e9196e32d8d8e985b0bb461648fd91fa2fea600c5cf18012c165828a6a8e6b07540ee8734881f3efc801840f1ff104deadf8325003104c609b8131005933b667f84ad094233b26c9c5af11350b5e39f82d697332f6c5cc82e71519280e0f98a02852b0a54a7b4d91844621fa6c7c73f102529fe37f8a7e9b172e4491a8242965b196c409417382e60292386c5250e1a2cb24e0c9c11919021e03180869b0b407c88384152201019e8c7800700cd360e2fa85f72189352e87d9021081e44323c9cddf02ee352a251c793094535fe20f930a9ae706940cd838e9a4b0054a504951889e11344a84b4d9f8612147ec4a5f8dfe34949a14a51a1ea57847c8495f9e76257a51fcb4d1fb11e063c09412946b28d451f8a5129e6297a11ac411090902ee05d8234886f10dc6b984008f034a0c3c040ddabba037407083649afb566488447818f02582428c94969aef119c9bc4d73aade11024fec9fd1509128e2518a5499ff33fc67944a394d2128c5304d6b8bee3f52343c46d0e6e1a1a6b3d0df21d2101c8714d61a7521024ae241498a4a375c0a44d5b873a001a6aac1a7114d353e9a791b12825352e90e8ddf0a4a1d926a4ca9d00ea2e2a3c0d2832c121e04ae382988b07085c2de42318b060a72033c74d046241cc03383ce93332664390872b19e92e1e2e885cf170d351683d840b2109069e0d3819d03c51cd605287348b2b10d42ca4d3b96c62d0c50b83d516a104ee93b813a9a7353d42494d3388d60d92562cbbb22ba287a559d3df17c12a165428bc680432a8c5598ac500422b0a555caab15de2adc0108ae680ab2e645468bd91766050402a4d2f82ee124a696cb7d09462dc2694c39d062d3496383870f0cb921ce43995f88ec71c7c3b14a7f8e0e1c3c389865c85d70bac53f4d1f96c202b452a4b11895e2c4244bc1f7112d0fce1ef83f30a69077e1e681de9a3725bc85b4d1986360ae44b94607813a181a68bc015289513d627a93549a271954a524d11899e11d21b5c36506d65292621cc4305be3242687c2e705da30ba685c44d0be12dde367834486bf0d7c23846b196ee328a182c3050d61341e2dd83b8928b11a44a293789a0b3e2c877836f21c52d367f283731e952c9e812901104fa3eea4f3d3ed13ce3a4a583c0ad0aff15fc5938a7305ce2d3239fc1dd0e7d2c1658a82e716092c0e5818263160d282e0f48a0a940707dc0f68a0299ff129c67348cd895a2332541c255046d241648295bb038a0bbc6484a718aa24cea05dc01d14e1022654180bb01111ac62dc86b094df29bc7f64575ac1215d222dc45b079d33e68b5908104fe3ff266dc56d079d13162e184c498f3084466d4b5b911a57da039d0d300e6407a55dc72b254d25464a881e2846f33e411b868d2d1a18ec31a8abb155233fc8514abba146203c9ec423799f239a411b8c79130e39a455d42379c164f6487090d319f22d6c8338d210422026c24295370806231c2b68e931be60b24186948f130e012c73382372791340621a853499f333e41d48e0b19f133fe1da95a699f3166c851457590fe0d8c96f857505b12e762ef8cf893b7434c4ed824b173933e607082a099ef41a41248f8a94e3006c0c1806a94db29c49488a6c99d7196c16a4cdb98d60b2246bc55111ad05360a6919c99933e3c7b2827f1e9532a601b80411eb531e62a786790cfe18d44bc4c6b8b6a16e41234c5782220ada62ac4db0c82110261dc24126bd08dea26813d003a1b8c11b46238aa2235c7b8461d8c46144430e4c29895a29aa5dec7d1109e2c3a09dc1f12b4904ce09d8132973b09247d74b5b9f1209248334b3f8de23b02587c5c30bcd2bce2e894d29583174494b4abb918e15342e585970ad6241a24ec33509521272500c5d117e10c96295832493d74f8c5ed48f79d1a23da4e3c5c3194527066188c9b192a008462e498f8ba2173c58d401f9a02) (ReplayFast.packedGroup 6 0x17dc08188fa8653256434f86a1108a256a178c2e906650b7600f8f88856f007c11b42b5818a17442b842af90024252136c14320e104ee176813a83cb07bc03b872905da57fc59841b9818e481c1d0875a836f06dc39594de836f2f643928bda82b34e5c834827f2215053e3dd82f08297052c1e9800c8297079407b90b7003e0b742c7859101ee07941e9821107da0e6c24d81b9036e05640a580fb01e60cdc129857d029e4f341368023013e0abc295827106564f2447085cd0f3214c427085f924ce18a441b82c1109e4fdc45091ef191d0abe9e680230422211415b891718d60b020a7c01f04221f1c19382dd0b1e0f4c63c814e8373079407b90b7003e0b7412980f3135e0ca40f280f70b22163c15782ab27b20cf44f49535048906de2be801f04a60f5c16e858f0b2207940ac8337036e03cc4d6943501ee51945ca93c907a60fb41cd82610e1e1e741958c9f1902173c11d88bd0c52328c0a785c30e3e4f3413687a3223212120dbc33707a632044d68c9f01ee01c45fb81b70caa42dc48b8261117a395465191e7109223220dbc6f5192905660a5801f07ae094c2be959502b206dc57b4159ab2a06e41d280f3003e0b742c883d704a615f403882df02b2313466e83d3135e32ec1578359067a4c6c60b4159ab2a052c00f83d704a615f419782b502b20fce1e98c0087db01fc04083b9014630d4794872f11b20fdc461432f8ba205620dcc3d305ba007c129887f02960e9419b83d70afa56540dc42b5a79217340ac41b9a8ae06dc16f8c390b9e05620dbc7ef02b31cb415a414b83ca0e9407b801f05ba164419b858f07ae094c2be81b907da33ec1e985e3029607c41978af715aa1fbc2f5885310064a749638ae706f60fcc1dc8aef093613842628afa8297178c1eb801f05ba0cdc1e9943f19f60fb42c8858f0afa01c464081b7192a19541f981590d0618a431d814a836f06dc0dc852c82b30e9400f82dd066e0f5c2f18ac702b20f4c1f68cfb0f86079407d80f301ee16442c7807f01020fcc85b89171042053c794826d0ee5178e00f82dd066e0f4c0f280f704a615f4b4781f903e61cac3f78abf255e214c2f5452d87421fac94941e581ee007c16e8591066e0f5c29683ed19f61f0c1d6839d03ca1f0c18c812f155223fa296c5bf003e0b742c8858f04a615f42f1852d0dd21fbca1947ad8e620f742e38b6e8dd316fc07b801f00fe020447483ad073a24ac57886e907ba245c45e46e9a7a22bfa296c8d50bc616fc07d80f7003e0b742c883370b1e094c03f80810afa01c42969595186626c4190814107a60eb41ce86e9190624ac32a8c9d13261eb45fc80cf0c0a17e44908c2b023a22445a5452d8bc616fc00f82530afa14b4a5a93c88a5b15f400f825305ba0cdc2df85e3110215f41d285bf0bc623541e982df0a5a50ca46ac0f7003e0b742c8858f04a602044d784e3073a277415789108fdf17342e885cf27920f4c54c46e98dd250cc44085cd0ba24f2454b46e9992e0f4c641946b06b21ba43f74881a9a617349e483d31401178e00f82dd04a6178c27189af11021a1447382af1089220600f825305ba138c07b8081073a277400f82dd0b22163c48885b10ca2214444d45e387ae007c16e8337073a0f4c2df858f0afa23d473485e311aa25fc2be83d7003e0b7419b85bf11aa50fc07b82530102261c9e48be71101178e1eb801f05ba0cdc1d2945711ea0f4ca1f839d0b7e03dc040857d00e21cb44cb8c4715aa173c2f1884d0fda4a4c5f38ae6988f0f5c00f82dd066e0e94a2b872d11ea0f4ca1f839d0b7e03dc040857d00e20b7c61c85cf0bc621343f69293188e2f9e32a8d1310a216c444d48f5803e0b7407b867d122e1a142c8858f17ce305447a4be785ba19f4342801f01ee0f4c48b85f30b1e36ec44d43a5803e094c16e858f0b220e92136c3b9035e0c6c497944c829f084407d80f305ba007c1298081064e0c3417d948f135e0904470872f027a09b40a78844874b03dc00f823b0cea414448b8aa92196423c7eb8211122216c41ee862511ba0f4c1d68dbb21b6218486a8287219a0e9430b452d8a5a17445f34a01a9a614b45004af398922d2a542c4170909231632a88c491ab00a44d688d515e626c24cbc0290ba2562a16eca8507a6003407d80f301ee42e41eb801f010208ec708847908ee100c22190b7122e2e544d5890f0146033457c83b91bba113ca228821132e1c6424282dd069938460c88a85a172226c753856b2a9a03dc30245a3840e168a02aca3900a927f64fe8a849c1f153446e8ea69c171014152487b89760fac43d850d0e0e536a704c1ad0e31381655485df210d380e34185fe80db114c0364dff831643726fecfc31e9609347f24df78752428a6f9c50b00d611226f8d45901fa03542af4ded88a611da6f5d11921cd37a6834910b04fe3f8a6f0cdc317a1377e2c58cf493175164a1481fb1316501a4ecc9d921cd3776215842f077137662dc82729b63028c85b4b4784c631c232ec6db0da219720a9cb471b6101b603681528563008c15889ec9ba345bc6e88ffe8ac31af4adc433f8ac20cfa6ebccbd1caa3062325c64b2b7e1d9249acf8d0a064a2a219c44f12690c16219830504793146628901691ef1684af145638dca48b447b421f8ac6087a6eac8ab0dce1b926a2cd4520e9374613f90829b97)) (q (ReplayFast.packedGroup 6 0x222409c455583ce07a40f58a068a5f16c406c85c904221982207c40f0a5e409c2048ffa8a5f101c20a8fbc88673de4219900d081241fa219c407082a4022195c87118410366399813923fe16c410883d10a1610cc46f830f133e27b45b780d906561c2448c432b87a21ccc2e4813109f210d431a867d08d614bc488956d122504e619581cf02721ccc1e883f70866084446f91ff26da172427c84350f5910ce8ff85b104224c54a2986a5086a383a195c6bb02730ac45544131826204e455489bb01ea1b6c36885b1135647fc108865d0342244c57c4131a3fe04c410881391552240c18789ed00360ea42c1953682731ba4098c3d7027215540988293065616c410885c90866241a3b8c58d21ad1bd61e98dc08aab04e43398130827304c42d8889b1552155409c83ad07a635f406a88ed21b904e624d95bf0b62226c09880d5027216fc1d883d30dea0374476960906ce112c8e8825f1ec64f249ba90f119f62cc42e6902b00d91bd624d8aa90aaa16c444d813101aa0cac04982110ee2099c43e801f01f61f1c39786f503c6044c120843f1ac51dc60988139045a0c6a37ac0fb01aa0cac10882670f8e1cbc5928af902260904b2b4131827216c413980930dea4c54a47944d003656fc2dd8aa90aaa0eb41e9836707ae4af404f889b0b7e21f42f18403023a0d9c038812f117204fc11c83091afe25dc38d8cfb05aa01b453c815d0ee21dbc42787cf0bd246342e781308ee710aca264705ab9e097a37ac30f262910ce53f881508ed04e618c80930b621bd455489ab11360c94adf8555075a035405c940701aa0cac05c8969084607ec0f18211071e0f94a3c921701460f5c09c823b00e20cac08e813f0866358c23c84711a7248dca6882b90d121c6c45e89fb05aa29944908c3f05be323237ac30d262919c62cd95e51d4d186e13082048b4716ac2f045838b92171c52f89068a6f08ec00f45318b3208da27ac39b000d112623595f0888756d46ce836d0f090cfe688847685ab438c242906885a32dd437a8a788263321c63f84a7168102668df82d110fd025e301843280db2624a3e404b82b20cfc04d801b068610bc1d8804b08ce0f441b288a2809710ac21881ad0762012c746833f02b2025c18a839f0262081c4db8ded062d012e0ac833f0132025c0d683b10572006c04d8023068610c4217804b13ee0c6c38388a305aa112403688ea85ab538c9a782d4809749a40ac833f035a0ec415c804b073e10ac041841f003605ec04d8131068611dc8df84f50f4e110cad644f5867e0ec404d842b1131110e53c8b7500ee0b9c51d8a41093e28f219fc13926a904c62348159068610bc19f83b128aa04c422181391e2d110e9de83cf000e545c4514131810605640e781dd012e037c09884f4867f11a423681590862012c09c80bd26aa3c5c04b88ef08860ae419f4443a9b20f3ca2a433fa69e372c4d787390b450b962ed8cdb0b2508fea0989c4846b2a7457d9291156d08365c98b14841308245498b9f05ce2f8a104c209117e2c02104c2ef05ca2ac20acc3af0756396415f81591bca39fc11a8e6e82b308ec00f8670825f052c57c858311710016023853103f6066c9f9842f26562da41aa851d0a420f5c23c84710e0a0e3c09787a503c610cc15c91bf00da06bc3b9808f0886199405c818501c614dc1cc93e71c12056400290fd047e4322002c6bd0c36216c3ab8005041209fc7ed8fdf067e3f72104d06120c60cfc8324005800a082410680b11f8914c69f98530988f104c02dc04100b530d65078c2d80c622e2615cd25141e11e49af806100be07fc0cc4bab8a9a56fc5d58592933b10649fa47178e2e1c04387899c9807407c209910097cf295491c8a4697571a1433e899c921b303c6688cd50f2e296a0ecc1d503b224325bdc25b046d2cc65988a8696df16c4303827496632ed45d98bab03e65b42597c9130c0d2bc62fa8e5085e301ec0f8872d0b164014178464f8046004c133864e95cf178c2b782429403155c216880e93bb46d45bd87dc825b092409649b18ada265e2a7942c9327152401a8249042909162b6810f27aa112c1fd851d0d4e592c1e5824492ff011c55e496584a6007a4b0c657123524ae0a5808a83bf46ac09341a98352077c4b246cd8a9e1a0c21486cd2c8523ee00f907c8daf174482c46cd8dae1b342788d0081cb07d407248f592c2001a444c641111123a637288810d421a7c42248e18866078a46cc3d11e512356110834c917b359c6c78c2c9173095c00f413b8b0e04ea440c8ef0dc920062ba8d468fdf00ec01a8f4a8bc708ec00f8b90898b1524a00821488b7077422d42b18a9a155415883f707a2178a158c7ef098a1ba41d885530a9a147428c83d90b920fdc12b80631002220411c92832712537415882c0910314642a685531002534418493152b4d20061fb825700c620049c488b890030fdc031823925064e2446547ef846e1ba404547eb83d202b493e47a38b9e174460146f585ce2cba262c4c50dd315342aa83d307ee178e8e495a88ae31f0c00f44c58626131209ac13500a113162e485550aa615342df83ad0d1a0fdcab1802f098a1104298c0470a5b007c6a08256898b296466b8c9119a61c7c24c87d307aa20e465883d1090e333a1fbc25f046d0fb69c695f6874b435480a8fd72196430442f90da8743) (q (ReplayFast.packedGroup 6 0x89c1a845638106096444a85628abb13541d48733010e3a3491686e507564664009938d0ab915ee84d8fcb201e42643a4909c8727106c2d443538e66135404383d701060eac1d486e5245a3a3431b830f0d421a7c2b7890306a325bc2ae422f89aa021c1eb80830e660f441d5839907521b949168e8d0c6e1a84117856f06a2204c086859a86a30f4426a808707560e641d487330dca48b474683d7010618dc117800d062a0734286835108da163c573835286a3135404383d107560e641d487330dca48b474683d7010618dc117856f001a09542cd422f87ae020c26a873312b60e4c0e6815125be143423a857b06a208bc4b7873e87270b641178d1a8463414c7e0904f20aa4124825854111ed051e7a38f5703163db2043c5c909aa1ccc2ab834f0a360c641eb80870dca1a94a268275028d021e2e484d50aae154439986e50d4a3a34455834f06320c541eb823107561a4c04390b7271a008c2d48804810f021c5e48ba3161a2eb430d90b6810f41340438b9086a72f245628bac8463172426a85570aa248b41a983d7010608c41c987be900b2ac42198805081d08c628c851d0aa217242ab8ae309aa3a341a983d7063242dc68b8f17046208e4507825895c7135439986e512de4e34a68802315e92ac66a58409082a43fa553d0270cda408a552cbbb17922eb439d8a1e828f5134aa090b680a7014c0a34a5f80a6315a04bc053012d27fe02989fe9483014c5974a3d80a630aa51dc0531755091602982449417014c6b941a980a606a2303c0530c0d1b3602986cc940f014c6e549fb80a630ea4fbc0531be1262e029898a860b014c18249df80a636ea4cac053132927160298cec92bf014c4af495180a625422cac0530b2902ee02980ba9377014c6aa41a780a6069a2c1c0530b0526de0298b7687e3014c1f8496d80a625b2088c053022125e6029897891a3014c46845b780a616da483c053120d267e02989de9263014c498493f80a624fa4c8c0531321197e029865e89b3014c26c48dd80a62372348c0530d21129602984a4801f014c00744bf80a612fa1a2c053068917ce02985f28be3014c2f845a980a616a22ccc0530b3113e602984f889e3014c27844ef80a613ba21dc053087510d602984348847014c21143e780a60f9a1f2c05307c9220e0298882871f014c1c742a780a60a9a123c053048d09060298240847b014c11e41e380a6078a49bc053126d266e0b48b9c91c3014c47049818d0610742ff47b5a7260fac918449d893a097a139c21104e6089c164449d80a61ed4108849d0bfd1ed611b86832756590a24ecc6b0c52211219ac49d0f6a0cd466584ad198d25de9d482d489e7014ca4284f292b34f846834945885a4c4a48cce931275245e0ee94aa922b07bc9804903ac0a0cf20c3c053030d001e1c5800691eb07c499748eb8f3a4aca46fcf8f02b64092298c0530a6122fe1769564916b177c3a5955d0296095a457c4691b8d21ae16f886a9113040c623452980a6112c29446e38d7a1b8a43dc39b079d203620c95868c63014c2a6867f0cf2163c2f9863112f11aa6354831a85cb014c17247ad815a2c4a3d2c7a929b10b863d28d0f154e0b840e247a598862b8a3cdc5450a7e443a3c2c981216d1d3e30a878b108e19b420a86bd0c391c4e3c5884715e1187e99d851d27a9155645a8aa515b105662aa8a151969014e6f2805307520eac73c827f1ab9014e0ac8053014e245a0acc159122d16ee023842b0abf349409e414d8ade053222dc44b1a69109e0a58084878b50a44b443b5820a3542178c5410c42494c90142af97862e345898be10f562e9a128cee90b861c7c93a42199baa0ee20afc2af2985051e2dd855f13d254d422d823c823f0cdc55b8b3b03ce31bc62e879906364ae43e7876f102e1edc1288c2502820b7c10c823b14a6057c090811f18ca434c2348c69028e4b842e8837100ad086655b8c2505be0862128c99b12b2256c350869f108a2e94174807b05e21bbc10b813f0219086655b8c25174a079c63795a50fa2213c3e7879b00f6162c5f582f10432318c10b936917dd0866171821904a10e8e39283c486ab100c8f789352709000680385372742409c2a48355084e40847a0901d0806187c811800d07761c4c01d8fbb076a0e8c812901b0d7a000440695b88e270d542018e3b0d7a0ea4812461fa742409c2a48f41203a17d41aa840307563eec01d82150f16211c30f866d20291ba612493da8dc7040c2fb8e8e83b3075c0ec432781c223d20bcc32702f10fbe29283ee868705641a146bb9bb24b5a229c73308a5116e387845a8cbb119c43d460f9b4a13dc30741a383da282a0ccc1a302b206621f8c9450881051e0a383f082fb004c0be44558e261152302c14b115d16f611d8d8a8b07342c4b6436ba4260daa2aec605216d0fbe28e83ee8a5f2e542ea89d689cb18ccafb44538d4655c2035c2170b7a139403586e285cb181c13940d98aa200341cc82e48037006c06c81390752142c297855d08a621f2297c5c923fe084432e401b8036037406c89cc803714bc06c85b104e6006c1e89225139914be39985c9027247fc2d882110a5e09cc98a86a50342142c597452f8b9204e48ff82110b06142c48a82910a5e1a943a789ed045e2cba297c3a90e66172409c91ff0b62084411e81a10a5e26ac6f984548b07) (ReplayFast.packedGroup 6 0x15cc2e0861b873e3bea2e0c5470b810ed618580951d0213a408e861b006619340ad8e5b04d60dbc1da86371cf5193630d830b1d4600cc740811d04d6151c04a84e9069a1f64403836f2ca63af431bce810a8e0d343ee882b0ae6589c7868efb1dd6003c78d461b823a0c2c04a8e810b7209ac02085d301ee350c2b9839f1a55174e7408547070602546c68d870b832354b1345b9870635b407b8d228ae74eccb12430b8706025474083af073636346b68d752c4a1fec3f1878f0fb246d46a6830b07063a042058d7b1b02354c1c18e81035e35a44bf899319f913f627684e716220fac65644b189da13ac51b40ef810625fc8de8a0b01dd12762e18b7888df09fc709445584fe381a1c1c38301410fee13f8d96870709fc6f34365812213b4274961905e9028604a8e7a801f112c1e3836516220284285800e812b0ea404a8e5a87033b641bcc3711a4509ce087841f27aa112c13985250a561474299836307f60f2c38688dd0a1211ba04ac379012a0e7474084ed09d2151c1c08091067a0e0c201840b08221fec3c783ad04d63c3422a8eeb27aa112c292853306d21e4c453445586da0dbc7968d3d1256384c11d89b487030ec46af4379812a0ea41d88e81075a396c2a39633067a3602185c2a51aa5025604a83a9073a0ec47408d751d9236e418583ad1df50c2e27484e70c2e10443ec87dd100e20acb1484b31dea06141bc8ee306de34ac4bf830a86f30de420886170fb2201cb148ef50d663bdc139c32527a902561d4839d07623a0427484e7012a09cc7648417093909ce74083b1073a0ea404a82730a7611542b982730a76025422a84b085eb13a4273961c812b13b42748d6d1aea46d43ec87af0fc602541c183811ab2023c2cf827505ea0beca0c8d6484e716e427e8d6d1aea36242a683ad236a361c3ec87dd0fc620ac04a82731ab21acc55444fd8b7213a427384fd1d9212761d691b51df612743ee45b9882e15ce20a83ad1dad13f62588547067912c627484e7075a5884b158ed6893b062c6b84455882e0cf21bcc4e909ce185c20887da867b58843f893f88617151c01e834d0fb21f8cb108ef685970b2c684824f1c310b2e12582491a7d0b1e2358737114909ce27484e7096109ae20884171b9105ce03b891525ee057209fc111145e2a6c0b98029027e186c5f982df05d22fa45c4865718161cb4135857d0b1e16441398c0f054e17342f588550faa45d2139c26b0afa302c0888a2f0c362fcc5de849884d7186c5f98c0b0e5a04fc54d82df17d2044451781ef02e6256c60784990b8609ac3e6902b0c262cfa135c173027e2a6c30d8bf305be2fa432b86890e6e56546044161815a4bd209fc111027e30245178a9b02c257e4605416180ee07bc41a88370ede1d7c0b081c3122904fe1358111145e031c54d81ef02e601dc48a876d0eba1d6c603876f0ffa302c76f938f06ae04fc224426b87a22ffa117c845240905ce0b98c0b181a161c6048111145e1c9c2438837109e20d443187ed03ee2a6c23c80772d0e0de41ab822f0ba6301c9bf8be8845f044451785870e4e09ac37d85f5161e4bd417885e682e705cc9348bf282e704445178c0d03ca2a6a088c111045e05cc1eb8a8906162f1a0b9c22f07ae05cc5708ccd03f30ba4a2d4173845e0f5c0fc817305d2565456f41f983f207c456f4173845e56943e8884f0fa620e41eb86b517d60f4c6564111845e00a422a81730221080e2dc834482e7080c0b98687044e097c2a785930d06434a101c1732656052c06a969d0ae505ce0b98581065a0b8431486390c6a1274475417381aa0cb40a5932b0b020b8431b8629138618e410188eb01ba290419e879d04e616e41a295a882231154117802907ae04441968cfb02e6516c4e989d115be333486d833121a61f3c4f5847908e21edc9008c3f058e173427e94d8858f050495993c90262085c86c82c7059615042e093170bee193490541738b0218da088c68701aa50ec11181fb01aa052c3e180f702e61cbc2118111058105ce0fd80d503c6244c3a48131073a05ca3a4d051065a0b844e18637ab2a18da39fc94311b91a1e06a93c9116a0a6231bcb7315bd115622a9595045d11561eb8c08845f0f5c22a822f038a0cdc6478c8d03e60f4c63d85cf2da252fc82c85c3106a15f4649881712b630bc9718c890caa05b222ac455045a186e605831324d20c5458e8c09181e0c242e186c917d9115633281c517e6323c392858708aa160461794b310ce20e4a3983d71919160606a822329a24f2414c814b2ab91156482859b07ae11e488d432b920a3644170422f992208b46064087875608bc04386df216d021e1eb808700920f44042808b001a018c12b4087845e1b3c04384d5062a1ccc2c0842d08aa186c11e89b7057e0c3c907880f08ea13e4226887f04b60caa30dc581045e16d44a280131add1156117845525f2004c4a244558e6608bc367831909aa08f44db830f230610b44a284750026005422684551b52060a2c0c22f010e1ccc36782370c6a13e412f435387a20032117c4d5045e0d4c2018087267615766a58ab1203a101c8134353875208bc201808709aa1ccc4558e8d0b0216a21a8cb07140908be26a873307521b9435083ab06a608bc04383d701060c542ae868706a221c48284563844e240a1a8c0830c6e3a3491686e50ac6)))) (q (q (ReplayFast.packedGroup 6 0x5dc00a834b03fa02520e3c40302ee00541a580950826103478681c71e5a07f670186df0771071e0b8850b02ee005404a83731a7a0db477581c1889637341e685288377170400a8d5f1e36371420982f482ef05c425e817702e213b427483d1195505de0bb817109da13a41e884d716a905de0b880950c261bcc27684e903821bb437083d11972304c569417189d2139c0bb817116e213b465b8d5f07a602b45304177802a025430986f309da07040dd81c70dda139c0bb849b0736130c26481fd25ce0c9c6568cd118ca0f4c52a8ccd0d8621e443788770ec21ef442782f904c24a0c09f91d906e603b2193c5c11b4607f40bb83ad002a0d2c6af9647081a11520fec1770992130c1d6817109d6139c0fe8b6b16c22df424e83f483fb05dc26181711abe139c0fe84fd07a6347a0fec177075a17046af84c109da139c0908ad51abe05dc264849b0df21bcc27383d3015a29a41288a6682ef05c400a834b012a05dc95f838b07a60ee4041855311a2192c9b2849103ae27b430185d7079e06c40fe83eb08ae1d544bc8739063507f637981c109d6139c6348a5d19ba0c9c9ac8c108363154c36a85c7097e14d20bbc1711abe13b42738b5715aa07f41ce839102ee09f40d884fd1b52391a0fec4ed09ce05c45ab8ad5002a0d2c04a86130de6070437683b911a21b7c2488cbf182613f20d8c5c10242368a0bbc5c11abe374c0c58f3282e302540d883d3010605c42a9839d075a07f40bb864a83fb02540b886df0b7e184c37c86f309d21bb42738ce519d21b0443b884f1dd105c600a834b012a13a427584e702e2132c27084dd19b233946748cc703fa0f2470185c31e72591c1b6844b1de10f262e18f2283fb17042e18dd282e306c41e985c1002a0d2c27486ed09ce4a8c1dc83c707160fa46728a6102e257c49bf8ce71896161cb1f417189d206c4273838b19ca0fa41e383c90b824a8c04a86130df21bdc37681fd02e211946738587286e19ba232c6550d0211a42f8846483fb13a40d883d309ce29842e086ed036607f45778c9b03ca4d1467388af18950fd62e08015069602546e9964707ea3c8c22d8e031de213361b68f388363133427484e709da32dc0bb8b110b8200541a580950c261bdc0dd839b03662b540fe8c810c360fac21c8469197a0bb40d8461b89ce13b42748cb70b8213341cd8b11002a0254656861b1b9210146df8dc507ea116c6da831906ca380c6e7461b89ce13b465684e9196e2c4400a8095082610347868f1b07ea116c18c8eeb1c0617f61b28f2c8ba7170400a8dd308263cca266c4e909ce13b465b81771622170400a834b012a184c37981bb099a32fc26583b9036616fc56a81fd2c9a32044358c388b830afc04a45b991661fea212d6091a8d0ed632e86ff07690fa627484eb09ce2c441c58cd886cb0db400acd5f1cb60fa404a9341074e0e641d48425002a4cac6ca840306ca16b225ac4b51ba516b627484e71df636e4b0f8ef486cb58843fb87e51b460d94b0d8f0c802b02549a0801509830fec6e94015874e005425a827f1c260d9470044b59e660d947804015812a155c2019199002a12d4709827f1e6512d62018095081212d42d68603243616e422584c106e209fcb2045b984fe3c8a2d6c27f1e25130613f8ef0896b02546848e0d1c0e0dc4301921b089637ea212cf3904fe38621f4ce5b0732396c6af8e65012a0e9c9a083a91cf6025427684e909ce355c13f87f71b2e384c415818b06ca12d420186b31c0638321dac6fd0f690e26468951b068a1d521c1c4092c3507fe260817703fe06ca1bfc5fd020e0fa21a1c08708f109ae27484e7082601042a18828814316b41234095870602841358095074e361a04ac38304d60d0c6a680951b1a028474084152c2e0e646ba434384d60e0c1a18d7b012a36340508e81074e202c6c3434381420e0c04a826b1b1a3a0427484e71aa60d0c67e83a70732361c6ba86bd2c4a36043fb897f1056061425a4343870609ac050842514e2362404a8d8d073235d4b12962f0ff509ae1d580a18706025474080a104d635b476e8df506861e244c98ea286871f8c1cf830bac4a3b22135c26b01420c2c04a8e810822102cb198f331e1a384c1a187890fc60dbcb128eeb001e3bea1a1c9931d6909ae185826b014200dc2e983431d02151c04a839f069a1f843c7899306fe3ccc2b98efa86ff3a0404a85c11d790d0e04a8e811c26170470f426b86160e0c04a8e811ada3b741a18ed681430c2c1c180951d0209ac6b68edd1dae02841a1d617073e3b22050c26b1a460c2c76b83831ada02847408415080e3b446d7837f1d9909ae050830b1d020e241a18411081609acb198d3d1e1a0dfe9c4897f0333018402f819886870e24185809506863ccc70980430ae6186a1a1c389012a3a041a180410b82350c04a8e810082170405083b51e72259472080450b723bc4258874106fd16e60509322876b011474080410b8202541b693231de10d0e0508389068602547408e1f1b2e3424b1393891c2e209c0328ddb0e8212c46fd4343812a3a0402185c11ba60d0c6a143899d020c2c1c18d870822174c0218d5281430c2c1da80a10b7218dc3268383012a363467e814b1b123a04405836d0711193607b8d148c6f0e0c6c380f71a7902861858e5b1d02028431b84111ce118de01b8e810ba6) (ReplayFast.packedGroup 6 0x6bc3b94015883a34d2007c54f09e214d2004c19f0351000e735800302e226c404a40038006002400780a10006003c0958eec801f00540268177001e013400a8071012a13b40e0810f022e3cb475b8f0f059604b42028dcf0862046477e83c72cda096c5dd4119802a3adc0968dcf012a144c0e3411782560132087c04d021e0052007c04d002a003c087c3731c31003e00a8071001e276c1a48526801f013400a800f06e63ada007c04d002a0254007817700b3107422d400f809a00540878119136a1e2c1b987bb1e3e373c74c8349001e056c1798e3e809b0054038809509d6016402681c11db237d47518ed7049a045c766841d0896116c1a483fd04b638bc9c38e89058a2e5a08bc059009a3b6400a8df5049a14fc751801d00b2013476c80151bea386c3c4880706fe0bd200ec15b020a10249ed400f83820254301841d0896116c00783f9003a045c94f89f106d10136026800882570dcc00ac0030012005468e87671d5100560dd8003012a005469b8d271a120b2c0e08d3d136a1e343ef82a51c16100c2098d311a06180c9eb40158376076c00a8e0d049616e4004839f1dee589409540158006002404a81fd002a36d421894270332229a00ac1db000606ec0fe8dfb001218543c687df04d6104c00a426b837622c40ed41fd8ece00220edc00300123bb43b38d3e8377000c004809500b206ec9d087671d8906ee02c8009012a2804691417786e63c7a0b8c0031cc102861d58ec4802b0ebc775400381420054001836d1e3d04ae1d88f228143000c02cc3271da1005600183271da200241cf812b000600543f387f51e46589477b40158afa000c1b784b1002900d63d4854f1d4e028429a4003806a0254001841d02ee380c359812b001213a427383af00b20cf4799939902e239046e984b10826076c3f4405980120ebc01a836f012a000c20e81771c061acc02c81bb03fa12c43f387f52c4a34ac77d817104d636e20fecd0d1c7a05c41358d9a83770254341854f2b9900d604a81770d0604ac2a783271dba07f43fd87f30f1e1d142588e2f273248d4691823b1bea00d4ab44177801205dc1d88327061505de004835d01ee0c9c15e835d00b20db42a18efd2c4a1fec3f9878f0e8a06ec00f81771c310d761ae836d06de34fa1aec32707010cf6193833d02563b7219ec36f0256350a185c4cd1db9000e193800300120254766836d06de3c3c698812b27323c4c71a84b10fce1fd4b12839f1de907f600483b1073e0c2c76e4059873e0022001c0090756000a026c04d128a0252001c00303fa01646d741fd83fa000c7688009020a586c4048745096238bc19e835d1db203dc1bc435d896238bc15e833d812a4e640958d231dba3a8c0ad8df50a8a1ba215ec0091db20dc461a8d2283fb000c004805903fa102419e41c1875e002202cc0031da2002415e837f10121d142588e2f00b207046914059812a13b4275805906e20d7476c855b132d0af604a82bd1d110cf61d78ed6864f0eac00442f5801202540fe82bd07563a220fec009075636ba001c009000610140fe83af1e3507f60018405081a07f41bf881110121e3c3a281ba83fb00240fe83af012a0af474b41fd80120ebc6e441c7857a3a620b8c009012a1a0c0a58a3c8007000c3ec87e10e82201c3c7836f09620db4b0d81c6800713a4275817107c60f840018511069905c640888090f1e1d141b784b102e20db40e3c01503770db42588009012a06ec0e386832732052c6cd84311479071e0048dcf1c7e070607b8e16837712c41b78d0d03760db469f41bb812a153c341812b246a350c684823b008655a20b8c8090e8a12c41b788110f1e02541b6801502e234fc686854f0d0604ac91a8d430476150ca018d0882e301041b688090e8a20443c781711c32007c2a581778476500a0b8c4b112ca04ac4328e4082570ec400440159a6e38e44b28f1e801305dc1cd85c1001237140b88009037617046af84ed07a200540ff812b076a07045a8412b8b8205c400a81ff07a200246af84ed09d607045a9401582e204ac00481771abe236400a81c183163c6a00ac1bb002a357c90187dd105613a427384b304fa3932095c00902ee0e747914009837605dc6af801509d2139c73880090256062c25988271056201c3ee838324060e740bb8ef1001e3c4a095c5c1002a02546da81c11a060dcc4d88dce8013357c00a81770b8202541b280091b9e0e746e99203038e1f62004cd5f002a00f427684e909d6139c0c584b3104e20b441587410ed61f749fc850f06ba002409541c182e214240bb8095078e0194a088dcd239234cc32f84f108ce58dc3518644837700540dd8413081a3c6c78681c11dd617f400a81bb08263c6c04a84031abe380c36f846f0ba506ee2e080151b9237142028dbf038236d41b281bb1b9d071e3a0836f0962340c9cc8d9a8383003c0bb41bb812a17046af8dc50806380c36f83fb0ba505de0bb85c11abe005404a84e909ce06ec77d8db91dee062c20985ad096620ac3ee88b124063bf478086df130106ee0bb85c11abe005401e809509d213acb1087f70fc61f9441587d9037607042b9833d054a12d428883e1038e1b7c4c08e06838f00546af833d0a7a170479682f51b9d07060b8850b02ee170400a80950806071c6e484051b7e07f46e783731a060db40e08db483fb)) (q (ReplayFast.packedGroup 6 0x3fa420b8fd88a971ea42cc4545857625d221dc43b15b50a8605f81bf238a0a8229fcaef05be312a29ed00121a514ce23d89468a5300b4112860c8a4f439480b90e9212204a48614043806e010c7b2430b861641ba292ca0b114d144e457937e8a2330544754301829616ea089c1130601119631984648a1f106c30f42ff885a0bfa27ec1f1117d109e0248426812f107404b41d9839607621f7c53307dd0ace23382b289eb0464696417d9aee1102012c02502f913b620b89dc89d71cc444044e992a224da1b5c73706d5025e0ee8096821f043c27480470abd13a620f82b9057e020c274938900c622e451d867d0da2241c30887a489d34e2403189911171139e0638cae89cb2644abb8a3b0cfa241a22cd56b1fad0c0622c83012be5135e26b8bdb09ca0c545f183d707a22a445ef8a29178a07bc4d385c30ec513965db8bdf0e5a2a440f8918d176e2f7c39684d717b60f5c1e88a291e162f1226bc4d717bd138644b91fd037e227441944d789c22f8c26b84c11629138618a9595176d135e1898bb70632134c5f144cd92ba2a3a265c07b141913060f684ad0b864ce4378927085130a244df815b164d12ee4b889ae896b15d443844b3a0be3d941b9906a8963195c2c882a687c33f0c831905f1352480a018c3e118463da40188fc6871b0e341e7449d8e620f7411e448d985a4c3a237c60312cd10d639883dd115506e68f387bd03711086184875887fb05b46b1965e827b18cc26d8116821701ec508406d80da161c5ba41098abe04f40858109025d0ed6389889286bb153c2c9434380ca0d72183c04310c901a620c93d50a4a51e49e0806913750bfe3418997068627c205bc42b016d0b3e201928b245622f20f1c6031a6a108420085350b661d920d2c2cf0581001e00383d88337066c0d281e285fb11ac26842b389760ed2109c8f90b25009e34193f30aa20b04109802705fe0aac15982fd0b320c1c84485d70f3a00341ec850b13290a6e8fc843485330ff443f93f6804f0ea41d585510532166418390890536003401393690f090a6e12a8e9b216d0a6634193f305821c2410983a90756154414c88410ade0a6a14cc3ab0e121a1433e83a90531119639886c488b709fc83141b395b606ca22ac1fb112106c646886d509e206c206fd5eb17ed0366024800d084e037c06c44098aa210160a595e687f70a8c45b8abb0aa90fd64c2859887d34d3c12a43e3a7c227da1f0c03d006e010c7a343c9a78a526a04cc87f04560262004d47900110f1e1d790b68707385c12b436384ae385c12f4305ad3e2a4c1768bb885370a6c68d4299860a42da149d3f326821a2a134c31310e109065af8a3883fb23f454a8be48373059c13188ac8353050c0f78077037104d62e485c70e7d03e618f81670351036e09892b280bb159c02e40b780be01844dd40b3906220dc3de875f05f206fc076406b89ea0f6202ac3d32c1222e2028c05501f2052c0fe805104aa166c8ef88c7076203c407a830707ae15a405985df0532517c1d780b700d6243c1b1406b848601aa059c14b00a209541c1406b94a2278a02ac3d300a215a40a582551b6e50f4aba822d0296014412a859b1b6e0f5c67d814b04aa1e640a594592d26035414c85690b9a15f41218269023a015482890592911014607a87090e02052c10783c7278a01ac06d80d50526089402880a5285225aa052c0f9016e02cc120802c80a3036c1e3822501aa07f4160805101f202dc059874280a3036c1e38225052603540358701278a052c0fe80f5060e50a40288135014a0e7485b4135841e52e401640db87a6052ca9683070ad21d2c2d188a280d7052c18383d70ad207eca1e83d32876552c05c81d701b604d403543c78ad255d4a96830702960e0c14988a28707231c2b4941483fb15a438487010296153c0fe955907060f2431d83c701f203c405c89fa87930f5c1c185b50a561c2438081fd04764f140a595592a4a153c18385690c6a18ec1e383af01721aa415d879912e652a419a8976878f18d42ec85b50e024f14a9294290d525164a1481fb05763fcc4ca43918172262a1c1c14b0e121c040fe95592a4a15a416443078ad2052caab908907065494164838302964224aab9341074e0eaca1483370aa216d42ec86350c76466412a830707210e0e1d48382860f25a4384830687230044a9c43838aa21c3c38095570296422434583a70756549419b93f307a60e0c3ce942912d255743cc82b313050e0e1d585690bc20e062da90b686ff113c23843799262045a119c68911de195c1194365980643821aec05f079d0cf61d3910a864f1214873408d811a4f62152c8211bd233248288413090a056c8368fc303160a92185d11304f642d217ad4ad03250bce86f848520c90b2e2428b94858b160c4b685a90eca113424642bda196417486d8a8520290a968fd9202825b012c4d9408d825a0234690426b972a12147e1424d8d061adc85c966b0d99026e04d9394849711dc272847083fb153c21a859683b70a1c014879c83931b2c36a8594838f095c12f806319fd000e00192148383000c8cf41bb80062ad20d4c0030f050666001877e82ef000c0e441718db21b3c11e412d835a4f62095d0250826442a08cc119137a417a08cc043007e405a08bc73111d1043e5059388814335844aa93a8812b0ee490790b6809b) (q (ReplayFast.packedGroup 6 0x4fc40b884f03a20c541848b2b16ce4b8477483570b9e24cc5a841e5a46e285c9348a55062a296c26080d682ef261c345888d093a48b20aac169018a1de2073d35914a9035e06b82fd191d035e22a80e501d6035c57040e581ce319c17e8c8f15c20abc0f28b6308aa295c0568077061e335424c87d30ec20392073c1e516c60bf4647831d15c2086c157845514ae02b40f4816702aa335431a82c7198a050c03b80e7195e1bbc4968d99027e03140bb86ea85fb0abca83821a855f0abc1998c8e855f0bf466681e516c611541578a56843707945b1845514ae02b4669847d0e3a2b8410d92f51999086e570847d08aa295c934807708aa295c64784990fa61d840f28b63015a03920aac45514ae323c24c87d30ec21dec0f28b63015a07a40b3818d01ca0f440aa821b195d11f666a831508fa323a17ec31519a90796570831919aa0c4c647872308aa295c0fa81e5199a51c441e87d5263d079622a8313191e035c0758a5700ee0c6466a81e5198a0bf424c81a90fa632bc3b08d990fae04fa17ec4550626323c52b831919aa1c8c9a28c4083cb0bf422a831303ca323a23ecae108aa079652b81e519a507de0fb94710b2a248222ac455062a115423e9269199911f666a845502220c241898c6716c653a48fe4455991e0f5c199d5951999035e174845506662d8c23e80d68667295c17481f50632335439183330fa61d8435f83d1195d035e1748a5703ea12043af80d68903295c03a80e888fb02b452b40e5991e03941e884e688cb519c0ed445783e6416222ad45b199911162b4958508fa369a21dc22726d105fe6d4817f0925108e05c807f010215c40798455084623fa21aca13144a12b4515443380ca281a207c01f10f90fae1d4814087d3170c46f41a38346280c4dc43398d421a7c42288ee866310cc13f840e86430c8403d807914110c8650f80771511003e007867f06b9078600f90a30e0654da00cc315056e0064adf81e10562546c2e585af06860f4c50783179552569a175c5d71a510b7eb0495a883c30adc1d481e11d4e0064a0e95a883c307842a985910d1907868ef81cf066e020c39c801912a607842d785ab0be659f418b4019a98a006438242b3835a26ca00cc73923ba073c9e294c52a4a254c00c81e10b5616c44738d290f02095200cd1dd039e4f14a6289530566148c29585ab217217cc00c8d2916f601bc1b484571a9d0acea6296cc83c30acc13c81e085671ce42c141e18e720782141c681068a18e40ed81c684f31b7c13c95bf1d4e18a401a42798106052ca9241ebac8a0fa20dbca7305d629aa0a0cd9d147e12cc13c8a8a81d705040f58a2701d60c4c1848b130f5a2e9c93481670d8e2f62075c14103d6289c0758bc9176a4e0c24c8bd90fa61d8454781eb144e0f445e180c7122905060f58a27151e07bc0758bc917c20c645898121036e2ed41878ba70f5a059c0c687770f9a13f4198814109ad06de18a8be081d703ac5ec81b717c20acc8fe88330eee0a840f58a2703ee159c14142a185660a840db8be101d62f645da892929a90ace0db8be101d62f640f58a27056616145da42b386262c4a150c2a1036e2f840f58a2701d62f640fb82b3067203b2159c1eb09990a860db81eb144e03ac5ec8be1055e2c4c26e81c3018a031c5c68bc30bbe0acc24f8bd5257e0e2c9618007174e34bc349835707b60fac5e8934f088a206c15042b383d6289c0db80eb17b22f841578b13247248dc5da42af895a13820dbc0eb17b207ac513893d036e1cc418a8bb506322c4c3d6899b27462f543e986a308ca1d8431e849d0b3a168c5e141b7951e03ac5ec81b703d6289c97a83190f5903ae0f58a27055e0c545da8a8f01d6079426b40eb855e0acc5e8846707a259bc0e68a8f063257c4b04887f01d62e6a159c1eb055e13340458a8f062a0acc26b846d1f110ace6e18bb4855f0abc9348bb4855f07ac1578be1065a1c8c16f8b13094e0acc0f58a2703ea0cb41e88bc3018e2a3c2668dbd0eda135ca44846d0cae542216fc32d07a22f0c0f58a27187a13344948480855f133c0f5801f099a3e2a141c309174d07ae0f58bb505be0a0c1e9822d06120aba16fc1eb06262ed2141c1eb062a2ed20f5c3d72b2a2f620ccc883087505060718315061e18d4a4487ad12c2195c00f8851099a231c2728f4b1d2656b2075cb13061e2e9c0b38315176a0c740f3893d02820b7c19887d302ee03ac351819909ae1cc431a8435094a08f451380c5018e2e342ef8bc283330c545da82c30cca0664a308bd883332e6c0a08b1309ae0b9c0cc876f15da2f2493484d70b3615cc23385b88333050419081e709ae1f043e784fd176a0c541848be1174e059c1418199171a08b451380c707a22f0a075c83917aa2c4c0758a2707ae17645ec40eb8ec220e458981eb17aa17645ec83d11786031c3d680ea8bb307ac250903c8ad315a49e945d385da31ea2e0ca5914120bb452340b7816e4e22092c7e1015a0492117c6a70d5608ba2ddc7392c1509be499826e8a7b14f434684d68b73398cad545b38aaa0a8cb6888b68b5b174481545a9953e2fe41768c1c8b4717942eb4595838649aa2c1c8150d1d15ce5478de117690ace1598bb117aa288c1e8915d177d0ace1598baf14422f448ae888e8ad345342414567895a02b4950444f825e113ca04455f9f76) (ReplayFast.packedGroup 6 0x52c07b800107ae19d41e9817b013e22dc2ba80a32ac643b49bf95d2814715d423b84791002106c221409f829603dc000809f0b0e367204fc0f7003e00041eb83d30cea028c04f81f31e222b2a051cca1054632f439693510aea306406780a310fe085c1df828e814711dc3be8cde813f03dc00f800107ae0f4c33a809f077e16ca04fd3510f460efc94b405588ee56a2016c66d23b5000601683d70262084400f80f701e603ec00083e70e5e181c9ec841b06fd00060a588b900aa00b41d383d307ae04c4108817b003e01fc04080f701e603ec04f8001233211e423885190a3a20044628239050e099c0888a5f0aba04744ff80051b061c62000c399074e100c1a78ddd110e000446988cf04fe3f8c7f4874f1fc9027e0988190807b4084849910d0252431a016c13101ee2e5409880a3005a42fc882402d81f603cc00f808107a600b44768690805b052c00f802d047612144e5402d81f603cc07b801f010201fc0bd802d0422100c01e809f23de27fc0268ada813f084400f80f301f60f9c227809f0e5d00f620180a3007a052c07d80f301ee007c040807f02f600b40988539042208ec0718f8d13fe069c56d8185011e02c43ab878d042a56a40898d44814703ec07980f7003e020403f802d01463f64201817b003e020407b80f301f6157c7f489ff033a102c7f0844f1fbd028e098801f047603dc135402d87a604c410883b9005a028c79484891b5100b61e983b901463ca401683e7118505ee0e481e502f507a636781c683cb079407b81c9216d07960e4801f01ee03ec04080f30c820aec98983190c8227fcab3830f1275072636f81c90296007c12b81310aa601fc07b80f3026e56fc3aa83d700aa08e479095b08393007c040814b01ee01fc0e481311b420e7431c86290a2218d412b82bb05ae56fc11c41c98c6a05ee0bd81c902960154ad441c981ee05ec15f814b00aa007c1eb81c9047603cc07d847108f25934314868105061c2427489d5139609fc297882111c643f20e4c1c9085206420e4c2bf0c76190c0a5801f1b4205ec07b83d3077207245e58774839303dc1dc801f01e603ec21c83e71b621cba0bdc01f00fe020407b80fb02964d049d08557074e46641cc8d9507520f5c31d8da1112205ec0a58dd100da33e20bbc73102ed06d626580ea83472a5c5658ac311522b220b7c6a32c9105860e495be82bf1cac2e885eb25824162076cacd098229ca070cb0f0d36212c42c8446818736cc0b080c307a2265c2b780e1010609342a786830bb603b417f82790a1213e40af864f21e21b9c1dc830d272a579a0afc0c3132e36cc2a786830bb659ac85c85628187265c2b780e101061a0c85c854f01860aec67540c382c20f440b08683034617fc233816f01c2057c2be80c302b228d49bd81b515fa2b64575965b155d06d69bd8077122a1d743b787ed06ee20fc96583590aa9068e341893e82bf0584341899702be119c49f89f082bf058406183d102bd030e0b080e1010609344cb80ed0d06030c18c830d0a120a6c697839f03fd057e0b780e10c2615f40af81590346313c1768ad7153222a456841a3948a2fc464182b5157d057e0b780e10c2615f40ac815f0e4a0304426885510c61f543378649256e29245fa82b51585057e0af8729189e068c176864915d1068e33782a910d1057e64b8bf902be2b220b7d26902c103062e780c082c3058417f8db301c2020c1268997014e09e41ec843b0cd20ee20b0c16101da26c434180e10106153c2ed90b907b20f3c0ee8dad08ed05866d9868308f2100c17f823b073e2d320aec5cf23c64b1a076c6830a9e24fc5e540e787a20e5a070c6830a9e1012061c431063227c2060c7250bd502ce26a84db154224c2055c0ab063202ca055c0b30156319406b8007191a29540418cd10d3612643e987cd1006216456f80c3037a05bc66380c107be038496492c306f64aa465640e18d4e23bc42285fb178d030e0558c6519a2001c34d8c8d14aa12643e587bd05f2098406b80e70b8604fc1ea92831959030630984468167001c055831b000e323406b80ab18ca29545b081670e5a020c31a8d1f1c561cec24d8cad016657dc2df849d274a177c09f40b381ae1a4c0da820526e604fa055c0d714aa001c646872d15be01dc966830d16c1001e934800701560c2463240ab865a07140f29269000e02ac09f8077246e347c06b80e90eb61ef45b081a301660c5466840b3910a4c649b98cac815749a491b800716c2079406b8315113e3342003c0b301ae0cb40e29269246e079419081a32bf220dc3af80ed0386035c0f295f9106e1d7c19681c524d248dc05980ab018204fc39580e925fa02b458682e3165619dc1ab80070a2503060d180c52bf220dc3af832101d902ae05981e524d20cb40e292370346035c055813f01c21cac4398b0c815702cc0f280d70e5649a419681c5246e068c39c80e11212242c5868b5d00ea050cafc94210c3220d4418883705c62d443b787bd0ebe2cac2ef815d01da03a418484df037e030406180ab16721a4c1db810305ed03860f280d7255602cc0f2923724d20cb40e280d7062a27f4b5d92408167079406b872b24d20cb40e292370346058439c872b065a07140f4865500ee121c30c932716a204fc07085df053a08f418482610d2602cc59c41e996ba57e43cb8835106e))))) (q (q (q (ReplayFast.packedGroup 6 0x15e05a801707ae00045be8089011e33c465183470162015a071c3d3016a0f5c67d801701c6565405a83d719f6005c0008ca7190e252c2e79059016315f405840e38bf2516c6538c87186e173ca67905906e6432a058c0b12145034e1eb812e81a3170c60b405d9192317c4648b3700b902e61e98bf0816b0c6405a81fb00020ec4230940728520eb406880d3036502d60fd800101720c344fb90b6816302c400080170de902c619b802b0002413412c80b501d60f5c2e189e280570f5c00086350e620c5405880e3005609640b688ef01ee51246b140f78b7e02d61e980b4813f0f5ca2b8674805703d42cc80e30ce61a944f48635000200ac19c831507ae0c6467d801709ca027c23488a301e70f4cb2540e3862a03d431a83d7041e03cc2cc83390632038c67d809e81e7005c00080f308d24d3c43e40f387ae09da058c23b000202c412180e38e6203d431a80170aee038c2cc867d118e55d435186a50da603cc8ce814d055a0ae41f840f3802e246495940e38e6208cc06d84db09d502c611d831501ea18d41eb831919f6178c04fc01707ae15f42cc81d30d461b4c167811101ae174419780f2802f50c400b89570a4214741d483ab0732377402780012852516404f8abd245607ec0cc409f80020eaca2c83d728620ea41cc80171bba11c46b189570a320f4cb5a891706ce501c45340578b86173c57d8ca319e607c42c38056811f32ec2e18cbe80fb2ff42e18bf880bb320c2698cc2802f0eac1d490b7002e0174a1883d7085a11e44a2801300fa4e341a2407d875600043848295280e027a02ec3d7208e50c200bc3ab0752005c85b402395f656545664017800204a406a943b00020eac09491d1050e0844a188017074e0e641d483d307ae038c46586b31d1a03dc37e86a3271a1a7c047802307262bd419882c30aea20040888477069e136433288ef0ab615bc0bd807d033a187442b885b0f221d5c0588f5100ba3d22058cf4504fe051c058419d9ee609fc7aa407d833a409c0d3807d0ea648320d3cfcf04fe08c20cec61d10ae21743c8878f241a264c118417ba1b627942bd861d0ea2483207bc3a707523a3400083ab23a250c41e983d72bee092c23c834f0836084c400825f10e203da094d431074e0eac1cc83a907a60f5c000896f03b2125c4b48129062a41446f48cc911e22082094c1d912d225bc46595f7049611e420d88010582523c4d08922822711eca2088cd09422c5a079d0591919027e1d383ab07320ea41eb80012852125c19a8de88113515c2e186b0802f0ea41e980010226005c044809f025203cc2ba87f881e700040794129813e005c1d583d3000208041e491d128b203f437f80d30252118c2ba823f16f504a61d5800128525164100809f002e0ea44af87f8813f027c04480170252044c1d583d307ae000423b847908362004a2c80f30792474437f8b332c1209740758b8709ae2c14a638b9881e7097c438409f81120e9c1d5839907520f5c000809f01e60f1204fc09f002e04a41d4800102f614f4acd839082f70e9c1d5800126820f1204fc08907560ea448f4089800202241d48113002e1a349a088f3240a0e9c1d5839907ae50a424b896922d6597c53c4089802e044c1d383ab07320ea41e983d70002067404f8557069e23bc23885bb2852097c24b817b0ca6090404484a91bd1067600b8191874e0ea431a84ea82f715d42894179ad1e5332097c12f029607c411a414b8b5a3004815412f99462fdc9488c5c816b0f5c0758b312b2a2a345e081f12b91027e4ab80170252044c1d383ab07520f5c000942912d2097c46f910b151a30a45494017802e04bc08983a707560e641d483d7000250a4a92809f029602d423893d8829711dc88240b5aa4a442c2a8858f027a1d9453c88df27e6441204fd429072229c44b44017802e0ea420484692209005e2a88051074e0eac1cc83a907ae00049f58a71002e052c2b7809f2852442c32a82a7016a1d9419a414b825e000412a412f8afa04a408983d701d622ec46b85e7025e214c43f883904821caca3886b5150d04be09480eb0bce214c41c884d0fda0f4c1a583d716621ad45e08bcf06b20dd2094c3a9000208ec311811307520004887824f1f1d044e1d490d881bf037c64040ff8b9e174460240fb8b0e162c26b40f78b1a29ba079cddd08f1028e03b81f6813f1544ae6408184be135a03fc0ff00b101b635e88c0805b199c335866d038100060bd802d0296007c47794d91b420cdc0008113093a0e741d6806d08460c6a036c001003e03dc07980fb0f8e05e447f402d803e052c6d083d307ae000404080f7013e4f149df871b005a01b457e8c1d198233bca3881f31062131c8f387fd19c62cdc8be8c7506f61f1c39a812e80db027c9e286fd0e36007c18a814b1b420f4c1eb800100fe020408983a9075a0e7400c95bf0146108c493941d00da4372089c0f7000242da016d3c50dfa1c6c18a800102f603dc0a59563005a161c8ed80a38296435c00f8da107a60f5c000807f010203dc2df83ad073a179c8848423124e214c53c8839014651c4168402d82f6052cab193c50dfa007c18a8da107a60f5c000807f010203dc33a80a3062600b41d483ad073a56fc0898927283a0b4486e402d805a59c2089c3d3003e01fc040814b07520eb41ce95bf124e50744c490dc813f) (ReplayFast.packedGroup 6 0x2a2a03dccef05da2bda02ed5890bcd015e271832880a30c540114029804600acb2f40238052015c1eb8cf1016a2de457b81e700a2327c3918023231a1f3c3b780eb05d201ec1368cdd11ea3134a71831a80a30f5c02b802915ee008c0758017000208048ef8cef05de22ec83e402980ae008c05a83d70002014410091df045a0c241f180290b86027c02e8ba5156e0bbc638405187ae0f4c028808f0b9e01f42c589c708be447c53d407d8b862f72028c3d307ae33ec028872d231a40ac3e885cf109e505c5e0405187ae00045d98b49158e162c03d8051026256fc1d695751f660c6c1d88089290501461eb8bb3158e01ec1e98c810b9e162c6518b4900023edc18d80510b3614c434986af2906094202bc07d00ae02a41168721016a0c2405240a980ae008c07588bb0bc5015e03e80b50046015c8fe8831103a20d43b784c1095a48e40548c5f016203ac390801707ae4c1461982ab07a6033c2df85c501a232748ea82cd028a120c34c95850806029c057811d06f659441ed83b90c2610f4069842505b5034e1e98c831ef6000464b833f28420d6425d87b31f25034603e80b50046015c26084ad247203ac05891fd106a1dbc9828c3307a6320c40b80a918be0f5c67d872100020604a718237192e11c40a184c3293d033e0758f7b000205e44b981311f1d015e2698b4b0b86015a03ec023016a01f44f080e3019e2a040fc8b4e819f02d4011807d13c20f5c67d85f90a0220dc41e884f0faa4ae42c588a10b9e0f4c643407d804602d410091df045a01f40758b17171e07b42e88ab320b101f6116820123be02d40678b8115022c8c5c181f300f9033e116820123be033c116820123be0c2406840cf83da26642808837109e033c1e980fe819f26642f583a31bbd01f62c486d6804701f401193c50e360804184822d23be02d406780d101b62a0459181f301a5036e10091df045a0c2406881ed01b5034e2e880d281b70f4c07f80d3800241642be825e81a333d457f8c1f18ee51cc41891e707a62cdc66140cf814a033c53e80a91571033e0678b21167a2dfca39883123ce0f4c59b8b58819f12b406780a981521b22067c01707ae000463a87b907a6309c2ba8d05031e54da054d1fd10661ddc25694cb04fa471a052c4c114da02941e9898e814b3ba4429883928e101f601193c50dfe1c6c0008201061208b41f191df016a0f5c014807d18de2adc6388bef0b861744b328c25014a516407e82d9017e085c14740a5804600041008309045a0f8c05a91df278a00a41eb807d18de170c04f86ff17de17446388ab72cca3094114952501e20ec405283e8813f19d41d890d880fb02d4011820123be08b4184800107c600a41eb805d0cea42941d8826301a2436202ec69b063e0f5c02e8c171832161c07083f3005901761eb80012522098c57b8cef1efa42b4173815b08ee3134a34901080530f5c0008b7d18362bec6788cf318e617442ee81e702ce098c42988491efa42943bd81b902b6497c0c64023847602d41eb8cfb004600a402e8cf116f2327c391801700fa12bc04f80a707620c9c142409f80520f5c02e8cf1016a2de403e84af047633ec0118c9f263e1f343cf8017013e098409882cb0501027e03e849b07ae02d467d8023005201746788b79193e4c7c3e987c9088a339457b80010636022695e839d1a320a2203ec3d7047602d467d8023005201746788b79193e0f4c65d931f0fa61f242228ce50f9a21643cf880313e627d498883bd0d261bc434b869500fa029c05480af01120a04130862f013d02262a482150f121f8c3c3838706b60f0203ed3110d2e1bc498f87cd10b20ef43e987c9088a200c3bd8723050a367c0ca8549007e08540df8165032d01761e983d7016a00a40118cfb002e000402e8b49194632044d68ac70e3e173c2f4885310aa200c03e80d317ee037c067917d230e425410b837b06ae325416d8c312cca06ec650816919364af412d83ad00a20fd41e1407d80520f5c56389ad016a008c00080d50b0230c4b328ca100fa531409b407d802e00044ec831b221e441402883f480bb005c1eb80010e5a052c8c6902b0fa2173442780db13b2179a014c023016a00a4aca805787ae33ec1e9805709825b446434057ada22d02014c5f9004602d400b800101c602c4a3884d315e620c45a591e70ffa05e41e98c8300522fe43888e55230e0dec1308357257a0eb41d795b2804702d40118057011217e407180b109a651c45a5807d106220cc41b84ad07a6479c3bb884f190601743888e5506f609f416694eb193a115426192bc81c75654653408980ae17e401180b50002170c04480ed00fa51c41e985d11062321c22b91e726963aca044d59500af02241eb83d3016a008c02b808f0b862df460d8ca325721f4c401831b212a538c670405781120f4c2e1805681130f5c1e98023016a305c6788b791976327c9e987ab0fa61f2c637880323ce45f484a8e5506f63374130827d29c6236c0448ce5257a0ebc33a4023802e0f5c000858107a6008c2e18029011241f400b800100a24f24b049532805302d405882870052160400b80010bf2134c5a58c3323fa20d441888630f7a038c2be805129664acc9e48ca504c2582498c953707ea317a071c017000221f4b04825c81630f5c53e8af708e62b22011c3d30b020f5c02b80e30045)) (q (ReplayFast.packedGroup 6 0x287208dc0011485044e04185348223000451640ff800228c207ec001142103de0008a5a81eb000452340f38002299a078c001149903b60008a2481cf000451540cf8002286a064c001146502f60008a4a812f0004527408b8002298a041c0010105021674985b513cd01960898bd7119a2f4a031d0cb20be09247c14061a0de09247c840459962174c567401788da166a00ac63302ed004682d8fc3200e417c42f906e801f00540648011001e0f4426a84cf13e250742ff95a8802b005c1a98014802f0044000848d11720f4416f401580223b6c00b8015001e0004045857d04a609e41ae9559077215ac1e8837b0cd20a7c9a980bf039e22dc2aa8dab02b90056008800f000246f40458613010601c40228c350ece00542be82530a9e42e4302865907a207f450288b72c02068c15a80e4802f00448694015800234948de808b0106011461a95590a5100460318061002e0054008850301864e84000808b237a49a41b18323234a43c40ff831a80c70184008850327420ee42848011018613c40308017002a140c9d0800f000246f40458063104a4e2405085090a16140c45c926929a2089c03284670cc608f4073848f0d5e147a032c2e120a1018e03080110cd101861cf8df90002030c0318767002a004428185092742003c041806109221c1c384811b0ab22712030c0010a1637e41c7805f00c201140328175017901960008d25237a067c0c140499bfe275200bc641001e11d400a80110a06142400080c3186a18fc316808b27420c3cb2686cf03d2076c02b89330eea02d200ac0110a06142406193a100023494041841d0c06005422680170a46146c2db82c50bae30d405a40178186000404582570002349420e94510a16005422686030022142406193a1001e022c0418e1724d230d40ff80170a6a18fc02491d30635012604b844d01861c24b2681c70bbe0a5c24580b4802f08ac11381e913e1004600080c3186a22e42a985092742003c1e896090022234400b837d1222110a008c6df0ea9003e000808b0e6e003c33d80ed0022154c4bc8625030d0046000800f08d6349400a850300ca012402283d10eea0ee2007c065008a00040459507010600442c785910cf21344042800f048e0a9c06740858002022c13c858f010603c2008c3d100ca0124008836b2b510196000808500ca141c1c7808b00c603b469291bd010622e42c78279097a13441d78183130a091c078c38105910196000808b010a018c076892500c2019422487371a4a46f4041850d14ea072c078858f04f2164433c80f3092a039c9ca83b881e7180c20081e3045e08f2078c0010a5903b6061825681cf16dc07340e5959632140d48c9881c721fc0868476807b00f488440e1ac8a4d3c12b40df80024e2206dc6bd09d9019e1ce806681a7034cb3940d582a6511a069c44b2d35034654395951519033e356831a81974af435d89e926c50306ab095951696179c94494be81732d2450c8b7900bb07d402e40b586460f62059c00106c502c600f8001070502be0009630815306dc4f7820c814b558494b408991161c544e5407d831610540ef889280f71b2c1be4057847a1144219405193f219b46ce402b8a920ed2014c2472549008e2c7867d13bd005e31583248003008c01583d7208e008c18a802b0c6a00a400b80010b360144ad5402b80ae00a4011831501ea005c00082370056166c03d8871016635f203dc3d7004600a40008237005611e42cd83150b1a136c88e40578052008c18a83d7000208dc015859b08ee015c15c91bf10e21dc202bc0170046126c0148001046e00ac1eb847908ee10fc22580230052000411b802b0b36005c43e405181523e6a014c051005201f40988023014a42e41878e9320a10146014807d0262014401180b5002e0f5c04488b700f6015c2c0920f27c256546528c5f16962b240b3923f125e0392044c029016a0f5c0288cfb004603d400b8001011203542c0829f044a089c1e9826507f5022603e802904c202d41eb805119f602bca5f808910620b0c8f381fd1caa0f4c2aa40af87ae33ec05785d1016232842ee884923ce0f4c72a8c8081630f5c396832f231a161c3e591e707a6375a057cc1917ee04ec54e4089805201f413080b507ae014467d823b011252fc41891e70ba2057c472828d0516032c10f9595029e1e5202bc30f004500a603e80af0262008c1088635022e126c014802b10a2191c2be830f131a03d402b8261016a0f5c0288cfb016202e41e9813d094a4754725815f0b9e044462c8c7d157e2d048e08c7e817304c41088635022e126c07a8057027a12944e040b184c2084405a83d719f6008caca9457023e4adc3e584a50f7a4b4c29f40af804600ac86940a987a615d203ec02300fa00ac39886350052229400b800101e654da03ec07d002e0004052953310861e9a052c017000241f2047c30f18dd01f601180f52566014400b83d7000201f42d488b7061e01ecaca8c5f04c6429c7be836f07a615d4854407b80f6327a03ec02301ea4acc02880b507ae01f40448bf7153a0bb460c408987ae33eca5f8837109e56545fd8587018202e203ec023016a0f5c028801700020c3c2e88cfb00fa02246508c6120b2098c54540898ba217744728849054631748f382630e1642b410b890080fb33ec03e8587065d01f61979595168e) (q (ReplayFast.packedGroup 6 0x14c31a81f10b320ff2029c4031ac618d439886890262100c238830f0c6a014c0ff893311ae02e41aa40538e62000431a8315115604c418c812f061e014c049856f0175024e0e98731000218d445584031ac60c3c05182cf01260a4c14c82c0814700041e34093859e0a4c2ae408f81460c6418a830f000218d43988131115602f4234812f00ae014c098846900ae007c000808f054256b403c81b4811f007c67d8001018203242c595ad011e0cbc04940c981da2f4c5d284ff1715030667d9595297e20dc3af884f01822e84584811f222a2e12060c21d16322a5c9208110817b035c0559595014b2d0c07a80d52555028e31a8001022e126c18a831909b6035c05581a32b2a4aac5a1409989aa04c2044c1710111024e6a480fe811f252405e401589b60052012c2790049022e0f781728113241c0dd407b83b6240a00dc01b00010076124801c80df4c544ac406d82720002033c41f048901962c781e4808f011c084405f9faa01b47f1405781ba24ca02ac20302cd00f607e8079152500d69348000805b149406f4029a22e417c8748f830c424dac4c9402591a204f4014824702c100662a98388802308dc13c83f6800f4ae405680f480030004003889b0b6204c494183a91476006419295bf006a3a9c1d6802f0022063c2df80d701562b0409f4011875a00040038a3b07520c94adf80350882004409883cd0762226c2d880190a9a165c6c9802503d60d8409940118002001c44d85b102624a0c1d48a3b00320c94adf80350a9a3a9c2be85bf03ea0eb40ee802f00aa57c421b80d7015604fc2e8818f2865001e02f8001000e154ca8d88d1068a0ea4008802d2b7e502c55481e104ae59343c040118002017c00385532a3623441a28df6800f015c0168131079a00041ce83ad2b7e017c346947911de0ea400382730922097c5c88064800f015c00083b1073a0eb4adf802d00be1a34a3c88ef07524a2c0038349089641340868517074a00f429384850021001e945843f0922001c05595951916324c24f8d7c80af00041d8839d075a017c34694d911de0ea4332802d2b7e007c087940b00ae503411d91ef08d225dc38d849101560bcc469818714ca1214051802b21d1017e01680012b7e017c1e6953e80bf00b4000806700de006439e82572a5a0ac409b805e80df00041d495bf005a019c12b8349269e0c941d6806f021e272443a964d282501be12f8067805a000419295bf02620ea403781ff2506037409b887500ce0544158801f06922e441d6817f08f210fc032c19b00ca35f2037c2b7000200b43a6904d07620e741d680eb075204c4adf801f28f201bc07d8d7d147e01940f980cb257e42c40568b0280df038c134907c80ab07d40eb815c805b04c46ad80012b7e0ec41d683a92b52437443e840f021e08ec12b80d90112110c161809310da13d2000c001132200b403d813100de356c36f85c70b92000436886db038e05b41d4839d076238140fd8257008e06940a7805480f72734037c5c70b9200b412b934f02f604c4483825700de4d3c3ff8098800300b4398800104ae17242e3813500f60662000c315005a06cc0f881e90262177c2e6857d063216fc04580a50b7e179c000885302ca4b643b080bd06822fda045c315005a06cc0f881e90262177c1d685c702be15f418c85bf0116327c5bc8c1701e6314c05680c5273e023a045c1310b7e022c95f80c12b2a2fe464e80f109420552045c271019e0324045838b07de035c255924b12f642ba064cbf91f320322067cb4b1f32033a045c14d0236022c13184a1215d053605683b102d63f8c2508c6c805b0eb40168091832a1b7c48d84e502ed00b62e385c90262166c016904d00ce0ea4207934f0af2207a016c59b026203ac26b83a907620e741dd83ad01f6103c86b8e7521ca442487b8fe5079602440d891110c2e1f643f183850b4a169c01640d9a84a019a02fc25700be504a04cc5df2a71017e12b8099269d00361cc80d9260e0674213805f0aa200343a3858f029a189c1a183a9074e261c7468026829b044c0a6838c817315bc15c91bf0c02522c4b1819b114d020e30183e7249d005604180148003000405c40b5800202d2100c001091907fe00089a4836b00040da41fb8106196a0fcc001056502de00080b6800f000400341f780021702055c001015507d6000808305d507ce000843482ef020c0bb41f181060ce2096c001025907b6041854a821f000408741e9810612720f2c0830961042e000810a83c7000421041df80022d920d8c083036101ae000806a8137000404d41d9800226ca0e4c0011bdd04d604181348383000441741bb81060de20dcc00115490236000808c836f00041a84035810600d2077c00101dd045e04181168367020c31841a780020c820acc00102b1068e0008be68097000402541a1800224320cfc0011869067600088948333020c33041978106192a0cac08307b9063e000860e831b020c59641878002128a0c1c0011a4906060008d3a82f7020c53f4133810604ca0bcc0011a2d05d60008f1682db020c0d04169800225320b3c08305910596000831082bf020c422415d81060e520a9c0011429053e0419550829b020c2eb414b800251520a3c001289d051600091bc827b020c3d4413b81060f92098c00107b104be000820682530004506411f8002) (ReplayFast.packedGroup 6 0x6dc4ea403183be07dc06b80450e763242010c00107a217241d6839d0b8e0ea418c926902b21ccc2df967308ce10fc02e84f30226008445b85ad03f900860c6822b03aa065c0a4401b80360c3c1d880210cea000439982b7075a14340e682b124d20c642e38177031a06dc7f0402193da0514036401b821e00041d883a90d66171c00d80470ce227e401886650042139411d815f0bde13144e7404780360faa021c3551f1900fe07b80d719264574659403b80f2042a01cc201007200fc01d83ab04fe3f9201fc3a9000a00e401f8043074e0eac2df8029008e3f5c7f1874f1f75011e13f8038807f1a34ab1803e808700e41d58fe9075209fc002403f9722020201cc03920cd00ee1d48004807341ac82e906f0cda14ec1d583a71f8641a401d906508360ea400286bd0732418c01f9007201600e420a83a10c3a416c42b95870fc614ca01fc50f0162576a01dd06b074e41a41d58fc320ba41bc336853b080e00ec059842f0162069c7b2403ba0de401c57892510c1100de1dd8130805709fc4ea4029800a09fc014802b0e3246dc51f402b8052001413f8dfd0fde184c22c80b301d6170c26282b91ad500a606193f30e32001400e827b214e07245ca401d803a0ebc00e80050052102c13f8fdf1e960dbc51f80691fb500a60028485199209249f2401d808600142a0801d00520d341dc87dd04fe0efc423920f05f6017a014c613082222f46be80671a09007600e8411006d0076021801d000a035c014802b006f072444c402b860e058c35e87dd0bde20ac915812d08f6061425b402980860014014816304f617d40e490aa8053001487d8f8b0b86062486a401d880610bc215841f003a00a4021804b000a15041a687dd04fe37a442385611fbd00a6002861321c6437c35e85f50052432a00ec41f085610bc2018005003e08ec24290e321be1af471d803b00963f62002c01d00563e3c8369105003e08ec0028403085e0c9a002c005222600ac7c7801d220a030c058400580563e3c00e9105003e08ec8368005221e003405b90e7090a1044885400580563e3c00e9105015e43cc01b90fd0bea00141b690e6800b04740028046806f00ac7c7801d01de4412015c02b21ce0eac7f3801d0056439c9a0911320da44149f9910f06e243cc1d383990a1e442c87c90fd006e0ae48644037880e386c08381570f1100ae038801d06960dcc9dd9105221e030c033911321fa102c83680370186444c2a3834d0fc21e3c4c990d8803b441403b9025007e3e3c86c815b20da0924015910f0f360dc487983ab074e3f9c885801d00fa062c87e911300fe048a015c03f1f1e4364836824900ee40940ad80c30aa2444caf38665005643f420d91031fce01f419e4077a1b200fc7c790e713b2443c0618deb20da01061248484807f441401f800d008100fe00f823b204a443c836803f2836080403b404180ee1f843c7902521ce41b402080c3222614dc4494041a0da4094020910f0a6e20ea03bd0e7204a46d488980c3221e0dcc4588f8f080604ac206836d21fa43cca06850306be051a035c4ef10f90176072809680af06b40964035875200bc51d95bf006a0f440004035888650740a0402f875200041e8800100ae1534adf85930e2e492439b84df1b2600042688737114a2aa49248035064a16fc1d6809f005e44c40e581cf092e04dc21b813f01ae06040b485d125b603149b08c9280af56fc00083d12b525074851402188d60f44b254015801a0802003c635000e1a34003805309aa0192003c015004211b404583190c6a1cc426a805703f251341e8800709ca0862003c01507a21354010846b0cfa001c2be86350e6207c408b80890b7e17cc0f680230b9a1174035805d15462b0ca7d8abe80d72ba455694fb15ad015e00a802108da001c045863507a224d406b806b0389008602b801580a600540298001000e0c6431a8731115601dc15b88a500a6000418786350e6207c408b898709be126c55595950041022e00383190c6a1cc40c8808b010e00040478a71115601dc31a83a71b09023e00a808b810e014a03bca7715be2b740e284a1245d01ae8ae8ace80cb18d427588ef29b207a2003c0070c6a019404c817680cb0194003806b0c6a1cc41e8800111561a2c4528177002a19441fc83af074e02ac056882280cb0c64187806b02a618d4398806500022de40988b49167622ac95b8b710fa61f2c27f869d0ec21ef458f85ed1229019600380578c6a13540bb40078632054c029846b000e015c5a281a907a22d0202bc46b07a20c6402b875f0fa24adc5b681a916b1015e03b8a530632245490387d703862d645948b1b0bf6256c585806508ba1192003c05308da01dc00380570242023c3ae876f0126567a02bc0d70e5a4b32003c007018a031c0df805308da11ac03b830f0fd6048463d8057027d001e029846d08d60c640a989150ebe1f44187808b0242035c6448c5b000e050c07c408b80ee022c049c1bd0fd501ae27b805300ee0b74035831902a613dc00080770c6a045c24d84fb106e1d7c047c0ad01d101ae27b959500a6000403b831902a618d416e868d169615f408b8797263a2c641ab806a80a7023c18780010c6a014c08b8093017242dc05dce9b03fe54d205cc319000218d4398812d076622acab3880d23dd028e7e98b27082e59c2049c08f0806)))) (q (q (ReplayFast.packedGroup 6 0xfc010801f0026002c85b8027000a4144021804708ce05140c180e10056259485c93cd135624e4285813b0581011e828804b0fba211c023905100961f6440380050016008400f802d008600fc38c823b00262e5401386bd1bd210ac20c882105ea0bca025c02d00262e5406688650009011e016803f0e321874016803f0e3200840028013172a150c00590b70cda4f9c9fe801b028a42e449c82748087001c00680d70b86335c17382ed188a324c0e89269034100b601f87190042004c201802d007100fe0108013172a002c85b8027000a001c15f88210086100c20684130f6237a401f89ab04fe419430188e10a0a11e2021c02701864f9c003800b003e08ec002802301ae170c0214023804e0afc4108013172a03340028543216e10a420e8de910ca12143ec8fc3201641943f188071112041428a801b1af20052010c0050042001c0148719007e09fc0098b95004e0afc410840d20ca030c66490511722056c15280230356020a014c013172a002c01380390822102c0148de9133a4192010c00500262e542a180270042208415f801d0e32480c3ee8847007a10ac15c80d70036170c9fe403d802600f4002402199920014010815b27c900860098b95004e0014003800d0042006c49c80950852137401180168043001c01080cd0a86040c0238fc300f24f6a023c1252405010e2c38cd6806f436c002854319520d343ee83af108e577c30e4019800e0c9401288d100020ea400c84670a120f440354033a1d2430c7c190e30a8200cc3714023804202b4011400b800a009c00580c320a218d415f8821006e332459a825f02b62ea201bc00b0c5218e40028027018642dc9d0802b10c201541a285230af20c0c03d896e805700ac4e5400b800e004c00580370572011a01bd2690262477c0f181cf006e02541dd8005002e0e6c13f83e0806f04c4021928b014602ec43d400b8e3242dc0238d7912720ae418d81850026001400a85a1104215043328027172a00e48da84ed00b61f642e1800b0fc6035c1c2846d006d011e38c90b7000a009c00d82c10bee004c00e8b95019a058c6f4842b009a4e3402380310093035c2e182f0808f1664a9e85df073602d2022c29105c900fe7f080c30b7e3f0c009801d1fb23eec2f187151bd210a401f840d1fbe27541a488b9147d005e2df8013003a157c7f48fbb1fc23f647e1803f08323f7c08285f51f8600fc2a18fe10b7e46d424287c51346016c3ec87dd0476201c423801f2ca656e46648dfd1032170c03a801701e500fe2df800701ae003424285c3047603dc00f8075199100767f085bf00263f6401f842b057e3fa47e1802d003900fe2df8013007b0ee42df93d9007e16fc15f8719172a03346f48163007a17bc305403f8b7e001c1c582bf0e322e546f48775012a104435e841f061200fa01ec2b9019a360c0b140318b7e2e5401e80310b7e104402394b1008a02dc66440478b7e37a2022c5bf06e64f9a01ec0310b7e00e64108417172900c62df8718804f001c9ec802f0aa60c5a011ca810b8629f2010c0fd0b8604a200dd05b04fe3f5200ac45b1fb9004e00a80130072154400395e7004e4f62009c00526824144664882102b6004c06193d88027001c12f85e301d6170c01e400d95ca170c06b400780460eac006800720a200c4410863f0c6a0c540118021265633242de808702b61c14068400d8046008400d8007075642dc01c800d0aa24fac00983ed2bcd00c60118021009e0afc9f580388047006c0038045063205d46fc8023063200840ec8179003600c41b280a10186016443e4031804618fc31a83150b7a1c1401080230c6a029c0dc890507a20452011c00700360c3c011922d010a1ccc9f080490632008c01081d90136006c003830f1d26146c29185d52bee4f84945831502ea0da419585bd0579008e00d8007063200840ec81790062001408c951f11320c2c0b185ef0bea486c011403180360c6401081d902f2001c00280310232547c44c830b02c617bc2fa802311460ffc0b78e4e8063006c18c802103b2001c00281192a3e226418581630bea008c2258d208047419413d90aa8043006c0038641245a0c3c01080230062011c02888a301a6012c0464051810a4f840e4873301a601264998130808f00c4003801b008b0c3c04a4031800e008c00d86410072154404395e700a62d6a011c015000e006c18781c1012900860108023000e0eac0468c548043008401840238042008c018c05308ed008e00393d88043006c00386410e661b94350869f08a60c3c18c8087086e246485b817900ae05f200dc4db09aa02640038319075e0c5424d86e10036035c264891d015648e4052401b8632006ca2688a7075e001c36e86d3061e42dc13780bb097e0da4498845127b1006e1d38f8d00a611e2003c6df07620ea400084f70d66006c49a8007202a0eb486590db21aa3f5c25c82212369001e00d83b1000249a418c83ad000e02442cd8929015203ec4a0400780020f441d685c7075224d4934802102ee01940a5802302be11740038168804317241d685c707620c6401080450ffe0c3c018931513220142022c00124d206dc4c8956a8063000493485c90b8e0c6406e80310afe088c22e830f00f500c61d4899100922a9a010c00124d20f441d4893507620c64018967308ce008406e899129a2) (ReplayFast.packedGroup 4 0x58c0ad86bd0bea003401d82f3088215b400481752781005e00b90171eb2010480a4017800a002c00180150476018c2cd8665006e33dc06d8060802b002c88b8119000a001c16a8485042a0af44eb90e91f061e3435e815b0ed200340938a9300660614a47854506360744037400b8006070400183af057e002c002800700260fdc54180730ade00344be835c80270eac001400b8016000c50080c3002a23ea005c0030186001400385e30016035c2e180131799002e06185e30006029c0028007002a03ac00585c308da039c5498bdd0e564bd200ac0030027070412f400b8186178c002800701d6135c2e18209060a5934afd4003800e009c85b800b0042414400180c30bc6004c2018022802702740ee81cf0f620aec022827505a6095c18488708007005401e8005002a0074001871900262e5401381af0572006c2fb804900520c04018401580061c6482880130016001400388210072010c006801f02b63322001c71920a2004c85b8021013a02fc5ca80cd000a150c19d8027080621943ec87e10fba1f8c403876b108e00ac41087a1003624e46bc8275230600542cf802d0832005c13f8101128e378c8229065041617d4adc81052366064c578847f0f0e1ae44d181e7028619242b28002805b004c04a402b804e10ac01e4021805a)) (q (ReplayFast.packedGroup 2 0x42001c01300060ebc00480050006100c0fc928b018602840e08d7d18a221f4209844b0a5e0e7c23740098006001420181f9075e004c1b2400580060ebc0018005035a07240968d20800b004c00180050bc60704259801518a1001600181c10232002c0018005000e005c82f900720d23d9482e89cf20de) (q (ReplayFast.packedGroup 1 0x253c01a4001800e000c002802f000249a4adf83a91476097c28483d1081e41f44cf84b4800b000c0008005001e0062002c003000e0c940128027033e) (ReplayFast.packedGroup 0 0x60ec40038003000a00bc000810f028a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33853 : (runProg 6 (evenMask 217) (s33853,get4 s33853 0) p33853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h76 h82 h88 h90 h92 h94 h100 h102 h104 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R Z7030 u44 44),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4732,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2135,Z5484,Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R Z6203 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z179,Z3882,(R (R Z7283 u44 44) u82 82),Z179⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z4920 u76 76),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2318,Z5728,Z2318,Z2318⟩,⟨Z3109,(R (R Z6399 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z411 1),Z4146,(R (R (R Z7557 u24 24) u44 44) u88 88),(R u1 Z411 1)⟩,⟨(R u94 Z1481 94),(R Z5056 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5958,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),Z6623,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4450,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1892 u38 38),(R Z5191 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u36 Z2655 36),(R Z6083 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3463,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R (R Z7091 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z943,Z4778,Z943,Z943⟩,⟨Z2168,Z5587,Z2168,Z2168⟩,⟨(R Z2990 u26 26),(R Z6228 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4000,(R Z7341 u92 92),(R u65 Z238 65)⟩,⟨Z1181,(R Z4964 u76 76),Z1181,Z1181⟩,⟨Z2352,Z5748,Z2352,Z2352⟩,⟨(R u127 Z3152 127),(R Z6454 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z472,Z4202,Z7733,Z472⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5099 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z5990,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R Z6680 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4508,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u102 Z1956 102),Z5247,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2706 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3531,Z6848,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R Z7166 u44 44),(R u1 Z44 1)⟩,⟨Z974,Z4837,Z974,Z974⟩,⟨Z2188,(R Z5635 u120 120),Z2188,Z2188⟩,⟨(R u90 Z3010 90),Z6287,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z302 15),Z4046,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u15 Z302 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5005 u76 76),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2378,(R Z5835 u120 120),Z2378,Z2378⟩,⟨(R Z3199 u30 30),(R Z6490 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4246,Z7772,(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6020,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z6710,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),Z4632,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1998 u40 40),Z5288,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u22 Z2757 22),Z6148,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3593,(R Z6901 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z1023,Z4894,Z1023,Z1023⟩,⟨Z2238,Z5661,Z2238,Z2238⟩,⟨(R u127 Z3063 127),(R (R Z6367 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4100 u76 76),(R (R (R Z7526 u24 24) u44 44) u88 88),(R u79 Z346 79)⟩,⟨Z1401,(R (R Z5039 u76 76) u120 120),Z1401,Z1401⟩,⟨(R u102 Z2394 102),Z5859,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u94 Z3222 94),Z6568,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z590 u44 44),Z4352,(R Z7834 u44 44),(R Z590 u44 44)⟩,⟨Z1809,Z5174,Z1809,Z1809⟩,⟨(R u49 Z2597 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z6744,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2104,(R Z5311 u120 120),Z2104,Z2104⟩,⟨(R Z2855 u120 120),(R Z6176 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3641,(R (R (R Z6954 u24 24) u44 44) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3699,(R Z7047 u82 82),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4744 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2143,Z5490,Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R Z6212 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3902,(R Z7290 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z1148,(R Z4930 u76 76),Z1148,Z1148⟩,⟨Z2338,Z5732,Z2338,Z2338⟩,⟨(R Z3119 u92 92),Z6411,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4161,(R (R Z7561 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5062,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u104 Z2497 104),(R Z5963 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3254 127),(R Z6656 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z678,Z4464,Z678,Z678⟩,⟨Z1897,Z5215,Z1897,Z1897⟩,⟨Z2665,Z6091,Z2665,Z2665⟩,⟨Z3488,(R (R (R Z6801 u24 24) u44 44) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,(R Z7108 u92 92),(R u65 Z31 65)⟩,⟨Z951,Z4782,Z951,Z951⟩,⟨Z2174,Z5596,Z2174,Z2174⟩,⟨(R u90 Z2995 90),(R (R Z6240 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u22 Z255 22),Z4008,(R (R Z7402 u24 24) u88 88),(R u22 Z255 22)⟩,⟨(R Z1260 u26 26),(R Z4986 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2360,Z5752,Z2360,Z2360⟩,⟨(R u127 Z3163 127),(R Z6459 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4210,Z7738,(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5119,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z5996,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z6686 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4532,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5256,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2719 49),Z6120,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,Z6860,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R Z7180 u82 82),(R u65 Z65 65)⟩,⟨Z984,Z4853,Z984,Z984⟩,⟨(R Z2214 u44 44),Z5642,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),Z6328,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4056 u76 76),(R (R Z7499 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1364,(R (R Z5009 u76 76) u120 120),Z1364,Z1364⟩,⟨(R u102 Z2382 102),Z5845,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3203 u30 30),Z6539,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4318,Z7784,(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z6028,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z6715,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),Z4648,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2006 104),(R Z5295 u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u102 Z2796 102),Z6155,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3613,(R (R Z6918 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z1064,Z4900,Z1064,Z1064⟩,⟨Z2271,Z5694,Z2271,Z2271⟩,⟨Z3080,(R (R (R Z6382 u24 24) u44 44) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4110 u76 76) u120 120),(R (R Z7530 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨Z1411,(R (R Z5044 u76 76) u120 120),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5865,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z6586,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4360 u120 120),(R Z7843 u44 44),(R u15 Z622 15)⟩,⟨(R Z1815 u100 100),Z5178,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6055 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R Z6754 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),Z4696,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2109,Z5436,Z2109,Z2109⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3647,(R (R Z6958 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R (R Z7068 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4750 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2153,Z5495,Z2153,Z2153⟩,⟨Z2961,(R Z6218 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),(R Z3976 u76 76),(R (R Z7310 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1167,(R Z4935 u76 76),Z1167,Z1167⟩,⟨Z2342,Z5736,Z2342,Z2342⟩,⟨(R Z3123 u92 92),Z6428,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R (R Z7565 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R u94 Z1536 94),Z5069,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2511 49),Z5972,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),Z6664,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4482,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u102 Z1906 102),Z5235,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2688,Z6098,Z2688,Z2688⟩,⟨Z3498,(R (R Z6805 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R Z7132 u44 44),(R u1 Z36 1)⟩,⟨Z964,Z4809,Z964,Z964⟩,⟨Z2178,Z5604,Z2178,Z2178⟩,⟨Z3002,Z6256,Z3002,Z3002⟩⟩,⟨⟨(R Z269 u38 38),Z4026,(R (R Z7408 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R u90 Z1267 90),(R Z4990 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2369 u38 38),Z5821,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3175,(R (R Z6474 u44 44) u92 92),Z3175,Z3175⟩⟩,⟨⟨Z492,Z4228,(R Z7760 u44 44),Z492⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5124 u120 120),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2537 113),Z6007,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z6694,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4542 u120 120),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5263,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2733 113),Z6132,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3555,(R Z6876 u44 44),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3830,(R Z7185 u82 82),(R Z87 u82 82)⟩,⟨(R Z995 u24 24),Z4881,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2223,Z5649,Z2223,Z2223⟩,⟨(R u127 Z3045 127),Z6344,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4074 u76 76),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u79 Z328 79)⟩,⟨Z1382,(R Z5030 u76 76),Z1382,Z1382⟩,⟨Z2386,Z5849,Z2386,Z2386⟩,⟨(R u94 Z3212 94),(R Z6551 u44 44),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4328,Z7791,(R u79 Z557 79)⟩,⟨(R u102 Z1756 102),Z5165,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2570 113),(R Z6034 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,Z6722,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z745 79),Z4657,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5300 u120 120),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2815 63),Z6160,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,(R (R Z6932 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7235 u82 82) u92 92),Z141⟩,⟨(R Z1071 u86 86),(R Z4909 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5703,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3094 u44 44),(R (R Z6387 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 Z383 104),Z4122,(R (R Z7536 u24 24) u88 88),(R u104 Z383 104)⟩,⟨(R Z1416 u26 26),(R (R Z5048 u76 76) u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5870 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z6595,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4368,(R Z7847 u44 44),(R u79 Z645 79)⟩,⟨(R u36 Z1828 36),Z5183,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2632 113),Z6067,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3436,(R Z6762 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z764 15),Z4708,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2116,Z5456,Z2116,Z2116⟩,⟨(R u49 Z2914 49),(R (R Z6188 u82 82) u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3661,(R Z6996 u44 44),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R (R Z7086 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z922,Z4764,Z922,Z922⟩,⟨Z2163,Z5504,Z2163,Z2163⟩,⟨Z2986,(R Z6223 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z225 65),Z3984,(R Z7335 u92 92),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R Z4958 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,Z5741,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6439,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4180 u120 120),(R Z7677 u92 92),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5091,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2525 113),Z5980,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z6672,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z4496,Z702,Z702⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5243,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2697 u100 100),(R Z6104 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3506,Z6842,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7140 u44 44),(R u1 Z40 1)⟩,⟨Z969,Z4831,Z969,Z969⟩,⟨Z2184,Z5628,Z2184,Z2184⟩,⟨(R u90 Z3006 90),(R Z6275 u44 44),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z288 102),Z4036,Z7451,(R u102 Z288 102)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4999 u76 76) u120 120),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2374 u38 38),Z5831,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3188,(R Z6484 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z504 90),Z4238,Z7765,(R u90 Z504 90)⟩,⟨Z1659,Z5131,Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R Z6012 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z6703,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4622,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1975 102),Z5267,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2744 113),Z6139,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,(R Z6884 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R Z7192 u82 82),(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4887,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2230,Z5655,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R (R Z6362 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4092 u76 76),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u79 Z340 79)⟩,⟨(R Z1392 u92 92),(R Z5034 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2390,Z5853,Z2390,Z2390⟩,⟨(R u94 Z3216 94),Z6559,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z577,Z4344,(R Z7811 u44 44),Z577⟩,⟨(R u36 Z1770 36),(R Z5169 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2593 u82 82),Z6043,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3380,(R (R Z6734 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),Z4668,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z5307 u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨(R u127 Z2847 127),Z6168,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3632,(R (R Z6949 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3878,(R Z7256 u82 82),(R u36 Z160 36)⟩,⟨(R u22 Z1082 22),(R Z4916 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5707,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3099,(R (R Z6394 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u104 Z394 104),Z4138,(R (R Z7544 u24 24) u88 88),(R u104 Z394 104)⟩,⟨(R Z1471 u30 30),(R Z5052 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5942,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3244 63),(R Z6612 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4440,Z7852,(R u79 Z656 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5187 u120 120),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2636 113),Z6078,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,Z6776,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z768 15),Z4716,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2130,(R Z5461 u120 120),Z2130,Z2130⟩,⟨(R u49 Z2926 49),(R Z6198 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3668,Z7023,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,Z7033,(R u1 Z5 1)⟩,⟨(R u79 Z793 79),(R Z4733 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2136,Z5486,Z2136,Z2136⟩,⟨(R u113 Z2946 113),(R Z6204 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3883,(R (R Z7284 u44 44) u82 82),(R Z188 u76 76)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z4924 u76 76),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2319,(R Z5729 u120 120),Z2319,Z2319⟩,⟨Z3111,(R (R Z6400 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z414 1),Z4148,(R (R (R Z7558 u24 24) u44 44) u88 88),(R u1 Z414 1)⟩,⟨(R u94 Z1482 94),Z5058,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u104 Z2491 104),Z5959,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3251 127),Z6624,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,Z4452,Z669,Z669⟩,⟨(R Z1893 u38 38),Z5192,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2659 36),(R Z6084 u44 44),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3464,(R (R Z6796 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7092 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z948,Z4779,Z948,Z948⟩,⟨Z2170,Z5591,Z2170,Z2170⟩,⟨(R Z2991 u26 26),(R Z6230 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z239 65),Z4002,(R Z7389 u44 44),(R u65 Z239 65)⟩,⟨Z1235,(R Z4980 u76 76),Z1235,Z1235⟩,⟨Z2354,Z5749,Z2354,Z2354⟩,⟨(R u127 Z3153 127),(R Z6455 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4204,Z7735,(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5101,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z5991,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6683 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z708,Z4512,Z708,Z708⟩,⟨(R u102 Z1957 102),Z5251,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2707 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3534,Z6850,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,Z7167,(R u1 Z45 1)⟩,⟨Z978,(R Z4846 u120 120),Z978,Z978⟩,⟨Z2189,Z5636,Z2189,Z2189⟩,⟨(R u90 Z3011 90),Z6292,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z305 15),Z4048,(R (R Z7491 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1341,(R Z5006 u76 76),Z1341,Z1341⟩,⟨(R u102 Z2379 102),(R Z5836 u120 120),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3200 u30 30),(R Z6492 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),Z4248,Z7773,(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5141,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6023,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z6712,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2001 u40 40),(R Z5289 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u22 Z2768 22),(R Z6150 u44 44),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3594,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z117 65)⟩,⟨(R u22 Z1025 22),(R Z4895 u120 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2240,Z5683,Z2240,Z2240⟩,⟨Z3068,(R (R Z6368 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z353,(R Z4104 u76 76),(R (R Z7527 u24 24) u88 88),Z353⟩,⟨Z1402,(R Z5040 u76 76),Z1402,Z1402⟩,⟨Z2397,(R Z5860 u120 120),Z2397,Z2397⟩,⟨(R u94 Z3223 94),Z6571,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z618,Z4354,(R Z7836 u44 44),Z618⟩,⟨(R Z1812 u100 100),(R Z5175 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2598 49),Z6050,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z6748 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z757 79),(R Z4684 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2105,Z5312,Z2105,Z2105⟩,⟨(R Z2880 u40 40),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3642,(R (R Z6955 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R Z7049 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4747 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2144,(R Z5491 u120 120),Z2144,Z2144⟩,⟨(R u113 Z2955 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3922,(R Z7292 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1151 u24 24),(R Z4932 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2339,Z5733,Z2339,Z2339⟩,⟨(R Z3120 u92 92),Z6412,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z4163,(R (R Z7562 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R u94 Z1530 94),Z5065,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u104 Z2498 104),(R Z5964 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3255 127),Z6658,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,Z4468,Z689,Z689⟩,⟨(R u102 Z1899 102),Z5218,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2666 36),Z6092,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3493,(R (R Z6802 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R Z7112 u92 92),(R u65 Z32 65)⟩,⟨Z952,Z4783,Z952,Z952⟩,⟨Z2175,Z5597,Z2175,Z2175⟩,⟨Z2997,Z6244,Z2997,Z2997⟩⟩,⟨⟨(R u22 Z259 22),Z4018,(R (R Z7405 u24 24) u88 88),(R u22 Z259 22)⟩,⟨(R u90 Z1262 90),(R Z4987 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2361,Z5818,Z2361,Z2361⟩,⟨(R u127 Z3164 127),(R Z6460 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4212,Z7744,(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5120,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z5999,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z6688 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4536,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5260,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2727 113),(R Z6122 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,Z6870,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R Z7182 u82 82),(R u65 Z66 65)⟩,⟨Z985,Z4855,Z985,Z985⟩,⟨Z2217,Z5643,Z2217,Z2217⟩,⟨(R u63 Z3025 63),Z6334,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4062 u76 76),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u15 Z317 15)⟩,⟨Z1366,(R Z5010 u76 76),Z1366,Z1366⟩,⟨(R u102 Z2383 102),Z5846,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,Z6540,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z551 79),Z4320,(R Z7788 u44 44),(R u79 Z551 79)⟩,⟨Z1712,(R Z5145 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6030,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R (R Z6717 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4650,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2009 104),Z5296,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6156,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3614,(R Z6920 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z1065,(R Z4904 u76 76),Z1065,Z1065⟩,⟨Z2274,Z5698,Z2274,Z2274⟩,⟨Z3084,(R (R (R Z6383 u24 24) u44 44) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4112 u76 76) u120 120),(R (R Z7533 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨Z1412,(R Z5045 u76 76),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5867 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z6587,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4362,(R Z7844 u44 44),(R u15 Z632 15)⟩,⟨Z1817,Z5179,Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R Z6056 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R (R Z6759 u44 44) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z761 15),(R Z4700 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2110,Z5441,Z2110,Z2110⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6182 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3652,Z6969,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7081,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4751,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2154,Z5497,Z2154,Z2154⟩,⟨Z2965,(R Z6219 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z206 1),Z3978,(R (R Z7316 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1168,(R Z4936 u76 76),Z1168,Z1168⟩,⟨Z2343,Z5737,Z2343,Z2343⟩,⟨Z3124,(R Z6430 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4169,(R (R Z7566 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5070 u120 120),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2515 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z6667,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4484,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u102 Z1907 102),Z5236,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6100,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3500,Z6809,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7133,(R u1 Z37 1)⟩,⟨Z965,(R Z4810 u120 120),Z965,Z965⟩,⟨Z2179,(R Z5605 u120 120),Z2179,Z2179⟩,⟨Z3003,Z6260,Z3003,Z3003⟩⟩,⟨⟨(R u102 Z277 102),Z4028,(R (R Z7409 u24 24) u88 88),(R u102 Z277 102)⟩,⟨(R u90 Z1268 90),(R Z4991 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2370 u38 38),Z5822,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3177,(R (R Z6476 u44 44) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z495 90),Z4230,(R Z7761 u44 44),(R u90 Z495 90)⟩,⟨(R Z1629 u30 30),Z5125,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2538 113),Z6008,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),Z6695,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z719,(R Z4544 u120 120),Z719,Z719⟩,⟨(R u102 Z1968 102),Z5264,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2738 113),Z6134,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,Z6878,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R Z7186 u82 82),Z88⟩,⟨Z1006,Z4884,Z1006,Z1006⟩,⟨Z2224,(R Z5650 u120 120),Z2224,Z2224⟩,⟨(R u127 Z3049 127),Z6346,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4076 u76 76),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92),(R u79 Z331 79)⟩,⟨(R Z1388 u92 92),(R Z5031 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2387,(R Z5850 u120 120),Z2387,Z2387⟩,⟨(R u94 Z3213 94),(R Z6552 u44 44),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z562 u76 76),Z4338,Z7793,(R Z562 u76 76)⟩,⟨(R u102 Z1757 102),Z5166,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2572 113),(R Z6035 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,Z6729,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),Z4659,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5303,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2821 63),Z6163,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3618,Z6936,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3875,(R (R Z7236 u82 82) u92 92),(R u36 Z150 36)⟩,⟨(R Z1072 u86 86),(R Z4910 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2291 u76 76),Z5704,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3095 u44 44),(R (R Z6388 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u104 Z386 104),Z4124,(R (R Z7537 u24 24) u88 88),(R u104 Z386 104)⟩,⟨(R Z1418 u26 26),(R Z5049 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5871,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),Z6600,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4424,(R Z7848 u44 44),(R u79 Z646 79)⟩,⟨(R u36 Z1834 36),(R Z5184 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2633 113),Z6070,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R Z6763 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z765 15),(R Z4709 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2121,Z5457,Z2121,Z2121⟩,⟨(R u49 Z2917 49),(R Z6194 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3663,Z6999,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R (R Z7087 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z939,(R Z4765 u120 120),Z939,Z939⟩,⟨Z2164,Z5505,Z2164,Z2164⟩,⟨(R Z2987 u26 26),(R Z6224 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),Z3990,(R Z7337 u92 92),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R Z4959 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2348,Z5743,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6440,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4184,(R (R Z7679 u44 44) u92 92),Z455⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5094,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2526 113),(R Z5982 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R Z6675 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z703 94),Z4498,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5244 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6107,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3510,(R Z6843 u44 44),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7141,(R u1 Z41 1)⟩,⟨Z970,Z4833,Z970,Z970⟩,⟨Z2185,Z5630,Z2185,Z2185⟩,⟨(R u90 Z3007 90),(R Z6276 u44 44),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4038 u120 120),Z7452,(R u102 Z291 102)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5000 u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2375,(R Z5832 u120 120),Z2375,Z2375⟩,⟨Z3189,(R Z6486 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u90 Z505 90),Z4240,Z7766,(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5134,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z6014,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),Z6704,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4624,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,Z5285,Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z6140,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R (R Z6887 u24 24) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u1 Z100 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4888,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2235,Z5656,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R (R Z6363 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4094 u76 76),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u79 Z341 79)⟩,⟨Z1393,(R Z5035 u76 76),Z1393,Z1393⟩,⟨(R u102 Z2391 102),Z5856,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u94 Z3218 94),Z6560,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z579,Z4346,Z7814,Z579⟩,⟨(R u36 Z1771 36),Z5171,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2594,Z6044,Z2594,Z2594⟩,⟨Z3392,(R Z6736 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z750 79),Z4672,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2083,Z5308,Z2083,Z2083⟩,⟨(R u127 Z2849 127),(R Z6171 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3635,(R (R Z6950 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3879,(R (R Z7278 u44 44) u82 82),(R u36 Z161 36)⟩,⟨(R u22 Z1083 22),(R Z4917 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2295,Z5725,Z2295,Z2295⟩,⟨Z3100,(R (R Z6395 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u104 Z397 104),Z4140,(R (R Z7553 u24 24) u88 88),(R u104 Z397 104)⟩,⟨(R u94 Z1478 94),(R Z5053 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5954,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),Z6615,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4442,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,Z5188,Z1871,Z1871⟩,⟨Z2645,Z6079,Z2645,Z2645⟩,⟨Z3456,Z6777,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z786 79),Z4720,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2131,Z5462,Z2131,Z2131⟩,⟨(R u49 Z2930 49),(R Z6199 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3670,Z7026,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3688,Z7034,(R u1 Z6 1)⟩,⟨(R u79 Z794 79),(R Z4738 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2141,Z5487,Z2141,Z2141⟩,⟨(R u113 Z2947 113),(R Z6210 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3885,(R (R Z7286 u44 44) u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z4925 u76 76),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2326,Z5730,Z2326,Z2326⟩,⟨Z3114,(R Z6402 u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z415 1),Z4158,(R (R (R Z7559 u24 24) u44 44) u88 88),(R u1 Z415 1)⟩,⟨Z1491,Z5060,Z1491,Z1491⟩,⟨Z2493,Z5960,Z2493,Z2493⟩,⟨(R u127 Z3252 127),Z6628,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,Z4456,Z671,Z671⟩,⟨(R Z1894 u38 38),Z5211,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2661 36),Z6086,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3465,(R (R Z6797 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7093 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z949,Z4780,Z949,Z949⟩,⟨Z2171,Z5594,Z2171,Z2171⟩,⟨Z2992,(R Z6232 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z244,Z4004,(R (R (R Z7399 u24 24) u88 88) u92 92),Z244⟩,⟨(R Z1256 u26 26),(R Z4983 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2355,(R Z5750 u120 120),Z2355,Z2355⟩,⟨(R u127 Z3154 127),(R Z6456 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z481,Z4206,(R Z7736 u44 44),Z481⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5115,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z5992,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6684 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4524,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u102 Z1960 102),Z5254,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2712 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,(R Z6851 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z62 65)⟩,⟨Z979,Z4851,Z979,Z979⟩,⟨(R Z2211 u44 44),Z5637,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3012,(R (R Z6294 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z308 15),(R Z4052 u76 76),(R (R Z7495 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1343,(R Z5007 u76 76),Z1343,Z1343⟩,⟨Z2380,(R Z5840 u120 120),Z2380,Z2380⟩,⟨(R Z3201 u30 30),Z6535,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z525 15),Z4250,(R Z7782 u44 44),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5142,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),Z6024,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z6713,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z738 15),(R Z4640 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z2002 u40 40),Z5290,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u22 Z2771 22),(R Z6151 u44 44),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3595,(R Z6904 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z118 65)⟩,⟨Z1037,Z4897,Z1037,Z1037⟩,⟨Z2241,Z5689,Z2241,Z2241⟩,⟨Z3071,(R (R Z6371 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z374 u24 24),(R Z4106 u76 76),(R (R Z7528 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1403,(R Z5041 u76 76),Z1403,Z1403⟩,⟨Z2401,(R Z5863 u120 120),Z2401,Z2401⟩,⟨Z3224,Z6580,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z620 15),Z4356,Z7837,(R u15 Z620 15)⟩,⟨(R Z1813 u100 100),Z5176,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2607 49),Z6051,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3412,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨Z2107,Z5432,Z2107,Z2107⟩,⟨(R Z2881 u24 24),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3644,(R (R Z6956 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R Z7052 u82 82),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4748 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2145,Z5492,Z2145,Z2145⟩,⟨(R u113 Z2956 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3930,(R (R Z7293 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1153 u24 24),(R Z4933 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2340,Z5734,Z2340,Z2340⟩,⟨(R Z3121 u92 92),Z6416,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),Z4164,(R (R Z7563 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5066,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2503,Z5967,Z2503,Z2503⟩,⟨(R u127 Z3256 127),Z6659,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4470,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u102 Z1900 102),(R Z5219 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u36 Z2667 36),Z6095,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3495,(R (R Z6803 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3749,(R Z7117 u92 92),(R u65 Z34 65)⟩,⟨Z960,Z4802,Z960,Z960⟩,⟨Z2176,Z5600,Z2176,Z2176⟩,⟨(R u90 Z2998 90),(R Z6248 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u22 Z261 22),Z4020,(R (R (R Z7406 u24 24) u44 44) u88 88),(R u22 Z261 22)⟩,⟨(R u90 Z1264 90),(R (R Z4988 u76 76) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2364,Z5819,Z2364,Z2364⟩,⟨(R u127 Z3165 127),(R Z6464 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4222,(R Z7754 u44 44),(R Z485 u26 26)⟩,⟨Z1606,Z5122,Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6000,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z6691,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4538,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5261,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2731 113),(R Z6124 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3542,Z6871,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R (R Z7183 u44 44) u82 82),(R u65 Z68 65)⟩,⟨Z986,(R Z4856 u120 120),Z986,Z986⟩,⟨Z2218,(R Z5647 u120 120),Z2218,Z2218⟩,⟨(R u63 Z3036 63),Z6335,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4064 u76 76),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u15 Z318 15)⟩,⟨Z1367,(R Z5011 u76 76),Z1367,Z1367⟩,⟨Z2384,(R Z5847 u120 120),Z2384,Z2384⟩,⟨Z3209,Z6547,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),Z4322,(R Z7789 u44 44),(R u79 Z555 79)⟩,⟨(R Z1737 u38 38),Z5146,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2568 113),Z6031,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R Z6719 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),Z4652,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2010 104),Z5297,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2806,Z6158,Z2806,Z2806⟩,⟨Z3615,Z6930,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z1069,(R Z4906 u76 76),Z1069,Z1069⟩,⟨Z2280,(R Z5699 u120 120),Z2280,Z2280⟩,⟨Z3086,(R (R (R Z6384 u24 24) u44 44) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4116 u76 76),(R (R (R Z7534 u24 24) u44 44) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨Z1413,(R Z5046 u76 76),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5868,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z6591,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4364,(R Z7845 u44 44),(R u15 Z633 15)⟩,⟨(R u36 Z1821 36),(R Z5180 u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2623 113),Z6063,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,(R Z6760 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z762 15),Z4701,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2112,Z5447,Z2112,Z2112⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6184 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3654,(R Z6979 u92 92),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R (R (R Z7083 u24 24) u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),Z4757,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2155,Z5499,Z2155,Z2155⟩,⟨Z2966,(R Z6220 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),Z3980,(R (R Z7317 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1171,(R Z4953 u76 76),Z1171,Z1171⟩,⟨Z2344,Z5739,Z2344,Z2344⟩,⟨(R u63 Z3125 63),(R Z6432 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,(R Z7646 u92 92),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5071,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2518 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z6668,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4488,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1911,Z5240,Z1911,Z1911⟩,⟨(R Z2695 u120 120),(R Z6102 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3503,(R Z6826 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z7134,(R u1 Z38 1)⟩,⟨Z966,Z4811,Z966,Z966⟩,⟨Z2182,Z5606,Z2182,Z2182⟩,⟨(R u90 Z3004 90),Z6271,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z284,Z4030,(R (R Z7410 u24 24) u88 88),Z284⟩,⟨(R u90 Z1271 90),(R Z4995 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2372 u38 38),Z5824,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3183,(R Z6479 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u90 Z502 90),Z4232,(R Z7762 u44 44),(R u90 Z502 90)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5126,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2540 113),(R Z6010 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),Z6697,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4548,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1969 102),(R Z5265 u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2739 113),Z6135,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,Z6880,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R Z7187 u82 82),(R u1 Z89 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4885,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2225,(R Z5651 u120 120),Z2225,Z2225⟩,⟨(R u127 Z3050 127),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4078 u76 76),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u79 Z334 79)⟩,⟨(R Z1389 u92 92),(R Z5032 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2388 102),(R Z5851 u120 120),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3214,Z6553,Z3214,Z3214⟩⟩,⟨⟨Z567,Z4340,Z7796,Z567⟩,⟨(R Z1762 u100 100),Z5167,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2573 113),(R Z6036 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,Z6730,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),Z4660,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2065 104),(R Z5304 u120 120),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2826 63),Z6164,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,(R (R Z6946 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z158,Z3876,(R (R Z7252 u44 44) u82 82),Z158⟩,⟨(R Z1074 u86 86),(R Z4913 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5705 u120 120),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3096 u44 44),(R (R Z6389 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z390,Z4130,(R (R Z7538 u24 24) u88 88),Z390⟩,⟨Z1447,(R Z5050 u76 76),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),Z6607,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4428,Z7850,(R u79 Z647 79)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5185,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u113 Z2634 113),Z6071,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R (R Z6765 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z766 15),(R Z4711 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2122,Z5458,Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R Z6195 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3665,Z7005,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R (R Z7089 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z940,Z4773,Z940,Z940⟩,⟨Z2165,(R Z5506 u120 120),Z2165,Z2165⟩,⟨(R Z2988 u26 26),(R Z6226 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),Z3992,(R Z7339 u92 92),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z4962 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2349,(R Z5744 u120 120),Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6444,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,Z4188,(R Z7682 u92 92),Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5095,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z5983 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R Z6676 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,Z4500,Z704,Z704⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5245,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6108,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3527,Z6844,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7158 u44 44),(R u1 Z42 1)⟩,⟨Z972,Z4834,Z972,Z972⟩,⟨Z2186,Z5631,Z2186,Z2186⟩,⟨Z3008,Z6279,Z3008,Z3008⟩⟩,⟨⟨(R Z294 u86 86),(R Z4040 u120 120),Z7478,(R Z294 u86 86)⟩,⟨(R u90 Z1324 90),(R Z5001 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2376 102),Z5833,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3194,(R Z6487 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R Z507 u76 76),(R Z4242 u120 120),Z7767,(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5135 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6015,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u120 120),Z6705,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1989,Z5286,Z1989,Z1989⟩,⟨Z2750,Z6146,Z2750,Z2750⟩,⟨Z3589,Z6895,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u1 Z104 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4890,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2236,Z5659,Z2236,Z2236⟩,⟨(R u127 Z3061 127),(R (R Z6364 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4096 u76 76),(R (R Z7522 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1399,(R Z5037 u76 76),Z1399,Z1399⟩,⟨(R u102 Z2392 102),(R Z5857 u120 120),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u94 Z3219 94),Z6563,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z587 u44 44),Z4348,Z7816,(R Z587 u44 44)⟩,⟨Z1791,Z5172,Z1791,Z1791⟩,⟨(R u49 Z2595 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,Z6738,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z751 79),Z4674,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2084,Z5309,Z2084,Z2084⟩,⟨(R u127 Z2850 127),(R Z6172 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3637,(R (R Z6951 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z162,Z3880,(R Z7279 u82 82),Z162⟩,⟨(R u22 Z1086 22),(R (R Z4918 u76 76) u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2300,Z5726,Z2300,Z2300⟩,⟨Z3105,(R (R Z6396 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z400 u88 88),Z4142,(R (R Z7555 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R u94 Z1479 94),(R (R Z5054 u76 76) u120 120),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2477 u44 44),Z5955,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),Z6619,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4444,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1885,Z5189,Z1885,Z1885⟩,⟨Z2647,Z6080,Z2647,Z2647⟩,⟨Z3458,(R (R Z6779 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z787 79),(R Z4724 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2133,Z5463,Z2133,Z2133⟩,⟨(R u49 Z2932 49),(R Z6200 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3680,(R Z7027 u44 44),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3697,(R (R (R Z7039 u24 24) u82 82) u88 88),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),(R Z4740 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2142,Z5488,Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R Z6211 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3886,(R Z7289 u82 82),(R Z190 u100 100)⟩,⟨Z1129,(R Z4926 u76 76),Z1129,Z1129⟩,⟨Z2328,Z5731,Z2328,Z2328⟩,⟨Z3118,(R Z6404 u92 92),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R (R (R Z7560 u24 24) u44 44) u88 88),(R u1 Z426 1)⟩,⟨Z1499,Z5061,Z1499,Z1499⟩,⟨(R u104 Z2495 104),(R Z5962 u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3253 127),(R Z6654 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z676,(R Z4460 u120 120),Z676,Z676⟩,⟨(R Z1896 u38 38),Z5214,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2664 36),Z6087,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3467,(R (R Z6800 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3742,(R (R Z7094 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z950,(R Z4781 u120 120),Z950,Z950⟩,⟨Z2173,(R Z5595 u120 120),Z2173,Z2173⟩,⟨Z2994,(R (R Z6238 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z247,Z4006,(R (R Z7401 u24 24) u88 88),Z247⟩,⟨(R Z1259 u26 26),(R Z4984 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2358,(R Z5751 u120 120),Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z6458 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4208,Z7737,(R Z482 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5116,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z5995,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z6685 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,Z4528,Z710,Z710⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5255 u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2717 49),Z6118,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3538,Z6852,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R (R Z7176 u82 82) u92 92),(R u65 Z63 65)⟩,⟨Z980,Z4852,Z980,Z980⟩,⟨(R Z2212 u44 44),Z5639,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,(R (R Z6295 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4054 u76 76),(R (R Z7497 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1362,(R Z5008 u76 76),Z1362,Z1362⟩,⟨Z2381,Z5843,Z2381,Z2381⟩,⟨(R Z3202 u30 30),Z6536,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),Z4252,Z7783,(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5143,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6026,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R Z6714 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z739 15),Z4644,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2004 104),Z5294,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2787 102),(R Z6152 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3596,(R Z6907 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z1063,(R Z4898 u120 120),Z1063,Z1063⟩,⟨Z2269,(R Z5690 u120 120),Z2269,Z2269⟩,⟨Z3075,(R (R Z6378 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R Z375 u40 40),(R Z4108 u76 76),(R (R Z7529 u24 24) u88 88),(R Z375 u40 40)⟩,⟨Z1404,(R Z5043 u76 76),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5864,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6584 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4358 u120 120),Z7841,(R u15 Z621 15)⟩,⟨(R Z1814 u100 100),Z5177,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6054 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R (R Z6752 u82 82) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z759 15),Z4692,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2108,Z5435,Z2108,Z2108⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6179 u24 24) u82 82) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3645,(R (R Z6957 u24 24) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R Z7056 u92 92),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4749 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2146,Z5493,Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,(R Z3974 u76 76),(R (R (R Z7308 u24 24) u88 88) u92 92),Z194⟩,⟨(R Z1154 u24 24),(R (R Z4934 u76 76) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2341,(R Z5735 u120 120),Z2341,Z2341⟩,⟨(R Z3122 u92 92),Z6426,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),Z4166,(R (R Z7564 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5068,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2509 49),Z5968,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6663,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,Z4472,Z693,Z693⟩,⟨(R u102 Z1905 102),Z5221,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2682,Z6096,Z2682,Z2682⟩,⟨Z3496,(R (R Z6804 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7131,Z35⟩,⟨Z961,Z4806,Z961,Z961⟩,⟨Z2177,Z5601,Z2177,Z2177⟩,⟨(R u90 Z3001 90),Z6255,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u22 Z264 22),Z4024,(R (R Z7407 u24 24) u88 88),(R u22 Z264 22)⟩,⟨(R u90 Z1265 90),(R Z4989 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2367,(R Z5820 u120 120),Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R Z6472 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4224,Z7755,(R u90 Z491 90)⟩,⟨Z1625,Z5123,Z1625,Z1625⟩,⟨(R u113 Z2536 113),Z6006,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z6692,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4540,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5262,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2732 113),Z6131,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R Z6875 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7184 u82 82),(R u65 Z70 65)⟩,⟨Z990,Z4857,Z990,Z990⟩,⟨Z2219,Z5648,Z2219,Z2219⟩,⟨(R u63 Z3037 63),Z6340,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4072 u76 76),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u15 Z320 15)⟩,⟨Z1381,(R Z5029 u76 76),Z1381,Z1381⟩,⟨(R u102 Z2385 102),Z5848,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u94 Z3210 94),Z6548,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4326,(R Z7790 u44 44),(R u79 Z556 79)⟩,⟨(R u102 Z1755 102),Z5147,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2569 113),Z6032,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,Z6721,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),Z4656,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,Z5299,Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6159,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,Z6931,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R Z4908 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2289 u100 100),(R Z5702 u120 120),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3092 u44 44),(R (R Z6386 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4120 u76 76),(R (R Z7535 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1414,(R Z5047 u76 76),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5869 u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),Z6592,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4366,(R Z7846 u44 44),(R u15 Z634 15)⟩,⟨(R u36 Z1822 36),Z5182,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2624 113),Z6066,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R Z6761 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z763 15),Z4704,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2115,Z5450,Z2115,Z2115⟩,⟨Z2912,(R (R Z6186 u82 82) u92 92),Z2912,Z2912⟩,⟨Z3656,(R Z6980 u92 92),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R (R Z7085 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z917,Z4761,Z917,Z917⟩,⟨Z2156,(R Z5503 u120 120),Z2156,Z2156⟩,⟨Z2977,(R Z6222 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z221 65),Z3982,(R (R Z7318 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1174,(R Z4955 u76 76),Z1174,Z1174⟩,⟨Z2345,(R Z5740 u120 120),Z2345,Z2345⟩,⟨(R u63 Z3126 63),Z6435,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4176,(R Z7651 u92 92),(R u65 Z450 65)⟩,⟨(R u94 Z1542 94),Z5072,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2524 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z6670,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4492,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1923,Z5241,Z1923,Z1923⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6103 u82 82),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3505,(R Z6827 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,Z7139,(R u1 Z39 1)⟩,⟨Z967,Z4827,Z967,Z967⟩,⟨Z2183,Z5607,Z2183,Z2183⟩,⟨Z3005,Z6272,Z3005,Z3005⟩⟩,⟨⟨(R u102 Z286 102),Z4032,(R Z7432 u92 92),(R u102 Z286 102)⟩,⟨Z1287,(R Z4998 u76 76),Z1287,Z1287⟩,⟨(R Z2373 u38 38),Z5828,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3185,(R Z6483 u92 92),Z3185,Z3185⟩⟩,⟨⟨Z503,Z4236,Z7763,Z503⟩,⟨(R (R Z1657 u88 88) u92 92),Z5127,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2541,(R Z6011 u44 44),Z2541,Z2541⟩,⟨(R u127 Z3296 127),Z6698,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4552,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1970 102),Z5266,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2743 113),Z6136,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,Z6881,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z91 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4886 u120 120),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2229,Z5652,Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4080 u76 76),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u79 Z335 79)⟩,⟨(R Z1390 u92 92),(R (R Z5033 u76 76) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2389 102),Z5852,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3215,Z6555,Z3215,Z3215⟩⟩,⟨⟨Z568,Z4342,Z7804,Z568⟩,⟨Z1765,Z5168,Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6042,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,(R Z6731 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R Z4664 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5306,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2846 127),Z6166,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3620,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3877,(R Z7255 u82 82),(R u36 Z159 36)⟩,⟨Z1075,(R Z4914 u76 76),Z1075,Z1075⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5706 u120 120),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R Z3097 u44 44),(R (R Z6390 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u104 Z392 104),Z4132,(R (R Z7543 u24 24) u88 88),(R u104 Z392 104)⟩,⟨(R Z1470 u30 30),(R (R Z5051 u76 76) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,(R Z5934 u44 44),Z2454,Z2454⟩,⟨(R u63 Z3242 63),(R Z6611 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4438,Z7851,(R u79 Z648 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5186,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2635 113),Z6072,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R Z6767 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),(R Z4712 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2128,Z5460,Z2128,Z2128⟩,⟨(R u49 Z2921 49),(R Z6196 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3666,(R Z7022 u44 44),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R (R (R Z7090 u24 24) u44 44) u88 88),(R u65 Z26 65)⟩,⟨Z941,Z4777,Z941,Z941⟩,⟨Z2166,(R Z5507 u120 120),Z2166,Z2166⟩,⟨(R Z2989 u26 26),(R Z6227 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),Z3998,(R Z7340 u92 92),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R (R Z4963 u76 76) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2351,(R Z5747 u120 120),Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6448,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z460,Z4196,(R Z7685 u92 92),Z460⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5098,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R Z5984 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z6679 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4504 u120 120),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5246,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2700,Z6110,Z2700,Z2700⟩,⟨Z3528,Z6845,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R Z7165 u44 44),(R u1 Z43 1)⟩,⟨Z973,Z4836,Z973,Z973⟩,⟨Z2187,Z5634,Z2187,Z2187⟩,⟨(R u90 Z3009 90),Z6283,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z300,Z4044,Z7486,Z300⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5004 u76 76),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2377,Z5834,Z2377,Z2377⟩,⟨Z3198,(R Z6488 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z512,(R Z4244 u120 120),Z7768,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5136,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),Z6019,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,Z6708,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z4630,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1990,Z5287,Z1990,Z1990⟩,⟨Z2753,Z6147,Z2753,Z2753⟩,⟨Z3591,Z6897,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z115 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4892,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2237,(R Z5660 u120 120),Z2237,Z2237⟩,⟨(R u127 Z3062 127),(R (R Z6366 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4098 u76 76),(R (R Z7525 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1400,(R Z5038 u76 76),Z1400,Z1400⟩,⟨Z2393,Z5858,Z2393,Z2393⟩,⟨(R u94 Z3221 94),Z6566,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z588 u44 44),Z4350,Z7817,(R Z588 u44 44)⟩,⟨Z1808,Z5173,Z1808,Z1808⟩,⟨(R u49 Z2596 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,Z6742,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),Z4676,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2102,(R Z5310 u120 120),Z2102,Z2102⟩,⟨(R u127 Z2852 127),(R Z6174 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3639,(R (R Z6953 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z173,Z3881,(R Z7282 u82 82),Z173⟩,⟨(R u22 Z1095 22),(R Z4919 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2312,Z5727,Z2312,Z2312⟩,⟨Z3108,(R (R Z6398 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z406,Z4144,(R (R Z7556 u24 24) u88 88),Z406⟩,⟨(R u94 Z1480 94),(R (R Z5055 u76 76) u120 120),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2478 u40 40),Z5956,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),Z6620,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4448,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1886,(R Z5190 u120 120),Z1886,Z1886⟩,⟨(R u36 Z2653 36),(R Z6082 u44 44),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3460,Z6791,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z788 79),(R Z4728 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2134,Z5481,Z2134,Z2134⟩,⟨(R u113 Z2940 113),(R Z6202 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3683,(R Z7028 u44 44),Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33853 ok33853)

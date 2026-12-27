import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s9442 : Store4 := (node (node (node (node (node (lf 57349) (lf 1892547) (lf 57349) (lf 57349)) (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 74770549080072) (lf 3154468903) (lf 3154468903)) (node (lf 14832771275) (lf 7248216100) (lf 14832771275) (lf 14832771275))) (node (node (lf 1409392645) (lf 13429734148749317144620) (lf 1409392645) (lf 1409392645)) (node (lf 14429905047) (lf 8322187280) (lf 14429905047) (lf 14429905047)) (node (lf 417829) (lf 990866690986672136) (lf 417829) (lf 417829)) (node (lf 53331750363153) (lf 990889780730855474) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 11208417415) (lf 3178765) (lf 11208417415) (lf 11208417415)) (node (lf 10537361549) (lf 783720901484331052) (lf 10537361549) (lf 10537361549)) (node (lf 614467) (lf 801717703244398604) (lf 614467) (lf 614467)) (node (lf 119311441748167) (lf 7969930297422576746566) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 9887652990688889487364) (lf 3178821) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8486322024707295297670) (lf 8322187336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 972858889278521364) (lf 48933166964805) (lf 48933166964805)) (lf 68725718605853))) (node (node (node (lf 1106053) (lf 7315693605) (lf 1106053) (lf 1106053)) (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 11745411214) (lf 972852292208590856) (lf 11745411214) (lf 11745411214)) (node (lf 14832771269) (lf 972885277557686308) (lf 14832771269) (lf 14832771269))) (node (node (lf 4630683653) (lf 7584194641) (lf 4630683653) (lf 4630683653)) (node (lf 14563844233) (lf 8322285584) (lf 14563844233) (lf 14563844233)) (node (lf 303125) (lf 7969876220142187741192) (lf 303125) (lf 303125)) (node (lf 102158438002440724053245970) (lf 945863679390810168) (lf 102158438002440724053245970) (lf 102158438002440724053245970))) (node (node (lf 9740205138888510980100) (lf 3178789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 14832345237) (lf 94566322405420) (lf 14832345237) (lf 14832345237)) (node (lf 1663171) (lf 76973062160396) (lf 1663171) (lf 1663171)) (lf 1777753)) (node (node (lf 13892706443) (lf 3293509) (lf 13892706443) (lf 13892706443)) (node (lf 102816082665643) (lf 8322482248) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964745) (lf 882803388063301668) (lf 48933166964745) (lf 48933166964745)) (lf 794719))) (node (node (node (lf 1204359) (lf 1876165) (lf 1204359) (lf 1204359)) (node (lf 85771907383428) (lf 85768349646864) (lf 85771907383428) (lf 85771907383428)) (node (lf 1369155862459154448) (lf 7305712368694143107080) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 120959836651660) (lf 945866977925742628) (lf 120959836651660) (lf 120959836651660))) (node (node (lf 10000375941) (lf 1024121) (lf 10000375941) (lf 10000375941)) (node (lf 12550627475) (lf 783712102706954268) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 666609714423037964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973385299) (lf 972888576092618808) (lf 5973385299) (lf 5973385299))) (node (node (lf 1122439) (lf 3326245) (lf 1122439) (lf 1122439)) (node (lf 6509830173) (lf 837765196524503086) (lf 6509830173) (lf 6509830173)) (node (lf 11953940559313576148996) (lf 891794094777729044) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 51133398278219)) (node (node (lf 1140957193) (lf 3162451) (lf 1140957193) (lf 1140957193)) (node (lf 59926403964965) (lf 8322416736) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852041) (lf 990889780730806308) (lf 48933703852041) (lf 48933703852041)) (lf 942187))) (node (node (node (lf 872488965) (lf 1884388) (lf 872488965) (lf 872488965)) (node (lf 1761431) (lf 94566321848336) (lf 1761431) (lf 1761431)) (node (lf 1089973376620322978) (lf 909801896486043656) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858267791) (lf 882803388063350834) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 4764803079) (lf 8389501021) (lf 4764803079) (lf 4764803079)) (node (lf 8043618171440365453450) (lf 85768350007324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532077) (lf 891789696731217932) (lf 1532077) (lf 1532077)) (node (lf 5973385285) (lf 118754504278072) (lf 5973385285) (lf 5973385285))) (node (node (lf 11476770955) (lf 3309873) (lf 11476770955) (lf 11476770955)) (node (lf 1466531) (lf 95665833902126) (lf 1466531) (lf 1466531)) (node (lf 963883583311200390) (lf 891794094777892884) (lf 963883583311200390) (lf 963883583311200390)) (lf 120960977617098)) (node (node (lf 5570453523) (lf 3375457) (lf 5570453523) (lf 5570453523)) (node (lf 59926403915789) (lf 7231754255613330292744) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698537163) (lf 114354578456612) (lf 14698537163) (lf 14698537163)) (lf 1876163)))) (node (node (node (node (lf 90117) (lf 1892515) (lf 90117) (lf 90117)) (node (lf 12013723795) (lf 3342701) (lf 12013723795) (lf 12013723795)) (node (lf 96218744414351) (lf 882780298319003656) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415693) (lf 891820483057057828) (lf 14027415693) (lf 14027415693))) (node (node (lf 2483134469) (lf 13429788193594314407980) (lf 2483134469) (lf 2483134469)) (node (lf 10134659209) (lf 119853210615824) (lf 10134659209) (lf 10134659209)) (node (lf 417813) (lf 74774038904840) (lf 417813) (lf 417813)) (node (lf 62127843385361) (lf 97863783088178) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 13356032135) (lf 3293453) (lf 13356032135) (lf 13356032135)) (node (lf 14832345243) (lf 94566053740588) (lf 14832345243) (lf 14832345243)) (node (lf 680003) (lf 882782497342423052) (lf 680003) (lf 680003)) (lf 118761685926086)) (node (node (lf 9887652997285959254020) (lf 3195205) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1368201) (lf 119853210615880) (lf 1368201) (lf 1368201)) (node (lf 40136939708425) (lf 990873288056438804) (lf 40136939708425) (lf 40136939708425)) (lf 53332555767837))) (node (node (node (lf 1138821) (lf 827461) (lf 1138821) (lf 1138821)) (node (lf 5704491029) (lf 3416479) (lf 5704491029) (lf 5704491029)) (node (lf 7583686673) (lf 765686707202113544) (lf 7583686673) (lf 7583686673)) (node (lf 14027366541) (lf 107759387836452) (lf 14027366541) (lf 14027366541))) (node (node (lf 4630814725) (lf 942163) (lf 4630814725) (lf 4630814725)) (node (lf 14496743572) (lf 8053981200) (lf 14496743572) (lf 14496743572)) (node (lf 12282380438) (lf 7674737322161552801800) (lf 12282380438) (lf 12282380438)) (node (lf 102158438020455122562727954) (lf 972885277557686328) (lf 102158438020455122562727954) (lf 102158438020455122562727954))) (node (node (lf 1188989884648439812) (lf 3195173) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1269911) (lf 94566322470956) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 801722100888141844) (lf 1728707) (lf 1728707)) (lf 66526963769429)) (node (node (lf 11745222791) (lf 3342661) (lf 11745222791) (lf 11745222791)) (node (lf 96218878664843) (lf 8053981268) (lf 96218878664843) (lf 96218878664843)) (node (lf 48933703852101) (lf 891810587452260388) (lf 48933703852101) (lf 48933703852101)) (lf 12986944728738600517664))) (node (node (node (lf 1204363) (lf 1892551) (lf 1204363) (lf 1204363)) (node (lf 1237139) (lf 85770228695056) (lf 1237139) (lf 1237139)) (node (lf 167133283975184) (lf 7969795155348894924808) (lf 167133283975184) (lf 167133283975184)) (node (lf 120960239304844) (lf 115455969345572) (lf 120960239304844) (lf 120960239304844))) (node (node (lf 13221601413) (lf 991317) (lf 13221601413) (lf 13221601413)) (node (lf 14698111123) (lf 783712105122873372) (lf 14698111123) (lf 14698111123)) (node (lf 12550824107) (lf 801717702841630732) (lf 12550824107) (lf 12550824107)) (node (lf 5704933445) (lf 972891874627551288) (lf 5704933445) (lf 5704933445))) (node (node (lf 5033271307) (lf 3162411) (lf 5033271307) (lf 5033271307)) (node (lf 303139) (lf 95663149350958) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 936830091722522644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 121510733439179)) (node (node (lf 44531361882121) (lf 3227987) (lf 44531361882121) (lf 44531361882121)) (node (lf 3020201997) (lf 8322482288) (lf 3020201997) (lf 3020201997)) (node (lf 12175328519692063694914) (lf 107756703383588) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1892581))) (node (node (node (lf 1409359877) (lf 7315742795) (lf 1409359877) (lf 1409359877)) (node (lf 12282159251) (lf 95663149137936) (lf 12282159251) (lf 12282159251)) (node (lf 1089971177395601554) (lf 936823494652919816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 113813011087502) (lf 891810587452309554) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 51129237020685) (lf 85770229055516) (lf 51129237020685) (lf 51129237020685)) (node (lf 1417373) (lf 909804095509135372) (lf 1417373) (lf 1417373)) (node (lf 6241820741) (lf 7674737355146901635140) (lf 6241820741) (lf 6241820741))) (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 10773348923200854310916) (lf 95665565597742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 909808493555810324) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 68725987057755)) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 11611234445) (lf 666607514057605128) (lf 11611234445) (lf 11611234445)) (node (lf 13893197963) (lf 115454224302116) (lf 13893197963) (lf 13893197963)) (lf 1876131)))) (node (node (node (node (lf 286725) (lf 893029) (lf 286725) (lf 286725)) (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 11745444006) (lf 891787497707962376) (lf 11745444006) (lf 11745444006)) (node (lf 14832722117) (lf 909834881834975268) (lf 14832722117) (lf 14832722117))) (node (node (lf 4630618117) (lf 13429788191944845590572) (lf 4630618117) (lf 4630618117)) (node (lf 14563860629) (lf 119855089664016) (lf 14563860629) (lf 14563860629)) (node (lf 466981) (lf 7305793433487435923464) (lf 466981) (lf 466981)) (node (lf 62128917192721) (lf 7305793456577180106802) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 1122313) (lf 3391773) (lf 1122313) (lf 1122313)) (node (lf 10537312397) (lf 94566322176044) (lf 10537312397) (lf 10537312397)) (node (lf 1614019) (lf 945832893065134092) (lf 1614019) (lf 1614019)) (lf 118761685926038)) (node (node (lf 774704907278172292) (lf 3227973) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1360008) (lf 119855089664072) (lf 1360008) (lf 1360008)) (node (lf 48933703852103) (lf 81371108671508) (lf 48933703852103) (lf 48933703852103)) (lf 68725987057693))) (node (node (node (lf 1204357) (lf 827429) (lf 1204357) (lf 1204357)) (node (lf 10537312403) (lf 3383707) (lf 10537312403) (lf 10537312403)) (node (lf 7583670289) (lf 801715504221143048) (lf 7583670289) (lf 7583670289)) (node (lf 14832771213) (lf 936857579513495588) (lf 14832771213) (lf 14832771213))) (node (node (lf 10000343173) (lf 7718199347) (lf 10000343173) (lf 10000343173)) (node (lf 14496743560) (lf 8322416656) (lf 14496743560) (lf 14496743560)) (node (lf 12282282134) (lf 7969885227341442498568) (lf 12282282134) (lf 12282282134)) (node (lf 981902380672499858) (lf 107759387836472) (lf 981902380672499858) (lf 981902380672499858))) (node (node (lf 1188989885118226438) (lf 3227941) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1237135) (lf 837765193840148526) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 81367618846740) (lf 1613893) (lf 1613893)) (lf 1777878)) (node (node (lf 13892706439) (lf 3162443) (lf 13892706439) (lf 13892706439)) (node (lf 8633859947400709554314) (lf 8322416724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 936846584397053988) (lf 44535120437257) (lf 44535120437257)) (lf 12986944728738600452128))) (node (node (node (lf 7158066364012550996100) (lf 1892519) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1237127) (lf 819749693805658128) (lf 1237127) (lf 1237127)) (node (lf 102816619585683) (lf 882780298319167496) (lf 102816619585683) (lf 102816619585683)) (node (lf 1695823) (lf 972868784883171366) (lf 1695823) (lf 1695823))) (node (node (lf 13221666949) (lf 1024085) (lf 13221666949) (lf 13221666949)) (node (lf 12550627467) (lf 783712105391308828) (lf 12550627467) (lf 12550627467)) (node (lf 12550824091) (lf 76969572335628) (lf 12550824091) (lf 12550824091)) (node (lf 46734814781461) (lf 972892974139195448) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 9597722763) (lf 3211569) (lf 9597722763) (lf 9597722763)) (node (lf 1368227) (lf 95663954755630) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 801722101290909716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 121510733439131)) (node (node (lf 5435957257) (lf 3277139) (lf 5435957257) (lf 5435957257)) (node (lf 7315234853) (lf 630578717038575624) (lf 7315234853) (lf 7315234853)) (node (lf 12175328513094792527882) (lf 108856349229092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1925349))) (node (node (node (lf 2483101701) (lf 7315742763) (lf 2483101701) (lf 2483101701)) (node (lf 14429642899) (lf 95665565057040) (lf 14429642899) (lf 14429642899)) (node (lf 1089973376418857106) (lf 945830694041878536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434513) (lf 936846584397103154) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 11208351879) (lf 3211529) (lf 11208351879) (lf 11208351879)) (node (lf 10478164982626875818004) (lf 783720898799976492) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516155) (lf 945832893064970252) (lf 516155) (lf 516155)) (node (lf 5704818709) (lf 7969885260326791331908) (lf 5704818709) (lf 5704818709))) (node (node (lf 11476885643) (lf 3350935) (lf 11476885643) (lf 11476885643)) (node (lf 12282355879) (lf 95665834098734) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575395639430) (lf 936830091722686484) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 53332555816989)) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 11611226252) (lf 666607515399782408) (lf 11611226252) (lf 11611226252)) (node (lf 8634058124478159274122) (lf 118753161838628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1925351)))) (node (node (node (node (lf 90119) (lf 7315693637) (lf 90119) (lf 90119)) (node (lf 14161436819) (lf 3187075) (lf 14161436819) (lf 14161436819)) (node (lf 11745443982) (lf 936823494652755976) (lf 11745443982) (lf 11745443982)) (node (lf 14832722061) (lf 936856480001851428) (lf 14832722061) (lf 14832722061))) (node (node (lf 2483200005) (lf 13429788193594314358828) (lf 2483200005) (lf 2483200005)) (node (lf 14563860617) (lf 8053850128) (lf 14563860617) (lf 14563860617)) (node (lf 466965) (lf 7674728314962298044424) (lf 466965) (lf 466965)) (node (lf 1712334) (lf 891820483057057848) (lf 1712334) (lf 1712334))) (node (node (lf 9740205138888510980100) (lf 3522845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 121506572181645) (lf 94566053969964) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 972854491232010252) (lf 1630403) (lf 1630403)) (lf 118761685827734)) (node (node (lf 11745222795) (lf 3260741) (lf 11745222795) (lf 11745222795)) (node (lf 90068884478223274941366282) (lf 8322285640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 97860293378084) (lf 44535120453641) (lf 44535120453641)) (lf 14832844956))) (node (node (node (lf 1138823) (lf 6778560549) (lf 1138823) (lf 1138823)) (node (lf 10537312389) (lf 981870486713761808) (lf 10537312389) (lf 10537312389)) (node (lf 167128854790160) (lf 7231925392399170682888) (lf 167128854790160) (lf 167128854790160)) (node (lf 114362766885004) (lf 972886377069330468) (lf 114362766885004) (lf 114362766885004))) (node (node (lf 13221568645) (lf 16309182643) (lf 13221568645) (lf 13221568645)) (node (lf 3959660571) (lf 8322482192) (lf 3959660571) (lf 3959660571)) (node (lf 8120639543) (lf 7969930263337716285448) (lf 8120639543) (lf 8120639543)) (node (lf 1089990970752647314) (lf 972886377069330488) (lf 1089990970752647314) (lf 1089990970752647314))) (node (node (lf 1188989885118226436) (lf 3309861) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 10335993998) (lf 837765196256067630) (lf 10335993998) (lf 10335993998)) (node (lf 11953940565910847266882) (lf 882786895388770324) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1794139)) (node (node (lf 13892968591) (lf 3244363) (lf 13892968591) (lf 13892968591)) (node (lf 8633913991695749628042) (lf 8053981280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166948361) (lf 972875381952888868) (lf 48933166948361) (lf 48933166948361)) (lf 876645))) (node (node (node (lf 1089541) (lf 15503777959) (lf 1089541) (lf 1089541)) (node (lf 1499287) (lf 94566053412880) (lf 1499287) (lf 1499287)) (node (lf 837769598262853778) (lf 891787497708126216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858300615) (lf 972870983906426922) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 882786900221427845) (lf 8389615675) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 14698111115) (lf 981870486714122268) (lf 14698111115) (lf 14698111115)) (node (lf 12550758555) (lf 882782497342259212) (lf 12550758555) (lf 12550758555)) (node (lf 5704933397) (lf 990910671452045368) (lf 5704933397) (lf 5704933397))) (node (node (lf 10403029131) (lf 3244337) (lf 10403029131) (lf 10403029131)) (node (lf 1400995) (lf 95665833803822) (lf 1400995) (lf 1400995)) (node (lf 125357547602052) (lf 882786895388934164) (lf 125357547602052) (lf 125357547602052)) (lf 121510733373595)) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (node (lf 7315234829) (lf 630578718380752904) (lf 7315234829) (lf 7315234829)) (node (lf 12175328519691862294538) (lf 111055640920100) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1990885))) (node (node (node (lf 4630585349) (lf 15772246187) (lf 4630585349) (lf 4630585349)) (node (lf 14429642887) (lf 8053751824) (lf 14429642887) (lf 14429642887)) (node (lf 466995) (lf 972852292208754696) (lf 466995) (lf 466995)) (node (lf 62128917192777) (lf 972875381952938034) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 13355835527) (lf 3326217) (lf 13355835527) (lf 13355835527)) (node (lf 10537361557) (lf 783720901215895596) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 76973061996556) (lf 565315) (lf 565315)) (node (lf 1761367) (lf 7969930296323065118788) (lf 1761367) (lf 1761367))) (node (node (lf 13624500363) (lf 3547567) (lf 13624500363) (lf 13624500363)) (node (lf 11745419399) (lf 8053751880) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 945837291111645204) (lf 44535120453701) (lf 44535120453701)) (lf 68725718605909)) (node (node (lf 12013707411) (lf 3178861) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 801715503818375176) (lf 1433647) (lf 1433647)) (node (lf 14027415749) (lf 120952453529636) (lf 14027415749) (lf 14027415749)) (lf 1990887)))))
set_option maxRecDepth 524288 in
private def p9442 : Prog := (q (q (ReplayFast.packedGroup 6 0x9be05480e480af015c0e6423b81ca0854137423380ae090a0cbc197044d048e1b381230699071e1508231053d043611981c7053e043417541c7838e043411d4233846a08cc157810d05e508f605280ce800308f40004291824e0d4a147c1b30679029e05380ce83df01fc00a41db845207ba057c21b015d02ee19a837f01760d3205ac1e503b60ada058c0b501620052115c16d01e506a609981a8828708ac0a1406b841601aa13fc05d019d08961e983d0843f03e407341f982de035a0a2c25301a20512078c0f1044906d6149828f03b60a420a1c077036a050a07ac33502420d02076c12906a9017e02f821f01d901b6036801481e703d407340b781e601c400e80b704a104260fc810884e307e413f40b383f202ca033c1f900cd02560fc8094813b07e404e401583f200520f8c22903e107be11c81ee82e3082c138416585ce0ae40f082e28297052c0b2817102d60584195416582e20c940b2832682e305a40b8816f0775083e1078322836306e40d8428981fa04e4077428582420e7a141c371023e0dfa0cdc06f033506960d280bc836306c41d441978352015a0acc197051904060cb8158800b03c4104810104520012138c1bb04e109fe016827e844306dc11040b7850a093a059c0b70165056e109815a816702cc00a403380660f1a13dc23504f509fe040801484df0f14070415782ae08d411882de84db0c4c1888161061d088e1da81b30755013e13e8223028101361e7839e8003013c000804c84cf00cc0be41ff83fe07dc10c425d81ca080e10a821883f7080c0fd821884a30824137415583760552110c35703660d7a0dbc1bd036e0ea20f6c0f903d9087619b81630671083e18580f10601081e09980fc83d7049416140e7841e039a0e3c23104660a820e1c039009105de10382888297099c19783bf02c60f020a3c14702ed011e103804681ef03dc12841478296051c0e14177813a071a0abc2e904660b820a8c01d04b904d6050812c81cf00ac0a84005843a088413f828301ce07ac00280d2810b021409a40af84da05da045c0af0116055a161c30705860e1a11dc231047504d609a811c8597047c1b6428b86e60a2c18042c5858a0b2c181816106090b2e0b4816f07050b16184838902c60e3a161c16307190a3602183d88517058c1ba401b80360c0a144c039008d0a1e162823105850a160f1827c84eb00ec1ec4273846a08cc165406781aa019a06bc20f01ad09be011826e84e300940aa4269840e09d20e9c02b03a5080603d809083f308040fc821884cf099c0b681670779099e196815f0651074609083a480cb05040ca81a680b3031402c80fb00c905160e8814504d108ee11982ec835701fc08e4003843609cc11d81ab04ce05dc001817484bb0974027415d810205720f8c21b040e09c20a2c1f102890676029821b033909f602980608283014c10d814084f7014c10d83cb0281074e011801d05f106be0e981ae84f3083c01580d284af083c0158256844b087411242778062031404f425b8426096a138c15504ca088212bc0d304ae093a137c0f901a509a602981d102ed0546069824f04c6054212fc21f00be03ba12ec3d501a5085e10b804301c10676124824f049a094c0f18281028201840ce822084ab014c12a425b8382056e01d815a80c7014c031425784c6055212ac24f03c6018a11bc03502f9031e06383c2845b07040a7c21302b501e61168079028500be108802e81af00ac0a7823701a5035606b80d5020903ae1ae812906f1019e00a806701d503de07b80f5066909461a480f3070104260338108848f042c15f40658062019205ec1e5017903ae0758106848b037408480cd0259090e10b804302b508fe0378106846f07ac135412b812e04aa0f6c3d3044906a6043822f023904fe00480110121011e09f8046809300740244175827e09a20a0c14102e9054609f8150829f04fc0a74155827e05520a1c143035107ae12e825083d3097411f41e384ee090a0d5c28504dd04f6142825682630a2412a40d1850e09c205ec0d103d207b413d828b048a02bc05e823704f20a3412d8123027a04c20bbc14102ed05ce0a08172828b050c0d5402f828a00ba0d7c14b035d072e108838a835b04fc1e6417d84220f1a076c0d701d905260a4817c81b7036406d40e181aa038208bc0d9022d046e06c811a82bb052c0d6415b828e057208cc0d90231047606c811c81df035c0774159828e056a0a9c14702b101ae014815280cf01ac033801482a704fc0a941578396078c0f580d104fa02f412f8246805f00bc0ab41eb83d203440f181ea835f02040d743d9828e084c0ad4269840e0552131c27704d1081610682050715011e00f8151008e08f611e8262815b026405643d7812e02b2024c0d300920f56125823d851208f2025c03900950f4e140824c87a3086c110426584ca0a061428280879f04841be4057814204aa02ac05700a909b613682870491015602a80a3019d0f361058029037a0552113c0a10389088e1368287048107be11381ef044509d610d822480f701f403d80ce84a70a1c13640e7850e094a002c00500060874073423b847609d21e5c22504da0a1c13f43c984220cda1e3c14502ad027e0408090813b027404f8014812b0254049801481b701fc08d40d381a6036a1e2c03d0082033a1e1c0310121) (q (ReplayFast.packedGroup 6 0x23c07e80e90206012c0d38003032204040bc80b9002e00dc01440178096069c0188035000606440bc80090202023c0ff80db002e06d401d4017805a00c404781ff01b600d400d8125056e055405a4003805a03940258009042a038404e8243037e06040d381950062023c0ff80db006a073412e80ff021a005c05681e7045a073c00180d3049a04f40878077024a089c038814503660d0a03bc257009f04940f8400380ee000c027838080ef073403b807b00f2072c0d9839280f70b7c1c24079821a09ea03bc28f0791000e0e3807700060cfa03bc071056d000e19d83c9000601e2035c2b700e2014e08f8332809f0ddc19a804f0601012e018802d01ca085401a800901c2009407e810300c6023c025803500620aba025c00b051a01ec01b814b02ad00a60148004808b039410a80e0804b0434012403f821a07ba00fc125053d006600f81d30606006419b403b803605da012c273050d00860e0815d03aa08b401f823c803704941414005800a0ee41be801b075600ac1488249049e094c13181a7032a008408a83b6804300140c68181068e05041d8400580420c7c002802f075500161dc8021063e038c1d98229021a0534010831f03f60e541be8167000a07ac0ad8275072e0ec40bd803b004900861be804b07560ee411583b3004201140868279049a0a04124825302d207b40c1818d02c60ec41db80e5075e086c134828d03be06540b9404b84ce0086086837d068e00641dc82090042094400d824d07660a040ce83b1028e06141db402187720eac1be8209021a0d1c0228071016e08ac02983b107660ebc14c81008037062c0c4817f038500060418001003601d41bc818b02fe062403b802080370044071807506e60c04011801b0246021c1bd804b051601b409981ff0231012e035826104d603440f48143009606fc0a7837480eb04a401140018106038c006817d021a008c00080750602095c18a407582da04a41b94001821a008c0498075012e0dcc000806a812f024c106815081270c0406b83148107008c1018211036e01de043812280e706c412b404d8142090a01cc0410132053c01c80cb01c6025c11d80cd02460294083804d00b208dc0144039812e024c08d81f7040500a607b81d70071009e0de8300803700a4013801a80c707f40fa8218806706640a9402186f6008c03b80f706fe0cd405d83770042018a011c02300660d74039818906ad01ce1b2802300660d74039818d066101ce086834d04f20924129802300660d740d38195030205041ad402380e60cc41b18365069a0434019835d00460d6c0bf80af06ad01ce0398363069a03e41ab40738066062c1ae403381060d5c108807300660cc2039c07305fa020c017835680e70d34039820906c901ce03980190092093409e83650452044a041c0ed05fa0d94086814d010603cc1a640ed86ca08ac1a6408386ae05ac0af836106b2096c1a6822104ad009607681330352065c08b80830389007e012801f00560bd20e8c1d1024a0aea0e8c301024e0bea0cdc0970155051e08681da813b066c0d3403b805a051c04e803b04e10516038834480c705141208062836b06d40f282a503ba0aa20aac07104390456105815481e309940784013802604540774037847a029c01b41c386fa0edc1dc834700460ec20bbc37f02420e820a9c1c502a5039e119806c809f04340274049821a034a01cc1690092070c038803906e60dd40bb83808073039c1d683a7041200e20e1c31501ce0c0206ac0d501f9025604a80ce817b0b4c16a829b0342043415e813902760b5c16680bd0561048e09180ed824203b206ac27f01dd019e03380d482d3043415140f9821a02be0dd825680a7058c0e140238412008a024c33501ce0d0a011c05304a202bc10d80f9004607840e84039807205a4024410581fe04120cdc181033507960f2825e818f020406341bd82420c32035c1bd00d5012608680488143028403641eb8412043411282908047008c12a81ea83db0eac12b837c8203084c08041eb8046034a0e8c20903da09420b2c2c503a2091a0a4c14903d604940b2812102be0e6a0f5c1eb053d07361058204826b04d40e6416582ca0c52123c26d02420b120f7c297021a091c163414982920b0a06cc0d903dd0a6602180e482170434160829902160b22113c31501bf06cc18e406781be019a03cc33300f20cf2036c06d042d04161218227042d01b611f828d020901a6034806c85bf06cc1c8404f80e2013a13fc05b04fd052616f814906050b7e0af816d06090abe0c982af031d088e00f802b060106c60d88222857704a417e42b9823e0da215bc125023e0bfa0f8c39902420dca0ebc1f103ae0c52157c17903cd0a8e1d580e706f9003e008800e853f0a7c1ce400f801e02e41e242a1870204a4090836501b60e8a14fc12106f1097e0f082a283e305bc0b083168187030c06740c18182033a02fc05f0272097a08ec2070239042608681f081e3082407840d581aa0422087c10d021d044e0868112822304340884291821a09e2075c29101d501ee03d818e83af05a41d3409d813a07120b3c3b3075e0eac1be815f01cd05960b383a68293059c1c140b582ca02d415d81dd05c901ee0a481d70325005604a801500f602aa149c2f7060203e4191404782da011a148c125052107460b7816903a1) (ReplayFast.packedGroup 5 0x2f200ec01d05b9008600e802102760ad409c82d1011602f2010c01d021a0b0200ec01d04620a7200ec01d046204ec08682be803b007411882b2803b007411882da803b069401f823102720b3a00dc005001e008a00cc02f00d20392007c025000600c4054809f0272006402c802b03fe0974137818d0306069c0d581f303b208fc095800e80330004137401380c603ba008c1f1009e0ae2005c05b0119002602582ef03420aaa003c12500fd000603181ff00020374012812b002603f2000c1ff00020464103802480030854071815700d2018c00b800d0006000407082170022010401e801b0052009411e80fd026e019a000c15701c601a40e6801903fe037407f8009004200e403882a1000e0444114800b000207c400b816302de00a400e828b02420e6a00ec159051a066402e80448003046c06d80008017014c0754007804201c40ab810d04b204c40f1824b00c209f400e800706e60ddc145804702b20de2004c0e303fe043406e8009001604ec09c80fd0232040c00b800304010026038800901b6074202bc0570342068c1784057855a067c154404b8346067c1534045804a04fc07e80a90006012c02d806f01b2015c022402b846e0094032818f01fa0394015805e80cb009407d800302ae08dc01a80e501ce0522015c00300ee040c025402180420c54015808903a100ae11b802280430c8c010807906020194190805900560c2a032c07900ca00841808059041e095a032c0df00ca00860a6802080cb061c18c818d0636019403c80c7029a063c0a68079044e02040134079804604a4180406584460422010c2f706020a4c18a821f04a2095c124824f04a6098c11381ad02e206e40118321000a008418b815f06360604032831880cf019c06a405d818201e2013c2b7004d012e0018031047a017403e807b010e02e2014c0050052012a035c12500d600a2046c05d014d021e0fd80b0802b07ec00a408383f609c203dc1fb016500fe01f8231021500ae0158239037601ea040c22f035d01fe09083a280f703c40ba40798186064203bc01100cd01ae0f8816f004d003e00780e08027004c08e40698422080a029c0db003d012e08f836e809309fc07e403b83a20494093835102c60d3a019c13f040202440408032806f000c01ac07f0062024200fc29f003e0b2a00bc123024a005a018c0c9018a02fc047817d011a07ec0c98191034e01a40bd809480530494142401d803a012200dc1c902c9005e08f81270695003607a812500a5002e14b812f0529000e016800301ca037401280310016018c1444009824a01aa001c02d0012039410a80e1004a00d4018800d0016))) (q (ReplayFast.packedGroup 3 0x664067401383fe005c09c81190336038c0ff81350231002e005800101c9002e00581ff002e081c08e8119013602aa002c00502c2008a005c1ff002e03f4103800b0026007408c40078032009c007803b000d004e07f8012800f001c145401d848a0072013c0070589008e00383748037040c00e400d800e0daa004c157001208c402b400780320434011802b024a04a400b80270022006c00781f9036209dc011802b001a001c035821f0021008e01b80228057006401680a3004a0084007802b00a2020c086812500e60042016c0170057008c01680348047049403a402180aa012200ec02300420072011c2d9046a) (q (ReplayFast.packedGroup 2 0x28c028802101b200a40088161000a047c00640018012001c007800b000201641eb806c8017010c00780030146008406c8083002a039c082801a8013055c003800f00060394051801903fe04b401880db002200a4019816b003d001e003800901d5001e009800b03fe039400b80fb010a055c003828d009a) (ReplayFast.packedGroup 0 0x940008007001e000c00c8157004e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9442 : (runProg 5 (evenMask 217) (s9442,get4 s9442 0) p9442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h24 h26 h58 h72 h76 h82 h84 h88 h90 h96 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u20 := (R u84 Z970 84)
  have u92 := (R u96 (R u84 (R u76 Z1437 76) 84) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R u96 (R (R (R (R Z1653 u80 80) u88 88) u92 92) u95 95) 96)
  have u128 := (R u96 (R (R (R (R Z1657 u80 80) u88 88) u92 92) u95 95) 96)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s9442 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2532 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1130 24),(R (R Z6752 u82 82) u92 92),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u102 Z1952 102),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u102 Z1952 102),(R u102 Z1952 102)⟩⟩,⟨⟨(R u1 Z40 1),(R Z2776 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z557 79),(R (R (R Z4888 u72 72) u106 106) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z6825 u92 92),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2048,(R Z7574 u92 92),Z2048,Z2048⟩⟩,⟨⟨(R u65 Z128 65),Z3372,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z705 94),(R Z5326 u126 126),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6959 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2217,Z7777,Z2217,Z2217⟩⟩,⟨⟨(R Z270 u38 38),Z3632,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z969,(R (R (R Z5773 u100 100) u106 106) u126 126),Z969,Z969⟩,⟨Z1820,(R Z7113 u92 92),Z1820,Z1820⟩,Z2358⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u49 Z2548 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z459,Z3868,Z459,Z459⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z6759 u82 82),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u102 Z1961 102),(R Z7252 u82 82),(R u102 Z1961 102),(R u102 Z1961 102)⟩⟩,⟨⟨(R u1 Z44 1),(R u24 Z2875 24),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z606 76),(R (R (R Z4900 u72 72) u112 112) u126 126),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u58 (R u26 Z1308 26) 58),Z6843,(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2107,(R Z7646 u92 92),Z2107,Z2107⟩⟩,⟨⟨(R Z164 u20 20),Z3488,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z716 94),(R (R Z5416 u120 120) u126 126),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6980 u92 92) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2242⟩,⟨⟨(R u79 Z341 79),Z3639,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1051,(R (R (R Z5788 u100 100) u124 124) u126 126),Z1051,Z1051⟩,⟨Z1827,(R Z7217 u82 82),Z1827,Z1827⟩,(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u116 (R u113 Z2570 113) 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z510 u90 90) u106 106),(R (R Z4764 u72 72) u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z6809,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7266 u82 82),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩⟩,⟨⟨(R u65 Z66 65),(R u58 (R u26 Z2978 26) 58),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z656 79),(R Z5095 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1470 u30 30),(R Z6889 u92 92),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u58 Z2139 58),(R Z7662 u92 92),(R u58 Z2139 58),(R u58 Z2139 58)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3496,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u15 Z762 15),(R Z5453 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1735 u38 38),(R Z7044 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2300⟩,⟨⟨(R u24 Z365 24),Z3697,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1083,(R (R (R Z5870 u112 112) u120 120) u126 126),Z1083,Z1083⟩,⟨Z1836,(R Z7223 u82 82),Z1836,Z1836⟩,(R u49 Z2518 49)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 (R u76 Z545 76) 79),(R (R Z4798 u72 72) u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1283 u90 90),(R Z6821 u92 92),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2010,(R Z7568 u92 92),Z2010,Z2010⟩⟩,⟨⟨(R u1 Z92 1),(R u58 Z3194 58),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z669,(R (R Z5153 u100 100) u112 112),Z669,Z669⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z6908 u82 82),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u58 Z2150 58),(R (R Z7680 u92 92) u118 118),(R u58 Z2150 58),(R u58 Z2150 58)⟩⟩,⟨⟨(R u65 Z226 65),Z3550,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5505 u112 112) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1813 u100 100),(R Z7109 u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2342 u111 111) u125 125)⟩,⟨⟨(R u1 Z426 1),Z3758,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1095,Z6721,Z1095,Z1095⟩,⟨(R u102 Z1899 102),(R (R Z7231 u82 82) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2528 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2533 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z446 65),Z3817,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1167,(R Z6754 u82 82),Z1167,Z1167⟩,⟨(R u102 Z1954 102),(R Z7248 u82 82),(R u102 Z1954 102),(R u102 Z1954 102)⟩⟩,⟨⟨(R u1 Z41 1),(R Z2777 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z593 76),(R (R Z4894 u72 72) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R (R Z6827 u92 92) u118 118),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2049,(R (R Z7576 u92 92) u118 118),Z2049,Z2049⟩⟩,⟨⟨(R u65 Z130 65),Z3378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z707 94),(R (R Z5401 u106 106) u124 124),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6972 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2236 u111 111) u123 123)⟩,⟨⟨(R Z272 u38 38),Z3633,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5779 u100 100) u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1822,(R Z7114 u92 92),Z1822,Z1822⟩,Z2361⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u58 (R u49 Z2549 49) 58),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z478 26),Z3875,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u24 Z1192 24),(R Z6781 u92 92),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u102 Z1963 102),(R (R Z7255 u82 82) u118 118),(R u102 Z1963 102),(R u102 Z1963 102)⟩⟩,⟨⟨(R u1 Z45 1),(R u58 (R u49 Z2920 49) 58),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R Z4901 u72 72) u120 120) u124 124),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z6849,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2108,(R Z7647 u92 92),Z2108,Z2108⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3489,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u79 Z747 79),(R (R Z5417 u124 124) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7040 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2254⟩,⟨⟨(R u79 Z343 79),Z3641,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1052,(R (R (R Z5850 u106 106) u120 120) u124 124),Z1052,Z1052⟩,⟨Z1829,(R Z7218 u82 82),Z1829,Z1829⟩,(R Z2477 u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u116 (R u113 Z2623 113) 116),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z4767 u72 72) u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R u24 (R Z1208 u20 20) 24) u32 32),Z6813,(R (R u24 (R Z1208 u20 20) 24) u32 32),(R (R u24 (R Z1208 u20 20) 24) u32 32)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z7281 u82 82) u118 118),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩⟩,⟨⟨(R u65 Z68 65),(R u58 (R u26 Z2981 26) 58),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z657 79),(R Z5100 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1478 94),(R Z6904 u82 82),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u58 Z2144 58),(R Z7668 u92 92),(R u58 Z2144 58),(R u58 Z2144 58)⟩⟩,⟨⟨(R u1 Z201 1),Z3517,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5466 u100 100) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1736,(R Z7046 u82 82),Z1736,Z1736⟩,Z2326⟩,⟨⟨Z366,Z3701,Z366,Z366⟩,⟨(R u24 Z1088 24),(R (R (R Z5872 u120 120) u124 124) u126 126),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z1892 u38 38),(R (R Z7228 u82 82) u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u113 Z2525 113)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u49 Z2706 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z550 79),(R (R Z4806 u72 72) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1285 u90 90),(R Z6822 u92 92),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7569 u92 92),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z118 65),Z3324,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z689,(R (R Z5156 u100 100) u126 126),Z689,Z689⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z6909 u82 82),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u58 Z2153 58),Z7734,(R u58 Z2153 58),(R u58 Z2153 58)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z887 u20 20),(R (R Z5506 u120 120) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1814 u100 100),(R Z7110 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2351⟩,⟨⟨(R u65 Z434 65),Z3759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1110 94),(R Z6731 u82 82),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u102 Z1901 102),(R (R Z7232 u82 82) u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u113 Z2529 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u58 (R u49 Z2546 49) 58),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z6755 u82 82),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R u102 Z1955 102),(R Z7249 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩⟩,⟨⟨(R u1 Z42 1),(R Z2778 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z595 76),(R (R Z4897 u72 72) u126 126),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u58 (R u26 Z1303 26) 58),Z6839,(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2050,Z7588,Z2050,Z2050⟩⟩,⟨⟨Z141,Z3452,Z141,Z141⟩,⟨(R u94 Z714 94),(R (R Z5402 u106 106) u126 126),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6976 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2238 u111 111) u123 123)⟩,⟨⟨(R Z294 u72 72),Z3635,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92),(R (R Z5782 u100 100) u126 126),(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92)⟩,⟨Z1823,(R (R Z7116 u92 92) u118 118),Z1823,Z1823⟩,Z2364⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u58 (R u49 Z2550 49) 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z486 76),Z3881,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u24 Z1198 24),(R Z6806 u92 92),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u102 Z1965 102),(R Z7258 u82 82),(R u102 Z1965 102),(R u102 Z1965 102)⟩⟩,⟨⟨(R u65 Z63 65),(R u49 Z2932 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R Z4902 u72 72) u120 120) u126 126),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z6851,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R Z2131 u106 106),(R (R Z7650 u92 92) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3491,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u79 Z751 79),(R Z5447 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R (R Z7041 u82 82) u92 92),Z1712,Z1712⟩,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124)⟩,⟨⟨(R u79 Z344 79),Z3661,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1072,(R (R (R Z5851 u106 106) u120 120) u126 126),Z1072,Z1072⟩,⟨Z1831,(R Z7220 u82 82),Z1831,Z1831⟩,(R Z2478 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u116 (R u113 Z2624 113) 116),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z4786 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1273,(R Z6819 u92 92),Z1273,Z1273⟩,⟨Z1977,(R Z7338 u92 92),Z1977,Z1977⟩⟩,⟨⟨(R u65 Z70 65),(R u58 (R u26 Z2984 26) 58),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z658 79),(R Z5101 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1479 94),(R (R Z6905 u82 82) u92 92),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2145,(R Z7673 u92 92),Z2145,Z2145⟩⟩,⟨⟨(R u65 Z221 65),Z3546,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5490 u106 106) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1737 u38 38),(R Z7095 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2328⟩,⟨⟨(R u24 Z372 24),Z3703,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1089 24),(R Z6714 u82 82),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z1894 u38 38),(R (R Z7229 u82 82) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u113 Z2526 113)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u49 Z2707 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z551 79),(R (R Z4811 u72 72) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1286 u90 90),(R Z6823 u92 92),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2040,(R Z7571 u92 92),Z2040,Z2040⟩⟩,⟨⟨(R u65 Z126 65),Z3352,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z694 u30 30),(R Z5320 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6911 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u58 Z2156 58),Z7736,(R u58 Z2156 58),(R u58 Z2156 58)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z948 84),(R (R Z5508 u124 124) u126 126),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1815 u100 100),(R Z7111 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2352⟩,⟨⟨(R u65 Z437 65),Z3764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z6736 u92 92),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z1923,(R (R Z7233 u82 82) u92 92),Z1923,Z1923⟩,(R u113 Z2530 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2547 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z452 65),Z3866,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z6757 u82 82),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R u102 Z1959 102),(R Z7250 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩⟩,⟨⟨(R u1 Z43 1),(R Z2779 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z600 76),(R (R (R Z4899 u72 72) u112 112) u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z6841,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),(R Z7643 u92 92),(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120)⟩⟩,⟨⟨(R Z163 u12 12),Z3458,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z715,(R (R Z5415 u120 120) u124 124),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6977 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2240 u111 111) u123 123)⟩,⟨⟨(R u79 Z340 79),Z3637,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1046,(R (R (R Z5785 u100 100) u112 112) u126 126),Z1046,Z1046⟩,⟨Z1825,(R (R Z7215 u82 82) u92 92),Z1825,Z1825⟩,(R (R (R Z2397 u106 106) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u49 Z2551 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z496 76),(R Z4763 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R u24 (R Z1203 u20 20) 24) u32 32),Z6808,(R (R u24 (R Z1203 u20 20) 24) u32 32),(R (R u24 (R Z1203 u20 20) 24) u32 32)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z7260 u82 82),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩⟩,⟨⟨(R u65 Z65 65),(R u113 Z2958 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z621 15),(R (R (R Z4903 u72 72) u124 124) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1398 26),Z6864,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2134 u106 106),(R Z7655 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3495,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z5452 u124 124),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1733 u38 38),(R Z7043 u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2295⟩,⟨⟨(R u79 Z346 79),Z3665,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1075,(R (R (R Z5869 u112 112) u120 120) u124 124),Z1075,Z1075⟩,⟨Z1833,(R Z7222 u82 82),Z1833,Z1833⟩,(R u49 Z2510 49)⟩⟩,⟨⟨⟨Z35,(R u113 Z2636 113),Z35,Z35⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R Z4797 u72 72) u124 124),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1282 u90 90),(R Z6820 u92 92),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2004,(R Z7429 u92 92),Z2004,Z2004⟩⟩,⟨⟨(R Z87 u82 82),(R u63 Z3128 63),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z659 79),(R Z5152 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1481 94),(R Z6907 u82 82),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u58 Z2146 58),(R Z7678 u92 92),(R u58 Z2146 58),(R u58 Z2146 58)⟩⟩,⟨⟨(R u65 Z225 65),Z3547,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5493 u106 106) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7108 u92 92),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2330⟩,⟨⟨(R u1 Z415 1),Z3756,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1092 24),(R Z6719 u92 92),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z1896 u38 38),(R (R Z7230 u82 82) u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2527 113)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2745 113),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z556 79),(R (R (R Z4887 u72 72) u106 106) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z6824 u92 92),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2047,(R Z7573 u92 92),Z2047,Z2047⟩⟩,⟨⟨(R u65 Z127 65),Z3359,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z703 94),(R Z5325 u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6915 u82 82) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2189,Z7749,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z949 84),(R (R (R Z5772 u100 100) u106 106) u124 124),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1819,(R Z7112 u92 92),Z1819,Z1819⟩,Z2354⟩,⟨⟨(R u65 Z440 65),Z3810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1129,(R Z6751 u82 82),Z1129,Z1129⟩,⟨(R u102 Z1951 102),(R (R Z7234 u82 82) u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u113 Z2531 113)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9442 ok9442)

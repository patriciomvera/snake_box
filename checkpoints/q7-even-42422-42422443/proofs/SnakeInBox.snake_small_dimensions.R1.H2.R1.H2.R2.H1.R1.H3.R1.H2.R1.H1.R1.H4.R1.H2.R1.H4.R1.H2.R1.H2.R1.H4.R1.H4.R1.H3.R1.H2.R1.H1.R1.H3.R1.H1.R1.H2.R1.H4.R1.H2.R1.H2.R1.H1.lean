import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s36412 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 1098976173398310960) (lf 77978150488493595035746308)) (node (lf 92370051022980) (lf 8855446040869469945872) (lf 92370051022980) (lf 92370051022980)) (node (lf 1035945575865442498) (lf 1004392886789505044) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 7453223273088327909388) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 1134996725959720976) (lf 9002902921859335503928) (lf 2885787659)) (node (lf 837765199679471754) (lf 1134992876326191132) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583965201) (lf 105014769614890) (lf 7583965201) (lf 7583965201)) (node (lf 138555110105330) (lf 738671705970737172) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161207443) (lf 119859854393388) (lf 14161207443) (lf 14161207443)) (node (lf 3422855189) (lf 1116992771199516716) (lf 3422855189) (lf 3422855189)) (node (lf 16711868629) (lf 1098987173548294214) (lf 16711868629) (lf 16711868629)) (node (lf 16980599005) (lf 990873288056635412) (lf 16980599005) (lf 16980599005))) (node (node (lf 88521223348365) (lf 1080983770423492698) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399648939) (lf 9150512904345811009594) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 7231889363602151653384) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 8560199067492894195748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3211625) (lf 891820483057057840) (lf 1089541)) (node (lf 8486322024707362447522) (lf 95660598984728) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1477237857751449608) (lf 105013293219860) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1957999) (lf 9002776796880513089548) (lf 1957999) (lf 1957999))) (node (node (lf 3020038157) (lf 123156241842200) (lf 8560181066288524214332) (lf 3020038157)) (node (lf 11068316686594672508940) (lf 9298239962830412316700) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 133605092909203) (lf 134155384815664) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 765693303735009300) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 1008901984982138926) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772796967) (lf 981901273039798316) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 1044957723861254236) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 6789167521225479897124) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 927820693310210064) (lf 270363) (lf 270363)) (node (lf 4094124077) (lf 1004384089891045384) (lf 4094124077) (lf 4094124077)) (node (lf 942181) (lf 7305739390291907379208) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 6936804525309719674918) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 990907372917112880) (lf 13221666949)) (node (lf 26940786647049) (lf 1080959575597105176) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241787973) (lf 1004410480049553444) (lf 6241787973) (lf 6241787973)) (node (lf 62129454063665) (lf 7453313345080875483148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 8117477227315245695044) (lf 9731956871)) (node (lf 26941189365801) (lf 9297942731852075089960) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 1004406083345154104) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 7231925398996240449556) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428896601853558792) (lf 954870335869190202) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925158) (lf 1135030259721961516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 6272559592575707807752) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 1098968476816900132) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 7895963147455695224848) (lf 1237135) (lf 1237135)) (node (lf 138551150198940) (lf 1004413776705437704) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 7453376393276635529224) (lf 7047258149) (lf 7047258149)) (node (lf 3309873) (lf 8560280133385698639910) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7305658333200028598407) (lf 878297594512916496) (lf 9003001997752602951730) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 1117015860944044056) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 1004406082137194534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 8117450174931155845132) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 1008913530189774888) (lf 990902974870585418) (lf 79724190736521)) (node (lf 3959873587) (lf 837765192095219756) (lf 3959873587) (lf 3959873587)) (node (lf 134705007206549) (lf 1098983325056270396) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980598971) (lf 846758099175309332) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1135020368882270286) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 8265096203806836424750) (lf 8120639513) (lf 8120639513)) (node (lf 123709890977949) (lf 6789140484234552836104) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050865) (lf 7453331372673524531236) (lf 17249050865) (lf 17249050865))) (node (node (lf 794657) (lf 7600842263873569800208) (lf 794657) (lf 794657)) (node (lf 680003) (lf 860290892316508172) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522881) (lf 7305757423382114566186) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 909828284765110320) (lf 1335429)) (node (lf 30239724216359) (lf 85764859985944) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 860285395295158292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925291) (lf 9002749775282748817420) (lf 1925291) (lf 1925291))) (node (node (lf 10403029131) (lf 10939105304) (lf 1044936275599687736) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 8043564128240474112028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 105015306240048) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 131954482479148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094107669) (lf 963872580610506796) (lf 4094107669) (lf 4094107669)) (node (lf 15034138836) (lf 990902981514461258) (lf 15034138836) (lf 15034138836)) (node (lf 141304224719037) (lf 9002956945263654748180) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506840682637) (lf 1080987068958376032) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001394393259) (lf 8855401038958056620110) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 9002776794681489833992) (lf 1827031) (lf 1827031)) (node (lf 3473689) (lf 8117513238520078680100) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 990899676335603760) (lf 1409392645)) (node (lf 1384489) (lf 116553870049304) (lf 1384489) (lf 1384489)) (node (lf 129206509461643) (lf 1099000914557960212) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 882782497342357516) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 136352529055768) (lf 9002920938456868274236) (lf 86321394720901)) (node (lf 25841409253391) (lf 927833887449907240) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206032956583854226) (lf 1004406082942500914) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 9002776801278559600660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 1135002774548742190) (lf 3691192343) (lf 3691192343)) (node (lf 11437512781245968597014) (lf 1135023662652096556) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 120410684874907) (lf 6272523563778688778248) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 7453250307880231714852) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 6198808649475800924176) (lf 221199) (lf 221199)) (node (lf 8389107771) (lf 860280996443275272) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 9002839845076273135624) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 8560118003799113007142) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 6936804531906789441586) (lf 4764803079)) (node (lf 57727112224777) (lf 954863182198259736) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139655) (lf 105014366961700) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991730552880) (lf 9002839847275296391180) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 1044942872669454404) (lf 13892706443)) (node (lf 26941189333009) (lf 8855256902879259574312) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443416787) (lf 1004411580903374904) (lf 16443416787) (lf 16443416787)) (node (lf 17249018089) (lf 9002812830075578630164) (lf 17249018089) (lf 17249018089))) (node (node (lf 3959660571) (lf 1008908582051905594) (lf 3959660571) (lf 3959660571)) (node (lf 1515577) (lf 7822239238048180518958) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 6936642379230459625480) (lf 6510321749) (lf 6510321749)) (node (lf 2105473) (lf 7305712384087305895972) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 9297915697060171284496) (lf 1826959) (lf 1826959)) (node (lf 1564859) (lf 1099000913752653832) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 909820588183650346) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2751602697) (lf 927848735286345744) (lf 846777890384609336) (lf 2751602697)) (node (lf 828755251310133384) (lf 8855193845887406506012) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465169) (lf 1004418176765280294) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 8560181039900245147660) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724123619464) (lf 107214061027372) (lf 1044950569250865232) (lf 79724123619464)) (node (lf 837769598262853778) (lf 981880382318559276) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12617996332616565440534) (lf 1004413780731969604) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846250171) (lf 7305793440084505690132) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 1080980471888609364) (lf 51131384569869) (lf 51131384569869)) (node (lf 136901614297257) (lf 9150566940944269787182) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218709) (lf 7453223270889304653832) (lf 139103322218709) (lf 139103322218709)) (node (lf 17248952545) (lf 9002857874867945439268) (lf 17248952545) (lf 17248952545))) (node (node (lf 123156108116112) (lf 8855220860888101011472) (lf 123156108116112) (lf 123156108116112)) (node (lf 1728707) (lf 1004410478438940684) (lf 1728707) (lf 1728707)) (node (lf 8121032745) (lf 7231790286609372577804) (lf 8121032745) (lf 8121032745)) (node (lf 3359055) (lf 7305793452179133595690) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1098979471933243440) (lf 1335431)) (node (lf 100617059377319) (lf 92361929850904) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094343) (lf 860290892853379092) (lf 7047094343) (lf 7047094343)) (node (lf 16846250155) (lf 765688905688498188) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 100066497314840) (lf 9003056044246666379320) (lf 13624270987)) (node (lf 33538124898341) (lf 9297996768450533867548) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020455122562727954) (lf 122608700391472) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 8117306064141126238228) (lf 16712130803) (lf 16712130803))) (node (node (lf 5704458261) (lf 138551552344108) (lf 5704458261) (lf 5704458261)) (node (lf 7852204053) (lf 954876376337989676) (lf 7852204053) (lf 7852204053)) (node (lf 16644833492) (lf 1099000918181838922) (lf 16644833492) (lf 16644833492)) (node (lf 16980549853) (lf 6789149506826970382372) (lf 16980549853) (lf 16980549853))) (node (node (lf 121508719730837) (lf 1135030264486920288) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001260109979) (lf 9298239990318203011150) (lf 138001260109979) (lf 138001260109979)) (node (lf 12986944728738600452128) (lf 882780298319101960) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 765703199339659302) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 1044943972181000240) (lf 9463472261)) (node (lf 57727112241189) (lf 131948911886360) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 105014366699556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 1044912086343614476) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771571798154) (lf 783715955829489692) (lf 1098981670956695612) (lf 85771571798154)) (node (lf 96218744414351) (lf 1008898681950535720) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 1004411580500721714) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554793) (lf 882786895388868628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 1008906383028650038) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 1117010363385823276) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 7231754255613330292744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 828752495148138532) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 7822122127965194256400) (lf 1319063) (lf 1319063)) (node (lf 1024061) (lf 860288693024784392) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 8560136001704948105224) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 7748515307749944885286) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 107212047581200) (lf 9002857882564526833714) (lf 10134560903)) (node (lf 57728185999369) (lf 1008919572671741976) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 1044940127917113380) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 846753701128798220) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1187857) (lf 878297596123529256) (lf 9003002007648207601732) (lf 1187857)) (node (lf 3288703017) (lf 8043735271623384268840) (lf 3288703017) (lf 3288703017)) (node (lf 14832804037) (lf 1098983324787834936) (lf 14832804037) (lf 14832804037)) (node (lf 9445854497302812360888) (lf 7453313349478921994260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361547) (lf 1135014320964337722) (lf 10537361547) (lf 10537361547)) (node (lf 3825655849) (lf 8264979110216524578862) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 666607517010395144) (lf 6510321693) (lf 6510321693)) (node (lf 1056893) (lf 6936804524210208047140) (lf 1056893) (lf 1056893))) (node (node (lf 2214830097) (lf 927820693310373904) (lf 2214830097) (lf 2214830097)) (node (lf 3825606689) (lf 1004392886252634124) (lf 3825606689) (lf 3825606689)) (node (lf 16577798375) (lf 990866690986868744) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 1098971775351783466) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92918464454789) (lf 981874338628845584) (lf 882806687403638840) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 837755296490553372) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192783) (lf 105014769352746) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 8117477196528920117260) (lf 8389599349) (lf 8389599349))) (node (node (lf 1204243) (lf 107214866432044) (lf 1099005860212703312) (lf 1204243)) (node (lf 8929061901273685835922) (lf 1135002771930857516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650899) (lf 1044957722250641476) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227619420) (lf 8117450179329202356244) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663780156267462668) (lf 1008923975214694486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 136351858475176) (lf 8265069186607118663734) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520916) (lf 9002749773083725561864) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3219847) (lf 7748515306650433257508) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 7896134284241535614992) (lf 1351843) (lf 1351843)) (node (lf 13222035588) (lf 122604942393356) (lf 13222035588) (lf 13222035588)) (node (lf 136904835915945) (lf 6125057699778824273932) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490127) (lf 8560181056392919564330) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 103359462211632) (lf 1597579)) (node (lf 127005875314855) (lf 954855485616750616) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436383241) (lf 891817739512496148) (lf 5436383241) (lf 5436383241)) (node (lf 16913400042) (lf 7305676342096147333132) (lf 16913400042) (lf 16913400042))) (node (node (lf 7453250302387237781643) (lf 116561319460888) (lf 8117450201319434911804) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 9298140883638609985564) (lf 26941055082509) (lf 26941055082509)) (node (lf 133605361361107) (lf 14965932080) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 6936723450620822208532) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 927848737299611694) (lf 85771907383428) (lf 85771907383428)) (node (lf 7852040213) (lf 1080977167783411756) (lf 7852040213) (lf 7852040213)) (node (lf 67626072694859) (lf 134153237332048) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 747687703466000420) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615939732) (lf 756683904919994384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 9298167939321234718810) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304993) (lf 1098953083654111240) (lf 15101304993) (lf 15101304993)) (node (lf 3490079) (lf 1044926379994775590) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1098989367538040880) (lf 10000375941)) (node (lf 31338833174537) (lf 927837185984806936) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436432397) (lf 1004403882979688484) (lf 5436432397) (lf 5436432397)) (node (lf 16040714415) (lf 9002812825677532119052) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 8560181070686570725444) (lf 3154255887)) (node (lf 855780147877691534) (lf 6715398561528040243240) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 1044940128856637490) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456441) (lf 1044916484390125588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870385950048390) (lf 1116999922186387510) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968418983) (lf 1117012562409111596) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 8117197971152999383048) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 90165322580004) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 6420223621556246741008) (lf 1269911) (lf 1269911)) (node (lf 8389107741) (lf 882810539452432392) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 7748515291257270468616) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 8560199068592405823526) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 878294295977984016) (lf 9002920932959310135346) (lf 13355835527)) (node (lf 128104447402149) (lf 1080980466318344216) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978770998051014) (lf 1004400584578973734) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 7305793435686459179020) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 954870334661230632) (lf 1044943972181082182) (lf 44533509398537)) (node (lf 7583703081) (lf 9298113868637915480104) (lf 7583703081) (lf 7583703081)) (node (lf 14295802005) (lf 1004411581171810364) (lf 14295802005) (lf 14295802005)) (node (lf 8255135803) (lf 8560117993903508357140) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 1008919577168183374) (lf 14698111123) (lf 14698111123)) (node (lf 466985) (lf 8855364992568851546158) (lf 466985) (lf 466985)) (node (lf 68725718556701) (lf 6125057697579801018376) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969249) (lf 8560118002699601379364) (lf 8657969249) (lf 8657969249))) (node (node (lf 270361) (lf 1008885487811002384) (lf 270361) (lf 270361)) (node (lf 1441222253529661472) (lf 860285394758287372) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16040911015) (lf 8560280116893024223240) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 7305739408983605051434) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368171745412) (lf 1080953530431176720) (lf 9002893914660080746552) (lf 92368171745412)) (node (lf 90068884478223274941366282) (lf 981870486713892892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 925777) (lf 1004406082405629994) (lf 925777) (lf 925777)) (node (lf 136905641320661) (lf 1044912086343876620) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094675) (lf 116561319460908) (lf 10403094675) (lf 10403094675)) (node (lf 7852204083) (lf 963870381587218476) (lf 7852204083) (lf 7852204083)) (node (lf 16577650839) (lf 108864469598278) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025498824769596) (lf 8560181044298291658772) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121506572230805) (lf 1135024766928781398) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064487979) (lf 9150539923744552026166) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 8560036922513145774088) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178765) (lf 891802891542118436) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 9150512881256066826256) (lf 1351717) (lf 1351717)) (node (lf 5839118407) (lf 1044957718492545036) (lf 5839118407) (lf 5839118407)) (node (lf 131957033582760) (lf 6789140486433576091660) (lf 131957033582760) (lf 131957033582760)) (node (lf 3424597) (lf 846774590507466800) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 846777889042399280) (lf 1106053)) (node (lf 92370051022980) (lf 9150593946049359642640) (lf 92370051022980) (lf 92370051022980)) (node (lf 963883583311200390) (lf 860278798225293332) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1958123) (lf 738667310071709708) (lf 1958123) (lf 1958123))) (node (node (lf 5033271307) (lf 107212852920344) (lf 909828285167910968) (lf 5033271307)) (node (lf 1053944579064422562) (lf 6715398554930970476572) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7584096337) (lf 1044940128319766570) (lf 7584096337) (lf 7584096337)) (node (lf 136355885498580) (lf 6567779561946705330196) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12013756563) (lf 123156241842220) (lf 12013756563) (lf 12013756563)) (node (lf 7852154917) (lf 1135007169977434156) (lf 7852154917) (lf 7852154917)) (node (lf 16711950551) (lf 1099000917913403462) (lf 16711950551) (lf 16711950551)) (node (lf 16980598973) (lf 1044916484390387732) (lf 16980598973) (lf 16980598973))) (node (node (lf 103914654638229) (lf 1117012567442522202) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648923) (lf 8043735281518988918842) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 7305676339897124077576) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 990882084149657636) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3375473) (lf 909834881834975280) (lf 872488965)) (node (lf 8486285992611741450374) (lf 100059182366744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1004423673115541524) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 801717702841729036) (lf 7584211023) (lf 7584211023))) (node (node (lf 3020136461) (lf 123158389325848) (lf 909830484191166524) (lf 3020136461)) (node (lf 1433647) (lf 783718697226567720) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 860288695843356722) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 6936741465019331723284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 116558702747780) (lf 1008913530592428078) (lf 116558702747780) (lf 116558702747780)) (node (lf 65424633159703) (lf 1008922871206674476) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139083) (lf 1099005865245966440) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 6936741473815424745508) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 1008885487810838544) (lf 270359) (lf 270359)) (node (lf 4094124061) (lf 860277697908342792) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 828737103596027912) (lf 876647) (lf 876647)) (node (lf 3211559) (lf 7231952430489609371686) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 1098993765584617520) (lf 13221798021)) (node (lf 57727649128485) (lf 1116988373152940056) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436383245) (lf 891817740586237988) (lf 5436383245) (lf 5436383245)) (node (lf 13577380161132323209296) (lf 828739302619283468) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745239183) (lf 1080953531236483100) (lf 9002920942854914785348) (lf 11745239183)) (node (lf 3288719405) (lf 7600878305864728363048) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262509764628) (lf 882810542673657912) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114409) (lf 7305712375291212873748) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428900450345598984) (lf 963872585778118714) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361651925142) (lf 1117024657037197356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 666607514862911496) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 6789203550022498926628) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 8264898028930557345808) (lf 1564823) (lf 1564823)) (node (lf 138551150198940) (lf 105012487913480) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 891787498379329544) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 828755793683021866) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 9003056040948131495986) (lf 1122313)) (node (lf 128105521160357) (lf 1117024657037197336) (lf 128105521160357) (lf 128105521160357)) (node (lf 663631) (lf 1004410480183771174) (lf 663631) (lf 663631)) (node (lf 16577880243) (lf 8560172032700990390284) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 1080971124227833896) (lf 1044946171204337738) (lf 88520417976457)) (node (lf 102816619585683) (lf 927837185984806956) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 1099000917242314812) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315739) (lf 8117414150532183326740) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 963886881576763476) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825541145) (lf 8855392014166615818286) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 6936714436824497684488) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050849) (lf 846766895268331556) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805813393) (lf 7822203192758487072784) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 846753702135431180) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 666609713886167052) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 7453331375972059414570) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 101160438923312) (lf 1597573)) (node (lf 56627600613383) (lf 783712100156669976) (lf 56627600613383) (lf 56627600613383)) (node (lf 5436399685) (lf 1004400583371014164) (lf 5436399685) (lf 5436399685)) (node (lf 16040943819) (lf 6936723446222775697420) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 13086588952) (lf 1098979471933440056) (lf 11476770955)) (node (lf 26941055131685) (lf 8264925057125391384604) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 105015708942384) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 136350381572140) (lf 1220629) (lf 1220629)) (node (lf 7852236857) (lf 981886979388424236) (lf 7852236857) (lf 7852236857)) (node (lf 136354475983060) (lf 1004423676739420234) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249050845) (lf 9003001981259928535060) (lf 17249050845) (lf 17249050845))) (node (node (lf 121508719763613) (lf 1117015863829921888) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 8855446074954330406990) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827023) (lf 801715503818473480) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 8560280132286187012132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 1044942872669356080) (lf 2483134469)) (node (lf 26940786663461) (lf 117653515894808) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398212802) (lf 860278799299035172) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 909804095509233676) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 138551552344088) (lf 945859281344397372) (lf 702640716170477700)) (node (lf 61026049810471) (lf 954855485616783400) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 882810542271004722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466164280) (lf 801722100888240148) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838675991) (lf 927848737836482614) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957927) (lf 981902372551442476) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 630578717843881992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 765702101975515172) (lf 2105591) (lf 2105591))) (node (node (lf 188431) (lf 702640709660016656) (lf 188431) (lf 188431)) (node (lf 33539064438813) (lf 105012487651336) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 7231970428395444469768) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 9002839861568947552294) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617434119) (lf 3506559) (lf 828760193340211250) (lf 2617434119)) (node (lf 31339370061833) (lf 1008906378532012056) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028331806791) (lf 122606553006116) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577380161131920359472) (lf 7231970430594467725324) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 11745222791) (lf 92369915838504) (lf 1098986069003206724) (lf 11745222791)) (node (lf 3288719377) (lf 9150404808059149271080) (lf 3288719377) (lf 3288719377)) (node (lf 14295916693) (lf 1004413779926663224) (lf 14295916693) (lf 14295916693)) (node (lf 141303956185273) (lf 6936804515414115024916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 1008913531397734458) (lf 6107144219) (lf 6107144219)) (node (lf 466999) (lf 8264961095818015064110) (lf 466999) (lf 466999)) (node (lf 68725987057749) (lf 7231790284410349322248) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 801730898994544676) (lf 8658067577) (lf 8658067577))) (node (node (lf 8191210140627507527822) (lf 783705503087034384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 860268902083624972) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 9002902895471056437256) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 93463857463338) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2751668233) (lf 954870333050617872) (lf 9002857885863061717048) (lf 2751668233)) (node (lf 1044936279962468516) (lf 9150341751067296202780) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223439) (lf 1044957720237375526) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 9002902897670079692812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662170764) (lf 100066497314860) (lf 1098993765584617552) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 1008901980485435436) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248672278) (lf 122608700489796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 7453367392674450538516) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 1117009268907638868) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12416630952) (lf 8855446057362144362542) (lf 12416630952) (lf 12416630952)) (node (lf 123709890928797) (lf 738665111048454152) (lf 123709890928797) (lf 123709890928797)) (node (lf 1157563659344281824) (lf 7305793448880598712356) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 303139) (lf 9150368766067990708240) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1004411577950584844) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 666609716033650700) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408207) (lf 882798990822244394) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 882808885621522480) (lf 1597575)) (node (lf 96218610196615) (lf 783718697226534936) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436399625) (lf 1004406080929234964) (lf 5436399625) (lf 5436399625)) (node (lf 15772246187) (lf 6789167508031340363788) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 107214597963800) (lf 7305793462074738245692) (lf 11476885643)) (node (lf 24741897609229) (lf 8855364982673246896156) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 122608834625584) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130791) (lf 8560027921910960783380) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704491029) (lf 878301994572759086) (lf 5704491029) (lf 5704491029)) (node (lf 4093943829) (lf 963883575726948396) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 120959097602128) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 6936723459416915230756) (lf 16980549821) (lf 16980549821))) (node (node (lf 121508719730829) (lf 1117024662070427760) (lf 121508719730829) (lf 121508719730829)) (node (lf 7010609527555859234970) (lf 8855419056655101018196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 891787497708060680) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522845) (lf 828753594659766310) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 1098987168514752560) (lf 10000343173)) (node (lf 31339370061863) (lf 136347495268376) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 860285396368900132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1098955282677366796) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771370446980) (lf 878297595318222876) (lf 9002956967253887303740) (lf 85771370446980)) (node (lf 131403384971431) (lf 1080956277062205480) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 909832140035276850) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130805) (lf 81369229557780) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 1008913531129298998) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 1135024762163740716) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 7305541231908302716936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 846766893926055972) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 8855139796094808195088) (lf 1319055) (lf 1319055)) (node (lf 4094009373) (lf 1004403881100640264) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 9002857859474782650376) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 8560172046994641551398) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 734172510832263184) (lf 882803388868755506) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 1080977167783411736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113813078204559) (lf 1098983323445657636) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 8117414146134136815628) (lf 1990771) (lf 1990771))) (node (node (lf 26939175837705) (lf 878301994170105896) (lf 9003056050843736145988) (lf 26939175837705)) (node (lf 3288702993) (lf 8265096200508301541416) (lf 3288702993) (lf 3288702993)) (node (lf 16443482325) (lf 1099000916973879352) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 828743700665794580) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 954876383787122766) (lf 12550643867) (lf 12550643867)) (node (lf 3825655833) (lf 7822347324439237607470) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 7748299118475156291592) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 7231952429390097743908) (lf 8658034801) (lf 8658034801))) (node (node (lf 270365) (lf 954842291477250064) (lf 270365) (lf 270365)) (node (lf 8657510449) (lf 1004393985764278284) (lf 8657510449) (lf 8657510449)) (node (lf 15638257863) (lf 1044909887320621064) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 6789203553321033809962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 756683911430455428) (lf 981891930814890000) (lf 7748515317645549535288) (lf 756683911430455428)) (node (lf 1044936279962452104) (lf 927827290380140572) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750412305) (lf 860288695306485802) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131093) (lf 9002920912068589207564) (lf 8121131093) (lf 8121131093))) (node (node (lf 5570207763) (lf 113260637044780) (lf 9003002015344788996178) (lf 5570207763)) (node (lf 4094107699) (lf 837769590141796396) (lf 4094107699) (lf 4094107699)) (node (lf 14430134423) (lf 1098986074036666436) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227619388) (lf 8560172037099036901396) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127663781805736230924) (lf 1008923977362178134) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 136351858475176) (lf 8855364996966898057270) (lf 136351858475176) (lf 136351858475176)) (node (lf 1008927827197329564) (lf 747672308155727880) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293443) (lf 8117450188125295378468) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 8043708236831480463376) (lf 1368227) (lf 1368227)) (node (lf 116561454579844) (lf 990896930777956364) (lf 116561454579844) (lf 116561454579844)) (node (lf 136905372803241) (lf 6272631652368769122316) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539279) (lf 909820588586516522) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335443) (lf 3162467) (lf 990895278289027120) (lf 1335443)) (node (lf 100617059360903) (lf 1008898681950502936) (lf 100617059360903) (lf 100617059360903)) (node (lf 7046995977) (lf 1004411578487455764) (lf 7046995977) (lf 7046995977)) (node (lf 1966314) (lf 765688907835981836) (lf 1966314) (lf 1966314))) (node (node (lf 1155085) (lf 117658683621400) (lf 8560172059089269456956) (lf 1155085)) (node (lf 33538393350157) (lf 8855446047466539712540) (lf 33538393350157) (lf 33538393350157)) (node (lf 133604958691475) (lf 122609640030256) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880247) (lf 7231871355800711905300) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848892909928580) (lf 954870335063883822) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363716799950966112276) (lf 1117005965339246636) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 104576584825608357357961242) (lf 1098993770618060882) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 8117315080136474017828) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 79167790186512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 9150666047623862812768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 9002812823478508863496) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522847) (lf 1098969576328527910) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 120952453726256) (lf 11074117765)) (node (lf 57728185999399) (lf 954858784151683096) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241738821) (lf 860290893927120932) (lf 6241738821) (lf 6241738821)) (node (lf 8855513644349823500462) (lf 6936804511016068513804) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 954870333855924252) (lf 9002902928456405270596) (lf 5301739535)) (node (lf 1071961176664260774) (lf 7822203205952626606120) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045637) (lf 1098983324385181746) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130745) (lf 1098959680723877908) (lf 16712130745) (lf 16712130745))) (node (node (lf 31337759285257) (lf 1135014320695902262) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418967) (lf 1135026961187029036) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555816989) (lf 8559919828922833928200) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 945846087204601892) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 6715371526736136437776) (lf 1269903) (lf 1269903)) (node (lf 139100906021021) (lf 1004410478170505224) (lf 139100906021021) (lf 139100906021021)) (node (lf 1089999768120737954) (lf 8117450172732132589576) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3408175) (lf 990883183661285414) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 89619861700624) (lf 990889780731052082) (lf 11208417415)) (node (lf 101716168335497) (lf 1117009263874179096) (lf 101716168335497) (lf 101716168335497)) (node (lf 999912930287337614) (lf 860288695038050342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 7453367388276404027404) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907356971112272592904) (lf 963877533915988008) (lf 1098987168514834502) (lf 82209907356971112272592904)) (node (lf 7583703057) (lf 8855419032465845207080) (lf 7583703057) (lf 7583703057)) (node (lf 16443416725) (lf 1004413780195098684) (lf 16443416725) (lf 16443416725)) (node (lf 16980599027) (lf 9002839851673342902292) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 466969) (lf 9150512897748741242926) (lf 466969) (lf 466969)) (node (lf 8389369885) (lf 6272631650169745866760) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 9002839860469435924516) (lf 1056881) (lf 1056881))) (node (node (lf 6509830169) (lf 1080943082922672144) (lf 6509830169) (lf 6509830169)) (node (lf 1441222253261226016) (lf 1004400582834143244) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16577781959) (lf 9003001974662858768392) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 828755795293700138) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92368641532038) (lf 1080971122617221136) (lf 891813886658396216) (lf 92368641532038)) (node (lf 90068884532266470469812234) (lf 1008892084880769052) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 663569) (lf 882810541734133802) (lf 663569) (lf 663569)) (node (lf 139104664576213) (lf 1098955282677628940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 117658683621420) (lf 12013707411) (lf 12013707411)) (node (lf 4094058533) (lf 981884780365135916) (lf 4094058533) (lf 4094058533)) (node (lf 135804116066455) (lf 122608834707526) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599029) (lf 9002902902068126203924) (lf 16980599029) (lf 16980599029))) (node (node (lf 103914386186381) (lf 1008926174237950042) (lf 103914386186381) (lf 103914386186381)) (node (lf 67623924949035) (lf 8855401025763917086774) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232471708) (lf 9002758780282980319240) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3375377) (lf 8560181053094384680996) (lf 3375377) (lf 3375377))) (node (node (lf 3020234789) (lf 9298086833846011674640) (lf 3020234789) (lf 3020234789)) (node (lf 56630687883271) (lf 1098983321835044876) (lf 56630687883271) (lf 56630687883271)) (node (lf 136355080093864) (lf 6936714439023520940044) (lf 136355080093864) (lf 136355080093864)) (node (lf 3359063) (lf 882803388063301680) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1138821) (lf 3391835) (lf 882806686598234160) (lf 1138821)) (node (lf 11074289796) (lf 9150666003643397701648) (lf 11074289796) (lf 11074289796)) (node (lf 1035941177349128326) (lf 1004393986301149204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056427) (lf 8117306059743079727116) (lf 2056427) (lf 2056427))) (node (node (lf 5033517067) (lf 92369915805720) (lf 8117477220718175928376) (lf 5033517067)) (node (lf 1053937981793255562) (lf 7600842270470639566876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510223377) (lf 1098983323848310826) (lf 6510223377) (lf 6510223377)) (node (lf 138554908754132) (lf 6789140490831622602772) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14161240211) (lf 123158389325868) (lf 14161240211) (lf 14161240211)) (node (lf 7852154901) (lf 927843783054671916) (lf 7852154901) (lf 7852154901)) (node (lf 16711950549) (lf 111063492853834) (lf 16711950549) (lf 16711950549)) (node (lf 139105067049149) (lf 1098959680724140052) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682645) (lf 1135026965952036954) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001394393267) (lf 9150593969139103825978) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 765686708812726280) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 1044925280483409956) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 107757508788272) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 102258474057752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 1044940126843371540) (lf 6107553867) (lf 6107553867)) (node (lf 7584210991) (lf 828739301008605196) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 131954482479128) (lf 7748542341442337062972) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 819747494782402600) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 1004403883919212594) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 7453250299084138692628) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1080971124630487086) (lf 1237015) (lf 1237015)) (node (lf 11437512781245968695334) (lf 1080980466318344236) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733373595) (lf 5460866824533992112136) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 7231889378995314442276) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 1080943082922508304) (lf 270351) (lf 270351)) (node (lf 8389107771) (lf 1004392885984198664) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 7748461248061741924360) (lf 942187) (lf 942187)) (node (lf 3227943) (lf 7305739406784581795878) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 1098999263142838320) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 837769590141796376) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241787917) (lf 1004411579561197604) (lf 6241787917) (lf 6241787917)) (node (lf 13577312605488242360368) (lf 8117396131735627300876) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13892722831) (lf 1080971123422527516) (lf 945863679390908484) (lf 13892722831)) (node (lf 26941189365777) (lf 7822239234749645635624) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832804051) (lf 1004410481391730744) (lf 14832804051) (lf 14832804051)) (node (lf 136905641238713) (lf 801722102901522452) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345582600) (lf 981886984287633466) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9076653869361651826838) (lf 1135039055815114796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 6567707497755597504520) (lf 6241869853) (lf 6241869853)) (node (lf 1827007) (lf 6936777502612443775012) (lf 1827007) (lf 1827007))) (node (node (lf 1826967) (lf 8855193839290336739344) (lf 1826967) (lf 1826967)) (node (lf 138551150198940) (lf 1044940126038065160) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 7748524298456525225992) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 846770192460939306) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 837759150552727568) (lf 7231970454783723536440) (lf 22541666230281)) (node (lf 128104447385737) (lf 756690502258327580) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223439) (lf 1004411579695415334) (lf 6510223439) (lf 6510223439)) (node (lf 16846315731) (lf 9002893890470824935436) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 1134999476013858856) (lf 1098989367538090058) (lf 720655664502898824)) (node (lf 133603213631667) (lf 954858784151683116) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 891820491177246788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315707) (lf 8560136008302017871892) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 981901280086278228) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639529) (lf 9150539919346505515054) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 7231862342004387381256) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018097) (lf 8117414159328276348964) (lf 17249018097) (lf 17249018097))) (node (node (lf 15100813469) (lf 8043564121643404345360) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 1004406080392364044) (lf 1630403) (lf 1630403)) (node (lf 8121098345) (lf 6789068428839538032652) (lf 8121098345) (lf 8121098345)) (node (lf 3424585) (lf 846770193803214890) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 990893079265738800) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1008892084880637976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047012421) (lf 860288693830090772) (lf 7047012421) (lf 7047012421)) (node (lf 16040943787) (lf 747674509326467084) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 95668450738200) (lf 9002956965054864048184) (lf 13624254603)) (node (lf 33538393350187) (lf 9150368772665060474908) (lf 33538393350187) (lf 33538393350187)) (node (lf 50033618231379) (lf 105015977410608) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 738671708118220820) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946361877) (lf 136352529055788) (lf 1946361877) (lf 1946361877)) (node (lf 3825508373) (lf 1008908577555300396) (lf 3825508373) (lf 3825508373)) (node (lf 16644751572) (lf 1044957722653294666) (lf 16644751572) (lf 16644751572)) (node (lf 17249050813) (lf 9003056024455457079316) (lf 17249050813) (lf 17249050813))) (node (node (lf 103914386137229) (lf 1117015865977405536) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816351084699) (lf 9150593980134220103758) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 828737101985349640) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 9003001990056021557284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 1098986069003108400) (lf 2483200005)) (node (lf 31338833174565) (lf 119852807585816) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 1004393987374891044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 76971183046668) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 89620667007004) (lf 990895278289190972) (lf 702640716170477700)) (node (lf 11142328842871013457934) (lf 963862685005742120) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1744981) (lf 1004410480989077554) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259417144) (lf 828743699055116308) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838921751) (lf 954870335600754742) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 1008923970718318636) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 6789032397843495747592) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 8560054952304818077732) (lf 2105583) (lf 2105583))) (node (node (lf 10551960966120767406094) (lf 6420169578360718196752) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 499757) (lf 860285394489851912) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 7305757404690416893960) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 7453331373773036159014) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 9002839868166017318962) (lf 4765048839)) (node (lf 57728186064937) (lf 1080963973643681816) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 945860936114782244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194345) (lf 7305757406889440149516) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 107213658357800) (lf 8117513256112264724548) (lf 13892706439)) (node (lf 7583703087) (lf 8265069178910537269288) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206611) (lf 105015709139000) (lf 134705007206611) (lf 134705007206611)) (node (lf 17249018041) (lf 7231952420594004721684) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 6107389979) (lf 6107389979)) (node (lf 3825655833) (lf 8855256906177794457646) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 7305577260705321746440) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 8560090981101837107236) (lf 8658067569) (lf 8658067569))) (node (node (lf 1318945) (lf 819734300642869264) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 1004384090159480844) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 909801896888844296) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 990885382684278826) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79790579942186610048679940) (lf 963859940119330832) (lf 7305793459875714990136) (lf 79790579942186610048679940)) (node (lf 1044928033423917192) (lf 783712100156801052) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7583965263) (lf 1098983323579875366) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 909804095912099852) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 107214597963820) (lf 1044956066809086032) (lf 87970662170760)) (node (lf 1089971177395601554) (lf 1080959575597105196) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248573974) (lf 1004418178778546244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 882786896194338836) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 1135023667417153620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136351858475176) (lf 9150593962542034059310) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 8117306057544056471560) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162371) (lf 7453367401470543560740) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 8855256889685120040976) (lf 319523) (lf 319523)) (node (lf 696389) (lf 1004413776973873164) (lf 696389) (lf 696389)) (node (lf 136905372803303) (lf 8117234002149041668108) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440975) (lf 8560172049193664806954) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 891816085010481200) (lf 1204363)) (node (lf 127005338443943) (lf 819747494782369816) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047012361) (lf 882810540257738772) (lf 7047012361) (lf 7047012361)) (node (lf 16980517099) (lf 6936741460621285212172) (lf 16980517099) (lf 16980517099))) (node (node (lf 13624369291) (lf 107214866432024) (lf 7453367414664683094076) (lf 13624369291)) (node (lf 33538124898317) (lf 8855392004271011168284) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092925651) (lf 122609103093808) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130775) (lf 9002749779680795328532) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 837765199141748782) (lf 117108525670547) (lf 117108525670547)) (node (lf 7852236837) (lf 981897974504865836) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278219) (lf 122610311200848) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 7231871364596804927524) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6936696433977169445004) (lf 1135039058432458864) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029098) (lf 8855446078252865290324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 74772159791112) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 846767993437683750) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 111056043720752) (lf 11074084997)) (node (lf 26940786663433) (lf 138546786959384) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436432453) (lf 1004400584444756004) (lf 5436432453) (lf 5436432453)) (node (lf 16040911055) (lf 6789203536828359393292) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771571798148) (lf 878301993364799516) (lf 9003002003250161090620) (lf 85771571798148)) (node (lf 131403384971407) (lf 1116985074618040360) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 1004413779524010034) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 945837291111579668) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 1080971125167358006) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669463) (lf 1008926169741606956) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 7453115184498247565320) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 882795691481890852) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 9150287701274697891856) (lf 1564833) (lf 1564833)) (node (lf 8389107757) (lf 860290892048072712) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 7305793433487435923464) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 9002893904764476096550) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 878287698908119056) (lf 9002893911361545863218) (lf 13355786375)) (node (lf 101716168335525) (lf 1117005965339246616) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532717199) (lf 1099000915631702052) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 8560136003903971360780) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361882121) (lf 837761900606865448) (lf 909835981749305414) (lf 44531361882121)) (node (lf 7583703085) (lf 8855392010868080934952) (lf 7583703085) (lf 7583703085)) (node (lf 14832803989) (lf 882810542942093372) (lf 14832803989) (lf 14832803989)) (node (lf 8389615707) (lf 7748461254658811691028) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 963883583041880142) (lf 14698127515) (lf 14698127515)) (node (lf 8120639543) (lf 8043708253324154880046) (lf 8120639543) (lf 8120639543)) (node (lf 8389369941) (lf 8117233999950018412552) (lf 8389369941) (lf 8389369941)) (node (lf 8658034785) (lf 7305739405685070168100) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830173) (lf 963849490866208784) (lf 6509830173) (lf 6509830173)) (node (lf 1441184869865881632) (lf 860280996711710732) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15638257831) (lf 1098953083654373384) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 6936777505910978658346) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79174032212100) (lf 1008895936393117712) (lf 8117450199120411656248) (lf 79174032212100)) (node (lf 1400875) (lf 954848888547016732) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 860290894329774122) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566549) (lf 945832893065330700) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570453523) (lf 113262784528428) (lf 9003056064037875679324) (lf 5570453523)) (node (lf 3825623077) (lf 927841584031383596) (lf 3825623077) (lf 3825623077)) (node (lf 16577650887) (lf 1099000917779185732) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658288700) (lf 9002893894868871446548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 1080981571400237142) (lf 86322065875085) (lf 86322065875085)) (node (lf 16644513960) (lf 9150512902146787754038) (lf 16644513960) (lf 16644513960)) (node (lf 9298167940976811344028) (lf 6789149491433807593480) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3326211) (lf 8560172045895129923620) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 8265069165716397735952) (lf 1400995) (lf 1400995)) (node (lf 116561454579844) (lf 1004423672578670604) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880550) (lf 738667307924226060) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162451) (lf 1044928579018293290) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1044938474622779440) (lf 1597587)) (node (lf 127005875364007) (lf 1080956277062172696) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094281) (lf 909832138022010900) (lf 7047094281) (lf 7047094281)) (node (lf 2064618) (lf 8117333081340843999244) (lf 2064618) (lf 2064618))) (node (node (lf 24740957921293) (lf 117660831105048) (lf 9002893916859104002108) (lf 24740957921293)) (node (lf 33538124849165) (lf 9298167905236374257692) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361377491) (lf 127556167467056) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 7748380189865518874644) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 963877534318641198) (lf 116558702747794) (lf 116558702747794)) (node (lf 11363716799950965997588) (lf 1135020364117164076) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 104576584825608357357895706) (lf 1099000918718709842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 8560036937906308562980) (lf 1056887) (lf 1056887))) (node (node (lf 8117414155484147122316) (lf 783705503086870544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 860264503768612872) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 6936804508817045258248) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 6789203551122010554406) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 127550328799280) (lf 13221601413)) (node (lf 57727112241161) (lf 981880382318559256) (lf 57727112241161) (lf 57727112241161)) (node (lf 5033730061) (lf 1004406082002976804) (lf 5033730061) (lf 5033730061)) (node (lf 1974385) (lf 7231952416195958210572) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 909834882237677636) (lf 5301985295)) (node (lf 1071961176664260750) (lf 8264925063722461151272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 1099000916571226162) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283625) (lf 6789203541226405904404) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330320810210796666888) (lf 927843788759089210) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 135801968320663) (lf 1080987063388209196) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869909) (lf 6051198663690790535176) (lf 6241869909) (lf 6241869909)) (node (lf 2023647) (lf 990882084149395492) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 7600815242275805528080) (lf 1564827) (lf 1564827)) (node (lf 12685099164) (lf 891817738707189768) (lf 12685099164) (lf 12685099164)) (node (lf 7852597349) (lf 8560172030501967134728) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 1044926379995037734) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 107212047745040) (lf 1098976173398556722) (lf 13355901063)) (node (lf 128105521160359) (lf 981902372551442456) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998050958) (lf 1004403883113906214) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 882782498147827724) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849072140) (lf 981877088682983464) (lf 9003056051943247773766) (lf 82209907429036952849072140)) (node (lf 91882494582086001678942224) (lf 8855446054063609479208) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134705007206597) (lf 1004418178241675324) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599019) (lf 7231970434992514236436) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 991289) (lf 7896161322331974303790) (lf 991289) (lf 991289)) (node (lf 123709890978005) (lf 738665108900970504) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056865) (lf 7231970443788607258660) (lf 1056865) (lf 1056865))) (node (node (lf 270353) (lf 1116971880478507024) (lf 270353) (lf 270353)) (node (lf 565315) (lf 860288693293219852) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9003056017858387312648) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 9002839863767970807850) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92368641532036) (lf 1116982327450206224) (lf 7748524324844804292664) (lf 92368641532036)) (node (lf 102816082649227) (lf 1080949679992438812) (lf 102816082649227) (lf 102816082649227)) (node (lf 7584096337) (lf 1004410480452206634) (lf 7584096337) (lf 7584096337)) (node (lf 139104933028053) (lf 8117513225325939146764) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 117660831105068) (lf 14161191059) (lf 14161191059)) (node (lf 4094058517) (lf 1008906378532012076) (lf 4094058517) (lf 4094058517)) (node (lf 9076798001593970114710) (lf 1004418178912763974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245789) (lf 909808493958610964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230797) (lf 1008926176385433690) (lf 121506572230797) (lf 121506572230797)) (node (lf 11585104750433446281242) (lf 8855446061760190873654) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 794719) (lf 765686706665242632) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 9002902910864219226148) (lf 3440913) (lf 3440913))) (node (node (lf 88255274378863047984037892) (lf 8855391997673941401616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 1099000914021089292) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549880488) (lf 7231862344203410636812) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424599) (lf 97861903990832) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1204357) (lf 3490139) (lf 891813885987192880) (lf 1204357)) (node (lf 1368103) (lf 9298239956233342550032) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 105013292957716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925323) (lf 8560027917512914272268) (lf 1925323) (lf 1925323))) (node (node (lf 9597722763) (lf 107213658325016) (lf 990893079265935416) (lf 9597722763)) (node (lf 1053944578863022218) (lf 7822203199355556839452) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965201) (lf 1099000916034355242) (lf 7583965201) (lf 7583965201)) (node (lf 138555110105300) (lf 6936714443421567451156) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 14161436819) (lf 131952334995500) (lf 14161436819) (lf 14161436819)) (node (lf 4094107685) (lf 954865381221548076) (lf 4094107685) (lf 4094107685)) (node (lf 136354475983060) (lf 122609103142986) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249050869) (lf 8117513229723985657876) (lf 17249050869) (lf 17249050869))) (node (node (lf 103914654638221) (lf 1080987066810892384) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399583387) (lf 9298239979323086733370) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 8560054936911655288840) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 1098968476817162276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 945863679390810160) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 113254932512792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 1098983322371915796) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 846753699786522636) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 136350381572120) (lf 8117477222917199183932) (lf 86321394720907)) (node (lf 61026184060971) (lf 837761893560320040) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929188018558074372242) (lf 860290894866645042) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306077753) (lf 8117333085738890510356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910023) (lf 1116999921649516590) (lf 1677910023) (lf 1677910023)) (node (lf 11437512781245968695318) (lf 1117009263874179116) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003407855819) (lf 6051162634893771505672) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899614) (lf 7305676355290286866468) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 221207) (lf 1116971880478343184) (lf 221207) (lf 221207)) (node (lf 4094124061) (lf 1004393985495842824) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 8560117987306438590472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 828753596270444582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 1099005860212703280) (lf 2617319431)) (node (lf 57728185999397) (lf 927841584031383576) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241689613) (lf 909832139095752740) (lf 6241689613) (lf 6241689613)) (node (lf 13577380161132323012656) (lf 8560117989505461846028) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11745222795) (lf 1116999920441557020) (lf 990899676335702084) (lf 11745222795)) (node (lf 3288719401) (lf 8264961092519480180776) (lf 3288719401) (lf 3288719401)) (node (lf 14295916741) (lf 891817741928415288) (lf 14295916741) (lf 14295916741)) (node (lf 16712114361) (lf 8560090972305744085012) (lf 16712114361) (lf 16712114361))) (node (node (lf 1269787) (lf 981891933633462330) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1135043453861691436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 6789068426640514777096) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 7231925407792333471780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 9150341744470226436112) (lf 1564815) (lf 1564815)) (node (lf 16912982172) (lf 1098983321566609416) (lf 16912982172) (lf 16912982172)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 882798990016774186) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677860873) (lf 927831143100301328) (lf 7305757431078695960632) (lf 1677860873)) (node (lf 128105521160329) (lf 7822176177757792567324) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583965263) (lf 122606687223846) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 891789697402585100) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 95668450738220) (lf 8117513259410799607882) (lf 720655664502898824)) (node (lf 133602945163411) (lf 963865983540641836) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 1004411581708681284) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 9002857866071852417044) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 1008922877850550356) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120639513) (lf 8265123225404600696878) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 7305649318299359805448) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018081) (lf 8560136017098110894116) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813457) (lf 8264925050528321617936) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 882810539720867852) (lf 1663171) (lf 1663171)) (node (lf 7584161833) (lf 6936642381429482881036) (lf 7584161833) (lf 7584161833)) (node (lf 3457353) (lf 8560136020396645777450) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1044936275599491120) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1116978477548142616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4765294601) (lf 1004403881905946644) (lf 4765294601) (lf 4765294601)) (node (lf 16846250187) (lf 8560036924712169029644) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 107214061027352) (lf 9003002001051137835064) (lf 11476787339)) (node (lf 26941055131661) (lf 8855274910680699322396) (lf 26941055131661) (lf 26941055131661)) (node (lf 102158438002440724053245970) (lf 107764957872176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 7748371182666264117268) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 138549404860460) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852204069) (lf 1135009369000722476) (lf 7852204069) (lf 7852204069)) (node (lf 16644833494) (lf 1098989372571549770) (lf 16644833494) (lf 16644833494)) (node (lf 141304224522429) (lf 747687701318516772) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572181645) (lf 1135030262339436640) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109995) (lf 9150666037728258162766) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695248) (lf 846751500763267080) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3391773) (lf 9003056033251550101540) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 108857020432432) (lf 4630814725)) (node (lf 22542605918217) (lf 123151745122328) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 860280998322323492) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 990868890009862156) (lf 16175194287) (lf 16175194287))) (node (node (lf 79174300680324) (lf 107212853051420) (lf 1044938474622943292) (lf 79174300680324)) (node (lf 11142328842871013425166) (lf 981877083783659560) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51132995625029) (lf 891817741525762098) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710125199416) (lf 846758097833033748) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159251) (lf 981891933365026870) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669491) (lf 1080981565829988396) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 6936606350433440595976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 801730896981262372) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 7600761199080276983824) (lf 1319067) (lf 1319067)) (node (lf 499741) (lf 1004400582565707784) (lf 499741) (lf 499741)) (node (lf 1892515) (lf 846751502105542664) (lf 1892515) (lf 1892515)) (node (lf 3309867) (lf 882796791798988838) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 89619861536784) (lf 846774591849726002) (lf 9597689991)) (node (lf 57727649128457) (lf 1116992771199516696) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 990896932388569124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952553) (lf 7453331359479384997900) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 783718705078321192) (lf 9002956971651933814852) (lf 13892968591)) (node (lf 62125695688721) (lf 8855364989270316662824) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319253) (lf 1044940129259290680) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712016057) (lf 7305739396888977145876) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361555) (lf 1116994973108994106) (lf 10537361555) (lf 10537361555)) (node (lf 8120639543) (lf 9150404811357684154414) (lf 8120639543) (lf 8120639543)) (node (lf 8389402717) (lf 7453151213295266594824) (lf 8389402717) (lf 8389402717)) (node (lf 8658067553) (lf 9002812838871671652388) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830105) (lf 837748699420786704) (lf 2214830105) (lf 2214830105)) (node (lf 4094107697) (lf 860277698176778252) (lf 4094107697) (lf 4094107697)) (node (lf 16040927463) (lf 9002920909869565952008) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 1044928579018031146) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454791) (lf 963877532305375248) (lf 7453367412465659838520) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 819740897712635932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465169) (lf 1099000915765919782) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 7748542315054057996300) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662154376) (lf 102265520603180) (lf 1098999263142838352) (lf 87970662154376)) (node (lf 1089973376418857106) (lf 1116988373152940076) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430134471) (lf 1004423676336767044) (lf 14430134471) (lf 14430134471)) (node (lf 68727731888189) (lf 7748515297854340235284) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 85837127663781805736280076) (lf 981902379597906006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16644513974) (lf 9150666020136072118318) (lf 16644513974) (lf 16644513974)) (node (lf 139103053717661) (lf 8560027915313891016712) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195139) (lf 882795692287361060) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 9150404794865009737744) (lf 352291) (lf 352291)) (node (lf 14228693186) (lf 105012756348940) (lf 14228693186) (lf 14228693186)) (node (lf 132506789404841) (lf 9002677717688710758412) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457359) (lf 891806190077001770) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 909830483788398640) (lf 1335435)) (node (lf 100616656707719) (lf 927833887449874456) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047094341) (lf 1004410478975811604) (lf 7047094341) (lf 7047094341)) (node (lf 16913400042) (lf 7231889365801174908940) (lf 16913400042) (lf 16913400042))) (node (node (lf 13624500363) (lf 113262784528408) (lf 882808886426894396) (lf 13624500363)) (node (lf 33538393350181) (lf 8265123215508996046876) (lf 33538393350181) (lf 33538393350181)) (node (lf 118211795902611) (lf 12818448432) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130743) (lf 747678905225494548) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 927837191689322542) (lf 117108525670533) (lf 117108525670533)) (node (lf 7852236821) (lf 1008919572671741996) (lf 7852236821) (lf 7852236821)) (node (lf 51133398212635) (lf 127558314950736) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980353213) (lf 7453232293481722200100) (lf 16980353213) (lf 16980353213))) (node (node (lf 8117288054694580748428) (lf 1135043458626453624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 9150666041026793046100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450596896) (lf 1044909887320358920) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3473695) (lf 91264834207782) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 990902974870536240) (lf 13221568645)) (node (lf 57727649128487) (lf 819750793317302296) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241787979) (lf 860288694903832612) (lf 6241787979) (lf 6241787979)) (node (lf 16040911023) (lf 6936777489418304241676) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 837759151358033948) (lf 891820483728162884) (lf 1171471)) (node (lf 131403384938639) (lf 1134999473395957800) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 990896933328093234) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130793) (lf 990873288056373268) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429905047) (lf 1116992774085738550) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 1080983764853276716) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 630578719991365640) (lf 6510321755) (lf 6510321755)) (node (lf 2056415) (lf 909817289648767012) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 756683905188560912) (lf 1826977) (lf 1826977)) (node (lf 8389107741) (lf 1004406080123928584) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 882780299124572168) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 909818389563260966) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 756694357259911184) (lf 9002902918560800620594) (lf 11208351879)) (node (lf 92919941079177) (lf 1008922871206674456) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532684431) (lf 860285396503117862) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 9002857861673805905932) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398541) (lf 927848736896958504) (lf 7748542346939895201862) (lf 44533509398541)) (node (lf 3288670225) (lf 9150539916047970631720) (lf 3288670225) (lf 3288670225)) (node (lf 16443416773) (lf 1004410481660166204) (lf 16443416773) (lf 16443416773)) (node (lf 8389615675) (lf 8117396136133673811988) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 981897981551394894) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 8265069182209072152622) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241820701) (lf 9002677715489687502856) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 828752496758816804) (lf 1056889) (lf 1056889))) (node (node (lf 2214797329) (lf 981863889644126224) (lf 2214797329) (lf 2214797329)) (node (lf 1441222253529727008) (lf 105012756086796) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911047) (lf 8117513223126915891208) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 6936804527508742930474) (lf 3375425) (lf 3375425)))) (node (node (node (lf 756683911430455428) (lf 1008913528579162128) (lf 8560172056890246201400) (lf 756683911430455428)) (node (lf 32438747504683) (lf 963856087935975452) (lf 32438747504683) (lf 32438747504683)) (node (lf 794705) (lf 846770194809847850) (lf 794705) (lf 794705)) (node (lf 139104933028083) (lf 990868890010124300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 116559171977260) (lf 10134659219) (lf 10134659219)) (node (lf 3825623061) (lf 954863182198259756) (lf 3825623061) (lf 3825623061)) (node (lf 14430036119) (lf 1004413780866187334) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025499227422780) (lf 891794095449096212) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914386186389) (lf 1117010368419266646) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 8265096208204882935862) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 8117315064743311228936) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 9002893903664964468772) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 8855364976076177129488) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1044940126306500620) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465768) (lf 6567779557548658819084) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342675) (lf 828760191729549360) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 1098981670956531760) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 1116985074618007576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1477224662940811272) (lf 1004413777510744084) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 2064624) (lf 8560054939110678544396) (lf 2064624) (lf 2064624))) (node (node (lf 1946296333) (lf 119859854393368) (lf 891816085681651772) (lf 1946296333)) (node (lf 11068316686594672508964) (lf 9150666010240467468316) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 120410953375891) (lf 134153237332016) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 9002758786880050085908) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 981880387217866798) (lf 116558232961156) (lf 116558232961156)) (node (lf 1499191) (lf 963886874261880876) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 1044956072647655516) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056879) (lf 765702099828031524) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615890572) (lf 819734300642705424) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 499771) (lf 1004379691844468744) (lf 499771) (lf 499771)) (node (lf 876645) (lf 7231952413996934955016) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 6936777503711955402790) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 134148203872304) (lf 11074183301)) (node (lf 31339370061861) (lf 1008901980485435416) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241738765) (lf 882810541331480612) (lf 6241738765) (lf 6241738765)) (node (lf 70926084153393) (lf 7305739392490930634764) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9731956875) (lf 981891931620196380) (lf 7748542345840383574084) (lf 9731956875)) (node (lf 1071961176664227982) (lf 8855220874082240544808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 860290895269298232) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018101) (lf 6936777493816350752788) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598996) (lf 927848738104918074) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7010591510958326464662) (lf 1117015860944044076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 6124985639985762959368) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 1044925280483147812) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 7822176171160722800656) (lf 1826971) (lf 1826971)) (node (lf 16912982202) (lf 1004411577682149384) (lf 16912982202) (lf 16912982202)) (node (lf 7047258181) (lf 9002893888271801679880) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 9002956955159259398182) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 783715955024183312) (lf 8560280139982768406578) (lf 13356032135)) (node (lf 128104447402121) (lf 1080987063388209176) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998018190) (lf 860290894061338662) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 7748515293456293724172) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429036952849072136) (lf 1008898686447255592) (lf 945866977925791818) (lf 82209907429036952849072136)) (node (lf 1466419) (lf 819750793317302316) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1044940129527726140) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599003) (lf 7453331363877431509012) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 1117005970372755534) (lf 14698373275) (lf 14698373275)) (node (lf 3825541145) (lf 8043735274921919152174) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 6567779555349635563528) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050873) (lf 7305757420083579682852) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830161) (lf 1134986279256424464) (lf 6509830161) (lf 6509830161)) (node (lf 614467) (lf 1004403881369075724) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 6051198665889813790732) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 7231970447087142141994) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 1116999919636250640) (lf 8560181064089500958776) (lf 1138699)) (node (lf 129205167055019) (lf 1116978477548273692) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223377) (lf 891817740988891178) (lf 6510223377) (lf 6510223377)) (node (lf 1135043461982863572) (lf 9003001976861882023948) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013723795) (lf 119857706909740) (lf 12013723795) (lf 12013723795)) (node (lf 7852236851) (lf 1080963973643681836) (lf 7852236851) (lf 7852236851)) (node (lf 15101255893) (lf 1004423676470984774) (lf 15101255893) (lf 15101255893)) (node (lf 139105067245757) (lf 9002920916466635718676) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730843) (lf 1080983768276009050) (lf 121508719730843) (lf 121508719730843)) (node (lf 11585104750433446215706) (lf 9150666024534118629430) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778331) (lf 6936741458422261956616) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 909817290051633188) (lf 3457297) (lf 3457297))) (node (node (lf 11275640994) (lf 8855401004873196158992) (lf 11275640994) (lf 11275640994)) (node (lf 127007486173319) (lf 860277698713649172) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925227) (lf 7305649320498383061004) (lf 1925227) (lf 1925227)) (node (lf 3473751) (lf 990889780730806320) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p36412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf241c9422583e60892110c1f30441089e0f98226850f07d414342e983ee0ba2176c1f705d912ae1f484aa894b0fa4252421f83e6087a203c3e5080d13f62c484fc867f0f2c19f434387960d0a178c1f705e10bae0fb82ea85df07dc177428983ea0a22202c3e5080910061f2840088070f94201442f87ce10ba218c3e7086112a61f484a88a67161c299452f8b0e14ba296c5870a5914c62c38530a21f0f9c887459b8b0a166a204c3e5081146f61f491bca35b07d48d6515f83ee457a8a6c3cb229947fe01e83f0a26b07cc89a4821808220828fec62f0ca147ee0768057044547e609f91f790221e1e4198786857b087c11285d9057947d607e81209f6b16ac34047a990661ea2400c81710011f1e41987c69d373a6c7da51f389aa01f28f8c5dd0baa1b428f7c6150b7547b60ae811c856f1d1c15b81ca8813017c2ef8408a3d7032c063801ea3d316b40098222a3cf15f43ae85929f633adc80d81631c5d3a7636f85670e313a6e74d8e9d09823ec274dc4b9096a3a6a8e6c3b30a9a47328f2c3cd018644ea8f1c1f10baa02d40018224a3c3074c1d1814902d9477e25c90cca3bb057405f81caa3b720640b687938fc61e4a8e6c1e123993dce0a686d9091a146a7b8c6e107293a3e7478f711d1212cc7b945978afa165a1f9c03707e547662ea85faa3af18ac31485baa3ab2044418c8331061474e2be81d50a9a164a879c03300e53efe78590d1096e43ca7dace9f1f7e12dc7da50b39dce42cc25b909ca3a340b475d84b72085473e3b09165237616ea8e6c57d0eba164c8b583d8a3970f9c30985ba872f0f241cb51c9806a014c03947b18faa1ec21fac04307e9471e07e84a8a38b002c0098072a38746ec8df51c18b12161428551bf80a608928dec5870b12128a8ddc5dd0bb21d1a7c4c6e1072d3a3e7c48e8f095e3a427c4c4bd096e3e228b2c76122c9129e1f484a68eef202c3bb51b9806601e28dbc345026601e281cc3e50ba61012819d0332072112481f4e6b9cd639cc2248e7aa36b42ec8618449219546ce0f985d504410abe05c82ae87330f241cc51b187921b841cc51af82a6066a8d6c613012e0a1a8d5c74b0ce21bd215fc3cd057d46a615d91a78c6e18cc2dd427b83de020413d50c1888a110c21c90c081ab469c6c680d51c49469e06b80d91a5946961e4865b0cbe0e6a042c1ef010a09ea102c1f1007608128d1c6c706e946863898680a33f1c548cec4d30d0d466e02180b4a233177c88c5199822605b28cbc5d522ed11762c280c508b9465606180eaa3270ed41ec51918ea20f5a8c7d1770ebe1d1a8c6c3e50b1616242044f9783ce3e5a365c6b90d961d1a077c08504f103a607781b301d1080e0f8803f0405462e8c5824504723c528c5cfa3045e3d4a8c4c1070955461e195911885cf007c88f82e70685461601d80b4a3070234216518182aa0544216517f8b12448400f814f039545f63eb87b9908a1ee28bdc1b5038e039a8bcc80f0f1f20fc3c751778dba1b6c2dd4f97818603b2100cf391f2e08bc6ca40b583e20802058c0b1000a02d2111c1f3044545d6046842ea23307cc88c517382961472897c58b019e44ba8b8c08d086145be37184990a5d45b6303861aa2d71f7c40ac817102945a60f083da86fb1b640a6837ca2cf0f2437491658c521d1a8b1c58707921bac3a351618cfa1c628afc669020e0bb20cfc6590b761a4c341419d833a06bc0cf515d8dc21d1a8adc193016545663fd88450f05455e38b861ea2ab090c14581fca2a706442bc5151870e072a8a7c18701c602aa8a6c6a1026e0d0a8a5c64f0c9a1d1a8a4c6670dd60bba8a3c6b10d7a1d1a8a2c12b0d16450e0a191418d5a44fe3c58817106944f60d981b1057e1cec1a2513b8c5e0afa091c1290d1a0ca435687c5108a20ba08ec6df0a5d01f60918007023901ee03e800300f544e62fa91378d6e1b243a3513187ce44c289ac5d504ba0cc402d8224a26703dc08c51318c26025c21740f98dd20e5207bc0f901ee072a897c63908b944b61e682bca257162c31c8460a22707dc889483b8b161172410c3e322551eae41c87aa8ee31dc441047a390761e8a895c4e307e50ae61e682b88f5b1e8c41d87aca2531364893c3e307e51e8641c87a087e30f8c1f8512583e20812891c8130eff209c3bf5121826204d400f511f826604bc00f511d8dbe0554297511b81720b2c06f511980be089288bc0fb05d944560378071003d2b2e1ae834b06b22b2a527c35d06960d6c527511381f6197c1765111836206e40cd5085a22241d421e9084a22310fc223906ea21f05440aa8430a21b4434887904b05fe422a887c30b05e64172886d04f20d20be4858510b836606ec0cd510786560dba0fec1eb03f944160f985ab05ca089a880d105220e440287ed0fd22160bcc1838f4aa217413c17a8f62a21338dc6fd83031cad441e8838f6905ea4142882d10506160bcc1838f4ea207440c18583071e81441e17c830f1e8943ee87d8925059621ea880d101220b441417f83151e8544167ad82fb2099440e7988315202144067a89049060641aa4fac47708f6118c4fa50ff86b60d7445450fda0963d5c17d9068a1f70b3416d8860a1f3015c02d81ca9a4b00f41fa402d80720482011c02d1a4a008c0138dde9a4b00b469e802b1a4900b60128029005a349a87bc1e107ad) (ReplayFast.packedGroup 6 0x4c2e0a5854123311e5e3cb80dca4eb077c93a80dea5ff4bfc0ac82e8a613011c10752f38c724bca983c06702854bfe8af92ff05d54c163088286a6070b3c32353018606366297fc6670a5d4bf60198074a5f71fbc409414f829e04540cb52f981f60ba2901d20124061bd210dc2bf0426086c1b852f7a3d60afa97ac3e907ce14b2979c0cf057d4bc632f91a0a5df1a3c19352eda25e46b490452eb801e0462940d2810fd91fce09587958f2a1fca974c7d50fa1146e0a5851aa5cb084415d82b90e764b92973c211057e4b960e08344a413033c90452e380c6081c2f18270a5270794949526d8ea249b41ed52e181ee047a953c3c9254d4b7e01991a9003d4b760dd80eca5b71e1c3ed83daa5b3079c918522383c2488a96bc0fb023d4b561f6810f1dd94b4e2d88682a5a300d489252cf900a203a0b7c3d902de4b363c887dea5971fec4068596a593086c171801ea58f053c0a89114a58b02a48bf52c3829e054400f52c182ae072a95fc12902854af61d092868f2f1dfc3cb47eb900a1faa95dc15323614ae60a7811503314ade2cb91f702894ad626d811ea5671bb430f4e2f9c5e38a421d8e2aa5631fa422652af84ee3f12956c6990e8d4aae21292a98c4e1132953c6e5072e4a963318746a547189c15652a1807e449294fc05500e94a7694e8447087e408a94ed029087a40da94dc6e907314a660a483a302dd4a5e1db875107b14a5639a8398a5271da42cd52918c120a0a942c62f0186194494280eca51f0fb485e528d8532386a945c1e10eba165a944c82d0fb14a1e0ee82d30142497a8e7d1cf0fb11f9e3f38812a50b097c89d52838aca141a940c7fd09d948ae3b1922aa4ff077c033927d8b2e47dc0a1527b868a293a93cc76303ce1c5c2cd527785720afc3198286a4eb448c2cb527387da109485e52718db2109428e526f87ae49b69098142a4d702f422752698dd614ca933c68f24cb04b427652639c06386c1458e2ca4c300e4056525f87b248bc06e525d818203b292dc625059a48e44158646a4b3079c92bc0c501d949560a686d906fd494e22282a0a4a3053428e524f85c60cfa926c0530445492e0d0837ea493175411152478256050a922c62d018a1944903845ea487055429852418c46113291fc06901bd48f62ef8406a47706ec07345478296151c36a851ca42b4854323464b82be1bac29846458c961c7c322523983a648ca91bd229246b1f7c40a8596a4671d6c1ec5231818a03aa917c7810fbd0a7e0f0875d07b21f643da829ea45b030c896522b8ada4842914c75d07b145e68bc816ea44f052c0b752258186482a911c75d07b248868b58594a43f2094324521da052110c717521b8062486604680b290571f84415521783ce166a90ac8290b2d484e3c587dea42307942cd520f884a0fe486a520da35201da414c8151051482e317912ca41318e489652078ba617ea902c43d1edd480e416880ea3bb08f479f51cf905a1bda8e1c7df102a479a8dbc6d50ded1e6e3d8879aa353013c02881caa32f18b422f4073801a01ca8b9c0bb01bd45963168650a2c300d405a51558aa648028a7c4b51d6144f631782baa237041c33482ee9ee7000c0078120909b07cc8e742b7879a0ada173c3cb05cd0af60f982bc90970f2c8db4849879a46a2423c1f32385164e3aa859282470d5c09148458b0e477241fc57f1ee520f636e9164907307cc8cb40ef8c0203ba419c57f22e5209e0da913c902f00c48a7480b8ebe4582403c5c122a909e60f782788fc7077488d45958afa1652107c1ed041d08360f6820c891f0f84247451d8afe1472226c58308991e563f187948fc31f8c3f047d38fc61f4a3e5c7e30f9506b640b81ac8f23205c3c847f1902e1fc23eac817100d1e0640b87808f17205c3c540018faa00023b9c80b0ee5209641388248fdf209c3f747e7904e1f9a3dbc8270f6d1fe641987f88f8720cc3e147fd90661ff23f2c8330fc920b641f883c900b20fc40247cf907e1f3a3dac83f0f69206e422881a8eeb21143ba4803908a200a3fdc8450ff51fa642287e88f9b21143e647c5908a1f123dfc82d0f7d169e41c85a68edb20e43b647f590721fd2393c84d0e4d210e4238726903f212c393481d90921c9a40dc8430e4d169e40d85a68f37207c2d34799903a169a0d6c79903591e5e3cb81ac8f2b1e6c0d647758f2a06b2000c77500011dce3b980008edf1dbc000476d8eda000228fc57f0a3d146e2bf851a89d7160427544e98b0213a2276c58109d9113e2c1844e89230f8424852018afa164a2c7c57d0b1d16462be8590a3db161c8f651e783c2479a8f1c25923c53dc61e48f7087e70f8c1f9411d8b0e04728e4c257239146fe0f991be9a4b0f8c69243f587c60fd28e5c1f523953e261e48f88a38f0fa48e351878bbe461a8b4c75d22d102163008084a3030f9c8c0518387ce460a8c4c669231145c61f39170a29307dc8a4517587ce45d28b7c58722dd44ee1e6913a81f30f2407c511d8ace4472894c04122510aee1e682ba83ff07c40ff44618b161182140c1f505010a160fa8284850707d4141452b8b0e14aa1f7c3e307dd10ce1f38432885b0f9c216442b87ce10aa88bc1f7222d116e2c5845a88b3162c22c445f8b16117a1a0c3cb06810d161e58344868f0f2c1a344a387d2128a1cdc3c907350e561e483948727)) (q (ReplayFast.packedGroup 6 0xf241e592f9182a03c420b8c2081e33054017821f0b96317c1e483cb079a0c6417482eb01e2005432985b10cbe0a245fd8c851a3612dc1ee8807193d0f761ee821f03da1e743fa85a709221804289939b1a1d305616f83c907964be49d38c03863230525c6c2c317192ef602992fc975b0c3c18c8c0c97470d4c4e642f186a62b7a10fcc0305e2087c5de8ba3277a4ad41e583cd0baa089c0078003236609645d68c3118a64e841e78c3aa7434ec49e24bad87960f348d9825f27420bd49d593a5081e2eb29e2c4db02414f0e0c680b2a56b4ef45d183cb079a1754113800f00064ad467953bd97464ef45de53bf8d8617d29dec3cb277a0c346728c26a77b0f2c1e691b304b2314c672c6c3149d2e8e5de83cb079a46cc12c8ba3061e30fa5d1c3cb079a46cc12f825927422e8c207841919f12e8e1878ba2977b0f2c1e691b304ba330c1e583cd2366097412f8bb12742103c663421f85e2300c10f93bc810b18043cd8084843f087c9df93a1177a339420a8bb8977b4efc9d0840d08362ef25e5c2270006449210fcc2b19064efc10f4bc58b52187210fc21f03f22f2c8928c9d178a071c0da803f007630945fb80e502760a3c069899a843f0f2c1e6821f000602d29e0c3c907960f349cec283273a0a029dfc25726cd2f9e1028be6a77b0bc43bc8c02a7770b2c55147ff8b52185a3f7c7ef0ffd4ede0959329276b44fc09f53b386a22de29d7c60722e932be388867e99570f2c1b54c438b621a023bcc3c927561de461f8cab275e0bec679936d19a91de69d08caf18a2103462140a581a61db43bc80a4a76306440c68c4f088e2f3a657c3c9195e4ec417d82f527664edc1df93b4a773000c007811ea76f1c4c9dad387197d4ece9d08d01081a348a9d8d3ab27424ec49d24cafa7564e841818caf2763103465c536b87964daa9d7cc3f275b0c0c65553ab87920f2c1e693a985d60ba42d5800f044d4e961e483cb27494e9e1e483cb19e64e3c65553a5995e4e3c68053a38c26025c1444cb3844e307600183f09833001c89342f1980632cc1f782f107e12f2e6288255199d267e1aa899e85e34e841e483cb079a000c0028007008200dc021803d044e16a42d585d505e22f2c60e8c1918860c046574c1d98420f241e582f1183a2e8c1808bac983b0f241e582f1274610c460e843f082a134468f4cb3a74a0fba60ecc1d188e0c046594bcb97962f641808bcea74b071c3a193a108be1cc40da83f1006e00f48bd89f509a2166a9d1c739037a131c268852ea7430f2c1e6939f8bbe017c113539d8b520034113539b8c0e45c29ccc075001a02b226fc04109be449a9cbd2cd02d94e56277939380aa101a9c8c7c90f1604fa9c6c4d1224d4df632e867e98db13746924c5f87920f2c083866905e1316e303861698af0f241e6937c96030d4c5804c2b87920f349484c03a71a0f2461583bf1806317c1e483cb18ad30ae6018c5b18560f241e5938118be315e18b82fd18da315c9c7c65f05d54e0610283c9036a06f438b9380a71b316c9508c2aa6eb005408f4c5ba6ea315c17a8c5b06064e1c636538b87964e26367836ea70f0f2c9c2c6c706dd4e0e0c7802ca703065c1de537f8e2e0f029bec08b05014dee2e98406a6f303f408f537789ae0fca9bac3c907960bac97c865f18060c64636537387920f2c174800701694dae9b5836ca6e316ac2fd536f806e0fc29b6c713077d4dae39883cb0e7e4da61b586d0a6cf0f2c1e68053043d4c0e3129302a6cb0ec48c853638dae206a9b0c7c50fad497e3ad81dd05b6497a9afc5ab080a4d6a9aec1f503e60aea9adc4a109f94d6624684250a7a439a952c66725490c961a78324a6af3b4c84583191ead4d563b49216a6a719ec8d352a9817a4aa29a8c68b269f04ac276534d82be1bac29752038e9e480a9a5c0bf0182007a917d22f07b54d2634f8346a68f14dc212846521c14d163ae934383be12142cb53418d1e04b4194533f82561a2c275533da062103c815533b848a3cfa99cd33926763d64120900ea677093c1248f30a67336346d382431ac14cde2cb93330f96206299ac08b016545e68bc9200820b0d5c082533386ae04a43468328a66320442cb532f826e13f2996c1db02854cae0ed9246a6531a2c3545327825204ac57c410582524c82080c1050202072a54cc54f0aa214dc54c5325833646bc0a88286a64700140068078a6431d5493ec1db24f94c7e001800d01654c760ec83b10ea20d6c1eb531b8792054c0e553198ac2166a98bc15307314c5637286e90b754c4e03392bea5df18e4067845ea50b0a4c6184fc59e66389c1498fc4a4ab04b49775253874209dc92a5229830603da7e6d2f922012e6e1bf8b8107b12e3613b83a10db20534914837f17031f3c3ec47b58116280a24fc49f24561ed2501c60905091ed623b84791735127e91587611406078c3da858b0c5a031432880eb01da117c41d86150bde029c03783e5080e45c488e849f222a11dc4c547b59406078c3b09285245618545c292bb170211dc59f8b6d171a0e841618277017a3f1495187170f763f343da9252a2fb45f41564b85850a023c04580ea97032e142358b80a5770eec95d531183c248a2501d22b14051ece13b83a105421ecc3db87b90fba0ab438f83d8940711dc23d8a02a61f054c7c444e389c61a0a986c65f0d05) (q (ReplayFast.packedGroup 6 0x15c43fb45c18f2a170460f4c238b12162c20d840300aa2e822e0c09b036e06fc611819527be13442e04c2398464f7e21e8c16984716142c384d10ae51e563ca8c22a7b716242c58bea8f2b1e546a2c4d925451e566a2844727b511363ca844ca7bb1e0c3fd84eca7b710fc6744ce78b12162c2e585c918c7318c2048ce6a7b300cc12d93d780a601e29eac5890b1631bc2048d029a8b342c95184d9087a33ba690c041224d345e30486189847308c21f8c1e9a1b197c678c0fb05dd31b619591128fef31b42c281b7037e161c41087f68ae31c542b84bf997f233c43298d0d086a345a5fccd171a422fe421c8d449a43161c2c591831a1a10dc690803d27194e862688508a54716142c48508a53b4754356523d80aa463291dc6c72381487e2c4858b0b4945f6269917ca37b13441f751898b560bb28bec5850b0e15c28aec5870b16025c30984328aeb1c542ba51498cbe0bba717c04307e1377623e8a529bb720c43564dcfa5121bca6d9d2a1040a065a6ccc381077d36262c485870fe935ee1a3836e9ad3010426c811e9a9f16142c4850e9a8b194c6864d43817a4a8a6a0c0bd0c4e45f269ecd3d07b520a641486489a7f068c2cb4d3da43e1f725f5cc1d08052f4e152820c8b4f169c5fc44a58b12161c2524bc78cba46f23fbc1950ae5129607e84a48feb0fa48c447b18e2e06442ba47af97d610245e9476d89aa1702329c5870b16170e303842a8b8316142c387170ae1169e2c4858b083610345cf8beb0b4b015420145a18d1604ac3ab836707b61f6c3c387fd1062050c289c4ed082a1ab2248d29d1c5d123e2a786a923aa48021fdc1f303e209aa13dc05f2479082e8ea86a883d71d848ae4021835e48ea000c03700860fbc00084d11ada11146b5400180020c640104085809a0832010c001006e010c02080f5000200dc0208021061e351a010c005008200dc042827b07f600042e1865507de12b40108007000607ac0fe879d0fea124428984311a9e145410541eb8452123c9d381ea891f16ac176832b03d707ac69f43fb87de010401b80f309a235542228d5084f70a741498d4927aa3502042c3ef006e0104303808501e6353c21f820b89a235520f5c22b1a8502161f780010c0e16c42ff8655095a00dc02180410042001c00183e10b4234f46a781eb0b86020c1fd879d01ea0c5418782ef05da35246a3837707020cac6a08d3f052609ec0fe80850f5e082c3b943fb8b5217fc1f087f50b4e1db424784e707f64f622d0c00107de0c6402180370c0e35a421f84d11ad903d607a8303060a34f207acd450632357a000c0371b32373c0218d710082355c07983ef095a001c002848b0c0e10c428980010f561fd424880f50b4a194c6cd83131b664f5c9ed8d8904f60ddc177400187de001401b8d991b9e181c2188513008635c40f580411aae03cc5e38bc9095a0084004800700060f8c1f0848b0f3a0c04189830d1b3636cc6d493db22924f5c2e08d7b1b1237742cf85a1010212443fb87b1000209ec9ef83770b760ba4331914b27ba0da42fa4d99806e0fbc21f8dda9af70c346d483131b660c046cd8bc7179217040fe8ddd04524f74326864f254a36649d0822b1af5376e2688ddaa7bf17542e98d7b009a372a9eec5f90bfa16ac2e782ef070a1b2a9edc2931b1218249ea53d9880e35329ebc60927a64d3414353d587020a1a9e9c717279d4f4636f852aa79f182430e53cd8c12186a2e0c5c103fa0c0418682290462366c6d48d7b06564e842d58224a797181c21753c98b52088a9e3c61308614f1628893b10eca1d1a9dec1550a654ec628886950a114eae1dd82eea74f0cac11253a58f461dba9d0c30d05da0cac6d4539986560bb23dfc6a1265d1e9610682dd0f7e1e929c7c01501654e265ec82f527114e2e11581fc98670f240c88c32a7134e1c5ee527f88ee49fa9c0c75707ae4db65ce86a898bf20bc3564c118326302232bcc11051203c432b4c538eea1f5a626c6c7233d30261e483bc82df074c0b746578cae2f9c60483191975195e5f383030602309a07ac0f50cad30ce38a83c08caf195c2484c11851203c46198ca706023042619c28901e230ca623c6070c3930ce18982fb18112ffe363868697c31b3c2fa4b9d8fc220da144c0f105122f8461d8c3718660bfc5ce4be181e230cc5e783c917c22e0c5ff4be787924db25f0c3c9060a4db46294b9da70e314a144cc33179e0a245ff83c905e630ec5c1c18d07790a2617b8c3281e303c45ce8bcf18be0f241e583cd05d24be417580150b62197c1448c2f17c20efc6268c3f17fe12dc1e48745079a0ef40c9911d189e13949cd8c470a2a2e0c5af827716412f866298bff062e30ea5cecbe7146e08145f08bdd26e609841318b9d08362fda95ac7a104192f861e48be127020efa5f0cbe1079e2f5a078c2df01e217142e193a69a37001c00a80ae982b00340574bad80624e62078ca3701e20d2460a8c21175a309a60ac30d01e1303638b861c87bb071c0da80ea81e3305451b80f1181a346c1ee831918420f2c9c48d2287bb07e410f8207199e2ec418c8cd1081e331c36185d307b9346e60683c90796346c18c938f19a1346e6108d1b0632348a606cc252716303268dc2671a1f0f2c642c6cf06e530861e483cb271d28de1e483cb25f1201e1aa8367146d0f7613485fa81e3) (ReplayFast.packedGroup 6 0x50f61d78a7ca877022c0575439801a01d2a1bc6750ce62d1aa1ac031015d50ce0f18194a8630ec455b542f80aa1012a16c1e301c94e260498284a56f076c95b47b385861eca10dc0cb04354b260fb92c885cf16dc173536781e24e22989c1d72625496e3ad925a908f4d9c4235425a84a0b02965c5cf259507ae1e481eaa55702f49555271829a49c22c9c57d0b2537260998dc889931a842644cc9876633229adc69926b54c660f29318a52f074c94b40ef83de03ba87bc75d21ed2f1e0858bc6a23b03148cb4c6b8b0e4472320c64118d550ae0d781bb01d550a614b828b1fc9509e20884171ed5509616482c51195508e16182c711950b0642b82c110b550860fb81f5283f0efca0ec3c72837054c1cd54198012002c8eb5417a67208fc1268d6ea82b03dc09054138066047aa08c5cf0ba21d1a9fec56527f950363468326a817022c043912ca813165497d844ea7fb124c9efc1550a5d4f6601b8074a7ab1cec39a866b23ad4e9e2d685f4a6bf0174201533b837206c40cb532f801e04c49af52cb8c0616ea951c26700f54a662eb8404a17301640e54a0188ee11ec23c8a009b93085c1a24dc38496094499d4dbd83c603040e54db59b6a36f485c84151b9136f66da8dc31b6e10446de4db59b6a42e494c8dc89b6b370c6da5299a172107485b4dc99b92432285cc419217143c620684171ef1437686e840d081643c286ed0dd082e436a86cd0d906020c6482e50d99e0a0c0c7624ec39d860c0c1808efa9d873b0c18c90569d8f436483183191d8d436618183011e1942e620d840f21b1372620e84132171370e6e48dd3081a370a6e4c41708163722930c26522c148f695282ee9a8b162c06281ca99ff076409f4cfb83e60f942ef917689931324997489d913622742dd4cf78c26025c2b3843099cf3c047c1831921dd336631885ba8e9b1d343234cc985aa48e2658c0950a4a10c2649c08b050d321e0f380ea98db074c94c4c698ade065a633cd1122ba321a631c75503b64b2c99f4c2d86320c1461a4adb8b0a16242f18c2d0f5e2b6c6318c410626335c389830d0602331465686c718cb197c3404c638f5e2b6c320802d280210545dd4c59861230f2616ccc918452e9e3fd882e95b710340164641805a104463342bd84c201e2016c02d057a38bc32047af89ae4a8a3a2c717078d129612a81fe805b1294016841b174d19062c4858b18590af695182bd27aa00b45d385e30836129426c831918450af62f186410b82308c3d784db099e0af462e4641861a503c62e45c987761c62252c5890b16318a15ec039060e0bd415e8c59031a03ec09044098806000c89342bd8b12162c204402da43e33ec90f802d19b2178c63285c92802311415e831318450af617d830718b231b462e402da43e324c320872f0bc61d043288c650b9200b42d485872802311412182bd0b82308c3d784a50aea4ff46348cff19ee145456d821904b6444c62e82f518b10af690f8c6528023114029802d0b561d140e48301061a316462e832b04b60bac1c082bc98c3063493045c9a43e172462293d50632319401685ab0bc6308c181830f18b2317419591168b935004632402da47a31940169401188900b62e48c59274e317491e8c650bc6318418783070b82308c9ea8cd9005a1eba2e4d23d18ca014c0e2873d05be172462e8343044a095c17a8c448b9348f42e4940d188917261808c650bc64f6461145c78bc6171c2e585c919ce2e9c91e940927ea308c9ef8cb118b235141818c5d099e4f52658c5e30b8e172c2e48ce7174e48f4a048c23274e3174a088cb109b64f529d3d23d274d50262e585c919ce2e9c2e38c6518c250049ef4c6186020c3462c8c6118b9500612b91609a8b178c17a82f72815339e6a2841b19cd31662c4858b18b135162e485cb0b8e50246a28c5d28224f5426b8cb1061a0fd49ef4cb18b92172c2f185c127ea308c3d793df05ea0c1c658940119b150462f1830f0622502a6a2c5e31a8a171ca0485c90b96504c9ea84d70d8e1a0c32f8cb106025042a09c5c90b960c64a08d41127bd35166a28c22a823319412a919aa81f1b1c6a7540d98ca098401a93d6a8174fd49ef53a798ca318612d8053274d102666c840918c133f60c7857298b332c42048c5898d316242c58c69081233f2a04c5890b1610025d3c5890b162efc2048ba69993136c2844c5d8b12162c664840918b91ebe2c4858b0f5d501e12d91bea80b16c430e53df8b12162c9ef540381160a12016c0fb031a136c016540181f6063401644cf8d8e133a9ffd3ff05ea0c1c65453ff99820bec65244cf8b0a162426d8506894b133c25245a78b4e2fa2611c5c117f22f3461191ff182d4ff62c3858b011a10ca9fac20527e94fee0c785850b0e4fe626a8572978f2f1c9fa818f0b0a161c2b984d5178d4fd65e385c127ea2f329fbc19100f94fd62d384df17d14fce176839aa7e30d6c9f7c13f27db484c1eb4bc78b822f1c1028bcc978f2f1c1028bf4978f2f1c21d820522522fa25e3c653040a2fb2266c4cd178d4fae0c88576a7d300540904c239846103460d45c18ca617029f3c5850b0e1ec23cac0fb023117063ca85c109aa4a8a9f2c7170aed15d60c885850b0e13842ba53e38d1a206a9f0c609050d4f7e2e585c9185b30b42048c44a38707843ae91c307b51fde2c2858709ba)))) (q (q (ReplayFast.packedGroup 6 0x547c98e444d8b0613fc2ae856b16622ce453f812b084a052c0e7844cab2f0ec4a365595956a0b1c5775593848608ac6bc55918a86153c59a558f944e28a427f855d145610ac9078a2cab1b118c513558b88ee118c58b5589a11241ec2069070ab0f289c51795858762543aac1c82d0de1560626384fca1bb0edc53d50d3a1ba434c20890baaaff0b1c2318ae29f0b118c5544f199e323e12abec10b28060652abdcab12af30b1c5755571858e55c2abbca11058e2882abac3670762521a901c74b0a9e076c247d2030e42123a7dec4930f7d3e167c2822b1f7955ce2328aa8a3f749348fd557195c611945754f19848608dc78c47f9849e08d41208f1c89871f6c3fc84c2a92b36d4a4a826caa9719c4aa5556f80a601d24f3c2c313cd2676161899caadb07642a785952ad720643f0931caad3159c921556785962b8aa9bc0672a6d55961658af0aac70b2c510556185962baaaafc9d108ca2762aaed3b50d51556e1c08282aab31d542cb4591a3f216429ddd3bb2ab20b4416389caaab34eec4db82c313714eee16b82d32775555e7fa841b1fd5555609b8346aaa73d34745841501e95546a419276aa9f04340888a94a8bb0434a2e554d80c609b2a5bc1db0b2e203c3c7810d29024adc0d380d302d53e3e108826a9d27093c1208e929e9b3b1c749ce931e9a3e3a86cd0d91f0e3a341828f4a81eb03d4a5b554b8de61c843545549aa9237e41458e12aa930a641478f20aa8f0a3c6fe4d379a6e39e420d8e5c9e9b0c1418c8f4caa8b19c45a0554388163dd2a83c4832a0d55061d6949ca5034a04227553f85a62692a9ec40d1e1954ee8788f84aa7311dc08255378256549ca9ad159028554ce5a28a7d2643154c1db946c8d4f1a9c990553186aa515aa32d4ad28c954be1b7826aa7bb0fe434793dd028154b6915861eaa5743c41458fef9fde10347f55529a1ba432a878d0f11edd549e095951c9ba7374c12782431ad55496094940c9ba73e141208dd2aa470eb4a3a52218aa24882a90c75d2443488487b551fa42633faa8ec3f90d1613b299bc1db266d3b0e3ac85969d273b1c7494e8b9d863a2aa8dc55f0a615466136821106de09caa8bc39f15e553ce1d78a6ea9c70ebca3a5477a95a5194a794aeda9c652f4a3b82c715d93dae20d84151ed554566b58f6f08363e12a89c10d02e1544651082cd1461541e2f2950694830b541618a40a91b52340e5550f88d651d2a86c0f70271542e1c681caaa131a341ab86acaa0f1d643218596aa0b1d7493e53ed83b204341d793ed0289540e08181caa9ff0314a7f51438d1a04a48a1513fa27e050aa80c759090649f2a7fc089011a3514a59845aa9fb0a947ed54fb8eba3d22a7cc367144153de1668aeaa9eb050c89f86a8a9e7276ca78c2cb15d953be09b8344a9db34a470c84151c3d4fde26a93f6a56b4ad43ce54eb801e01d2042c5cd010953a6243846d13a1539e8388da3081e41eaa72cfeb1fde103c6c254b1820652c2a71d4bd28ee2aca07ac1f901ea355c1808d9a82e305c40d0817283471abc41a878b028b05140d18140a9c3069c0b654df86fa2abaa6ec50500f9514ea55945315660b5c4ed54dba976017c31c9298a9b3139c2874f7da32a3df2a6bc5110a1e131427e54d582ae4452a69c193078d531601894c5006250ec15c4b7f849a08cc78e49ef8eae3d224cfc9ef06c2267a4f7c9ef069a269a531ca6306c20d3c5264a6396fe0d3453154d1938a26f4a67c471138552b616a94aca99b016c112546fa8de369c11b8d74a8df093c11a8fa895930d2c564526f849608cc6ac4f7da8de03aa7a4c1d924dd3a2e7be8e8b060a3d22a4cc0892931532e04680aea993014427e54ab85aa52aaa63c0312925531606380aea98709848b054bd85aa52f2a60c4151bfd52fe0af839aa97b0b441618abea977017c11154b99ab208dc6b751418d1a45049895483818e520aa5bc0f51ae14d863ab81d926c152d60ec8dda9ef335ac7bc8f6e96f704ac0948b7a841719c41058596a91b06eca4682b8a967017427b8406a9630e0c17754af85862daaa54c1db295152b616982c313d152a634681290eaa52a2a55c2d305a22712a54c5971022529e3c387c71062503409f83050d510c760888673063952963a586710d51528e3aa94a183b6165aa4fc39b077952762329486a9373e1c17c8f4aa93305ec0555497825249f23d6c7ad0419525602f8404a92702240bd80b2a8730014a1c4f79881e3de29b0d33326c20f5aa48c3551445523e1668aeea913522455447e78fce165aa46c387012649daa45c387050d52261fc8aaca53b1d5494e4ddb87ae376c3ed548783b251aaa42c1e12539520e04582b8a90347e42cb547f8d1e51f61fc84eca8f70b6c4cd54798b2e04448fc5477859a0b64551547583c251aaa39c56f016151c60e080e4a8df031431d546da3ce45ac87b546b8eba48d487b546985b62772a33cb290ce22c9aa32c2cd05b6272aa31c1930161518616d89dea53b4a742cb545f84220d12a2ec11114e9516e6a280c30c7551663638510a8af1a34356545580aa40e2a29c2db05b226daa28c3a515c1513e06182b88c87204c4128642a89b0d741ad8a62a8970ec45a2544986b628c25b7c2d505862dbaa23c2b30c752c3e1d8839f161d51161ad8a32a8872adc1d28aa6a883030ca1fc1e301d9) (q (ReplayFast.packedGroup 6 0x21340fb955511f5581e1f483e50f7e23f2ac8cadf15ea2becaa2c465255553ce8c280b5006a03a2595c75503b64e24a5b88430e6a1cb41ae8b2b2a8a5644b14839d29e604a4b03867b0e3214d490088110f0e1f1cb13c13f05fa5032b03d6072c4d58a6b0a9486ac4f23b48eb812909d622b2ac8c8430eaa551431681db0e6a1cb4a2e9591073a53cc094868d027e55743c3866d10221c6429a9200aa8b29f4b138afe96570d749c488432b9a55142888b2b2c4b567c1ce86290e6a588c99f9607875e22ba595c62b0c5a18a439a872d28da14d459583bd0e3219ecad84b2ba1ee1f6c3fe946d0c5618b43148b2b2b635274af0533f8e861cd43a0873b23ae21340fa81f72c0d2cae39a873b0cf60b94335848b0932125499f8b2b0a7629daacfc3af073e29c2ac8d45d03b643dc3ed87df0f0e1e4409f8145034e018c074809b02d65274539554594fa54ce1d794f18aa251b29c4c8432b9a53c459e862927122d0498e87d9105a1f6c41883b12a8a0d9c3ab87350a224b8c9948721165a46ac9fe9590a7131cd43ab836703b22d0453d83b707ae1f7c3c887db0f860f1caa2810d06360b7ca999389161954ce2ad91e0a9e30d74a5b95332b62144442195cd06de567c31694f115822c0cac591d4a9e3210cacf87352c520efc587946d0a6a14e4a78962503e207dc2dc8681220158a6421959f0c52078cae6873502a658a4a3685350a722e1498b942129e2589639a962523ad58a61ce8b8507315896a3696250a6a4f7ab13c12909d55896ac8946cab63210cae6959f0c5a5894ad88af0ac4b210ca5b95332b3e18b4ae69625161e5882b12c62903c61cd40a9960b073a5084a3685350a722e14a78839b05ca475aae0c343068204cc111559f968a0ec4acf5533908654cc31695c115022c741d7950eab8318b499083b12b82521ab11c2e527130e549c48396ac43562ca43561f80fa517476d561d82b60a12b0dc55108ca165440687e925564aa451684232bd3158caf45619838203b2b0bd4bb0f7d5856316958a91db23b447591d6ac27070407556118e6a1cec1729607ac0e0d1aa78c3e907ce14ac480490f921e24442dd54b7908657349dd95612b92558cb0894b713b618b41b39615139a557c8ea52e386ce4c74338936ca3ab076caac91d525c552deae695c92ac6558442194f10c5a559c23994b716020b2cb0954b786ba5734a5b9563aac6266ab08d5cd2ac2210cb0889db06de5856316961913565854b0b56198c5a0ebcb0bd5bd290d58561ce839f2c16273a8edc3af23b55846b08836eac27076caac88110f0e4c4c56f5611869252deae69561108653c4316956708e652dcb069611073a521ab08d5cd108653c4316956708e6582c16594752c1f0e7c570560b8c521cd40a99317072e07d414282e52c1552deae6884329e218b43aa83af296d58361658a6ca5c71d54971560b8032475aa5bd5bd296d123e3a581d5091d58261f68eec874f05241d39198a3ef47dc900560783720e6ab02c0390231580e3018618abdf04a434695eeac030b3457154e183e607dc1a048438c7a47e2247c3b9091d154ea70813e891f154c338848e900b201442155ff880a1efaafec5cf0be957ee1668a6cabf30b3457251f98c06186a8edc1db021a47e42a691d3034e476a66cc63519b154de0eb9536abef29f41db8b44abeb1d2c33786a8abdb04dcaf687beabe7002c00c80b2abe318bc3198618a7bf12649ef412d825a51f262fcc5f2a4d13ae0ec84eaabdf0444339955cabdb19a41a354e38696538aa2bd45d28ae19e435755eb86b653cca3a53ef84220da4a7744eb821a0ebc9f743278d1e04a439a873b0f061e1c3e287fb0fb60c9c275931d05be122c5a086770cd557a624c852aabcf55a459c4b0186ce2c02a2bd4e314ed4cde0fb83e90cd216ea413c211104d4b8e99b810525c6515aaf2c889111616eaaf1c90b121a16eaaf0c8f311ea16eaaefc903120a16eaaeec8f711f216eaaedc17d01653a4e74980f4abb300c403c46af8d1e04b439a873b0ffa1f1c35751f983b6043c8fc91d2a8f30d6ca3c4c638256318c99484b92901575e7bd840f1ee9317e34587fb18bd068e08881a2abab07d40f9944e834719cc0d155d3a8ba28a40898a088d5f13ac92a848b05be19aa355c6af0e3a1aaaae8c7150d0d217642e885b0b75573e34586acab9b18bc319861aa82f505c1259338ab970b1c57255c993ba0b2c5775561aac22762ae3c0a318d9571633786f4aae31634ab855bd8b1a56f2910c1e1075e4882ae1c67328cd57062358a72ab7f1c848d555bd88fe557aaddd31b2b73023c14255b7858e51b455855b588c649caa95d52b2a760a2c7fa55b1963a118cad88510958356d416182d1158156d657882c7156d56ce5a0846b16391fae93887eb255556c639a86210e762d1c5a08b1d0eaa076c2cb8811101a1ff43f49527255649ac9548b3316760fdc21184930a6606e427e55af83b604a42c855ad817a4a060969280ab570b0c2328a38ab53000c00681e301652af616182d1157950262329408ab4f081c13555a596b6568e1ad949c947f0b0c51f46f98aaa19d437c554b8fb61f64418882d2a95521e1b39486aa27028ca8955a185a20b0c509528187f21a3c94044c5898a14caacfc671240556762878fbd9f7a1442acdc751292a018c1d88f48ab33) (ReplayFast.packedGroup 6 0x3c641a991aa9e3357348fc862d2ae24e24ad182c703b62a943ae812928f1374eae093370a12585ca77444d89d247e431695cd271255c40ff834903b647e4315862902265734367844d1e3249346e9444d8b1a11341d3946b03c62b041cf8b8525762a9aad1caa300d60444acbc75d256d5656389868491fb23f447d91d68fcb23a447391d689d357349dd441f88c604f61fc812b24d61fb43c387e50ffa04f420f84b709d14bee23583f925f6165aac8c6030c754bee97d926aab1f0044202557393aa0b2c5735571aae255caab2c0e92abb47fc6da5529955a0b1c57354b7817a11ac94054a9a1b203d42098e8aa7c7274409689d4a72f074c1d783d6a51f1c4430e50d3a1a654a2908c0e91a4a36d28d5cadf058e2a928ccc1f303e209a2486c90d0b76508c473490d91d20b1c466449d893a19aa421cadf0596273224fc2c714d911365328aa30a9a0ebcadb43a78a96565a089c8432b9a127c2268a310c5218b43158113095a558c9aa84ff08025634ac74113889a210c518862d144e18a424f95cd1452558c9aa811314121584516842b07de1094ac6928e8227079c3148b8526aa14d45198a290e6a074c3ab835d022619cc1d783d70fb61f7c3e1879106360e9c8cc82df144a051c1cd444d893e210cae68621121a2bbc5a1862d163602f48d595c926aa118c22651abab9a24344218b430c5a2c6c314849f164e57249aa91ab14fe158459c842b07de56d28d5cb270a6a07641ad83af1dfa241438d8b470abe2ce498584250f1a200c419490d893e24348d5872d0ad648428d5c35d093e24348fc91ab0c524d542b6861ca357573424f890d2456476c58591d2961b16ac2d8863a961707643ab93650aaa0ec497187d90e4220b48d5490d893e24341ae8b0d0c522c2c9aa85690c393bf608683af0aa52c2eae68b0b0eae13fc27593ed0256019c4ea4b0d908629f43ab8b0c8a2704ac34581d90eae0edc8c88f490fb61ff44188512961b13ac095859295f7160c93886d91009154e0e7855307ad217631586292b9a217457d82cb11cd2c2eb0689aa95f718ac31495cd10ba475c16588e8921b2c3424f8b0b0c5a18a4ae6807d28ba2434b068a7313564d542af8a79085610942318efc921b517403e835d161a127c585862d0c524e5c1b7890d26aa14d42af842b1da252a45888425164124369cb836f039e517403e835d2b9a476c3ab93e30ce60ebc486961f0a3e3b2c29a85410cba0ef49a68afaa7c71a0c339961ea72f0d74586849f161657349f181cf28ba4d5429a855f272e52a63ab890ca72f2c843ab962502964e5c1eb53e3839e517458595cd23b61d5cb1283d70fb61f7c3c38791027e069c2ab816c961b2c2c31586292b9a1cd45865389ab962aaa8edcae50596274a8e9d56513bd2c361ae83c700fa517434395c31dce3b6c587836f2c460ec44874b0b908629f41b38b250eae155c486c1d9075e13ac1eb81a70fbe1e448cc4905821e07641db85592322154e3ed87df0f0e1e442a9459389fe2cba28fc1290d1a557224fc8432b9a1cd43968621093e28c45108889111628cc517862d23ae078451385930a3e2824482856f0cf61c641ce846506ba51d2482c7550afa28d42358597101a1fa493583f707f228ac24a93fd0f7e28b451186d527c5147e3168a2703c21d54444888b23ae1cd428f961b1469164e3168a27145e07845198a210e6a28a4482890d146a15242328593101a1fa495492ab084655a4516490d83c2152c2c988190fc20d749b24905945228bc3aa8a0923a620643f0835d075e43da28fc35d2641127e42195cd0e6a1cb428f8b431216243459f959523ae241453f8b0b161a127c2b7867b0e320e741ad9474961b18b458d8b470762568a585c90514fe18b458d8b3f0eba076c5778735164e2c2c24f8597101a1fa495492ab0846579a585c75d03b62d1c582c54b2ad64802482caef0c5a2c6c59f875d03b6242c48691d70e6a24145a38b050aa21194900880d0fd24aa495584232bd22ce2582cb3f164e1d741ad91da920b2cfc426c35b2641147ea5b88432b9a1cd43969389109a2cf45758903120a18b43ab836703b2475c58b8b0514f614442b7867b0e320e741dd83d7161a1f7c3eb87d50f9a122c59a849918d5122e212814d0db20df4245851e960b240c48291d706ce1d5c582448b89160b7c9ea4b058c5a2c5c0ec83af021a0f5c3ef87910fe22c14585814702962cd4595c56322dd2c2e0b6816b088a10fc9544b0583b20ebc1eb87df0f22043459184eb27da4c2c0d3812b00c62cd48cc816b165a127429a809b00420472426cb2b271252dcae6835d23f2213458596292c2a2c1433d94a911d92c2e316875503b65734585961528ea5564408880d10621fa4582866d0cba1aa4635868d2b212c161ce862d0c52078c3968e9d160a56c65c292ba961718ac314875503b65774af788ec909b4e24595835d23f218ac31686292b9a2134585867b2b620e741cf960b11de23c48f74b0b8ade18b439a872d0e320e74b10484da7122cac1ae91f90c5a57344268b0b0cba31acb10839d2c16562c582c1db160a5562585d389165647e4316875503b6573439a872d2c0e0e74b058e9d0e3214d49008b05901a1fa4b07839f161655145825607ac5247e2426c62b0c521d540ed87430e6a1d0439d95dd0ce604449db960723ae))) (q (ReplayFast.packedGroup 6 0x5c48fc431d86ce53c20d3c56b26a905c6316816b2b9a044c43081a716b60c745b6935513ca26b429a855f16ca2a345b4810f0766028c21281710f1a200c419871b06b61bba18ec3ad0c5a56920d3c8610c5a05acae681130e6a1cb440e875703b20d9c4f083ad07ae069c3ef87d713ca1f543e6892116ae248c54591d70ade107c33d8b670e32122c1dd8b50834f0d9c0ec875707ae1f6c3eb87c30f9a27ac4d68b6110621f0c3c3811302220504339831d027e2d2c354828b034e1c841bf8b510776582a4f5c6290c5a044c5428a8b150e079c9aa8b850abe10ac544842502220c7403e828b1d49278640e811313c20eb41b3862d0e6a51b4a4e8537122e2a1448c8b55083e475a4f0c1130c5a0eb41b3946d293a15245a949ad8ada4d5240ec113039e1d5c1b383b307ae1f7c3c889ad13c227944908923103a475a4f2c56926a920761d986290c5a1cd4a8985350a8a2d9c24c91ed103927863ab8367039e0ecc1eb87df0f2227849aa85350abe154c0878b5f0146489a4f0c3670eae1bbc5b049ad86ce044c1d994f0933b06c4b09490f8a9e51b2289c3670a2524361b3890482d75734089816b11fb0b4c4ce416bab9a05ac08994ad10c318a430e416b82260b4c47681132b9a2174a56862d13c205ac4f383672a8105ae1b381d90eae217c43091d7075a0f5c3ef879102d648ac4d6416b821a028ca89816b0a6a15142ab814713ca45bc4f148ed8586044a42ec2c305a627aa421c125068d2076217852a8fcb183414147858c7a5192377c3b3021e155c2a946af801a032c93b449f80c6127a274c68b02564ed4356449f825627ba226c67b0a21107e2b293de874f0d5c0ed875502820eb43ed90f6864f0d5c8ea414182521a34a53413d8a6a1392089c11323f204f42f9862b0c5a18a4396873b074e0504282841f145e577c0ec86790a021b442008b2d06b60da40958afd064e050c0319564883f044c8fc813d074e17cc315862d0c52573439686210e76107c36885010cf219f447e95e52bc21f9448781db0e9e4bea20fc11323f204f41d395cd0c5a18841b48501083e28845138a23296e28aa20fc6212b9a47e4316813d02260e9c1a48369083e140433c875d03c2141439a9327089a127cb0a946b0b2e52041ce881128ae15bc405449f8eba07842be8621093e1a3c357881d0fb6204487b91e70b2e1bbcad9449f96265614599444d95ea2b7c97d8af8883f18ac31686290c4257843f288ed296e140447e4141874e573408991f9027a17cc316872d0e76558c0a086790a021b44ab9850506920da4ab081d90eba210cade86af26610e9eae6811323f204f42f986290e5a1cec1d3844d083e1b4424f86770c39127e31586292bbe4a3c9aa441f8c5a18841b4841f1442289c5178a23017a140c515958d2501107e31685f306920da424f84e90c56100442e93270c4224349aa81d92422018c1f982610286566c3c187850ff61e3c20f8b052456157c03e8b1114e6289458a4b11a8fe29dc23192d4960b2ccca3f8b1c883f2bd456f841f15f128961d7930a921b4c9c57e8b2d03b20444193813e90bb4c9c5888b1f15ee07643479211025a018ca9a44e98c5a1cec997850315d62c8c57e81d9022204a409f87830fd2562c591862d162e188493583f724220fcca099608893f0da41a485f30c5618b431495dd2bca5064aef95e111da449c892811102525254281806327ba23f2226c3a72b9a044c8fc813d0be618b4396873b2ac6476c0a095610222140cab9844d02561b4433b91d306b65662226d57306920da499381d9108604fc34787830ff651f4ab393e2874f573408991f9027a17cc315862d0c521cb439d858d089a0e9c36885090b22127caf28a230cee28d41a59586893f18a4316862b074e16342f985090b22127c1ad84e88b231cec6e4914d026e4a6499b84fc893f163439d872d0a121b4451495dd0cbe45341ad849e874f0d241b4862d0c52127c2c88a271446543c23594e3074e0e7c5048a35144a078cad8459186920da43168629093e13a62c6862d2b161d740ed862928d6165c408878709d2044467f44e9873a1cd43a081250252545caf581e32b764c5a24fca2916222bdc0ed846b0eba51aca718129073a0e7c1d88a7529022c1c59481e32576054cabe444dab9a044c8fc813d0be61cb439d956323b6076c0a0844d0da219dc8e9874f1609113609e81132b9a0da4226812910851136088834903b647e431695bd0a9216420a0c85d23f104f608995cd089a04f4282957a827b5734abb844d09d247e4315862d0c52044cae6873b027a55ec0f3850323f62e14a948401093e24341b1806b028124365518aa529120d4c7d282a51fb1127e0f38345038204cc64395d901d904f622684e923f218ac31681132b9a0d249c4957b0a061b3c36395290802559403183f321a604f424f8141858e04ac571814115bd127e0958aa9154a05060ec868f02864564096413da3f213a408995cd089a55ec367862b0c5a140c200956500c654a409581e70c522e148fd93550a6a24341a486212c2204f4088867502822b043c2922b0f1e127c16391e115c104f65518aa903b23e1409e444dab9a1134abb91f90c5a044cae6862103b655c428095291ba601ac1b1812b2a09374e5518aa90eba4bea226d5cd2aee16348fc862b0c52573439d844d1ba6) (q (ReplayFast.packedGroup 6 0x1c0078078a0434084a9555bb817a028c3d955b7888210dc81155b595ee0824572448d92ea26042468968ab67182c21555b18012004403c4b9380aa4a6254aca95172a14ec5c955ab88f22b729c6c03727195696205841721412e2e23c847708c62e2aac9c5d708a250ba8e8c05323b939b621d8e6ca29f0a4c7f24e019c0610d47005027a04e453c8e854b9888a111c8124fc19f823aec25d8eb09f8312fc25e902c9af30b1c16c8b629adb0d5456247f3817a160c955814b0fe509266b68d79049208bc7e04d978bb208823cdc6010f3603ba3fcc7f91b2d190e3ac86430b29511e2ec9446a3db3634807823d1f25154e0878552a11b28441b38ab4820b2a945588a11020a2ad2073c0c301cd3c7641592329e37403c802841b1b193b5603581429a7751d45584d339a66103469d4b978bd2179c5cb45a183b21682415c82b0c8d37667ae843d1ec135de8f693ca9adb35dc6b682311bb135e67c5823d1e351fe63fc959329712aee55d82cd15a935ce26887189ab33b3476d84b51da909161228d7284a309446bc8d6f1ab208ec6b04d799e3a091c1168d789e3b42346d34251ab4a094411c82451e395696ad28f11047a3d62ad2c249045e3ea28eec5d9044542361188d74a05f40bc26084b7211940be83c84b920e5365e8ee8d97205e35728eed5a523ba3c3aad2c249045e3e62ad1cd97048e3572813d1d109721304813538f800e4e3a817c249046235ca810c4771579364e6c99025204236426c9d02f2042102c6c9502fa05e3652810c41308324082ad0cf931b1a08bc798559b8b9e17e2468c8d105b20b1c49248d191c60b3446855999f9e40741488f3eab0f1efc287502ba05656166ca903d2b03106c812502ba056105c20e8d90a057365c20c902aaafb2a2441980ed1a8a278299ed33d1b2e364c2068d90a67b4cf420a841b204155ee23b8479130d55de318917116a9555e8388da308364222a6ac5690b353616a6a8d811b0e105c6c254d5aaae1074a6a5573aae636c46d584171b5d55ceab9841d0836425aab9d09b083242ba523c355148d55c6159881c9bb707dc6ed550381e64e9296ec66925b940be207902ea9234014803840f1b1940c6a4895032056102c8185491a04a40bc206903c90531d644144a9388f2118c5494b019602524451955678a2256042875559ab12105c208906c9e331d6478c554183b20d9ca94c68b16a14856004801701653c6623e92149143076445049399e3224e2783cf07096a3bc2a8bc75b07b5544e27e850e9e330d9c78c46478eb6191a8a7d14f1d69540e208841720412df65be835314bd48d691a9168a9e3103c73454d588323fb2a5bcfdf296b35fc20c8fe4926f24dc45354a786ce0d54448549583c248de3ae9236a14f3dc4b0e8f88a13342642208437212942668538435213128360f081d903a62832a46c511092e143aa42c34928e91e962e687a4927324e44544499893215eaa3fc43d21054db6a3f936484171d541054b9da6da4e5a355c671263a2e74355547f973a5292a3cce4301a6368aa38c067028944fe095913f2651480e1d89202a2ab1d2c8aa546b8ad21c62921c561248505ce0868172a8cb09cc198826ca8af19c486954298ce21d2c0ee835d26ca2e749945419ab7e52929f1c3131e094f7e16d82cb16c5278e4fe82cd13c54f760ef9558a76b3b2c82483011ea14e2624d84a10a154cde32f933189a61a0a6edcddb003d4c9e018956ea61703ecb0252dd820e12a26d4cda9081e41e2227c46b0eaa113a86dc35b06ba269a6ead0cb21b6103c6ea52778d1a49da96ac9e109f94b361db928f8d1a0d545a85281806201d293bc7572909489e2b59292a4431934afe5211835e166a8eac2cd10f146ae0cd84d5032945660d3850c950b11dc5425151a1163b4c18b90689fb311dc2318a509e330d544494e8b881a3a2a49cc353127124de1a989369d4b041c3df47a5809a1e926edc7430e8203fca814dd382b653526bdc75b07ad1f9e1a1825b068d10863f384209a7f096c6bd4b8583ee040c88a4b6d8a1e04dc1b74b698eae0f5a5b3d05d05f63e1a5afcf63209e0c0c8584b5b88ee51d25abc65f05d92d56062845a96a31d5c6ed4b338eae52d258ec5d708012c560d8947080c30304099806096230bf48264b05a0d63b2c18290489523118c4af4a8d88c6225a545c39f075e0ec45484a8983625862275c12b09d52a1e08c84e482e70ebc9cb92cd02e52a16231895a947f1cd439d85b70cd6126c00f448b8e861cd43a0872d09151fb6305842e889f1a2c1fc844f0fda1fa43fe880d1a7e51f251ec089010e072a51cc7430e820acc15a948c8fcb1d0c3a087e52b724542505c9c308d626f24f5c10307060ba24f0c059080923b604495da903b183414245918126072a245d1bb044d05c60ba80b282d7044cae68171148205c4ae681132b42044c0b895cd0b2228fc4f0816b10c227ac0f1862d2b5618a439a848b170a1444287881d11da4ff451c842b268e28f24f5c1130c5a56ac3aa82c314160d7491045918e6a1d0c3a0873b2b9a05ac316914b091621844f2862b07de14342c8949493c30b0c5214833835e4b722c8c6290c5618b439d806f285e20cc1358591044d20ce1b7825b0f7e04dc99b834682e3044c1618170903b1c5c377d4291ec60a34795448ba24a081403880e882e3) (ReplayFast.packedGroup 6 0x3dfa7b6c43908863db2b52c73b23a20d12b51c60708615a8684d90970822424ab4fc5f10b754d9e9b38bceaa1b54340e54d05888610f46824e27a026389c2219018abbb16d430e547f86de50ce52793c3a0de38f472184351c8141be9e19071087241ba9e1c44328fd4eb62d785f483f307e4744905506023bd29d2c5b50c2d33ce2d9861699ab16a42fa431b86ba0ec4338831a991f1a5c1a1420da74a083263dc3cb079a0b8456f4c3f95fe0d4c5184bb9991e0f241e68bb9185631ec9e1828d2c1d300ea1980f097cf005400281189773323c66a8c2b18f62ee414595ad187d2ee6647821f18062ee411a804719aa30ac9e18c7b17ce33ccad68c3f004e4eb42ce8656ab5b0f240da81bd25420efc1de82052729300e9688cd5187e2f9c6798c03275b0f241e592f92759552e3a181c710754f0e10f82a518f54ad636185fa934707640ee89a2a3071f7c40a93449ca7189cad64d15abba378c0b38e269a1711f458b4cef8b12162c0ae4bf597ea342c8ff8cee9a17162c5fa85871a2a460c6854d15886a34525facbf50ca6342c21c8d148f5b00e49e145a38e221c4c729459f8ea20d74aa591908b3b02040fec1fd0b3e167413cc7ad04f107f60fe92b50f3a168c3d58278a56b4ad40fe4a1d943a043453453eda6b646be067965ea2d74fb48b596308a834c3c0a991af033200e496b451b8a82146ab4ec11103b604fa33cc6790b755a6e1e686370e8d59b68eb8650a2f307548bc415d8ba610020acc15d02b14a26018966c8deb1bd49448b68ad331164229883aad2f027c0b7568bad16117a52ec57f0b020d9c52e569582be1bac1cb417386b605cab49c5d3272559c61f39670ad235a0c3a3883b0d32109c2dd415982b2007a229c1bb08a614ca8a0c3572281473e8e783d6ad1f4dbc074568d88b2116c39d968b838213f2b44c1bb0a655a1e2e984fca4d3057c93456858ec6157c908951aad071b8c37385baad0318b441d567f818a117ab3dc6072cf559f6afe85f50ba6117ab3dc095086159e6004801b02354fa600293e8acef174434c85baaceb0154940529f806e4a7ab39c6050c0e14aab38c6070b7559be2d4861a857b00d415e530b831a4c2a8f9c18f23e559b6046801eacd728f40719280810f021c046883aacd300d403c538b81fa007a2e2c5c527151e6e0f7879aaa430784a9056678cee3362b32c3cb0d2e1d1a194c6890e760ca410382beacc718bcaf449b9a44a26e47cb940b2b9a4f3a9e3c097278d597e02f965eacc317b42dd55d78d2a1b4287cc7690c5a166c0d9845e9ed7002400b80ae9d8343e41134e899d120c641818ec09b033fa47f684151b01359e6b38f6b2bad597e2ef84049acf35bc6b2840d1acd3d1e1c493049d133a241828f46acbb18bc89d964fac9e0aeab2dc5a90bf5596695282eaacaf003406382252275198633286610e8d595634c87470cca13f2b29d3cb22625946063912cac9f031c143564da072174c4f0805f2275592e13181feac93175411256478cb619643a356458d021414342564384ba4762b20c6c52ba11bc6370839a8a7f1b5429f86f0a47f0b5c0ee846f247d58fe08a811723d558f60ee82d307420f62b1dc62704120abab1cc71d065148d63ad81e1090648d2b1bc6930d2216eab1ac3db03561f6c3c39306ac6714d42cd516986c645a2917c76523de1a4433b86d089db0fdc27640df83ba48bc06f563185b6545ab17c62d24271da4328516980ca0b5c996921322d14c1e0eb9306a7db1d649f6543381360652324c7250c914fb60ef84890b2d3e660f180c51f3203aa9efc1e328664e5638b81969f333e64062911d0c5a20ec3b086512736174c9ca8c6a9f330314a1f4cc3999a2f742218cc2957f065c04d865693c70d6c9f649b98186321a123c9b9157e0b2c4e2423ba7be278a118c2311f32091c11d8f0eac5b100458e962b8bb61d1ab0fd4110be94206b0f85fc9b5336a484049b985b60b344dc562984f60afc31c8b1cac4b4d7400f91eb00a60afa7d4c22b047e3ea2b11c009002201dab10c1dd1e39572e0ee83d89e07572c781561f84d217542fa49fd93fa0b6c1698b24ac3b28141698b42ac370eb41cf8b0693fb27f416a89d2ab1f16bcac756198b5627827e0cfc1205241142608eb6ac2f01dc027805508bd497e23a925e8463403c1188f30ac27015403b560d95ae179456a560b8c1e10aab04c6050c31581e16c862308da1922af7c7571737078491a41a98bda45da0d2c3750681068616183a104ee1d6c31281a1055a06940d48b9a83431eec3dc87cf0fae0dfc0d09232abdb350c95487f10f7957ae2f791769a8335049884adb95b62fe2af4c5f32bcf1d9432855e18ba617e2aefc5cf277d57760b281691d5d572e776840d1ded56261f295ca95430e9455055598bce19127e7ce3105263f3a83fd5892ab241dc205907e971b07845c654478c1a511aa6ac76329a9546e36f951aa7df1a5c9f7552586ae5492ab4c6a12bd949ae313926aa65f1a64997441f8dc6107aa77c6df2ad152ee35094eea6b7177ca5d413182624d6a987c3bb261d391e7238e3f081a38f2aedd00f200a103480354c980aa5322ae6c0312b99516e3a1942b28b603aa414c8291d853e667cc822d1e7d536e2ec94daab371934acd423184623e4aae6d22b0165572e2eb85baab87111c2208e42ab7f))))) (q (q (q (ReplayFast.packedGroup 6 0x25040dd80190b660e944b388f9050e2e3448d920b0c350e962d983a526aa186a1d2c5410136054c4a081bb074a21aa44cd12b11310e9642083e507ce48ac949845b12da25a44a983a524bd21061f283e7017202ec420512b87ca0fa4094812b12c52e06067912a92c724b43df89629083254c895891a8a83007400591690a8225b41d8801d001621044b381e5023e0662420c5b70a821a144b692f512ca14e485a874f0a721b5410286f71eca210418787e121ed15062db85b30a821a0c5c086e10e321d8430d4b818b6e007417785b70a821a0c4b5801d0016226408f8361033a066410281cd03c60794741886b12ce460c5b44541a5ea25942db801d0016150449682ed261e25041708899023e0d340cc81e512ce0e7c87b8abd97020df22a0c5b7003a2af417786e1003a002c08f8540a2d3047c0ce4abd87ca0fa43df8963003a002c44c811f033206c455e8c8f06d223622a0c6970ebe067400e87190a8223641b49169033206c41a28c8f042245243da9316a2d306e40a99149191d15063af871911320f941f487bf12c61a5c00e8abd0a8206648a481b90d8e0d0a55ec12b03c60794435916912cd0e3690f8abd079a0e347449701230e1d943a396f527912a868468aa0ae03176cabc942f22324bca8c3cabd071a3a2490f8055230e4bcc20285a90bb659740f5861cadff0b4c4e15187957a446490396ff230e5adab7fc38d1d122af488c965f0bbe4fb4903914d26ba20ec97682e52ce15bf64f18a80adef2d1c9908a7eadeb3a24b7b86111d125bdc9ae83e52de95bde89e93ed22595bd62ef9323262a0a1ab67c2d713555a4602a95d8acd3422c7c3830721614f268f2807aa40f09ec97985a4871b578455e80552d2201ec13d9119157a0e348c396b7071a1b1c8c3805500f200dc0199669239743647a6841703f13a0e74183152d813a0e8e58e9505fe3a0a8e5c2fd062e3d3a1c6d4db27da597c13d9119157a0f341c6883b00aa0f9490f92092af2576496c95bf2646177c30f914d03e65b3c288920705ca472a903c2ef16564f221c6c27b22324534b2f805507ca487c55e81f327da536c90495792bb24b6403c8037006656fc2ef83cd035e0e34903914905de48f42d886172d9e1444b7a84e4acd30154b34550ba5e64a6415f5207aa16446a293c7470a4e481ab73c70b2dcd5bd6385876aadcf1c043a356cf8ebe5b3caeb5691a5e64a6415f80c300f52af655e807aa40f19842544fa9a40e194278bd57906892af6b73932314064d6cb4896f502d62af42c6805500f200d4aec8fa92462267432881e30e561d84b538acb06e6552478b56eb8ec22f12b73d35b2d2201547d484050b525b94b7a55798bb61a849c94abd80aa56c4aec8fa92d224d6c1f296eb2af210142d596e7157955e696c8abd957a55e2b75c0552bb25bac96c96f6add75bacb7b56fb8e062f12b75c055080a16acb4895b11f524d6c1f296e7adea1da4b3650eba1963c1425b90ea9f535a449034f1795822b2c55082c71e2b29b49908aea9c1f140c2d24df18bb61a549c94b7f9f522dfcb7342439e2a3c5c21e824304565baa121ce0f048637c2684c447087a3422b48d21f00aa0f9457687651d1219442e9945527260314b6986072bb24c8cad880eb036a5a442184e898c5a2e4a0fcce8903f15be630186050e8d5bd6b7a8aeca65b04a41ab932ca81302f43139408919f215c16588ceadef2af455856f5a8a605acb6b56f38c5e5b8a960c2b125824f82b78d1a70b76182489656ef938e0b444ee550b866e542ab76d2c303c6072c07580a7223d2e1e301860924592a865588a6526422ada547caa1151e0edc5c34aa187462a82763c2431d8d5b6697987ed2db154d6567847315b94996347812b2a6a4992b6cd131057529361a58a4c88530324214561d8cee16eaa34d61d05aa51a2526c35b14993ee634b83469f671d94b364f818c125b6278acf811e2a08dc7ba4f81848608ac7d94f179e2e090c1158fb89e2f3e0411b8f16add708dc70349e985b20b1c16b89e8add3031405f842eadcf3ea478882371eb15b960b5861d2dc71d843284fa984863ea2b70d40b01655b7e39596dd8e761942b6dc37915c15b669f08283011e0afa214c42910755b5e06182beadab01d401a826aada70314b4056d18c12324ab67d667231d4c0e2409302ad9b5b344db806b13355b3603480671421555635095549eef40041808eba83f307e47bb56cb8dd20e6a9e4c4312d924f22291c60f0a4610c2b64d3c7241210b2b63c5ab0be95b1611291b300ae44b2b61c303062a0c6475f56c1ad820c041899050ad833b9c17d8ec8ad7f084415f56bd8b621a12b5dc82117714e561e481b5037a0ef49ca83be97070f245c1537f83224dfa824c2e120914ab62c492acad73028c0b756b7826e1a848a6834704220dd29c5c00507e111760f3808d08ba1d0c31a94fea59f097c91082be9bbb078c0cc4a5180664e2a324c7530fb61f7441888250c921ab22cac59514be119c528459588ca377228ec537084a1654967851cad6b0b1405c80dcad670c147a056b1840a03a2b57cd9723661942817c5ab0d091646140808f0b211486116822f1b1909161228f92894714842514d59a05e3562b56c5a90b620bbcae056ab978a17eab54d2dd0f7d5a9e1ba8344a5b7076496d52058d4214327b6cf6d240a) (ReplayFast.packedGroup 6 0x75c09e895f1aaa249c16593c9132648cc24380670fbe1e043f1413d891e146443f813d131a11cc393413d891e146443f88a9027a139c4c1801300160f941f3856909fe25dc03a806707f214546e04519891e1a9c4c685190dea1c9e87f94748deb123c2db85b30b5a1ab61d695e28d4f04f429cc7630ad2485a28cc48f07ca0f9c5aa846512bd123e09e83e50e4e0f9c1f4968d0f7e1ab429c8755091e139c1f185ad150a14642f185fb0d4e1bd4a518811101a20c43f49509125e24ac21292ab21aa42f4489840f01864b3c6e646f58eaa227c44985370b1e204441895308d4f1d54009800b00ea21dc40888310d4e54c444946a787ce542449788630dea24aa28cc5190b660f8c1f296e5206114661f283e90e4e1efc3568539027a0f9c9d3968d13221d5427385192946163c29b889e8a331d542be84e707c60f941f383e9102220343c38db500c61a9c44f9705114a225c2f2862321d2438c28c881a8d4f139c1f3932d125e24d4353892a90ef528c9ee88508f97076ca4046a788fa528c40687e9268e109492084d321c606ac35390e48e4f143c356c48f027a139c2db80130b6616b400583e709fe25bc44e86ad13ca4f24437807512aa11bc37ac067084a3732356c13d274e535400983e300160f940f38ffe8a73123c09e83e507d237144b987bf1266228c1ab85390dea3cf44c496f50e4e23043e5878b106a179435647cb9146073c1f283e90f7e24cc094810d027d1c9e49984e712fa15fc6e285b7003a0bb4987894b0db20b8439387cb2a491bd60ec83e72da6256c1ab812909ce25f42bf86f50f8a4ccc10391e5124602f43ba814b029a2304b60894a8deb37143c1813f10ee252c086839f0de921de43b810d118121de2b783bb123914e645183e507d21efc49983570252139c4be887703ae14e43c193128a7321dc9db857f0f8a1dd429c940d029a0b7c987894a932311ac241895c91e315bc2724539918221dc0a593b70ee9139e2b18dba891f5364247922b0279123e24784e7003a0f8c00583e90232220c272866d0d1643fc3ab8b9c89cf139c09e85690a1d123e09e875706c213ac345812b03b21bd448888110a720e7c1d6839d091e22bc478891d8ec2006400586e102a61c6426d819d1bba02ba488c3610f0e20c409f83170d511bd60ec875706c20f8c1f483d727e21f6c3ef810b10622054354866d09ca14e629a856f0ad2479c460448f8eae0d840ec812b0d160f8c1f2848f0cda53d403193a71b69123e273813d0a1e00741f1800b07d248ac2b48a86827b123c488848f132e22ac1b0891d0b6e1a041f183e90eae04f40ec83ad11920f5c9f887df0216205427285350ad6479c4c8451faa925c0a247c6f50b6e16cc2d690ff0a3e22a4b82874b294a20bc24788a309fe22742c0853910364d8c77e45398c4a189c45293c9112d123eb8294a5105e1d2c1f283e70afa123c4418dc7113e1b5440d86210c4e5c0228fd0a921fe16dc34083b1263a1f6c3c3851f0a72231a854d0ff0b6e1a043a8813c9dfb1b548c146f5a1fe16dc34086f511521d4477e45399b8e42a44c1898d0a7251b237ac5b70d021d2c33883b12e12355437a868b28524ca49718851106e1f849cb90f71146483c67946f58b6e16cc2d6851f113a13fcb8388a28a3f0ec4338874b07c60fa4971813d03b21c8445a86f51b8e14d4272810b0a86147ab84c74b111e4b8c345868d12255c1e1d88a8528e93bf698e87db0fbe1e1c40a813d118e42a46e3898d130614e48f3413d803a0f8c00583e902c23bf408c813ca15312b41f183e92152139427f810b12ee04ac67f57058b6e16cc2d683e507d21a2c346889d0f7e224ab81cfc31e620a4c71256c381865afa97dc62725f523461f28d55223a23428b4c3652641371e2b281549b8b0f941f4868b0d1a45a228ac3e507d2371c28a8dc4a41f4f241f283e7034e4d5445c855d09fe118c45f920f11794ede05d80b92d85460e1f383e9230524ee1f283e912561efc4aa491d87ca0fa409581291275244e1f283e912261efc48e48b587ca0fa4345868d1169147e1f283e9276e147c4b787bf125d560eac1880eae03116444b5009886a4022935c3f924d55bd631186252d87256c6aa89228c8711c43118642a15325ac2b588c692f310f48544797813e1e5a0b7c2d3013a05ba46dc1bf0e8d1e6e34b83408b3b0a943cd402b8056167246bc8db07f2235a49dc93b0f7e25e2118cb7f04615b0600c85b3050a4aea9e8c6ed19e54f261f283e711314bd631789b8a4bf157c6dd5187ad865b028c1c89f24d222528b4c9330f7e25ca7ffc0751b693cf679e898d0eb2264a79ec7530eaa262245ac8b50f7e22f2778cfff208a0c0c79e4dbb87ce0fa49e84db98ac205526aac63907ca0f9c06784609aa706e40d881989a9712e47784b8d87ca0f9c3168460913318b422c4841828e007400983e300164d54949885500ea220c08d8067108222646dd84b71aa9226625984af1a9521061f183e91aa6375c25e8db882ab055497a43a58aaa14f44c2414787c60f9c45d83a5028e259c420935510d6124416988f89083051c4b3922b19e5051e2a081bb171a21ac420815512ca054c0a3875d03be15fc4a088f92c7a1f7c44c81ac971b23e42a0815512ca054c4a080190b660a1c5c6891b244a44ae2d9861a874b15040aa896502a6)) (q (ReplayFast.packedGroup 6 0x2b6056810f028e04f42db83e707d20554090844302da39bc6578325896a39ca0b6c4e7015904861f383e302aa0fa485f922b015a051c09e85b7003a002c65790c3097204847754155821e48ac0568147027a16dc00e83e300160fa421a843909ce397c6578e650972046c6f440ad82aa043c895801907c6002c1f390c1091e48ac9aa80ad1ce210d47304155828e14d42a4853d02aa36ec4be410f821e051c09e85b7064a1a0c0b6432587c60f9c1f490bd096a437a0b6c3e721c9043e0a3810f090e04f42db83e307ce0fa4247816d24d2497c33f89510cde0fb4865416d891e44ac9e48147090e04f42db83250cfe0dfc337816d0032002c1eb9355252602b21ebc3e307d215e40c790ea82db0f8c1eb816c86ff26142128960864b043c895848f27920dfc0a3813d0b6e0c942b684e708e632bc21288bf08d22402273c56d2be511ce89593c90ada22e40a3813d0b6e32bc47a8469814605b21bfc947084a24fa192d12b26aa05540a3813d003a00641f1800b252602b41bf83250e26048423484b51a950c9689586e10ed20c9438c4155a256051c087813d0a6a14f42ab8155108236ec4a383bb117d11a6868843d1cfd112e1f383e516a90f5e21e90ca82db0f8c1f484e682ab05b42aa815511910eae8428e4486ff0f8c1f383e921ce433421e8e7c864b04f42db868282df1ccc38c4147821e121c09e894106fe25b40b789690ea6051c16a88f8828f0fa41f3926912ca051c19288ba828f05841dd83ab028e246c2b68d5512ce254c47c81e10c461a9a1d5c3bb02c2051c2b689670a6a11f42c7880d0fd20fa41f3926912ca4aac28c8952864b0e9447c416f890e1d5c09e83e907ce043c4a0926912ca23e419288bb029615141d980a3074a05bc8bc82c302d621ac4b389b912350c9609e88f906fe25b41f483e7021e250493489650b46121c00c85b302a60eec95d930f0a820a1416f85350ada3554317896712a6479c21288110f8e0eac16882d311b221acb6b820704220c9449643ab87ce0eb480b43a5829615141d996b886ff1bb41aa410f821e0d562d9861c854f07843aa836718c5055629a8155074905b62ad855712d9043e087925f091d043e1d5848f0ec604f400c800b07ca0f9c915816d0b36485c0d980ad08b6043c45d88b910aa14f4212846921c1043e09e8545021e21ac4a9809f08d239da087c3a30a8a121c2db85b30b5a043c153889d08e6225a153c75706ce154a0b6c51506aa14d4247922b07561b642bf8487027a0f941f383e902da35543ab82a7118a2574087842524e225d424687d50d16435c86f844b103d0a9e243816d0eae35541e685150a6a123c91583ab0b0a04f42db92f50c5e1c5c65796e7054e22e442a88af08d202ec95e42a786ee00642d98287090e1d5c6aa85b70b5a074c1d1810f0a361a8c3ef8b6906920d9497288cd2c7a21620b6c3550a6a123c91583ab02da249445993c9123249c440487932b8e23a20b6c3550a6a123c91583ab090e05b446288b5279222e4313875715f505b628a83550a6a0eac24381d3074619cc9e4810f02da1ab44aa416d8eae053436c857f0d1620fc40487d50fc21f4c40f83d9054e0dfa087c3a303a6121c3ab814d07ca0fa43df893907ae1f7c3c887d502da49c408788968ce70e8c3ab814d07ca0f9c3398b5512ba1ab623187ea8ce721ec87d96968a2b0d5429a848f24560eac09e896911764f244a9927110121e4cae388f886ab14d41d58487027a0f941f3875306aa168c28a86210c4611644a945a3890e04f41f283e90d59145636c857f07ca0f9c40d8afb1046254c6aa8b5512364c0c4354355890e1d4c29a848f24560eac36c857f07ca0f9c1f48355116a145440f8afb0faa22e441f968d117914561f283e70c42188c22c88b889cf39742738e7486ab121c31e85350756053436c813d0b6e074c1d185150e2e32bc28d87d10fbe0dfc9198b6904ea0b6c16c90fb06920d5442c92e510c5146e1d186d907c60fa428d451587ca0f9c5aa83a303a614d41d584870a2a026c636878d0f1e200c3ec9271107e2da41aa893a8a2b123c0f383a3090e1d4c29a83ab0db2161409e85b707c60fa438b8caf0a2a48e43ef851b8f221f548f0851b021612e4859451587ce0f945aa863d0a6a16cc2d682cd133a03aca2d81c701865b9c48c86890c462bea1d5c3ab1302123c1f283e724561d8c2438753117e04f44b285570b4614545aa895708ce16dc1f183e90e2e32bc1d190ab212e12d48584515917e04f44b285b700320f8c00583e90a2a21ca2d1c149242e21cc16d83a32d2d0eae09e8965091e121c48093c912ae0f941f3922b117e0eacaf985570146168c3398e6a8d5b1a2c34689628d4f0b5478c45199aaa5b02243c487091f04f42884487827a25ac1f684872792257c09e896b0b6e00741f1800b07ca0f9c1f4848f1306497c6dc867f236a2a4486284b902363bb2247c4872792257c1f183e7084a2a4485e4487827a25ac2db801907c6002c1f48993090e4f444cb922b118e123c43f8515815a120404f8e751cba32bc273c4b51cf5123e9e8899724be260c4c9813d12d60f8c1f283e716aa257c2339272890f264c09e896b0032002c679876324be48ac90b8983118e02b443f853d013e120473b447387ce0fa49ac413d891e16dc2d985ad0d5a123c454851910fe) (q (ReplayFast.packedGroup 6 0x7dc0fa941a87430e8445683a311dd0e861d083b3116d15fe034806b109d15e628283748aa71b5c2a1842524a105360a6854983e607d489e851883fb01340fe414b8afe052c0e88796829b053428cc5b50c3513760f0847d246d0536473814d10be028426e85790a9238b20a6c14d0a3224849aa87172bb9146626e85490a32005c2da92230aa2153c29b8553116113762bc814d11ce07c40fa82d310be577438b93551242137445880a30aa2163e70e828b1c09137647382d310be0534aee871726aa24842a48519002e16d47cc842f09ba53bca908537123d15e62a4814d0a3248547b5819326aa24842bc84dd2a4115e60a6921503263dac9aa8921002e16d42a785370aa724a448f8f99085e53ba2a4c54908ee24822a4c14d2bba1c5c9aa847b10bd15068a78e50829b1464473814d0a3707c40fa851b0a3a14f66fd828f1e45147614582991c29146e0f881f51f8905362da814d0c3514661d688e6829b07dc00b85b50a3222c4aee8f6b214e26b47cc89151242245c217875d03c21194a77891f029a1b6428e451982c2485228ac78f0fb20f52273c6df0e3113761ad888c848f057c12344b7801603141e581370d421f9c6a28b85011203aa25ac1e50ad6065a247c009002201d20aac15526891236171839a890f175412f91be88d313bc13d4421872e0e4c308940287f3573c5d3935087d31acc35f874687cf137489343e58c5e5a921f1c03700ed0f5e3b286cf0ca10f4e1e995b7206e10d481443d3a06a40ec21d902487a3002c37286e92cc10e3e68a8fb0849b18b4af341659ca242b40b28ee0848f07dc0fa86eb073504b64f48246815b04dc35094d6803b1d6c69e4019803236ac20a909a8033103c2068db080170f44005401383be45aa005c0ad07d2004c2f9800b224a00642d983e307ca4f24b3195e920620a14089952b0586118c48c4013801644941eb85b7071e007417680ad07c60f941f3801300c6019c6da887b0d861b3c5aa94a9091e257408f83f90a0225d2009c3d7071e24d40948909049a02b4009800b07ca0f9c210807516aa25740ec83d3075a11a44c48f490f06140c38e87fb025a25d2239c1f91d163d321ebc38f015a16dc2d985ad07ca0f5c452911d1126225c23988a30a064bd444e888f151a394a239c3e507ae229488e8897071e224c2db801d05da0934235950f29c60ec41cf888311564c3c44a43d787d202b41f183e5090e0f5c4524469849a4afa1f4c3e90026002c03c8421849a02b41f183e51b6a1b3c6cf84731b410fa61c78469096e0fa424780130b5a08948f284e7096a018c21083e5223a093405683e3081e104c20a88d720ee140c361848d1b51139e12683e307ca3e942078fa2896f018c05686cf07c60f946da44b580d6223c1048892891b0934056888711ae2384469850111b2152425c95ae88d311a425b8886871f02b41c783e506d2002c009807907c61b3c6da446980d6019c42c444b8eba2e6a1c7c44b071e0fa647188a5049a004c1f185ad00160f9403c85f900d612d46cf438f889602b41f283e90f7e0e3c246813d23d2355423444b780d22142246c1c1171a0f941f487bf08d3471412683e508d212dc443885911ae123225bc24d07ca0b5c4378851096e21a2234d1c5049a0f8c1f29490871f112c009800b00f2139c056813d23d2030c912862f191e1d9434b83cb0b6e007423480e5036e1d1c1c782ee88d30f941f1824d292202b409e91e9244a18bc1038c8f223a1d9434b83e90f7e0f2c8c284690a2a1d1c62e840f176514561c796d089cf002c0098079151112de03584e6891f09341f183e520da106483d444b815a0f9412683e3089617cc83f448d80ce3682225c3e507d21efc009800b114a112c28d8074889722940ec848d049a0f941f3844b13121d74247895d1aaa249416183db0fbe20542cb8b55090a21ea225c519089621ea247c46b091a0934a91448d891e2422225c3e507d21efc4ba824d015a00741f1800b0a0a112c4b4895d08420fe42468da120da36e420c84b70a29146e4ba812b03b2093405683e507ce0fa403181430f061fec1e989890a0a112c4ae83f928fa41f438e848d1e9249a46dc925f151d0f4e12683e507ce0f4ca824519914a0f941f487bf049a02b400e83e3001614144b4842100ce12346cf8da11b7212dc205851582363b4a273c3f91b4112d66d0840d1b4d123e05685f3049a0f8c1f2907e890f004c005807488e7102c6d14469849a0f8c1f2906d1b3e3d4c12088d6884309341f183e507d241f4839840f1b49093612680ad07c60f9421084690be640c2234c4210026002c234807506b6229412680ad07c60f941f38b552062225c13286c308da40cc1878f3888d309341f183e51b2510861ad8359110d0f4e5aa899087a318f4895424d849a0d6c1e882d310a10f461ad85b70b6616b4af2424d86b611cc1268887058e223a126c47306b6093497a888705b22292126c47311a20f4c1e8835b0b6e16cc2d683e507d2221c44b88a3049a092c1a8846b0842224c1fc846888e70d6c44582d50586229444791e504220d2c44944698f7e22721ebc5f31b690dfe3b285f30da10d56aeb8508848b148412243258e6a1c620b6c41b1fe1055689187e2828f165c40687e92a8904f634b8344821f1d3c90040ad86aa44ac08793c9015a2a12090c4430649) (ReplayFast.packedGroup 6 0x2afa309c05d2171037604b8613050902ee05d82d303ba0284943842501ba1c7c958877a8c47188c16a8f1c91c73da41828f4491c3033400f447588ea533a46dc6070ba60fc40018005080a101c2188451117222ec8a587470bea1d7c62d48d984c6080a1c5c38b078105c6044817091af1cec39686d091a704441ad812b2a3e0f52126c5f30499175e2eb962a91a30d749b6400b80163eca466c00b2dd9232600596f0918f002cb0e48c580164bda460c00b14a122fe005969e8cf3002c33c48bd80164a2245dc00b2d0522e6005967682b3002c0ac48b7801659b245ac00b2c4922ce005963e9163002c96248af80164b0a455c00b2bd506a600581a89153002c91748a5801658da451c00b2ccd22860059660913f002c6ed489d8016374a44bc00b258d22560058b849127002c66c488f80164cfa446c00b27a9222e00592ca910f002c9a9488380164d2a43fc00b234d21ee005931490ef002c964487380164b7a437c00b23dd21ae00591d69093002c4244839801620e2434c00b231d218e005917e833f002c0cf485f801645da42cc00b223d2156005912090a3002c88a401f8016007a2ddc00b0b75210e421828b2519210e795828f1c05210689896c92b66594241fcde106323882411d6b31e5d207e0f881f30ff208a4ad8480d86e62b2c28f48098e6a1942401c1bd11b516be2d785fa8fd707dc0f98fb88557077415547e9873a3a0a3f2c2052729148611585208b8b00bc2e247d5817648fa3e9c2c92c7513ae3ab84ea8fa328e435f466f892a19ba332d42102410b9e2dc82e6891b055c24644a38cca128a3dec62f2d7d1ece26b83ee8f2f07844d1479383ba58c23c7d42502991dd6a11814c8e4f022c7a344298c6210a238dc00b054605348f5434f8b7228fa0a0c34f0281068e1b081a28dd355dcb3f44eb86ce13aa0b9c1d902e51afe30687e48d5b0d9c59946a78ea24b8a339c361161519be2d595fe8b47509c878451b86ce27ba173c69b05cd073e0e7915487430d5c989431d83a62892170c35326c10a7e3ab9530845f09147878f3104723572034d5dd02420e740a6822f00d226b47cc829f04ee240c47981e126221d743ef881508d6165a14fc069135a07dc9878121073a25240f0923703ee4c3c7cc89ad074101a6090839d029a0a7c42d81dd06b20f543ef878105c201a43f142e1a45611fc481429f829a07dc987822f04ee07ec4328f6b03e202846fa422f845200440f881f303ea002414f8f1f1f2208bc03b8d7c853f07dc9878121073a05344d68f9905c20a7c6a088f2853f07dc98789ad1f320b840fd829e85c304841ce814d129225641ac8d430f761ee43e787d70ce60f5438d924a853f04841ce829e824305340fa82e1063a146c28c82e1024257740a685a31f3248ac481885b03be11fc16592368b47577409085b5002e10bca7782e1029a07cc0fa88f311fe10947f18fad054a405a2bec14d059647540a6451b8f1a4aba18ec1f703ea57747b8831d11de0b847b5851a863b04840fb81f52bba3dc42be85a324560c722d1c1f703ea57747b881210b4648ac4a445a3829a07dc0fa95dd1ee215f44a682cd0c4a0b842c0c1e11e3915f60fb81f52bba3dc41708121029a005c2da89ad1f32252421783a111de53bc16189450a6e488a1d0c94908ca24f21bdc0c510750c764a6847d12910b861cf81f703ea57747b883ad11dd0ab670882911be90aae16583da84df01d413742a9a94e24da090c12103ee07d4aee8f71116e1a9c0a482a9029a09dc45642a983ee07c40fa8fd50f1e3c8a0a4c01b00120462090c14903ee07d4aee8f71002e0024090885b0b4619ba090c2a903ee07d4aee8f71029a16e400d80170b6a002490a86e911de0e8496c88f3085e14644f2935511ee449c29a855f11fe12a438884250fd6425409090a4835b07dc0f982ad11d6555418e41498d4e034400b8009035a02ac15582e1029223ac156c129111105261708149035a053416586a703a202e406881f7002e07cc00480ab11d6027c71b8e0b17c60c8439341ad8d4e074406881f703ea57747b8814d002e07cc004955501560ab41bd81ad0b0231dc4a1827711f50dee15582e1063b23ec095888885c307440a680b9013a1eca155d5dd03ee07d47b882aa855b57740fb81f51ee20524155c51b11dd06b60a682cb017207dc0f98775035a1f5c3de95cb07aa1c7c3ab8349055a1e6c4a7827712150aa635f81f703ea57747b8814d03e60c7437488ef115a240c0a481d50d4e1ab47ca837b05560aa4170857d11d51a9e0fb81f52bba3dc41d0457d8afa07dc0f9875d26221f7c3eb81ad0d4e206a374c1f703ea57747b883a1242a146a18ec6bf063a0a3414586e8863b05340fb81f52bba3dc445689030226508c1d082cd120e16e42da85af11120c74af495e28f230d4ca3a46bf83ee07d4aee8f7103e20e847ea8f230036002418081190d7d1e3e1808ea28f1b0b0c0a6472798a60f5237ac39f0de90c8e3eb87b90fbe02e40ee82af064606b237ac34b20911ba60a681f103e607d47998f23054a3c4a35fc14d03e607d47578ea3054a3a62356c14d03ee07cc0fa8fd51ff20a947cf46a78d12210a339c3d926222282337c0ab0a3516de00b85b5085e14dc2a8854f12fe230ca7789948b671bc41de45ad9e963d5c17b8e8c8b4721941d188528767)))) (q (q (ReplayFast.packedGroup 6 0x16e45fa44cf85be00b42c18bf5099e1db4607885b0b7331342dc485bac96308a3f1c00325d51cbe66988d918a915d62c18bf50b0a161c9f244cf805a330460984cf0fc630f446c93f4899f304c01684cf198100b62ba802d0e5e1eee12c81fe8e5f1cbc01681c506921cf41a28ce48e5f0d2439e81c50e5e081c1a28575005a49843a081c9036e07fc10280e5057e293c1bf94770f751cbe2ba802d03fe4a8412c8c6f062230122b8c003044500b62ba8bf927ea0c442b88adb005a38bc2068cf48ae315c439e83490e5e1b440e2820724f515c62ba93f505ee0c2410383490b062fd42c2858709a6216c2b88ca890b71cf40e283450cbe215e17680072249214e2c1885317e91ec626a94128aeb160c5fa85850b0e15d43d8885718aa0c2c61e819127f1215e2ba87b1061e0c1c671876d8b061db45fa45758aea160c5fa8adb10a7134c37945758aea0d24427858317ea1ec438a919f09a61b0c611830d05ee30d432f86848f631ec462a831118011ec6186830f185115d61a4873d038a081c1a2858317ea16142c3857509aa214c18783070f62338a429c5750b062fd462a830b27ce30f22bac3490b062fd4889857527fe30d41798c3c909f213c4298c0f060e304a429c30d06263302427cc3918b230023ddc5850b161eea415c03302311f8e3f18ce305f632f240dc5d50bf11fc646c8bc68fc70c0c18a8ca88fa716142c486cf0a1d1f3e2f285e714d51f2e8cd84e48f7727d464c478f86ca4eca379c6c323811b660f0868b11a11aae36783748ccb0b3478e465d8b86336a329c12b0f9516e62dc8c2918020c0c60545b9985a32f41808c548b6b16c430d45838ca6160c2da8d0723fe11145f645b7808e012401645b599d211046834583887610fc21b8ceb23fe2fc22c0c003182915fe6768d89195915f6254865d0db61c6229dc3c90b0a1d8c37085d68a370d84355448f83b20b849478129040e178caa6851a859f157c90b42c98e9e49fa123c031241906b68fd95a9044506965a68b4b15be2d2454182d5239905ce3a8855b013e05ca0d0c54f2a4103d60ec875722850276b6a807a802f00c4940801f01c628f2008c0170a3218b400880f5013a16bc328409d81ea004404e81f703e61cac3c781a5048d03d60089623013a07dc00d81f10012068416780f5035a047c164850510e90b3e2bf885700ce22120d0c0112c4602740a682a30342233c0d641a1802202743c782c10afe0682008c51903e207cc00885f3091d07460a681f703e207cc0a582cf054a3c447d583031f39004629d836f002200240e8453b83e607dcaaa853b002207c4004807504da178c04e8121073a15f443e884f2a8221b22bec121073a15f403388a711360774a94457d829a0b2c0d6453b802200241a481d08a2f101c6da44238e521d8433243b39bf239241818e3486ef0c6475e432386962242167c1f703e207d47e98f2106063f72162d55506dd0b060fb81f104ef3ff481f83031e7109be6fa8e23060638ca123c36d1596052a0d6c1f703e205220a5c1f703e2404479883031fed027604e8247029605340d682c0848f052c04e81ad0591052e09085b9029606b48d0414b802200241238077103e052c36285ae848f215c3368121073a077c47287512b961f6441686f30daa1b5c46e824711a9077e389812083a301d48cc41ad802207c40f980090d8e1b0c13741a1890a215a0a5c1f103e608ba04ec1210b72468200bc01708f602720a4cd5d2602362a04ec86708c6005e04e814d002e1894090839d059a160205dc505023d02760a6809d0176005a04ec09d002e18f4090814d10a6219c43a814911020eec2be886510b609dc0d095ed0da61b64211924310e1052631e857d029a1894415931d109d02ee167862502420e74b1040b983ee07c408680ab9d763aac1818e80813b005c090839d24b6053200bc14d029602e40a480ab002e04841ce80bb013a22b43ae9286813b077c090839d029a07440d682c5013a5ad43bf87dd26210746090839d029a14ec1659222817704841ce89591206252412380bb12f506b6477824711fd052e0a480ab002e214c43a8865048e21c429d885b02420e743c69222829302ac0908377077902ae0a480ab002e04841ce814b292a21d20a5c121029a06b40a5898f12b20eec4a4890304ee57b46a184230f7653bc3e7925312f506b60d681d102420e742a7922283a304841ce814d03ee07cc4ac89310ea25554ae589710fbe1fc493541ad82420e740a6814b12b21d442c186272b961f7c3eb87d90f021fc43dc882d0fc64aa43e9806311be06b44a483b3048e1b4c4bd881b236e145c19141ad83e207cc9b1868d131617cc136414b82420e74a4a4149829a0b2c3c6885a8157005c4c38121073a15f42db9222802f052c43c88e711860744090839d029a07c400b80090156241c162809d2d6a1dfc3ee814907aa37d41868de28297239c4748017001202ac4798769024207dc2da81f50e061c5c217859b2d0a07340d7839b029605340d6885310ce56ec43241ad82420e740a681f50142386c13b893d017625120a5c14d10b622b447f80b9035a052a479c017001202ac0a681f103ea210c165885a919f0b1c46748e991ce23a2164c14d05460b2446748e98b725914474448f891e09b2474c1f703e2052486c48e7a456577238fc1bd036a) (q (ReplayFast.packedGroup 6 0x72a453c313062a3aea44dc89b061a0bd4762489b9da60c04825489182b6055c00f4885941611bc2428acc91030fe4209914490fb162c98f48799c52409421c902290eb40c45c9902a90e747fcb474871aafa364a436c483251521a6242844a90cf50741ca486583c615fa42dc5d32965214e8c388e31d0d213eb3f9616908f211c241846d138659fc566484795ba2714235967f159d20f621386e72d1211823fbc27d02b64a54896405b80b6015c0e447f583764604887863108bd1fc62338d0a8fa733841818ca6895f1f4c2578f0909763bba257c4af09623bd23e9cf071e151ebe2ea84870c9e21ec2dd869b03951e9e381861c8f47024c0e440f381c6038407981c88c2720e4b044025804a184a123c025048d005e01280168baf00942eb4799804a236a1f4c02507d11dce01296588edf0094960476d804a5be2293c0250a4d1d1e01296e68e830094466473d804a543239bc02525c11cbe01291368b2300942c846cb804a5a6a330c0252cd5195601296548c83009491e4601804a587a2e3c0251479170601286608b7b0094b2345b9804a58b22dbc0251d81169e01296648b3b0094a0a458b804a36f22c4c025282107ae01281ea8b0f00949e24585804a4a922c1c025245115fe012931a820300940804575804a21ca28ac025254d133e01291a8856f009415b44cd804a20f2252c0252375122601288468813009436543e7804a21a21efc025228d0c76012914a847b00948b3420d804a44e20f7c025226503de01280f6839700943a341c9804a072a0e2c3491b86505cad141bf8e9657120dbc1d3075e145418e40f3804a05d489940a5804a184c202408380a6097c924402d89122b32014c6cf2c850096079802d0106592c5fc841b010600b401284a503921d0415f9125000a280cb258bf90b8e160c5fa80a5032638bc2d386410b16161c2e18029099e33d4648857f19d231f42de865507c20a3c2ce40f38106009471791250006160c5fa8717178a4634016964b17f2530c5df840d177502962ba8024810700942c18bf527ee00b405280831a9e1b3c5fc84111895020e2c18bf50b0a16249d0802d0fa6020c5fc840d014b06dc0798cef243e2fe405293db0836020a0dbc58317ea16242c58c4519de487c5fc8ba508363104268840881e700a460d83191a0502960148bc906322e82041c02919ea0c6460b40298eda0096012858317ea134c012923b00590096012802918aa338c18984cf197a30a407d858317ea13549c185c117f900a60148025187a0c64609858317ea17048f98be4805300942c18bf5062a0c5c60085c127f62f42012c4cf0b062fd40e28025099a362465e4025838a00b4267858317ea009465e94c3175e00a45fc841b0fee32b2014c02d099e098c8cd80b5195a00ec5ed85870b16170c21e8cb4804b07140168737037e161c2c5802907320094131919b016a0014003803b05de45242d88bfd19ea10cc21e8d10804b1cdc0df8029073200940e2858317ea161c2c58bf927ea03cc2dc80830086170c1f38d11014a2f22041c5b917f2020c5e4841b19e903ce39b81bf00520e640e28083040a2ff2041c02d0b062fd432f81ee805300940e2802d0fe206dc0df8205032a08345fc93f5047a530c0ff8029173e1ebc20d8be88053072401681b729860814072822922ba00a45e0858317ea10f43fb8bba80532b6c5fc85c727ea45742db808300523252041d3f502c60a6c06989aa8053020c1ef8029040e07243a082bf03da197c64d80f30ede1e8c397423d840a09d40168c6717fa0294a618bc8814b058c01480831a3a03cc1f0802d0b6e08f412a8c6f194207b414d80a4847b466c21e8cf4841b592c0164025838a00b43f8858317ea33746098ce307c203cc32f80250d8a4cc2012c601040a2f948ae8cdb010600b43f88c13038a338ca618bb7004a197c5fc8adb0b8e16dc11e81ed041a1dcc15187a70e5f4c2418f82ed0cbb00545014601838a338c32f802d0b062fd439b81bf073207be8a482eb000e02d41b49336838b07149fa831703de08145f245b9a98600b20f7c5870b1200b43f8872f0fea07149fa831719ba03cc32a83e117f216f42e380290b7231e40f780810c021e643b985b729862eda300c5870b16180432e45b9838a4fd418b85b91c5e335a2dcc1c527ea0c5c8ae85b88e5f133c6548317181507160168263016a00ec8cd81c5062e335c5f285870b16170c2dcc43d19b507160168263016a00ec3f8919b0b0e162c60b8bcd0b8610f460f402d805a071466985b919820c5418b8c392542303a38ac0d3139516e601685870b1616e461c820517be170c6658e2f087a33122dcc5b9005a071466985870b062fd42c2831927d6303a2dcc5830e2e2fd20e2c02d099e32942c18bf5038a1cf44298adb040e0d1488985b9109e1c5432f858317ea1bce26986848b7300b42678ca50cbe1cf40e2885315b6081c1a28856899f133c17e82fb005a0bfc39785b918724fd4607858317ea1384379472f985231543978bc68b73160c5fa85b90d8a134c8e045b98b062fd42c2858727ea308c2e084e119fa2f42267c02d099e0c142dc8cc1281e338a2dcc4cf0b7200b41828cd30edb160c5fa871522f916e6267810b05be160c5fa85b92986133c2c18bf5189a1db45fc83051792106c7178cf48edb592c08582df0b06) (ReplayFast.packedGroup 6 0x24da4aac2970a7a06941e68121056625544a3894f1ac6256614b81a5079a04847b1841908263d747af89578f3244bcb2649478c12251a4aac2971ece0a5c7b18937082e014c9ec8f5c92a34dbc7ae494b8e6a048401880e300de227444f8396927704e40e4451d85c227b214bc1a502421474304893b0c5e0a5cb68894b0c9e254489d8921837624824a8c64f2da218bc30483cd024217543d785bb0a2a20cc0a980b0928b428420d8dac889341ac18c8eca884342644a24297834a24ec317851d0c120a6414b812112a24794b2e913b25e6382c13e81bb0456252c32784210a2a16ec2e885d322c610b422482d31379254e30496f30c3925460d2893b0c5e14743048299052e0f34090894b0c9e17542dd85bd0b0a44224a7c60904be1ebc99182869297069449d96f312952536956886e92974f3c28e4947928e18624a4c5b5271e4e624a3c3cd056617544a048cf919e42c24a2d0ad0876428a4a1d09f1b5e103c84b49418bea24fe45283e6927b16d4176493ba79a1472499c4e513f924a638385bc8a3b0a2c14b81a5241214748ff8fdf275e3f8c21a8fe4807b00f40574923970e186a490c5150b76174448ec1eb0c3906964918921034a24743da91ff0dde24e4494828d126610646ad491f8242247a499c267071a102c7934929924224748ff87b512721bbc49484191ac524a6490891d0f6a47fc49c89230dde0694133838d1251247649d8923124214f4501891d125e00140068933277524ee49181a5297a099c490893f051a24ec3da91ff1ab624e4207893d1e4d24fe49181a5297a099c4908d6312761ed48ff8939081e3d7c49ec5d317c124ee4908935a79a14f2492c5bd0b75248e49187b50dde24848ff8939124a0a3420b8f2c924b248c3da86ef124247fc4928938925b16a42d5800b2dc9248e4968921126a2484491829b1c06105c4398dfc9247248429e8a03000a248a29ec53d051a0a6c6f9492d924224b43da91ff0dde24e420b8f67051a3cb249ccf5d051a3c92496c921126a24b449b829b1c06107469349379ec610746b149359ece0a6c703492d924224b4146829b096e37ca496c9211ec6249e20b84111eba4a7c7af4921924e24841458297034a24d43da91ff1fbe24b413394b4925b0a5c4908927126a1ed414591ff1fbe31d4a5e86ef0832102c4968d7e926b0a5c28e8a030c122474002800d126624bc30d493380f203a2493c92105160a5c0d293bb28ee099c12e892f0a3a35fc8ff89271fbd24be3268a030c123e040498420924324bc14582970f6a2482497c29705323954728892f01d20a5c14c84171c960fcc9bb84d91cae0c646f3492f852e147414c8a03083a50e46974915978a089a484c32b273d06960d287b5034a245450180051212248e6fd80dd07e2376248ac1a50f6a248c0748914924706943da81a514061824002800d01260a0c4918079125e24c63268420925f4f340d24923853224240d28a03000a003472a892304d618241418e510242104472685df04f64e7c2dd91052299248e1c68e4d081a0fc47254915834a24549dd827304d224762ea8121140618240068093050616ec88286e5072d0a060188053050124560d284b7a872280a224ce4f1c9a112472842e386223da2140d403011616a41718280834b24244918f23051e37ec8ff8f5d034a12dc6b148dd886a3d8244ac5d52cbe09ec27a96d3063a22ec9cd44b788323d8a0d2c91512462424791828f1bf647fc7ae8c3b1ec624bc0d2840b12563d7a0d2c90912463c8c49780831e260a941478dfb122a3d8c48e806f01c2038c01891ff1eba30ec46e812108163d7ca2a85d32d2652cca7f8d45096e17d4281850110c622540d283211e8924be49189091e460a3c6fd8f6323fe3d74492c4171ecd245649189091e460a3c6fd91ff1eba24544938d62922b248c4848f23051e37ec49291ff1eba51dc3268f63122a24a62058f5e924b248c4848f23051e37ec018891d2ade09aa491c909051614748ff8fdf296a2494484828b0a3a248c48e806f12521bba496cfe11257193c071803128aa5a4c27b84f52da635143b6910f243124a607080e3006247fc7ef8c750242102c7f094550ba65a4c27b94ff002e218c9c7492592120a2c28e91ff1fbe24946bf892788321bba492c92312120a2c28e91ff1fbe51dc32686ef122a102c7f0492392120a2c28e89219fce47fc7ef84170ddd2476484891d1e460a3c6fd8f6323fe3d7420c840b1ac60e347af491f90f60e6248ec9090516147437791ff1fbe10642058d7f071a3f8248dc4351e512466b3785f4922f129411349158062515404380ae9227171c0574909879e2372210c1210bde193c28a85ba85c7048400f822702ae0b8c21048dd91ba0a5c146829b1e421ed46fc490381f6007a46ecf5105160a647eb87b51c75208e46e882292030c341888f40918722ec46148ff861a3ce247cca231442289c7298a2a91bf237caaf48f790aa13f247ac7030b1123ce79c8e2d053a4062471c48311c523be07f813891d30c341888f8691cf0d4c5ba48e5827a0d142e885f491c711ac5b948dfab7a11bc58b48dd86323dda46dcf551f4a08ac80348d9a4c2280c28f432386b60c8a0fec2a503f923567ab900b04563e9a421d2630136210c79c82931f95233e18c8ee0919b161417648c38c1e10ca1e8c3c907a2))) (q (ReplayFast.packedGroup 6 0x4a0428f9663149d198e4a992090a3a44f4b2f8211042a482c0e081b3037618bc151814d079a06941e38a4325420814892887b032e001c1cd82ed119a198c3b2876929ad290e28e8953227a08441398a3facc60dba372c6e50b7528f608884ae841b000c1064a39a55a1a742dd4a2593ea282e8698f03063254ea1aac3550a2127be39587651a7d13c69d884e509e2143a4a9c9530a3927b61c483be93d325c40e549c58b82139224bc2a3029a0f3413e8389003e072c084849709361a8a4dec8c711ad127645d849c937300eca1d470f8e1e072a4d6c18b0b3207a24cbc997097a12fc83c4997a0ea130484744bb89763b5a49acded051e3a9a28ec51d034a4a84151814d079a08148928007279a265c49a92e5225a06ec0d9898522ae065a4cbd3cd0a3a095437749938bae10124c2c3bd078e1c3446686f08a631a7c34d85ba82b322ec0ac853092af1d7c151814d0d6a1b2c46349398c1e072a49bc9570a1d24ce03880b2924316c435146af8d6a1b040e5451d932e4dbc49c851d0d5e09ac1098211042a265c490928113252486151814d126a18241589327126e01d449080331266481c27785011309268e42189a305160a6470f84171c2d268e2d1898892730a8c0a686af126a09ac10a83cd0a3a2e1c49c493392660a6472349339ea63d642068f548edf390c14c8f568a3b1abc1358211040e248ca34851d0edd20fe7338e5d081a39e2357c99726de265c12d81a51346248c1b4861f0e061c5c389883f009e015435782b907760e043f18472907f4bcc0d280752502001c01989ad172611cc8af82e912660e0441f49ad879a24724d1c99704b605ac15d81a513220e041c482bf01965b5c1e680750066187c386871303960dbcabc8472932f09b410a82732a3247e4151814d079a24e4302891c932b4824b2f8d67051605b24c9c9210a3d26467c082ba931f18242dd498daca64f0a4c5c01502712626796828f1c0d260e7ab828b1fb520fe1458299107d14760d2839d05a60b5428e497189f2143a4abc2a3029a0f34143885512ad24ee2c1818302ee24ea1c3c38712df024c9f04957870e07224a1c7030e1a072a498c36f123b1aec36681ca8a7b4c8c142429b92860a6c6d6840b1b550a6e209841921250a365c3861c834b06940ff891d131206947179125000a00d45018983131224740d29125000a280c14682630a790a3648e81a5224a00145018035131238bc146897112ae106c4b7428d923a06948928005140600d44c48e2f051a0a6c6948e170836387a29ec3cf0a7924760d29125000a247412c8931123a0694892800304b24bcc81c898d006a0eb4717898b130124764c681a5224a00d40028003075a38bc1388215131e18bc00c840504f6482427a8609123a4f824c7c98d034a449401a8271042a000c1d68e2f003210149e69208931b06941319125006a0eb47179572926344f489d860927c206ec498498b931647e415f498b838223944904989840a06924c3d14d0a1d26166ac89fc9307255c4b894b708320a3c72849819b3a4194207906692ff34b471e840f1c7d25f68348d9d083241924bdc1b5038e03b24bbc0ed038e55f24bad4bb0a1d25ce3b6861c900f0b0c4038b4f06a6290a4b8ce4b051e3f7a4b7ce55051e3f9a4b6c41b19bd25ae49696e5285e181cb694969ad425694857840d213d259e7f78ff482db36044b3816d1b05259e206840f1b0d259630e86db0b75258ea46951292c30b4c4cf4945914a1b4200cc019128a424a4afc83b2cbe36d24aec76d0e8e18724adc2bf118a0704047924f050d256604a93ca926b18dc49a49579afe0a3c6974939927e186229ec53d051a0a6c709492185aa29323b7c2d52a7d15ee103821f0b0a0ce43b685ba8a7b38ec1478fd6898b15dc2bd88bb0989108684c8421212d083600788b4834b14f40d2820d11ba53143b748dda3ca248a3b7c1a5041a14f409089590ede18bc327913d2276182449096d08edf08340d293cd0ddf47e415d4297837606cc0cc420d8a7a069410682970c5e502ca1a922501c6255214bc20d0a7a06948fc940b052e50d228ac7330e521b4214bd40b006222d41e680e3245a5b443b7815701fe3e2430f420d834a14f44ac85d5041a193c4ab91ff052e02c428a80cf05624ebc37788dd127108364ac85d5034a0f348fc86130419256629e91ff052e246ea8a891b1aca10747ba491b882e10646b74189831205f40e448dd852e2374146891a8a2b18bc090920b11925b440a9851492af048406188c90c5e489441985152da121de06183cd0152054c987857f10ee016c42a88ee92673a3c49949558c5e502c01888b5079a0484b68876f02ae216407f8487072e1ca4328495191d23a3249ac73b0e5a05ac3019603118e1b4229ec2970a7a0eb46fd453d852e0a6c7b1853d01d2110c4a8492780aa597ca85453d92aa249c14d8297034a0f340908e030a7a37f49b78d27126a104c4ab8dfe8a7b0a5c493829b1c0614f420c8d268a7b0a5c493829b1c06255429e81a5079a04844ad862f129e25624adc121128e25669799455081637fa49ac297126924de1e6893692ab0a5c493829b1c0e380c20b8411083a37f46ff929f1a4d24de46489290c31249e14b8927034a2554979853d0c123d8c49b8d6312b2186a49bd45526de3d7c2058f5c924f0a5c7b38f63124e) (q (ReplayFast.packedGroup 6 0xccc0d294c300ee141428191270b4a268c1c48c2b0d7e247228ec76d0c310b560798369066601c40ac834905aa1b3435d86c707ba1db428e850111dd1476a158333298601dc893851d03c603acadc89891086105c1d3451d80ee290416a8333034a530c03e83c70a3a472c38b870322be556c2978a3d152a24d20acc0f3034a1bac0ac876722ae485a2d1d1f10da21a5c11341598b4601dc07986eb066605640d248ef80ee29045bd833300c601dc0d2839d058653ec5b5435588d60b0c5ac415987f60384071806f006247fc30f870d0e2e1c4c381835511ae1b44aeb85a70e7e1a4c3488df1122e59fc13593af254213940ac81010955227616a94ae8ef3029c45845a3a3fe03cc375836906660694a6180e101c601bc01886c70d761b343c685a30ef20efc1de87170e06029c0c6871f0396227c8e5477980de0f2444e81c90e7a23bc8e545a381c2038c03780310a02168c1df83bd0e2e029c0c6871f10c5168e07080e300620f242d18737002a24f48e543898c220e22375c0772959198e40b84ce8b47227442a81c886731baca5f40f380ee51dc199936f0b46069430f870d0e061c4c38b80f3066601bc0b583dd242e072c19c92a109e10ce60b581cb00ee09ac25282270672261a2d1c1a50c3e1c0c38b870d02d60dbc1e581cb0d42485c28744738cc60a2c14c8e18857b168ca9d95431ef503ce8ff8077066601bc0b581a5148203cc30f870d0e064b44135877906b6072c252907f2af2089a079d1ff066601c4037816b034a0af430f870d0e261c0c1b783cb039655e419a832f01e611ca123c0312932091a535c8fd06ce2172521cc430c31279e2e380b2931716f4340470f879606e40e0899d0e821ed452142d385a6436a199c70f00ee0ccc9dd46bf94061afc4a9c00d131524262eb84070d3221ba3f2d12504d90e9e535828b0532385a1c4c38905050cce3878011074e01dc0d289e7066638bc95087e5224a000c0028a0312121d843818b0b0bae2da443784070c5a4ab2484c077034a0ccc89280051406001c00192a10fca38bc4f3870f00220e9c1df8b0b178a187443d84070b62219c17686a10eda1da44968d8508ee0a3c69b433393ce0e9c03b81a504da09cc103821f12121d843818333094a32cc599490980ee1c3c139826d13ce00440d283bf178a254c9e7887b1212219a4c4c98905160a6470f4a4387360f0a4f3c3a700ee0694102826d04e6081c10f89e70ec21c0c1998abf094a061c0bd85b693cf0814136827300ee1ed41d381a5078e0efc0bd91ff14862424404839a925b0b4c4f3470f81d224b40f1897b040a47fc387486190c21942496c0e900ee1ed40d28b4d074e0f1c1de87750ec21854419892d0ca222dcb7281ad0e76584456d4b6993265bec2024953a79e254a4c2c3c7077a261430a853103d52d3655f80e896971d841e34b1782d607aa55fd31f074e01dc0d2820504da09cc103821f078e1d843818333122d20263948808932b09cc5e5827092370094203470f948601dc48d957d051616a4a018d84874f01dca5e8b17295a0e9c38781a5169644940028a0313291c3e1d38077297a09b413983330c3d0e9e3878e2f00ee52b458b94bd034a09b41398207273e087c4a983a7157e4e74370838106de1d7c2528227001a1f8c40e86af2aa52afe03b94ad162e52f4136939f12a60e9c55f470f80ee52b458b8021297a0694599870f16992d3e8928003000e4624202470fa54244949ef8005077a280c38786f0969b01dca5e8b17166652b40d28b4b8042455c95083c71693078c0cb4b3380ee09b49cf8d6705322a1258bc20500ee52f430f826d04e62c5c199c33303492c5e03b939f23fe290e03b8d6705161ed40b6499587960084381870d254247e49ef81cb077a1bc419c832f04e10cce381870d0665215e25285b68f231c5c521470f8b6a215a382c1a5073a0b541618b6b0f222d3228eca4105aa553a199c207043e0ccc1b4816b03950f8e382870e874f4f04010942d03c656e42d485b680ef14744ca8b17074e44f491291c90c5e083403b803107c60e344d144898ec22bec3818488932b265458bc51d1246514a4cac3a7241244f4b2f851d132a466c8c28b0b82da0a3c5424995874e44f4904965f132a47fc4a9c95305320a3c4c48663082a356a57dc62f054605341e68add8c2a1d843818a8d8a62072a02bc3cd057644b402b8a8c844b015c1124adba34a4da2106c00d04192b367ad8f43060a3a12542ca851a66106ca784abf878e0692548c75f0b4d0e9e1d396f32799272610382e093834e3cb0246d9854605341e681cb057e14c42ee8224874f0b4428e81a5070e0f1c1df827d0c3e2f1454783810a3a272430f862f24261474b7f91fd0eca0e9cb5b82d313821b64b774a8f854605341e680c303c647940e4805b044a2164054899c937718bc151814d079a1d9445281ca874f0b4c4cc96ef074e26ea546c4a50449272616989c8950f072c252853104492a1672c8e63082a34c2541c333039529aeaa38f248cc737fc1478f268a3b147433181a52de60efa25ec4bd095d294625784c11f7d290e0d981bb1b65254ea76828b1312530469340d781ae0364693828b1a51198e28e8953227a085490581bb0c5e0a8c0a683cd0cc61d84378858510dd198e28e8953227a084410a8663280e4b449058057244a) (ReplayFast.packedGroup 6 0xe742dd876d09131a24356424786664eec03b85f30c9a193c00881a5048e0b4c4a385110a1a4a4c14542d38b623032145c3552559091e0ac8333277601dc2f985ef00e600442dd86070516592c123428b80e6210c1d384350832110c69a424785a64f0a0acc333277601dc2f985ef0c9a193c00881a518560e1c3048a03252256e41c485bb000a003400a823d0b7a1704956869b0a1a04e40e489ad07e21392039c1a5066612241e6815900e6056424480770c9e069414585fb23b2174412386ca851701dc0ac918506661934244940b007a0f340d294630c9e004445886bf0d6e59344608abf05164a4c1684159834a0ccc0ac9463252602c20acc0770bde17cc0d283330c9a1224a058c61007a0f34a31864f002214444a385bb02b21ebc3b6415980ee193424485f30a1e27140d28333040a0564134940b18c20f3449292ef0bde004446482b113ea25844c14b4d88322ec2244c33300ee193c0d29463169a166c4968477066612249dd4925a3fe17bc2f994630c9a193c0088b4d0b36144428784f509de1db449284e4969b061c05842478e4e44f2039c03100e6091a442c1c1226a0afa168c33305a22212049c0932915205e143965d0baa595a123c817048d1afe1e686bf05752c2e585836e96670e0417585b119252c2e13f83810a620d1a520c5f306dd271635092e6928f16f44e249239ac210647a947af8a1e1a841b74489866623f403b85f310ba06941ce948712590566930936f02b10d562f7873311560d52199c3330912248ca5e4489928e0ccc03b81a514820f3406195d523ca18bc5c380e901d61ebc24481e307852b6e04982869483251c074936f0666251c074838d29e64c8c50180f2893312642bb494794820ccc3ba8077034a030c5c3959b057e48b48ec87271376251a55fc5ed07a20f9c1e14a41834a290454ac18d1381290603b8333297a193432781a50eea461404d91ff0cae23d42f68a41127e1872520c1a500ee0ccca5e864f11ea193451ec6050e5d26161e4898493d3531c41948f5acb617ec47a861c9347038407b885093131bfc300497190f60e6a49ec20504d124d62ea85b685173de414594e486ab08f41e2433380ee0ccc1aa893d24c224d435b86c926de0a3c44e493d86aa45ec03b8333034a1c1435b86c9113b1db430d47058bea1ffc38687030c010d56199892306660694520893d01c6187c8ab870d0e06166c44e835523f2169c23b870486ab227403b81a5073a05ac5b785f50ba659fc1aa9486927b081403b8333127a1b3c13482070c26087c4a6d1f90e5d05c601c8170927b0ccc49ac91900ed2306393808b2ae21cba458c3cd241218e435fc7270e5d0ace159826886ab227424183548cc7230432b8100866701dc0d285f30bde05ac19986bf23fe198c0f18193031a05ec9aa871f0a1e193c162806f01c2072416189710e060c72162c19326aa143c0bd818d014e02a40f18a892afa21f432a88b103e607dc16291989163144400f886f291a262c2724663866601dc2f9816b034a005c287850d13ca0f1a00bc64f263e4e3c90a85f30dca198c9aa8c1112ba13e400b4663a63e4e3c90a8c090c9e005c4b886628dcb4c7c9c7921512f620cc45896d70f6a261211ec3c9039608f437248b18c9e17bc40383c510722532403c87b063a22e4350822704fe48923c6c87b25591afe10283328cc70c743b687a686670ccc07444738a1e52ec527433380ee17cc0b5825f2dae01bc93081a5133a0ccc0f392d926de1afc81c80f2866701dc4ce85f302d6097cb6b826724c20ccca2a8f172da60374403851e866701dc1ee9261034a4dbc07981f50712182418e88b90a1d03ce23983a70816210a03bc07701e64eec0798077297a06943318333006203cc991915b26aa03cc19991610cc647fc03b87b5071a408235fca03070e30ac05f81c88cc703cc03b8333071a45849918a030d7d056604d94390cc6318432b40f381e60ccc27981588cc700c4a4c94390cc64a02279c031287202ba25bc7e325f90b5602a81ef8ec224240e5415981e60ccc03b82d5096e0ccc42189890d7e105c02a93d9074d03ce0ac816b066601bc07981a503de038c07086510e621da41a7c7610a1e0f1c161c0a72bba22c20f7c15902d603ccb7181ee851f30ac14741f993d207220f7c1a5078e0564199807101e607bc0f192310e561da44ce80eb029f14440f195dd178a220ca1794d7029d07be079815902d619420acc0f30eca0ccc038806f00ee069416a815906920da4363893503f2038c07087b523fe1c5c2cd8651049a1d0c74481ef0f1a1d94328834f001507be0d29493039204949c781ef02721404279833300c601dc0d2839d058654ac7ec94fb147a2d821a7c743014e22c444f834f0a1107e60798077066601c43b282d502b21aec49a893d01ba06943638a030e2e1854948801507e2556c1dd811921b207e42208443130f10d4738493d8666069438183f1051e072c74486be851f24f4145828f051124f6617829917a924d607988ef8eca2182375c76500de2da235fc33326de268a0acc2d501e61d94199806f00ee069413585a30e2603cc03b833300de1d9416a826b0b461acc0d283bf047a1872079c07728ee01dc0798159066601bc0d282d504d6187c38687130b450b56968833282b303cc199807102b20da416a81e725b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb54147935511da25740e4834f09f2248430e42d5808631c41488c30851f0b54147449780863cc41488fc28847010c79c82911f950e1e0218a4f20050b56495911c85a3052c090942b055a0b4416a8809070e096c8f280dd25225b4c1cb82e509120e9e0218873178a50bc818438782960ab416a82d1008609ac10880dd2da60e9a1aac04311e50b5612f91e5125d0b461b782d0855b010c16a82ad053a0a5478f42ad80860ab2168c14b05a10d3e30a89e51172143219bcc2b070d0b560218fc485a3293c154c0432006389414e8f3084eb185442f8a8c8297052c13a96b085171c0c302861c84eb4b440a5c14b04ea09349d782a884eb03a413a8387029617cc12686eb008621cc818427582961d942f98043133a47f4af487d101ba078c1e3871710e60f4a0a7c6950271052e0a782050296053c13a9225051609cc13681f3040e087c4198a89101221f416887610e261c5c244865105424d54195839b111a0ef405380a92712007a168c207043e21f45e282270656507a145c14f0516187430382a9a3fe010c0fc83d285171934327814f23fe052c4bd85ef058a1c5c9aa814b029e1934372850e8297053c1028071029e524c13a814b05160384071806f03f24d5415486510e620d3a154c1f926aa0384071874316da0722145c0e101c601c403783fb04d6081c10f8809244a524c0e4828b0ec22f1411383370e1d0a2e103821f101248941508741066e527a0a5c14f02964d540fcc1930e89052e1338275244a020c4ba8071029e524c326864f04ce038407180430296187430286072da607e4645828f192d052e326814f23fe099c2f787130296143c2888017031a0d520a5c0430552052a0a7c0e925a209d4021828b1086053c3b48c8726aa19449c686032dd20cca0a7c28b029e18b4918865103c62d2a0a7c2d504b60a2c4ce836f029e07dc21182d0829f0b5413a828b06de26741c3807100de143c28886a10cde12241e3814f0e8112263b088b685ab0a2c1358275244a0e1c40483fb05aa010c1d3c87307110b56038806f223a18b4062939f05aa1d041e34389acbe40c21c3c04318e24a145eb43558e2e21bc24a84e48543081c10f82272df6245a145c275244a010c133808310865c0c145936f0542321c05f804327960cce43c8443086a38aa145c2670bde26741ee864d0c9e4474b6992312d263c5c30381e305520a2c2dd42a18086099cb81884312ea0a3e7ec835306ce118c5ba4275873a010c13a828f01361ed415092f50f6e1f7419983550692030c1ce804301da07341ea4355851e1ed497a833306aa08141394355851e1ed48f292f504260854b688c2b03ea201c28743338f6a030c045860900e2038c49b428f81d20a3c304826704b64794aad899d06de27bc168d6dd068d0a3e074828f05a2030cb7980eb03c60f1a168c06f051e0b44169d2d104d50b46304955b071230ac0fa899d01ae0a6611396eb122d0a3e3048c2b03ea17bc327864d0b7603a412f96d7071256e49568c870a1d09fe06187bd06dd091ea32836e80ef038c4d140438666010c03b94aa834b2544474830f1e0901de03b8043034a09fc12f82470ddd0696123804300ee0ccca5681a504ba1bba0d2c077034a010c19994ad079a1c1414782690c262532147c24700ee096402186ef04ff010c1999476848f010c9e641598bde193400885bb13ea181c41d40f389ea116206bc531068501ce09493912665010e0d280432542056403980770c9e035c14792092416210cb2681b305a203cc26f859a81af010c950815900e601dc19985f3048e44f4421825d04be084406b424780ee17cc0d281590c9a0ccc008824704ba22145858990848f01dc199801102b217bc30485bb04fe17cc02192a100e619341238269042244a4527876f12fe0a644914247841a4bf2021c15900ee1934327833300220694021828f241644f40e080cb0baa4764b24857b0d9e323a021c159066601dc123936f00e617cc021913d04b20974108884301af552406b899e8087069403b83330022056412380430bde18242dd827f0c9e0f3432685bd0b0a4dbca5440438c9e19341e685ef0c1216ec2c283870be6592c12c804307ea264489d895b0382032c24b424782b201cc03b864d0c9e0ccc00881a5048e0a3c904920b227a59340e080cb0baa4764b24857b01e6592c647428f8c120a3c38189ec851f0f3432789bb0b1217ea123c15900e601dc123828f24125934079428f80ee17bc2f98159079a193432783330022069430485bb04fe0b4c4a385110a1a166c0d8865484ff0f34326864f2c9a033c976878d2c51091e03b85ef0be60564326864f066600440d28259132244ec89e827f047a06cc2dd88b905a6166c2874159866601dc9dd85ef00e619343278011034a05649509129051e4fdc1238843074e1104221858e848f182450192912b720e242dd8005001a005411e92ad0d3624ec08c415986664eec03b85f300e6193c0ac8355048e06d45358489237a166c4968e2f08ee210a244c07300ee0a3c5dc964b169a33321aac333277601dc2f9807304ce50e453588d8848f0ccc9dd807711fa17cc42e864d0c9e00442f181a5073a091c8de86ad25260d54244831c8d5b01dc327864d066623f49dd85f30d5a16c40d2850f0f4e4ab2356c33300ee4eec2f9885d0bde193c00885e3034a) (ReplayFast.packedGroup 6 0x260c2f686cf0d6e53cc20088db11aa261408982c7158208f4a284985881640124c1c7650ca225fe08988748aff0b1c4bf8bc50afd25fe5758adf144201aca4b457f83c6489406191e52cae53342bf93e0929b0b844a6844b03b22bf45a0806b025249b22c7c76503c6052c170822912aa25f4a7986cf090e562c46a4487890e163a4bec14b0ca22586089895b90e621d24aad231223a5a4492b41a783c6052c170822906d625544ad935525ea1da40d39319233a5abc4be8193246203ac07480bf07e625824bec22920063e848358ac10cea56d24adc95512b608224aac22902960b841b5876512aa4d5498c887312fe400c65f897d02264584adf87b1119a4ed24bfc87303c6064c91880eb017e258621693c292ab052c170895492b7052c5ad82e186c60d445114209829628bc59f8afd05c2081c10491e515d524ee49b893b2a4125565ad8a2f15fa2d04094875100d63d224a8c93728d9253e2de8682828f28845178a27145a1d740f0814691a7234c517494d945e24dc8e1493b88ca289a49bc54f146924d686e8b40925f1d5c3a88b46925b28d41db8a0891a707843ae8a2b11a6288248dc0052d45234e97d8a26911b0ec41d78a808d7f2ac4508932b15591ab658d950f167d16ce2d983c68cdf462c6cf457586ca0d8c519453d806656fc08d44a5840e08841d3c21f09490e56aaa935b0f7d0e1e2eb891a866f131c446428183b2234a0a5c14b03fe0a0216ad0c721823982140c3ad066e47fc1ca86150ec215d4090814b00863234140864d1256174c2c48387223a1b7cb054281866e47fc140857500861ab2140c395066e0a048ff853d05aa108c35f83a7223a19ba495c93f0bf51afe21191ff0ec21944316866fa75e1afa29ec33723fe0a042ba8043203214f480984172b310e561d6857500860e5419b91ff0cdd1afe02186be872b052c1ca853d05020b543268bc50c3a28f42fd453d866e47fc2ba8043191a0e9c88e93af070d0e9e4958336872b0cdc8ff83950aea010c1d686ac872b0a041ca82d5066e47fc0188043178a0e9c818805505850e5619b828123fe15d402195992032105c8094281866e038c2ba87b50502479219bc0e90aea0ab430483370242052c1ca87610a7a15d41ca8761055a052c8fe9323140514f6326894f23ca3e04474853c872b15d49e782ac82af0e640ab88cd0729245e1e58859003e0724081834691df37ec7b184451ec923667b689171bf9223e73482931fe1201e50d8353158d1fae1a98ac4886f111421b84411cb51f4672e82931fd515d63e8880711de1fac2ba88070eca1f444bd88331512194443e862d16d255923f5c8d90aeb03a440387030c2a26ec3b2814b111e078c49683cb0d2e169c8e8942b133a03ac1a393df0fd602fc07d8574911f201c381861513761d940a5892d0d2e169c8e883bd133a0d1c172888e925b201c38987d102961d94b6f9368838b071499c480790e6201a492c1c506ea4ce2403c8070fa2010c815467f8b7a19fa491c4470886344a490cfed0526398a34ec69d0bc1245e7b68e0091fb570c84384431c8923ce7198f4105263f42406ce252016110c802480791b220344ce862f0296474439d9323103a201a460ce2d204a111c81d480d8fa219443b08bc5133a50acb6f814b26462034b53924d151e0f1a406c14b101a46fc8f28a028fa31f44460897b116123a645283d09183230446cc0e323fe052c4f4803101364c8caec80b3099e063432b48c187ba1f44458c64d05161cba442cf35205a0c0c7fd485d879207223e8c7d102965aaa3e8c7d110ba063404d864f02962214327936f0cae23d2442c97b11e921763e8885d0c9a27a490a938f130a0ef242ec14b2da21ed41dd8afb23ca4c7cb244807ad4e20323e8c3dd0c9e052c47a47b7807216723d7d5570f5e107420c90768f5f367c20b8da6815b02b428747a7a7ae4c8c42c96a68f1b40e420080030a02449a3b7c1f50bda1adc397823d05071844141470f879616ec29885852b811bbe30881ca8a7b03a4b2d853c8dd71454aeb85b88dcb0d7450f46ada03a363c20d9012851f4534527414b851e052c96880e885a3086413a428f840a052e14782d1029617cc139826d06d2081c10f8833151257a4b31887d0915052e1d686ad051e09b40a580430dca017c103821f0242597c31696d31012181c0f7861c8dcb40746c7841520291afe35f8f37086a3cd235fc04305223f2421a8fc68d5b0b440a5828f23fe17bc4bd864f0242010c4388d9303ce143c27a831d0eda22ac30e466fa032363c20c90128b1f20cc103821f03c6510449a42d181d20a3e0a58043051e0b4412691ff275e163a168c14b055a0b4412d91e501ba0d54439804306650e26799901f06323aba168c14b051e17cc037812104d657a4b31899d11ae122c64782998cbe002a147c07100de052c090804305a2038414791ff0532096c8f287b52b320dbc1e5874124320e1c21184171f8e0a4479a42c381c2038c88e96d327260b0c90c429985a20a3c8ff80e101c601c4037814b0242010c1358207043e0a0414c874124325b4c1c44299a44a081c10f880905310a064aa8280851f0b44070807100de052c090804323fe0a3c1e587412432163e1d68387a032404c21a9016851f193432782d104be47943da82670bde03840718071029604841c38423092e)) (q (ReplayFast.packedGroup 6 0x14842f985ef04ce052c2d783cb06e24d540f380e923fe55f403094d302420f94446829a87cb456437f8ea52aa90dc629085af079604942f985ef04ce178c1a4814b06e213341f2888d16b50f965a0851b167d0dc6544883301d2052c0f1858b24ae55f4ac583e506e2154ca3a81db073a4a74090868912c61bfa2d7c125148214822c7c10b104514863558124869f288c93b8a32824b04942c7834f07960ea63b080e910662a2440486510c5a21f44c99564869f04942908375101201a40a58ab70b1e0ea453283b906921d942d3834f078e044c80c841d20390ea62c781250a420ea22a9c59f16810ea6034814b156e01a40a581e324ae2aa446591e501d22a2440496df01da02a43da93af068e220c16f848d020e2a9c9de83a9155e154c974837c8b1f04941b58521ad6209b2163c3f72811049609281cd03ce078c33782c70ec2185432896e50b1d0b1e0318349029614842d782c68a432cfc2908b408b5f24bcb7b85212df9133651782c7925a2542092c2c707965b7c33781250ec2133432896e50c5618b41ba806f00e210141f890308b3f0764290c3b10b3d0dc65a383b10d590496163866f06920dc4130806f00e20b0c092876912f904965e2840510e6501434096df1012052cac583e50a4224bc0924521967e515c5a04125abba018c8f2814b256e49f4085812502560d1c29080bf1106280c2468107077e1efc2b8839f161114861e580eb0e82279a1f2ca35145e0ec449d42c3858648c21b8c66f06e90d3e034814b156e052c0348a11263a1f6441687db0f0e1d441d886f91556141428086be858f0b1c1b742c380e201bcb69862d243219447cc8731178a0b0a163c2c7049a57a40a58960858f0dc43b2814b058e19444aa91ff12fd0b1e404814b07ba50ac91884cf06e21d9432880791326044c01b9030848b08ac7988d61046a3c42118c62f1b2d08ae1228521048208fc6ba4223991608ac61b41a7870a0baa05cc05b044501a616382310ec201a40d383cb04522a241a7873b0c5618bc05c81e7059e27948fd957d0a1a5aa41a340b984520b1c0748231069e46140a581130c5e18ac0348761248a06b405c434f845201a41188761058e2a240d386510b5e596c8ec85312d4d0b1e118876100d2069c1e58229058e4bd416789e5069e4744744850d2d5255521a7d3550ec21944ad8834f0e8d0b1e03481a704520f9401882c70e7618bc8e88774858f0f9401882310ec201a40d383cb0452052c328936f24c23ea430a911d22ea4c8cadf95b127ae562c45a80b30a6253bc3a383d30f4e0b1c2128fb704563dfa163c2c715d11e9e1638ae287cb052c0348229034e08c4ad893230ec20f2c4ce924507ca19449b792612cb64764298958b085e1d1c46c83d304563ebc70684471f751dd61ba884a87cb0dd41f246ff814e02a400f4571919e3d8a118c229046201a4b5542318dfe01a41188229178a2494146857101691bfe118853d8ff208a40ff42e1870a1902118cbc5029601a42ba822922c220240d3932305c208c492693d7244a2e1c01b803300620a1ca1583970656319429e838d20fd08c6114806906ea08c2170c1a72dbe01a440f82290f4e00c44ce96a7249a030c17040698cde19340d3869707962194266866f0bda08a4548893f02421dd437f806890cb0dcc0d3453da206400c4808eae86e71a5c3b283cb12e50b861e38865077d08065e2924c8173562c10040698036052c004888900d222b408c80b8841304d43bc41a7845208241b981a702960b8429e85e311aa0b1c8ec91e515de2b7c510806b01e923560d3822904120dcc29e876102960b84805965b248a562c9aa82cf237a10ac40bd009200914f63b082292de65abc1184209834e052c1708229102e479410494f30d9e2354361893526aa079c2b689e512aa55fc11494f323ca052c7c9894d2022256cada853d09823ab249ac229102e0824a79814b05c21b3c46a91e5126a0b1c23b8aea926b08a440b820902960b840d386cf0d6e17b4645894d099a56c4326893e91b7562c805420984520dac11841a78452236c1b981a70296082497a87692d5e08c42f18935058e2b045778a6d15be074c9664935845208240f3814b05c2236c1b992f50ed25abc4aa8231201624d44a6c22901d24614ad04935a6de5154802840b200d082646d81a7029608244a6828d1269260e98f80e8926b0b1c1148934929b08240a588db04520dcc1708477201524d65608aef22d229b2104c8db034e052c49a8208920b0edca3a48db8eca069c0a582e10452205c8f2894d03ce1414281895512fa17b436794f30802235446d840b12b60b1c5608a6d14422414572495bab420fcc802494d8452205c8f281a702960b844a68229102e256c118814b05c21adca7988d5034e5684ad8888d19161d940a590032c2a2afa40bc76503e65abc912862f170e47f4474881692b71b3c337494d858e3c54560466f8eca052c32881130b1f18b44ad457f988e5b4a0d3c14b05c208a40f181a7073a04842c783730afe4d5497a876926325abc8ac895510e608c4b2d842b278641bc05380a9230a05f40c7865710aa23540e4858b01c240e4337840b11b508c611482308aff08a40f189550b1e052c49782e12b1615fc4a64231a9e608c22c7c1a7073a04840f1814b05c208a43b2858f25ea140cb57895510e6) (q (ReplayFast.packedGroup 6 0xc647584155890a0552212c1a526ad08ce1198e9a87cb0d1436796a6867f0d0ca70885881af035c0f9833e80c310dc03043a9896612f4867439f9b4609047ab421d843a44ea1b8c35d06b6296a14fc8fd053e111471e435186b60d2c525434f86a62dda173cd6d15ad0b5608181c88473087c11c823317550b4e10f8c8b046a2ec2163c7eb143108b610f822d046630c2162c36306a22922111c223043d020e030808282b700540ad93f2858751bc8f6429f91fa41d2100c34b06b628520a5c1d30295077e174932f05d5052e3a891ce828f1d446e7919081eb22ec33540839cee438421e90c680d33efc52891df095d018616a90c1130d005e0a58147035a01840a380f500d2020c00b814b0bde193413f829b29760484444890b233223ec1ce849e80c303d403485ef028e020c00b864d10e6077c9aa81e713ca1c5c03083a90a1a04841468ccd1772102c66341df810603d4326814700d217bc2f18017029608040ef829f2b163334161429f81ea19340a380690bde020c030850f036a0a320efc1f1024223ac485839d091d01a6034814b03be2a940a38ab5002e1d5c50880f50bc6020c3b092451552317c55691d92975077e0a580691422051c55a81d901ea178c094829f251e20d4417878b0f8a589a07ac147029603d40d6c35d288903d600b81df07f606b4041876102961944b6f8489022618b46e4844f201601c4ac680f505ce4d544f2856d27d2517475641df8106052c00b80690ec21944089862d1f0a402a0d6c08303be06b2161c50f051b1d84437885f2559077e3b080172de619443158995073e0b4a0d6c147010601a40a58a11156a2a940a581d90eae1d84328811307b605043ed41478106005c034814b017a28441ad8146817b17cc3b080bd0ca1051e041801700d2052c0a381e713ca140c4398061035a17cc1d48aab29120fb483641ada6aa484c38888d6828f020c00b80690296051c2f985ed11962ac423b844b02261854666892a828f020c3b08017029603d632881130c5a236a05ec62b11ae077c4544083851a06b416280170296051c9aa81e70afe02f41d482c722b214342ae808301ea0b0c0ec836715de2c6c5988a7f0fe62ce2161c92f146628d45108a27145628245168a5d0c4e1a2c36a8425100a151a07ac34f06ce5632041c14726aa005c0d681e70afe0ea48de8069029618f406880f5201641c483d861d0c123f6c1618fa70106103c6d140f5802e06b40a380bd03ce15fc1d480f5058f0f2c3b494bb0d42453427f87bf03e6175496e8669117621ac0e540f5829615fcac681d9058a24bc1a781ad0bc622042318b12817b051c2bf81e7035a0b1400b8069029618f40688b01075203d483d900b0c3a2f143048fdb05863e9c05e822681eb052c16281470afe0d3c0d681e70752005c9aa91bd16020b1c2f183e506e203d21f2c46315e90ea681c945524b90dc620c841320d90d3e2318b1a858f563447c907109fe0fb4514414782960b141b882c70afe051c1a742c787ca28ba0a3c3a906b6288449b8a27028e24bc0f082c687cb0d9c59f4371869e0f2c16281ad002e21cc1b890710a1e52ec0f9808301d2368c207889520f50dc60a5857f2b150d3e0a582c5002e2c040d680690c7a0344327861d178a15fc304958b1fb63334805876d0a1e13d483d82c31f4e020c2438983044d0b0e15287a484032c045178371069d051e0a38fbd11a506b60d68017089e06b410081e70ed20b0c4be420184020d6c162814b06ba28ca1d4c37106ce11dc59f437188ee28ba100c37110e60b140f980170402402c4b5907e840306b41b89405075208640f9814b2b1659c4b6941ad86e208040748bc503590806100837087530dc400b83a907ca113eb58827287cb0dc41d4806f12290ea65e2822086e3005c16882c500d2052c5088ab70b3e2ad2162c2c506e217cc1b991b2873f089c029899486e30b140f9940500150b161b885f3029601a45088aa3002e0b143b2864d06e62a941a98ccd20163e9c3b794fc86e3005c16882c5002e01a40a58a110eca1944089835b20150b163b282c510c10b4613592d104e10b16034814b0be60b141b98aa4858b17cc0a580691422005c0ec85ed06a611dc558935503ce140c8de895508022ab4a44906d0832499213fc761040e087c0f982d0824b28e40e540bd840e087c029883300b5005e00b814b017a096c12e80e923fe04943b08651022609363168874824b02f4092966304fd049600b80bd04ba096c07491ff101220cc0a587b5024a441c1cd941f161e55ca092c01704ba096c07491ff029657a4126897e817b005c0f9806902960b145588125156e0dc464285d5053618bc31686cf01790dc63b08017040e087c32896f323a20ea2162c1e725ea1da44aa91fb0baa25f2092c14b00d228441a4932114ca078c4aa8aa90762527205ec34915460db45548ab1017a189c55a950f089e11ac1cf8aad2bde2a9c3508b1680c35b4c91892571f32486a00bc0610ec2049429085ef0be6099c1b783cb002e4d540f389e5059e15b4074957d0a1a4e3c3df95690951005e09285210be60dbc03082670bde005c090864d05370f2c3b08274802f0f2c2f985ef05360ef437080e90bde17cc439931f242a0b142028d9302d6005c28742c5a23a18b40f7429b81d21d840f1887310e205ac1624061824a) (ReplayFast.packedGroup 6 0x236a480c04303590a662058d4c820b134c33f4097812e0a64082876511d3044c3284299812e04143b28017002223a43cd869705321b42474c09704e2080478d48b1875a50c23d3c83b109e0334203448594120d4c537422d9746266a087c74f2b06043a097c44b1561025e082809707961e6c09e8697025e19343b2801700220f443204097820a17cc00b8097177208043618cd1045a0bfc18a8ca326e630da04bc105116204142f98765002e0044100864d090a1e9c89e860911d22284b6880968f4f17cc00b93ba845b08b41e68c8b17621064480893688e70f9c4b942c38816372a122ce31083634aa082c473048a09c416187a7002e25d408247a7848a010c78d4245848a03542f180170a1e52ec242804313ba266c4ec89cd03b61a3423b929c848b09143268017090a010c28794bb020a09a42f7803b015e003404384050f4d0916114918504891e9e46f94e6890b40142428d8c812f330c9e18585012e1e9a49bd475138512ee4cb8ecd09763b6a193c99b13ba276419389cc8ddf315c3778c92890b10648054105820a2ac424289b6926b0244218492f88f611dc4e14105ad9a0412496c091039124861ad8920924b0bfc18b8ebc92430d7453049158cf616ea485c79b04012406033890086cb0d8c1b289a692030b2c509423f847e092c6b5420186b2080232dc4e10cb60f7a47fc0a3014226c205cc3a7017123f60c780b09193597c200488981fe0bb237ac8c92095138e55286f5154d115688184551112407a117c5bd09c508ae1178245045649ba06ac0d528f2402a47dc5890b7523e62988344880352ec200935f0bb60d12476c0a3014226a2475c0170161236e4cc8367138d23562ea96c48d47072c2eb86a291a7010c8c948cf83b2545a465c31520d1232684583031ead1bf6924800f2d59196e32d86fd0d0919160218644889311247a84889861e3cca429c0ff05dd14a61ac888888ab440c801429f853e23f48384243848610bc29484550391213e4498458903f39e42068e668fd339641498fe8876f104420589208447135490b414b876e052a0d2d04f06023b82041c31527c501860308083044606923b7c7e910a50b1e38386fb0fed088e2238e6c841b062c0bf81c8806f00dc8c280372bb2015403d8031041a1d0c42783cb079a005c16388c90446207c3b78ccc858f00dcaec805500f600c41068743109e0f2c00b8c971192088c6458ac908da0b1a464ccab0419231623b847916f922d623b95aa841b01ec00b803701c65764267805500624c8c10688ed01661fd48ff83d2913b04840c69678912b005c46e8aec911b061c0bd81c888cb235c916407980f23a0216ac465163103fe07f82d48bc31afc30f44af8c5617821d4d45322764eea034c069095e12fc1d4485d8dc21622411c73f0e621b421d5d0850756208c21d8e408c331db437d8618908f090c215482b820603fc42e82ea8cd30dd4254c0d10951182e12184308b173ab480883051fed128e18983011ff111c63af86d0806f19a48b680368487182c49c4233822648b457641a59cba10fc85e40d192023a041878eba80f30c5c7a040378cd220ac1c6803724c201ec2e2936f0bfa0f74a15899d16aa1b0c2c593c3084a26741ee85fd0d861b24acd85f90e5e17544728a4d08e211b42818505242e0b1c2518233058900de415838d0cd2090c1a486e5111a466c01b937700f24f5c03d95bf11ae013c5bf80d11ad2321c42381a4911b01ec1ee942b133a162c121882b071a458415e888d061a3c0a446c82b04860e348b082bd047e01ec5aa8669103d22261ad8a1084874dbc121420d822608345764243a7860dd4363866910560e348b0807b07ba50ac4ce858b1416090c9e1458bab7e162c03d424386ea1b1c1b58b55048522062058ef88487090c40f487985fe0c547a54145828a076c8fb487182261d1a121c24311b20cac763447186b211c2437c8ff1d6520ae9b783328b1746e42c5882a906b20d479f4865ad7a185a430c83d1e71212e18c8eb28dcb0d641ad86e490930a94015480787ce250c0904471949a0b1c2388806907b3acc18c903e906b3ae418c90468d831c44521466187961a5c3b6458f8d821982055c58f015520be7169035087e40ea411d0851c79207e23c8463159d205e3af8944900b1d7c38c47f787962a323f9d0ad1cee058c780476f8ede2b223d3d6d90f4d1fae90491ad17011f3e6bc8aba8f4f4f1cb4a93a28f4b1cec3bac7350cd6224a3b7c2cd15720d4c50942c7942e0d4c56142c5858a0b1a3a6c4d907e517a6b3785f888eb1f3c54f85e914d100b6a68953529a211d401646f990fe0afa35fc70711391ab67fe903f060a3aca33cc817201519be2d886168cd3005c03d46618d6a188e3b6867887a31d941e8446788ce188a313c549119100ae149802a8b8b099c35545af875a567a2cfc3ad11190e9602183a48aff4d7446244bd8eb612f216ec0430e990b4e2a488488473010c16e422d84720b4a111c22d0445069e33381a68aeb18c441e40c7818e1fda167c763059d15b602185c48abb185400b80110b750e9e10383a68aa70034330454783b24fc2290c0171ef912f62f3960689533ab479883192021127e7408ea10526378a089c04302250b5e16b844a86670ccc243c879206a10f4716446b86260c5476d444f8aea423221bd02d1e6a)))) (q (q (ReplayFast.packedGroup 6 0x5b414a8a84959f24ec27e488981fe22224a2c40f1ded0bee4a282fb062a366a44dca030b6522264448b0d119916b644d85ac8c331ccc39486188a8b151459a46e7a69a46b414386e70a5525fe7c590f50606417a3f8c46d16e10b563f882d5167906960d28f4b12fe3d8a564c23d04e92b1e7e78f3e958b010cae44ac3951e0ab2560c2fb1d552a6612a8a98957f044cb5f9476957708449794ab9822651dc1e681ca9533441c055492392462fcc2208bee8a6f14dc59d4a1b9a362a62251ceaf09463cca466ca1b11992abe02191da927302c401c89388ae71db42b94871a04e21c40344aad8b6a33c2554d20b044a0aea3e8d4050d011b2e3e88f6e8d3f1a7c36540cd819a11821cfd00b1c4a1114806423f847e0e7a54ec8c7114a1b2a54cc039023d2a5e1d382268a873ce480c83131d65126626b83f482d305a454c8a9d0a862a5a07ac577093203d24c4c989154644041e48584931f1c44432493f927e3b7224fc043093d21f643e858091cf0d9c47349899f9a0b8a0b4c55102d11906361864091a71d8ca3546f98a921be2170c72905c118d61d68b0e87fb18d41fe460d8ea2234a270c4e12ba10ad630682b4920707dc481492b83ea263a483c011002e241a484d59b1255198e00d866290ef1cac4844823814e21da3a0c3cb0e811e362e9878c8dd7208c37547098e1226220acc01702b115ee0fb857a929703844a542e18e6a0b82552d46116891e56171879522012a8e1719117220102660dc81c1013122be457819a82a3256c0a891aa8fe7045c08a801e82cb05943f9401394f629f400989aa8a8b151453d49d3813e274a54fc113132251da547c609214e4a42546c113057651da43fc9d905b62cf2239c70b0e0211cc3a344238846406221ed08320e210f4721454194723e6a081c2ed05d6040c8d8429d90fe0a742a044e78ec6157c27342b5856a56e2496d67b125a5a8a535ca6b08fa11fc4ed4a6b93b2120459e4a61842252ea14ec29d0522386a43fce031e560a547b1471b8b561a6cae0446b8e3621fc896444989a20662171c44914d611ac1718e8688d70c2c1848e94889311242358f5b062e3a1249dc72b1275232e465966906160c3c7b148cbacd2232c7ab4a5d94c22972535c30d060e0c3c77347a38f462c1217fd00320220bfc7fb4a699dfe10e46f74a6194c23aec184901e94c30c2c1888eae94bb400c80883171d59296e07f82e882d3156c0b449e988b2116c39689e8920306cc4804a519dc63d9418c90b494970bac520c3cb065e1db24f8c83b08b618d420349a193e216844d04a3d9402020a51cce9706323c3a0b3c3191e7105960b381648973410475b84b9208928b6265958694570bb43b74885888e2212513c18302ee133a05dc0330175220620b88809447001ca754a21a99214324fbc47908c611ec4fb4385865e0e140e548e191c2117a346c68d025253d250dc3c905d1285e27b850e848b09147144a1584da0dd2036c763242d009e013806c942726649cf4a1184ba206a505d6290196033c20149ef8a060dba4f6c85906dd27a60d9859a82d315145cc416782ce05a46f549e58df61c1c30049c7a032271681f83151e7106960d2831305f63b123fcc7f906563a4c05549c38e360ae24ddc99926b526c688d84e48d531d54354496b92d642724d6c07d0edd26a6883876e819b033411349a792c23dca4d1c32b2751267e17e84a31e5d2666904965f05a6586415c4997807e4b5a4cac21104d926364c6921d20752636a5c8e29088238b24c3c627130b06ec0d981949307081c10f45b784da0da42db409181224f2a42cc95b023e216407d834687230cb41978391100607224bfc2fd1d1925f68af911709c9238606488e092f3020c678887892eb117c06496a2864b1cb4192416f8e5605ba34ecd770b850ff61fe869c8fa71f4c61d4973a0b210f471c496b92f2395a43cc87916bd25860c281790391256e002937490ab17443a34099813221524aac7ff18b614ca2fbc5890bed214e97c91170cce4c5a1c8c1c90722214a324c649119d25463949210929b1cac399873b024925166b882ff1abd24fe6f3843d1dbd055e0ab82eb161a1dca0abc39902ae06ec586888890f321e45b3493b8e661cec39f8124905720ac17645738bae16ea2b8d6a30ae60182041c57101063e1c18b8e8c927306044894533917614ca3c7c35d06962de2173c78f05cd24060dd81c7070d236e4ec809f14f51e8e3d1831105f23afa3d1cee705ee4142320c4db0d05009601281c9014a032400f4427811e1e8a162c47708f6276213ac0fb0c81025e13a809704e20b143b486510c5a109c6da447389ea1a8a213cb1d1192140c5654401a00a3894223900c858b1ebc13ac473058a17cc4808097058a17cc2f78269040a11cc3268769002e00446c988db079652ec13a8401126e1874a0284270f4d236e580899f0142203623d8e2c88e70b1413485f30c9a025c3b480170022081414f93c30c0e18742b4850d198622e44ae42c5812e236c00b80110ed2193440685ed0a0a1adc162847291b71b94406c64d002e236c406493782ba101c00680cd2d4620ea46dc8db012e461404d864d0ed2005c0589293031e1adc32b895c91b724dc3268017101b236c4064937acb6025c00b80b12456187246dd3bb25e62632162c3cb17720fb4162436586ca) (q (ReplayFast.packedGroup 6 0x50c53283db06b648d21edc0df14f6005c00e85592dae0844537848502525a720a1c2d906c60f6a06fc0df14ea050c1f783ed28ba01f475842cb82564c1a0a1c14314da1564165849a81bf11bc1fc89ab028629b416580df0b4229da1fcc14314da037c53b812b003a005c53e850514fe17943a984a114e659fc1fb836707f11286a8e846d0fde49aa237c50514fd050e1ad80df14ee11bc0a189ab0256007498387830f0e1fec3ed879314fa282caf492ef14fe549c539446f828626ac0ec80df14ee04ac5328a9906c64c1c3c187890f0e1fec3bf87db0faa0f6c539871d09da4bba0a1c1d901be29dc00b8a7d028629941b182d9119e1f6c3c381a382563b520a1c1d901be29dc095801d2dae08441038a6f090a1a3c9a087c910021e2ca3e814314e6018c92c40df81be140c53f40df81be00740d18a7d0ea617942ac82db05b226ac53296d7040e08440918a6e874307acb2e41a3802e26ac033876909fe29d400e86510bc61d5c0d140df81be128400b847b1355037e1d080df13550e8600b8a7d0bca0abe1b3864881bf075c033875706ce58d406f401d8c42044c2c68a7f08de007453e80170c5a18bc4d58a7314da28242ca806703ae45cc3be877b0f0e1ff43dc83a12a4e0abc5378a77040e52ec1a484ff28ba51c200ec58d14fe179423781130c4228240ec8367003916362c6846f88de29cc31684a188f229f2237c46f08da12822c6c58d14f61414504811328ba01f4759458d8b1a28242caca7b0a66044c1ad844a8ae329ec299c47d08fe128653e849b802e26aa1eec7550e9e2d1a142c2850b650cee01b80e8823f00dc076401b8012006c08f4323a5b2383a178c29f19861d1a133c90b0dc9022601b807107e202220e8c1d1059a0bc20e8c017187d04c600b859506a6238c00b859506a61fc45be408993521b0c01b826704ca097c04489a90262074419183dd28aa01c457a842526f2256c19d43dd83a20f7400b916d00c10f760e881310112005c5c5803704ca099c4d4825f07ba187c38b88ca87bb0f742f886b10d7a188c191c99d027a0c8a0e8c9a90d860744098803701120994133849a86770cec284449b802e2e2c4998be708490cee34a88f683a304c401b808904ca099c00b80a717160cec46587ad084904c64d486c30262026c4d4803700de099424d81d10e86552c32b967f117a2274280969283a300dc133825f135217c4098849b09421e6c071806f00e253fc0e8801e8943038c04d81f701e253fc428449b806e0994062806f0262038c00a809b0cc601c400d849b06f6005c8b6449b8e76227c3ba4131818a00dc4d485f1011201bc00b942b07ba197400a801b0c1e224c0988501093627c4396873b0c162cac4aa41318036224c00a80c501d6078ca15850902621284ac985330ae1183e01b89a907ba197400d801506f6183c2d8872f0dc610c2307c3dd06f622fc307872e8cbb26a401b826704be267409e832310a210a42e6c0170c350c8e0908017274a1c4c0e8c32303a10f8e9d68cd50bea22e4b4342798b9a09e2044c03704be197404492d9135217c43b386b707ba513c00b876d0c761472044cb1d014e2704044833b8d8626a2044cb1d0112038401b826508ba4dbc053808d0cba097c13382e3078e01b40f3809b0cae07242d983c70ec6222419d83e30226034433c4933926600da58ec0172b9a187a32ec037002e07d458d80150cba573468b465d806e07d458d81e7232a197258dc071110621440458c86962f116422f81c112592c4e0e5832f0ee528865108074961f17cc2f7855d0d012b7e12c8265012d21762dd885d1925257e0898db512be46bc9cf415595be05544e64b0d80aa4bf254cc0431531123e4e689dd091e266a1fec3fd051900066eb80011a712ba6b2b93e095335b3c5324a83ace605a2515d47516790b569798639150505c607482d502e228ac00b89c1031e187c54ad66f052928ae54a80e891372f9c44d417182e203a24f6cb250bca2c9a0b8c2d5002e00e4515812102e209744198a89138221f430f80a7031e1fcc0b789ec82e328ac16a8017040a27040b8861f03c6063c0368a8904da35148838017171621e2515ca9505ab0b5436782d51353005c48c49a3808653dc59e4949859a241a444c0171666513c44446f188f2118c58c42d585aa03a21f0c3e12a050b5637887212456078cb58801704da20cc54494411a8a252416a966f0b6d0b5600b82d5153209b24a4d22b0776268c57480aa8de35ac44a483690de24e3c00b85b51455252637896b1135209b2378c6f12d62005c4a4826c8de32c3439083bd0dc220cc378808b2d6209b4ab8891c961b1c84b58883304da0ef41b791070de208443da4721802e187a0dfc1bf0e4257d2585c47708f22cf2584c32b10552c161f784ff17d5155e53e855716492bc657882cd168915162a8854495eb005c5c54559808615622a6d61b0a992bae00b8aea95db010c00b951084f30a940268278900f010c4034aeb8086044c59296d72bf10b5602182d501052ba602182d521b125be4b782ac8f9f175c20342e78bfa2b8c17387cf201d2b8e5cb960c8467005c1194ad7ad5245322acd5fb14f9153680d90130876405a2a5c5590a9a152c5404807abf22c922accb410ab229ea31dc63b100d2a162d98392812b025421742958242217c402416d8032) (ReplayFast.packedGroup 6 0xc0c78082031f050e4e26d945900fa48ac5ff422583820d0c11243738162023626a808d24564a4c30f408d807202bc26a811b2876063426d8205011a4aec192808713ea0dcc2da897886e7135426d832525761d8413a8878811b00e4057808d023624e40e0943b031a136c10294050c3e5a044fa8373072625e21b9c11b1272187c5e294b306e628b2357c6610c391a3e7fc901f05f2400a17fc4d527d10bce17f82f30616009a2fec271142600621d0c72b0e661cec0cf411ba3e62e0c894809b25421cc408d87390e3203c41e486350fa5070e00b821f040e070c1d0820504da13f62c092fc8743070c08d821f040e46149b591290652025a0e1c1c3043e081c1e5858d2252321404b41c38be6005c0e18743038e1cc40da873f0072532c41d88fd0b36144428784cb09fa160481c411ba542046c1e585fd0402046c65583a1199e2ec420d96ba8bfb046c01b43a182361ce439883cd0b1a44a436183a10bf9046e10f82070d1e4e1c357811a85230a44580411b8d1e1b0c26d9387043e081c39f803904d2046c510851124564df2357c08904d11a3e9c386ae823700e408d8a2301121a3a357d5a7043d1a3e07180e10f6e260c194467f83562792324c7ff0c9217d233cc0c3023d198e3b491fc8cbb324c56d81948727054c42983928ca7282c977445b88b20ad422d46498d921adc28e462382e20dd2307c47d025d170e09080ff05de0a9c4489294854f16141534571912246c22acc953084d152e395832f119914ce49b843592ea170a16ace2f0721090611c87190c3908e63028964841f193c00b8011063a162445285fa824f096440d4049824e083a014d6092c061abc5214027a0ba00a48318027083a366a013c029004e15c42998328805300a482e804920aa10642218d9b1c720224b3a404980524dbc024905920ba47fc21c8e38809332ec8ff80e900221e62014d05d20ae102c82a936f0826366a013c0271b364dbc82a802920c2110482e4029804e366c9b79055005238e4024808d20b210d482e4049804e366c01890010a6641348ad83cf20a100a60138d9b26de1562013c0270c1e418a013c6531b360b5471c90010ae23d3c12080270f82152c82a80d307e244a40018ec9061a413412e8a11249218f41518238804f152c82a900105aa38e43298d9b01a615c47a782410eee188c82b8049004e44a4764813b0051188e2a5905505aa38e40f98cbb20ba10e43cc90588a970b542a58e3885ab19743248cbb0c46415cb2f8663226a09749ad911927da536c896888d0e4e102416a8b4b0bf9198e311905700be1754203965f0c9240040218cbb209a45349cf8a130c721c9c8a6872f1601188e20786228c9315c43b786490cbb366c329c25f006d1926894905508324172311d1ff20a9183e20e905c8c171a5c2384029805241322cac6cf0bf515c62ca809b1c5e41542b8844712e641843038c0c8b2b081471c4571a0a215c482683cf20011636044807a8ae338bc2998d9b0ae2418c20d90548ae3081471c82632336156682a854b88864172299c54b254614cc831454ba6de41740449063082e415229fc25b006d14ce82e8411082e415c94f905489db09840b844a5912a4eea250c1250f9d126e3b094528713446c3df81de80f30e244538078873721ec495857b0735067e0e583e925a6067a242c055013911be4928b111db50fe6915851087b7022407443a187964e1c25280968723098c56f438f802e476403d8096870f5b346c6437f960a597c04b435f89ea0e1a049d6d10126065a194c26b006d0826090820922210b5e114803703890b26363930c85570ab41c78012854f0e4441541db8e2219fa0d5c7610df61854326892911f506668af934d25fd053e2b788f103320eec88d4141a3fe12d2087c207043e07cc1f340df8b4e053a032c20725e5004e0098a08803b1a5c973401381be29ec0098a810e9e007453e84832ad9007606f8a7b00262a0400b89ab0ae2043c00e8a6500ca2a643a782c9035649d200ec14114fe0074af4410f828229fc1558a770d2a1d9406f857114f6004c540874f03b600741a494a1101e20b4153837f0cda140453a854b021e14fc36b8a7922c629c2155c0df14f6004c540874f0ae2076c2cb88110f0e005c4d5835b0595050606f8a7b00260d9c299859f28e9004e06f8a7b002629942998141002e0aac4d542a786be29920a0c01314ca037c53d853303b629f43ac8ec310321f840a1401387f20a9c53f835b01be29ec3ae81db2516112ca3a881105ae29dc009814114dd004e00e86a10b5e07ac00996c30ab10b5e945881128ea1d740ed812b0d162442153c35b054e1d7c33e82d70a0229dc1fc832914de1a5c1b486d08653037c53d875d251651d432988110f8e0bf492a42d78ebe0d6c06f8a7b0eba007445685f10be614cc42f8a7d0026528491a85a71022156453787c7079a030c094832907cd0a9e06f8a7b07b626ac1fc82ab14ca0a9c1ad801285570d8c16b42a787b60fe406f8a7b251620643f0875d135600741538a7f074229b41ad82aa87430f3405e8349123a51d437085ae854f0f6c1fc80df14f629d494588190fc22044418875d135600744568367054e0aac53b8a6d079a1854146894d042a0e821fcc0df0ae10f6e53a80df14f614cc06f8a7b002e29f43ac94a110321f84408878703b6))) (q (ReplayFast.packedGroup 6 0x61c91591ff13ea053c356402f802e02c400887610ade199c2448025802e00bc012804528e600bc02284d3004a0b5400b88fd28c617bc00880b1047250142b5815901050116012809b005e46f416a801711fa195ca3185f30bde193432780110a2214342cc828d008a257405880af0c3a13d4350817d0062182494d8a4f06de18d44c040458b8e13e44ae4025805e0b542f98017004a01141e5821f040e01fc1b7826880ff288c3d84045805e009426a85f30c9a193c02280fb12ba481446640458be61934327802f004a13540ed82d50bde005c00880450b7624ac2ae895d00fe023428686a106de4402046c191078901fe07c833922a501162f9802f004a13542868017002217bc326828d2809009616a864d0c9e01fc01280450b7a16143b74045802e004432785ef005e00942ae85bb0c0e0b548de88d9161e24ac326807f008a247c31a893f063225aa022c1af03761dbc15382e2804b005c00885ef005e4f4c38b80250b7608e4022808d2d960efa046c64f0be600bc16a87170c9a01fc0828025002e00442f785bb0472181c8de895d11b202349e18425061a0c3c534408d865e24c2022d4b102fe219c1e240258be600bc00b8011237a16c40128cb1008a14c4a3f404580fe0094017871702fe0e2c18e4025805e1c5c326807f0c9e16142e085f327a6005c00885ef237a0b5404680f50d320264a598109039a0114012818b0b3213120e6d4b325461f9ca1940998b82004432a87bf01320114951943281eb17bc00b801112e217cc1e0850d096a143a046d3d30b0a1c5c4b8808d0a660f042b09282811b16142de85c10d324ab424e960b0a465a2c0028015019252cc012820d0b3203d203fc02f05aa46f432b8bb90be608a400b808d2546087c1e483cd088634146248c9717864e8c023807e811b0f2c5278cc280ff2124640402f811a00141f88015001a01fc0e685f30bde1934327801700220a14182802f0b7624ac23584292072181c2ff822907a6010c0fe90b71fd609e47d79643044e1b2428741fd808608a421d8ff321aa103c13c8dcd04be3eda017c285002e00442f78239011a00141f882d5001a01fc0e685f30c9a193c1149405047a40e41af821f177230ac6248c9719f23204017804303f90d7ea02801700220a342e085070d3a199c030423d802a003400280170022021c11e88e0850b005c00885ef0472023400283f1002a00340e6864d13ea056404388e1280a08f60f78923177102360e685ef0c9a193c00b8011011a08e4142823d0b625014120835f08620e7c4fa84211076226449d8900873f16c4218801701620c141cf8043105d0e7e2a2801286bf193c2f7823d0b620a140e685f30c9a005c008839e847b0a1400b808d01620b5400885ef047207342dd892b0aba181c0ac8305108605a436b80130c96132c1e1816482b305640e3835e811b07342f98511002e00442f7823d0b76181c04681cd002e00442f78239047a0b5420f871f063a15742f9868109e10d7e18e8017002217bc2dd86070c9e05644fa81bb03660d7c44c441f802e00442f785bb039a47fc26b841f02b2123e0dd81b3032d107e1f8800705aa1934327842521b22904466423d85aa005c326864f0b62107c218808d0e3a47fc1f8933b000608f2046d129011a01821cfc6e31276143a11ec0170bde07342f9864d0c9e08f48ff8391016247fc04d8017002216ec28886670fe6195a11ec1cd0be6005c008823d073e06743f98510873f07342f98511047a005c00885ef0b76107c1cf88b9092a123c567471d8e3e251a1cfc1cd0be6143a11ec017002217bc2dd81cd0be60e7c11e871d092a143a38ec1cd0be6143c00b80110bde16ec326864f11722b3c371848f880a1874210c64d128610c4aa5423d873e005c00885ef039a17cc326864f0a0e22e411e83bc873f17bc32782850c3a090600b8011122a0902142c1cd0be614420e6c5f30bde193432780170022166c0da81cd0a1a0a346239293002e02c40e683ef00c107369498017002217cc327859b036a10843998285073e167c34481cd0bde178c16a9405016224ac1568013035a2d444ee8b4702e628ca1cfc67f11a50a1621087330c9e166c0da81af252617cc2f7864d002e00441ce83c70c2a157414d85851262293c1cf8285113600141f88946873f005c94980b105aa193c2cd81b30be64b3c06a848f00860e7a333d1ff06e6251a210c64f0b3606d494985ef0c9a005c008876d047a072c2dd88ab0842251c1e0864f0b3606d432685bd0cce38bc3b74421802e00442f7864f0b3606d432681cb115608f427f929322520f0454587e317ce101c87c88c308411b8e45d880322dd1b5e2f78017002216ec2ae8a828d9345342bd94ba860b1c743678d130c9a193c00b80110d9219fc18286e30dad1c7681d8043002e1c7401b96cd1ba11c76689871d063a005c00885ef04711c7684385d10c9a005c008871d05361b2238ec6b7149d1b8e89483911f0617bc3268d130c9e0e4c37190ef0606416a371c01700221b8a364cd130c9a193c00b80110d9243bc18285ef0dae44a41c88f8306060c3c82d90870dc703ec2a58ac88daf43bc7808ce70622098c84346c98d86262a182d0ef060a07fc6734305860a344c1018f8306060c3c18a905b210e42b407d8cf1070a0bb2182cd130b7a1614877905b060a) (q (ReplayFast.packedGroup 6 0x12c398814f28ed012e1e68049043e081c2524049805601241fa80492b5a012c015873907921cc4646804d1ae62a2a026c02b036a06f426c84488097012424c802a809301246038c310096327c61083011911012e61880490632301a024d129005700ac5dc80f1082e325a015c02b0136046c243402b985603c42f1821f040e0f2c09d802b009209b41b5404982762ee4024828908863122024c02b07960dbc10f80f10b962ee42b6879f0ee2105c3ce87a100c600ac02682370b7e1ce4398873f079a1a9420685eb0c7a18fc3638ab915da012c19189a32a02525c024404b843e31fc6808bd3062a012c7a4402b809a04ec078821f046e178c103826b025a31cc5ee8c37071a0a94015404d82760d24125402b80560134663424b81e2178c10f8207065204b209dc13b25a204b607885e3043e081c1e68271012e45ec096413b81e22ee4a61813b08362ea209dc21f054a04ec07885e31772087c10383cd2b5a1294130896d176904ee02183c9079a583a078c24b01e2323466f813b0876111a09dcc8d0136046c32b83050722122465f40f1843e081c1e487431f020e8c23580f10276010c223843f086e10ea09dc0f1043e0f241e58c7117ae322408d83790cae301c182926119162eac190813b148911ae5dc809b088610ec64b8447843e081c1e6849c87470f243a1821f040e3e0412581b5037a0f3464e8c8300860a945708379074632e40098a37180510fe10f83c907960c142238c71191210fc6454447860a0e44223848918e5111e10f83c9079a0f3c15296db1945092e223824b08d6087c10383cd092a195c04d843b093b129401294768723087c10383cd094a0e44a3b449588d6111c10f82070e721cc439f83cd094a49841c8897b157112261e68aed00860f2c0e844478496111c5eb8487840a195a223cbb90886325a182c2631a1d092e23592a102362ee412585351245092e1258a3702362ee42238443090e0c141818d18860b0c146274487946e0c1465b444797b22f3c1818bfa887702248bd430587924dfa125cbb90e86092c21d844708863424389830518b5111e5dc8447087511ae5dc848708d6111c9fb8d1e890f56b46288c25090e348c61083011971121ead68c5106323092235cc9d0086087c1e483cd01e22fdc65c8c5719060a9463d8ae0887f0c841bc8af288774d9c21bc11b0cad10a6277815c884307cc435862f0e3608c2207c86b07d104263678109005e2a54268840e821300bc0848a94881f00bc207441f808601e2207c5012cde4e4c4b4440b80764cd21fed02b2bc2364a1e2c35704650a6614c841912890a6614c8d50834f0da40d3891c80ef046c03b428383c60a0a1e1c1210ae1050e0ec81428783046c49c424b9866092a1d4c89507510e7e08d855287171cec2a5435f86d200da170c73905c10d5e00b93cc867316dc13942438e76090a19bc8930f4d0b5637e91b285571cfc43b401b80362162142c1e30ef10a0e0f9882284f30484457407386ae01ca12fc5b1149509361ce899e8497196c270424195760dba11ec6e10ade0eec4054235802e27d2106c8ed0026027c4db41fda88e09c20fac36f132a0dd20edc17106d503e649d80f8839b030c37c41c38c1207d4012864d1856242410785d50dc22644141418b8b6a45b4445837a83133b7420b8ee482ff1d8c3a3859a82fb02741384085810a3bd40bf8f0481b3187c2da8d1b275602c2042c17d031202148ff80d91e0a03a4500417d83120fc400291ff1bde0fbc06c8c27237a141478585f52bfa17443ff894309ce5a8c0be418983124dbc6ab418983163c3206ccebb01b208a40c48d57046a093c1258e9f1e1a3b6c2ea859481b306246ab80171d76010c0e189b701b23c120e1c0251e1a06246ab818b883a3c120c4d36f1dea005c1f581891df601540c592811bdd062677a80852a7905fe20c84171aae021478640ef845200da042c17f006e4dbc77a8f05010a51542058efa810b4dbc77a8ebb04be3a7c2b6879d0f421eac02182290112004461392f3004a070c6f787b51d520a9404280ef1df63bfcac985d30c0e06220e1d36f1dea062e2218f048313250430b417fa4c23a520bec43f1dfd056617a8026819b18b42c340ad978a501430e892b0c0e284c90480cc814b48842fa88550ffd0236052936f04c2009400b84d509a6023428295e70c5a3a24512408d814a134c26a808d0086098412d83490a6a00bc012801702d60dbc3288769015a2f14a1792f32ac20b14041839d28d90236052936f04c20094046802f002e01fc81886cd0ed22c3402a9281142e4dbc2698079086e20d41e3818b082e15944968486814b00bc01280a50e8a167c084c4d12ae50296268856b0aca00bc5e29405004a02344048349002e40ac052839d0c6a24ac98b40a5808636d45e294b32ae6062c0bf892d014a44bcab082c528e902669408bad009e01440c4408d8e620422017c02f004a38bc9b7826d04e60fc40018761002e004432888b72de619ec245832b066d00be04c8563005e023431681132b660cca0a7c0250ca104263a18650820b005c00883fc81f3229428740f5800a50e43f24099805e0234089898c811b0094b71407f849a1942022c19d055500be01781c3002e02c42b7820523fe1c7a017c017016215bc30a8761002200bc315862d02262454120818d02f6) (ReplayFast.packedGroup 6 0x31c07280e782261372072c13101ca005c073827d042a4efc13983f51e3509f600b96d72bbe09c2073c0170d8e039cb6b873b2bfa09b4102930d06de2c541a340e7842a084c12e945903ce496420280e71a4a4cf2098c0c30262084425c413181860a1403880e5224a0de41f980892bb60d5c50940e5826209f407280e684fb0d241598211040a0de2098c349056602249688f8e81cb0d2441382b2818f0fdc0a685eb0696031c072813106920a0c1594131818612e4074853f201612cc57a40e5802e010c5758b251646084424180e528e9031e0a683f7018e0d2c50685eb002e0d3c15c82110262010c5928b2301ca35ec3ef881510d904c62f580c706960ae410881710966597c098900b1b1a104c8034131826209f215cc17101860ae42058378869f05341fb834b018e030c037807101c616741a792f32dae2baca418af5113e1ab21a7c0e3069e030c06380710b3a14fc12b845d10a203fc159802688bb0224a058d250c720e5e08988748697031c0618c871f2e02241a583970a7e095c233845d124e349483f446783ce16e442880ff004d0e5e7cb80c3190e5b5caa89483129657341e3434f81860844b6b94830e76119a1a5c0c706923e5c03880890186321c9c796e11636235c972878e85670d6c1a58a48850b14fc25c428394c2142213ec34f292a010c072caf706a628a2063c0c703c6030c07295512329039607280c703c6030c1099195050a0efc915850881cb031c0f180c301ca09f4b6b82b90c66197213ec0c70bd6078c06182110b2a0394a20853f0f45031e00b827d0566031c141861e8567005c1dd861e84fb078c06196d705722bac39d872d04fa0acc1c080e5072e0224037807107be17dc27680aa8bef1b442864397a85a05c449e42b381860ae413e96d70e6a054c0f1839701fe2144a168171056602a489245eb91ba586c2b1839d018e0a0c1d683b116510a0e0f180c305064c3ca1680ff10a1158e1d783ad002513761ab922c89730d5c15c437981865b5c1bc82b888cf01bc0388916869f0d3c52b43f787ee005c40343f795ca12e41d684dd16c228ec0ec801716c648cc3ee88250fb61ff423384790c8e2d4c3928621018a117c28183f7269e2d7226ec01709ba2d8a25fc1c90dbe158a25ccb65002e2d8c2f28a3b0972201c15744b9802e11e45b140e5890e00cc01c80e489670d5c90444b18e2604842f54045879601120edc4b903b63ad425880848797044c896947686ef1fdc4664303842a0f2a013cacd06060214180802686070c0c1bb41db897212cc25f9042805700ac0ed41a78056069a207c02b081d170e01585c2874300ac1d040cd805603322cec02b0b39156601585588be700ac32445ef8056188a0bfc02b02fd17ae015867e820b00ac082409980560262052c02b014917860158a26884f00ac213419f8056067a276c02b09d9128601584a0835700ac0d5420f8056083a104c02b041105c601581708baf00ac4a045c7805621722e0c02b162d16fe0158b128b7b00ac3e742a780560a9a2dcc02b0f6d16de015863a8b2b00ac52d4591805621c21c2c02b070915ce01585728b1f00ac56e4589805624b2239c02b08e5161e01585f68b0b00ac4d341578056055a2c1c02b12c10ce6015833884eb00ac13a45718056253a121c02b048508be015822e817300ac05c456d80561a8a07fc02b01fd0a1601582848ad700ac30c45638056211a2b0c02b0bc10a36015828c8abb00ac4a145538056163a092c02b0249152e01589088a8b00ac384453d8056279a299c02b0e09149e01588f483df00ac0f745238056264a28ec02b10ad1386015892880b700ac02d44cf805621f2265c02b0bad1316015879887d300ac1f444a580561dca24ec02b0ed9125e0158526892b00ac3a3448980561cf2243c02b0e6d11fe015859088d700ac300445b8056171a224c02b0b71111e0158588887f00ac2c2443b8056160a080c02b020110de0158844882b00ac2674409805610221f3c02b07cd0f7e0158862863b00ac1ef41cb80560c7207bc02b01ed072601581ca834300ac0e4412f80562a1a045c2d7082a025c045876911d23c6a045c0170b020b5c045812f008626dc55b8ab108fe22c40d0412fa0060eb4097408b802e1d8430a88e9200604bc24b808b2da21ed415895710dc21b62097c2d7136e2ac423f812e882b187c915841506ae0f1480184971562183c5594415a8a63c6a206c1c125a90f360818f708797593c37c43c980561afa1d3d3410f9220043c59267082a491a1d1c02b0e5d08d611a8b8a872301dc01b438d8a6a50621bcc0170c72511c159808904d50db6015891c864719f40844321acbe049c6da43058a022b5a179c02b0b120e9c1384237805607cc3fb8237039500a60158028851300ac489424b845200dc29e4237914a0db210fcd91088636520e3c02b0d7a1ac42f8876d118e14720ded2ef01ba116a0c4c1c71a924dbc76e81891dc611047704189838e35249b78edd031206f401581c71a92022404c4189838e35249b781891dc1071e0e391ff1bce0fbc2688ee3088a3b820e3cedd08323b820decde708863b820dac07b205504ee44588d6825b23fc4e9801282370bcc34740f1a01640fc1888eb2809b09648c2404ba5b633fa024c8e7148e2952015c02b038e06d402491ff01d5012602483cd0e86))))) (q (q (q (ReplayFast.packedGroup 6 0x6c40c2816f04021b9409e847110722a4202bd22b033603dc0d091ab0e021c2c24a84f92772037c285403d8046080c0548603007a0c9447e8185055a0ad40a8881d2ae244ec30d403d8c061cd4396873b005a008c10180a900220eec0c68183032200f407b8d6900ae147c3728471088e152a02bc043235a124201ec02302ee060c0c687350e5a1cec016820303820ad402b851f068a0802016c043004600b439d872d0e6a00f40c18177008e070402b81c10e7600dc1b5834701f61aac0218d692055015e15b80b8808f008c0bb818303420dac19680f70322063401182031ad209bc4428ef0807b00b439680430046080c05483251d3a23f426f82ad278e0cca016c023040602a4008836b06ea1a5c3af8a910aba12543708275005a0a6c16e910b043a2b0a016c37500460dac34b855d040602a4915802d030228041aa402d86ea0dac34b84950ebe12742ae8023040602a417393250559008e01180eb0e1a1c0c22385f9004603ac3818615041d008e075870d03fe03b402b804301d60eec0548011245603bc011929115f600f431c802d10c100f630487030fed008e077803d01da015c0218ac7006e03ac02b849f06f20c7c02183bb004602ac06883191472446c6fa8f1f1aba07b42e58f3b0102011c1f0930881df03b402b804301a2092a01ec057008603b48c2922b015203ac1dd8187032600f4068c0ab065612a201ec24b0086461405584a901a2446c19681db08b600f427289bf10d22b4a076c1ff00ae010c1b584a880af03ac1dd80a9002203b4a2993bb0226126c381858f0aba264402b85dd15d103b60bd80ff01d60eec1ce80a924560b7c88d8c6b01da12b48138e2f01a212a40a18697065a0cac3cb83d50fae1f3408083e5049503b691580a901d60e741dd82df223631ac0f880ff03ba08cc3eb87cd022a04042b788f106b203b4367836b01de38bc3fc423387aa4c441ac8ab083e327644e789d7157a4c4207fc233245607c407f8b22846703ac1dd8233223605ea119d0271c5e19a20f8c0eb073a4c443eb87cd01fe04540bdc1ff015504561dd8b07073a0b7c88d837d18d62c82080d4df154d03fe07583bb089e15bc1ba80ed8952162c71789b081d703b40ff852901fe01e401b81ff01520044a298113093647fc30a82dd0b020dd404b80eb011503fe0ff80a9033a2614380870b00f2514c08983a90c2a08dc17140ed83fe107a075c839025d039628a8804818307c40fb80ab017f05340218948815302a4a1593df0182078c05480eb017e031491580e50ace15bc216833302264ec424a40e583c602a407580bf067603a4038942b082a240c98780c1018603144ce83db02f611fc076937918d60392076c7f303e20534ac78843120e0b3481840c183c602a407580bf01860cec0748071285610544ce817b018203b48858b49077638bc23f88431a421fcc0a68907059a0b02076c56f224d03064108c6907e502a61ab80ed0152005c08085191106038406081c101fe0fc481c8d930466044c08a85f1076b1adc1f3411583c6005c915851112c615bc95c81150a8a13c21d6d66f0bea047e11c83a281ff03b40608101002e03fcb37840481ff03b4070955c81db078c08f80ed00de029c05480170a320f7c44b8077245603fc6ee856f0a1103fe0f1811f01da029c00b817b0a32214407f80770e260eb486c410183c6005c062811f01da1464080417b83c6005c91583b507ee031408f80ed2af60406215817b032601bc06280a70152078c42883df020227c408e840a885701bc06280a70152078c0908077112e0f7c6ee89f10ace102e8b886e90b524e4a1fbd22b15e90ed607580c515e90eb60f182050f2203aa1d2c2771e7233c441e40958e5a02546234379808623ca147c07d24560a3c2854363ab16010c4c640958c0e005c008871706c6044c316886b08561fb404a917516560014893898c86c7181c00b80110aba22940a785270ca10d3e3948761283d01ce103807286971bec20742dda3fe0b72174c36911990b9e1b98a1a85bb0b743b295e7022601fa16ec64d0746005c00885ed04710b664ef806714690b3e2e982b8826b181c2e694ca81fb03f401c91f5113a05d40c086ff110604d40d0428385061c4c167812111150a0e9d287ff05050b3e25886fb06390a0e44585f5050616ea15cd2b50d860abe01285f4850b1c4437942838c0a0c7213ec19d2222471c56742538402323c37241fb8c3e158423841e1949a20a41a8414398320ba2098c27105cd03962c48060818f05ac0a7406b818e04c40358143075a2b4c50c81d9002e2b543ad80e524661f7c40a847d0b2d050e063806b1432076400b8ad50eb604c40f381430fb21f74416882503c22b641da84790c8a0b7457187230ece58cc37b41e1802e2b543ad922b14ce0e941678ad0828718346648ad92456299a035c017018e03940a1806b14b22e541b181a388ee112a035c14303460d6403541a383c2076452b406b8286005c06380e52a2e1f74412806b14ae120caac406b802e031c07295170fb61ea4098806b0bce07ec1294143802e031c072814314762d8c0ec8363006e545c92c87dd16a6209425e414383ce19e2098c017018e03945928aab14521d6c0a1836303b21f6c3ef8787102a179c0d1886d163e2c8c2818b2708f20aba072c043164a0b6455540c787ee) (ReplayFast.packedGroup 6 0x8140ce40b9808e00b401180150152010ca3b80bd005e2abc58084ba8127011c0168023002a02a40088e2f0172024ca3b811304fe18542c78d5311f102e695d83bb0f6a0672049c0471f8200b401180a900220814892819d2676000c003870d012623c406482ef0b6223e43dd85a306e202e2064cfc1191e0dc42004093a23645341a180d70d36181c04940b980461002049d4ef0955016e481833e808f00b40498023002a011c067870d02ee060c38192a101be09ac28e860b0172016c054801124561a8419e81a101921fcc28540df819e1c0c3868047012602a400884470a6647e42ae85d70d2a1a443038336819f0c940238023002a02a406f80cf0ba60a5402b40cf819e037e22f8459221600e4a6540cfa54209ac139805f25f9011e054802d012651dc91580cf25761ed406e8046819f48ac04980a9005a51dc4fa85b525420e92049c0150ec2024c0a7409584d62ef413940938046005405e922b02d60c9404a862d005e34840c68363105d00b60168023002a033c39d872d0c5e18cc19280eb01be4b94413821101262ab41a040df819e008c08986390c5e02a491580df149e27d480540df8c421e5c46b85e313ea078480540cf805a008c06f80cf0ec203ac00a80bd01520044915802f13220854146850a81d71b842e440df805a008c00a92e7042205bc1dd8990819f008c00a80a92456037c1ce83bb019e293c97689f52016010c19382db1455033e06f83bb002a1d7c252855d13221a543498691042609ec3f59653019e00b401180150152189c0dd81b30f2203ac1399281032d033e1dd8991005a0054054922b04b2033c075c18d2252018206fd66f005a008c054922b052a293c06f804314d6454495088ca81bf400c88192a114b900b600a802d01031d8401ec62f029d00b6016912f0e2e008c054922b13ea232c102966f0b6a4a844c3402d8ace33dc90488408047020401683bb007a008c054922b01d61c0c386873b01bd03ae040802d017347e42ae402d804600f4054922b147a02e4011819d0e1600f40168015018e01e205cc081007a00b40118015015203ac05c870d052e01e455f836e81d702a4040803d004648ac38b8a3c8173020405c816f093a186a05cc0a9010200f4011922b07761c0c05c80df8b7e033e50090d8817302a40408113004648ac06c8a010d5902460928506811f00540178d250152346c3b0816f052e0c9474e939b0afa07ac377859124162abc2a64081802a02a43b0803d004648ac0a781130c5a27d4430403d807a1d84717801504c6098401680c7205500f600a8255004602a49159125000e28042da93cd25762a7c17786ac805b008c00a80a924560da40168e2f04c2592c12a91250006001c01e8081140216d417686ac810300543af80810e6a18b42918db481031d7c0a7403d8ebe00540548113119a4c3c0a78a9e805b48ac0548015005a00f4040811306d21d7c011808321b20eec25240818226010c3af865114d500f601180a9245600f45008860807b00f435d8023015248ac16e819d0aba0254316804793ea20ba01ec0230e2e01e2016c0150152004401285f10d7247e41f34023802a02a49158023254200b41dd818302ee1c34381843b0342011c01e8057048d00f60d0804725420da497c803d04da016c28e81392cc61a545008ab904ed00f601291f9081100b69508023002a00b4040875f06d200f424e808f04da009430d408f802a020401692a1015248ac97e93b9005e042411e8a01153e2712040c0a925420054016805704da2c349158a2306de28b4a094057804a2462023c05125f900b600a8023005a4a8405480112456441c1b7930f066208642c18325053616d45008978805b0054054802306d200b401ec16f0d2a15bc0c2817927721222016c75f1d3a0044915849d0c360b9c0179663277214249cf8227091616ac24a827c804744a405481c1002a0f0401180250ec21944089862d00ad008e0e080a9078206cc01180910b12033c2b394771319008e91580a9140207041e092a100c20644380870b06662ae443c80fb071500560548023002a07041e08023225200f40238037005a02a4b66821f1a55015e0488332808f02a4a29811307ae0dd201ec02d0a52005401180a9002200f402394532776044c24d86151166033c0658d21012243cc1d580970e0204ba023c02d0152015a01ec0150382008c05483c0802b008c05480810152004400a803d28a64eec089849b0752185411b885f043a0daa01ec015005a008c054836b06ea1a5c023803d0aba023a023c36b006e080c2c1832d008d023e1ba80370406201436d86e119e2011eb668148807b011c1924015805a14a40548015007a00b402bc037070d00f6a29920b2775005601182030152004430480150dc24c3c1dd80fb08aa044c24d8376802b00b401193e1235a00546b4852912b615bc1d5402d8046080c016803d00ae0eec0c6818302ee1c34381855d04ea023c0d084f901724f847c0833d0ab102e628f912d0172099a047c057077600f4011870d04ea063401682030382023c129851e811f023c9f04057807a00b401182030152037c02b81c10782070410182ad22160aa4304808f2b721c2c9f082b1261e03ec466813d0dc9037e0ba815312dd015e01180a900ae020601c818106e6121a02bc02d004600f410182a900ae)) (q (ReplayFast.packedGroup 6 0x514c9dd808b01d65bca045cbc5017e022ca2993bb008617ec33182c4817f514c05f81132bce17b408f408ba8a6044c04583d706ea022e0459453017e044c021864f006e035411f80d7009a02d48cd85d523c6000c11c812f0b4e181c22793c281ab022ca2980bf0226010c06a8015022a02c4106844f1c85035602189b703ba514c32785e3277602fc089861d178a501424e86090c4e1a2435b82d3155206ec2278ab50736510c5a8408ba8a64eec08980430cc6579cb79844f006e0dd48448da3049e34ec4db8aa1073a03548ff8205011503ae0e191d926e20b4a06bc229012e466c11540c981921064161400b802a002c06b80eb069206b41df86350086407c188818925421152075c1530286002c0a0834901d60054b6f88091b9206b402182d104325014495891f091a05347178c470291053600b90db035a0284021834904e605349b78148829b005c86d8011117a20320a4c33329a60f4a0a1c00b149d035e0058141002a1a1c06b868080170054a0280eb002e004400541418dca1d9400a86af040103ae01286e5004a00dc1a48141012e175400b80110d6e05241a48025006e050404b80eb02861082075c0250692005c35b8765006e050404b85d500220f440758141028600941a486b7006e050404b85d5002a08949e7912c8293088411888d52cae0e8c1e893048287009401b8349012e052413d814282931d940128149087e0b9431694db071105263b285d5004a005c008886b1142169c45d861113760c120a1c5290086364a0a0d1290282050c012834923fe46f499d813d0401050e0128143183a59220a1d12902820d248ff85ed0eca0094acd91bd0af64cec1294141804a0d245658025002e0044894965b23b223e4a5d81b90a1e050428641398b36142208dc1e32572048437f819d022e09e208cc8a90c2a16ac1a58816822b06a41d141038c6618dc151814d137a57c2080c9b3140e269428989fe80a3013c028858481ff009413640f7a0160c3475940f58c7226645c981fc81df05c413440ed83ba4e02075c2d50e1d037e39986950b79035e01794048193432c85d84131b7d02e62b2969908a607a429281a0815f00cc97e85e1023102a63b4814e812700949bb85c50d860e3a048d1071429023e04781b1035e1c4c32f81f70e0e1bec1ab810307320cbc1958a41223616fc2b98acf1116079c04980e30151023e38980170cbe024438386fb06ae023c0ab8a410b9902a6102826d2345024e074835f0a1d02460e680c31611023e0fb8893018a0a9a023c4f50ad900b61ae8a0e8047005c008886a802b005438986fb0e0e1c4401180a90022023c0ce9111005a0dac1ba8a910cc219f44ab88c72772024c8ee8d0d269100b600a87130e22023c0ce86fb0152004426d83a1005a19dc20783c8805b00543888713011e067401184db005a02a4008922b008e1b94285930d05ae0aa48a6930f09c5023e0118037002a1c4c01680a90022023c04880470dca47fc0454091802a1bec16e91f907d1023e01180150e0e0dac1ba866105ba186a023c6fb0e0e06ac2c3402d83fe008e00a87110e26008c95080c88047005401680af0046060401c84db090d008e057808f005a011c04880150e2602a400880b901ae06b4011802f07963ab480183131e61035e37d870705ba071c06786970791008e38980230d0502e6057802d008e4aec00a8713015202e4011c65f09c2044c01140b981720b74017868281731c4c38383cb0046097c30d40af805a00543898711015202ba047c02d002a1c4c38880a9011e02be0e083c1052d023e0168047002a1c4c38880a90022482c896808f110e060401c8486805b00543898711221602bc05c873b225a02a400a87110e260674885802d0171033e135827300a62a5a016c6590e761bec38380cf09b600b434193b904d6169c54b40cf8cb21cec38380110d6a1a0c117836f005e0b1c55f8607066502e600a922b017219dc22640b9802a1bec38381c9093a1c4c388819d015e4aec6869111015200442dd888b0bb209ac9a49384815f00543898711033a1bec38380a9002202ba048c0150e261bec383871101520044048819d055a02be30480af0cbe444c49582c70b9e176434f80f5103902be30480150e261bec38380a900224c3c5478287015e0724443895a815f182439d8659060624aa048c043002a1c4c054922b008e024401c94cb019e160468d83c1015e070409c80d709f61cec23080b8819f005404880a900721bec38383c1015e035c19a80ce81af1584017895a819f004434b8531067a1854235826a817327d42114091808e4aec02180a91a36005438991490045023e14b91f92259011e00a86fb0e0e02a400887b52da2182454e930f0cbe24ac2e382150d3e54ba016c31d0ae1008e251824d15823a0200ac02d0046005405480112456011c2b7808f28ee044c3b080bd0c2a1c04048408f808e023c0c8856f004611544cb811a81274aec4ad8a02811f011c01680230152023ca3b871714b9023e0118015017a011c2b783f8808f00b4011801501520044023809301721d8405e802504d609cc029808f0542163c0b584a8811f023c0ce40b98126011c01180a9005a51dc25440939c5e00b40498023002a48ac05c80cf0e1a1c0c102912525a2000c1798401044e0d4404b8a4d09062302067c0470193) (q (ReplayFast.packedGroup 6 0x16f40b640cf949e575c28b404981c21374380870b0182033c00b87010e160304070849502a61a8428781e70e221c5c273856901c21254380870b018246f41ab801700ee03cc28680f109ea1a842e0804914c503ce07084dd0e021c2c06087110c16033a078c50d09ea1a844b4896705220af2070c01723f1030600b91f9029501de385870100ee0524060856907de1c2c380907f0f5e132c9c9942f0b3213d40bf849d0c5a186a060c70b0e0246f483f87af099650bc06085b52cde1c5c09091f90c36125430380f3066d030603b871702421c2c38086152dca030431681250a0e134483f87af03de0ffc9c940c1846a402a03bc07701c20302071c64d23f1030638884712762134406040e18e2215a41f7807708e2030683f8df10f5d01de38b81210e0201dc059c64d022901de8fc83a280e3574c03e809880df00dc038801725a2187c00a80770ec601bc93c92170e221e52037c0170c3e005403b8763016649e403740b3844601f2037c0170b6a187cb37807701660dbc03792d101821dba037c03700de0d5c03883c30ec6079c2e1832f04be0384290817e818302cc03b80170c3e1b0403640b386ae14fca278077002e187c00a85b525a20d7c28280c080ef005cb37861f26de0d5c2da92d1006e01bc03880b301c601dc09083c3055a2c2c4bc86c12ce2018203bc0e300ee4dbc059836f28560d5c00b861f002a0ef438b870d0b660e140b5898c81c702cca1580770206005c30f801526de0d5c2da803700de01c41af867d01c61c5c4be85b281c719f400a83c30b5e0422059c0770206005c30f8015006e01c405980e30a7a03c41af850112a503c600b861f002a00dc03880e30a7a2db403bc103002e187c00a966f26de0d5c01b806f011201c4168810701ea089c03b80f102ae02cc043942f20fd055e00b861f0a1e1a8417840f180ee040c01b808905a2041c00b861f26de0d5c9688921035a11dc02180151086108c4e081f90e2613c42ae4077802e00dc04482d125a20d5c081861f020e005439d816b0ac201dc49081ad08ee210c4e080f080ef040c01b808905a2041c0b5900b002e1cec2b0803702060224168810725a20d5c30f816b07f6005458584a90a3e2f9c03b40f5806e022400b8211245a03d4527907e820f005cb37861f06ae00dc037808902a619f423282268207005cb378357006e01bc044810705a214440a98227020648b20a9c61f0d2e158430541078a220d5c29f944f002e16d430f801525a20d7c060c0c105d6041c35a8560820f0ef44d640c1802e187c00a807d26de0d5c2da803700de01c41e686e102b61c4c38b80b3018222444288a85020e066403496a3100e0cca042c30b06120212072c67d01c904d614196c70cee19ba01dc03b026905460bb8183034103260648dd4829b553c03e818882970e8c0a4c44701d5050ea7c8aee823b1b3c012837482030fbc002c005023a005c080823509fe141423d8463134227e2080c11d09a2131c000862d21f2117c0dd81430aea45bc08081bb0a5e1ccc0e080170022000445095668287047400088990c5a10d208ec11d018e280208ed1ff098e134400080c7046a2d54b3f87350c624dbc010852f271610c2063c4d1000213fc282952d018e485c29c872d2cfe050a063c00113ee13448b689e8800b134426c91ff00020014063811d096a1fd44f48148823b031c0218b0a818f001426884c70002489c08e81010295001600280c7023b009404540c7800a47fc1ed8a010a0a2462002c4d1098e00040028101018e053462d811d035e53520a6c52d12a214aa080c8090a5614bc0dd919712b1001600080050202052e11a83f112362262080c005018f21cc500400589fe141406381010009052602186f0800b010c268800107e20014b5189e90de10406017808a818f040400b962f0ed211ec063846313f626bc1b289f30ab61b540a54101a3fe11ec23c814325b204045024143952611e42318b89171e294c2898b9082831b943058200800347fc8de81412252052471787b307de4dbc1f88003028605340008157279e054c0a8899902d21da43b2815919cd05a6114935b0491056600b892f083a09cc048897e82a70fc400187b31c5e44a41f7936f028605340ab8153028245940a092990ca1055e38687030b7a148c27a84ff0aba18b40748a0119cd05361f880030012050c0a6870d0e0616f429184f50aba15cc31685b482a71ffc30b840709ea12720a8c7ff080e13fc280876a829b050c1f8800307de44a40a4828b029a187c5e2852b080e101427f8169091e5a020a6c60707e2001421784510012000c1458c470e1a12820a1ce2f22521ecc0a88143029a1ecc717912902a2050c0c483191cae1114041414382a6050c47741539c1211147c34143862e377c222814282a338bc0a88f651d220c5c7c6415194a205361898315010905060a083ee8293131c1f741439d1a0c5c7b141418ba60fc407580030a024dea097c30f02b1047e00a861e81f3153c29b40eb855e17ea024c46d009102fe021956281333b4c04c8de501d647fc7664099817e02646a340bf817e3b6404d83db002203ac766841308723b3c2628ed081d7026420c8d46813302649b78ecd1db2105c76940d78e0e072206ac0f9039102669b78ed31d9a022422084431dae02646f240bf883a3b4a045c3c5017e) (ReplayFast.packedGroup 6 0x47a039c04900d901061ad8a0e806708d4060402183d2068200cc2f91bed0026004808b02260064012804102b200842f8801b076a041a010c08b00320094010804102b251dc2f18043022e004c0e9803f0066042c0d694690eae01cc108826902ae13a408140738086022c00c8025008251a40108159022e004c0e9803f0066042c1b7810900e609a2020c08b00320094073803300722bb458a8113007e0024001801b008209a42ea8227011e03b4075410389fe0522076c69707cd023e0218af0808309740b886c501d60dbc7da808f26910066045803f006609cc00c839302e10066019808b007e09b413980430042045c0098113001200641b781f5043251dc14d808b04e607d456280bf0086006c16c875713c50066019803f011609cc1368021022e0104282850104f6006401780b782ae51da00cc59f078e0062010c113008600fc0198007021603b41a48021072601f400a810302460db436980b7133628a451a81dd0cea0ec40a340b78226022c36682e906d209b410383490086076405b8b03025204fc16c878305f61f14b1c8546824707d405f8aaf158a0054021867323a5040e045802502b2006c083402181da022c01f803300720084073817100fa078c00a902f0d0e1b1419c40ed806600e40748033007e022c1398269004a044c076808b006600fc139802504d251dc1088109040e178ca34875702460562076c613074501ee044802500f5036e09786f48137280444c89f480cf0d6c1d8890e8037026c33883612406036c04d83610ce21d2c05b804301da27640eb80670d1a44fc57e8b2d0d4204dcab0808b0086517c55d88df0035036e00b809b008603b406d8b3d02a655d206dc0db013503b605b80430136020408180ed09fe146c33989ec8207026c34586a681db2cbc06dc5e50a35026e05b809b00862d0ca3480e7291d02de06d8767016e0794b19808b022657a407680db0a0a27f433a811107da130c98e40ed802e4aca06dc6ed01b61c84045811300860d6c1d894752bd229aa06dc08b00860d6c98e87db0f0e036c4ec956105964c4c59693ef15f9036e00b80e7134502de021801302e6036c05b8043002621344ec40db8086004c05b801701ce21344d140b78086004c08683b90dda0f1ca6e81888137010c00b89dd0dda020459f83dd2ad64d0a040c1130152022a00dc01b00862cfc1a4947501020ec45a3401b82ae0d24073808b0226010c1b782110f7a0aec0e0808100362d044ec8a2f0ce20ec498e87db0f8602dc16f8d990636026c0868012816f0d1c34480ec8137010c00d8a2f01160dbc0408b41263a1f6441687df0f021f6c41883b101ce27640ab87bd016e044c10882bb0f2e0d2404d838d2215006e07387970692036c00d88370fc24d9200dc0430692036c48280130226022c1b7821105760204073879702ae1ef40e081031b32006c14b853507625482081c3470d12082a00dc08b0f7a08442a480431166040c3548689003600cc01f80fe81b7022c1b7808102ae1ef405b811304220aec0738797008628d44ef948729460e742cf88130efe056c04dc09b01b6018c4dc80fe82b706cc0dd8549032a22cc2884081811602040abc0e7008629ac073804302ae0ebc1d88013002a041a0abc0e7290a055a084c043021227320acc04328f628c20abc04310fd043e089836c81bf1d7c06f810e82a7005c58541498116044c0218b2f075e0b3416d8ae713aa5b0cb6b89c915f1042616d8afe820f010c5524103a86e519a07bc0d10a8103d604580c081e706740b2801300860302078c65f2b29035e13980250d864202060c103018240fc26b80d709a608144c640d78206030481f84db1e72035c07b40c18206030479c80f109b2212a078c0c11e7219b4081883d09aa19b413b89c726162632060c66d018238bc079903d01e203d2081c10302123ce441e8107207a03046ca91292b01041e08480c12252041c6c9410981ea040c07880c1207a0fd4079410382123acc41081490d860e4c80586410cbe040a0a4c0c12b0904260a486c307de1a0c084865f1ffa0bdc17e900b20320814b20898c8293030481e80f307ea04260858f3910de0c0480582c91ff903060a480c1006e098479c883d01af1b1c79c8eb30a860c049788ffc818303049bb903f0292035c75940c1a04a052475980c125a204220a4c06f006601d49dc805109b2045627e898c80a31354028410982920fac08a8329021240c20a4c3eb2055049600a800b0c3d0456437900a821309ec27a85df2966597c0f9805500664bf406283571426016c3a082ff073e2632083c5d3057240fc79c80eb0d9e0c3c8054103851e1a1a07ad2a11d6503ce812841b1b2903c681f80d72c96059a070c5d301d5035e188900a8183171480580c1012604d2067c4d3131d0306188903e81431bec06b409f813e028400940bd80ee029452780bd0e2e048438885b50276030471792d125424f341d680850bf9030603b80a5149e1c4438b8121017a16d409d870b131102960608077002a012438b870b019e182433080b125ca0294a3b81ad21b60ab40508e2f25a20912067c61b0183005438b81210e161c043888615005e1fdc089807d14b9012603b870b0e021c4406081410e021c2c03b87170e22038424a8049002e59bc06091bd06ae081496891250006033c0a986a1035a)))) (q (q (ReplayFast.packedGroup 6 0x19602394772061009e0338db500e20af4032825b004e41fa041c05d107d01960388067008e36d4818826b0086007c3638a23022601940ab80bb010501c69688db480d7223c20b87e880930af402e804880cf022c8184027808e36d4183830d12d2009c02c4065a9d2012a00fc01f20610166781888100b1017602384f31b6901667818ee908223bca024c9670d960a4c40f401f8092039c08980491b6a14fc15f81b3287200dc2a48a23003e002402c92ef008601940ab94e91e0601740148107027e434a02ec043002a5354ae9405980924bbc2a48db5006e14fc00b816b2dbe198c257913b227a288ca1c801f0a22143c0e0840d0c1200c4a6b849308660182024cdb5006e098415e834900c6010c0b58049002e053c05487490ec21444287836f2b3a132486980bf00a20c6407c8144809351dc023c06f1b6900fe24090da8073144423480b909c9009e51180ae8043010c03240198086050c1e78066801f0054013875f0e06132c00c84070006449c3818039001d00662818020801f1d7c38184cb0e2e575c368860b0162101c3488003001e3dcc17684a7224a01a40968018804f1d7c38184cb0a02009c13d84072726047c3f18505007209c450081ff084900e607183a2804f1d7c280870309963074203402187de4ec403e80110ebe1c0c265871700421b4424e855d019a52cc284854b0c72115c27787a500d207a40d089eb027a096411d80d080432324ac780270ebe1bac3c684290d6e216c0ae85d3207202cc24e85b70b76140428189e110be17e4151866b277202f40ef829500d20eec1c1806b0041009e4648027285e2e4c02a85db0aba00fc3b1853b094a011c97e8038808f23245c9942f0bb6157401f804900d9009e464804901c2597c0138403080a4a642ed855d007e48ac023801709fe13bc000807d00d213740984047919210142d580e12cbe2a8c0be81fe804f0384b2f805d00b209c40138047007e02640ff89f50849009e0388026813305443f14071acbe0d5c00b870d0e06112426584f50aba513cac8404781c2597c13881ff24561f8c4648acb013248ac070965f04a2048c1bf8108804f2324b2f80e1000609c4565800f00920c9401f8763245623343f180b5004d00fe02388c90a2200fc4fa8071169e232a038c511007e27d4023910c809301dc05e8aca808f011c46487070df6148c0078b570006132ca178449002a597c27a82cf018609c47b980b513ea0692023c7070df611242658121007e13d4288849d118d00fe4648121007e1c1c33d867d0df6030c0388046807f012401f850f02ba039201fc0492cbe232400b850109ee13bc52783e301b616ac01f8b8b06520814000869d087900fe07e8271154600fc3e540fd84e202d455140db802a101402487e300021392061c7070cf61c4c37d81210ae502162e880ea80cf1894332404b80ca019c5978a310096058404285630501021659280850a0a029e0538b42810b036c59e404ba89228c40538b4300ce2cbc095806501862d143a88085167a141459281110095030e00980652456068c59e40858a9e0212053c067165e28c403285a080cf019c51840718c065622033c07101862cf403380a6818713fc038922b168a2c941d880c300e248ac5a2875100ca07641ec87d9105a1f6c418850316860d9c0df40c380e248ac2aa8b4480e3030c5a1850100e257dc1e3814c818701c45a2801300ca4a5c3ef8815039e24340998b3c80e301c459e801306b654ca038c4ff01862bfc1a689ef00e1030ea1e814d026e1a8403e8b250ec6004c0868065077a0d6c37081b703922cdc2af815f2a364d3406189db0162027c2ab8dec8187079c21b811480cb044c06d8b3d00ca28c40618b2f0d4203f42b1811b0ec6072437083bd09fe0532061ca3103b2043c5a1868b09d62344061410f81b62cf4045806514620da41ad801b168a1414915807080cb036c59e808b00ca046c915810f027228c42b18323029904e61b78064821f036c59e811b24560ef43708065021e0dba099c4ff1649046e5a2801b1461019651880fd15fe0d4c03880db167a004c2c980db167a074c2828b430a262d1429c875706a6276ca3b91412a6e0e9c0328b1881fb28c400a801b1689036e518835b010a036c2a8801281b700542a78b448187029c0094085a8da0214a2540a7802a2d12042d46d002a158a040c6f501b6526a01cc0850f4500ae0158039031e060404086cd02710206040952d0a15020616e850c80570dcc26d818d0242063c0ba811b014e0e442678133005500e60c68121072600e42808373014e0e442f7403987260634090818f02ea060401c92d71436020407e80a7072206840b880c3072a00aa041c083034e43620a3ca010181007e00f82130afd04fe338801b146502fe09f80be810b021423740818362020209fc0e715d904be3fc81c48253039c0e841158e5a090a085c733055502060e0820880a3010cab0400d801a00dc25b801525fa014c16880250be5003601b874d04c2171429f92fd001a013c02884fd0fc6178400a83490c3e44ec085962f27960204248410b94060ab40858063022a02fcab084772b2d048e04c8f590632424208fd39304f6025a00cc3b3025e00647044117813e277405189b48213287423a810d0bca287a081c165033a0a7400940ed877e00541de408f802e) (q (ReplayFast.packedGroup 6 0x167c00587ae807f00b4102862d005e005c008800300021874056860700b204949e1402d80760094016403b800600ec9ad803d012d00ee03f802f802e00440018001007618b4017809700be33ec0f7402f807618b400b80110006015401b8025005e07bc08c8cfb020a143201dc0010ec2005c00880032cbe025ca2a8055006e13cc08c92fd005e042c29192991192169438086fb097e13bc1d580690f1d00c600180d68013039c033803b0082013402180170096044c004967f006211b4037808b007e007c04084252616232a020c043002e012c08980092cfe00c4236806f011600ec01f8a89017e23948ff812929cd0026037808b00120814020400980de00ec045803f0226597c9cf821704f6021c35080510012016a028c03b003e013400b806f0ba625dc0f389a30086012c241808b007e109201dc06f0226022c028805d2cbe031441d803b00590176102826c80a347fc02e401b80360322020c04104d901162e9815d0a0203aa01fc01f02e100f63d980048057005c0244019a25200360608113011600ac01e800d04ae00fcaf380190182022c015800d04ae36dc02880c1022600f401f95e7011600ac0019071008651dc108822c807f00fc022405181a6081472e403f818200fc01e800320e2044c3288761079e0f1c84b4045807a43240608043009601142f29468808b0304045802b001a095c089801981d200ec1bd8320801b0304021803f0026000c8388051001a012c02280e703a60062022c045007a03040458003012900360608045007a022c0018273002e0032028c03d0182022c00182730056044caf3802700a6044c2ef80df0c3d01167b7800320e20c34776403f80060494838403d8182022c01582591ede0974838830f00a2432a015c0c10116044c01f803d008a0afc0d981c10196000c7b780c120e20c34776800900560bd482940458182022c01f8025007a51dc020c089003e03ba01fc0c10116000c168403d804a09949e68db71f5e03040898feb05760a9410280c1008639741ed8714806700fca26403180865802002d12900060fbc7178005084900b60018272805703ec4818427138500a601683610081007e09a811d0572175400f40238baa025a00fc0930f66025a00dc4c10531000e0228015178a5014495801b008a0054a028bc500d600a40018023002e004411c803d00c60094af488b701524dbc048806c803747fc001c03d008a0054a028bc500d6000c00d8063005200940198045005600c403c401b803e011400a8029002e010c05f801b23a500f67178029040a000c0228015178a018c012803380e21014013401f808a00545e2808300ea00a43178063004a00cc15f89e1003d00ce04180750052018c12d82110c5e594c012803d12be00ca041c063157628fc014407fa79e482203ac0290c5e01d410d8e2f00c6009400b93d92a3101d6014966300c501c6014862d07ae018c1208029002e01c4a1c800325fa18b41eb8063004a2024b1780450a22143c9fe96a32d020234247407180e24a84014862d07ae018c012962f008a005430e86072d02123c0318029011a1442038c02900e2018c012862d0ca20f5c404962f0006011400a80ff0fa22f14a028227065601b2038c60901ba56e4b40406d802e0d3c43382ad058a25e2001c071000600a4031912501fe017c1f8806300da00a2038c063183a00a402a806d804a009a035c029002e004434085530d0901160148063008a00bc1f78761004a053c3168396808b018c0148025008a01ac03683c70b3e389c2cf83c7002e0d240218027002655cc58684cd021a0622036c8eb005101ae01480630152044c02280252c5e21d2022ce2f00c600a49b7861d22520fc4a0280ff0c52001c1eb9399078e1a043b74029808a00a405b81468053018c037817100a2019c8ff8357011e20cc0148713236216bcab9406780de03a2022c04500ce187c3b18711242d019e022806700c50116035861f245602c430d86070ec64f3403687110b360e4c0d983cb008a38bc248406d8c36181c30f806b245602c4090966f0472234c1f783330c3e01ac090966f0472234c1f793cd00c651dc1e58a8d1332009c12c861f24564f340358763024259bc11c88d30c3606ec48f825f135901ae30f861b279a47e43b187170c0e01b42cd81b3079620ec4fb80c080cf01bc0b8406380c601c49158067016201ac04580f500ea15a4063898c80eb022c033806b0bd20fbc0da40718c3e01ae08e806300d6018c045876900fd018e07a80671402047411a8067140218b4031406b8af20fba033c33b23fe022c01b801707f900c606081f9015612a4018966f0c3e0364037817100da0dac2fc812f116900c600b82dd1a3602c41c582e1002a061c0e5940505da0cb414480310121019636e86db117e1452031d5e706e900ce3b4803280b3163c1e3404f804a013a028c0250269013e0448011009347e41d640478b62181c4274027803e4bbc0238db500c6019444c862d08be01643038935004e40c4b1795e700a22b14ace953902a9009e6da8047003e4bbc032862d08be013c03a8035057a06f402e80270091016600f92ef017e40c200fc01f2061009e1db806a803f009c08995e7003e41fc0058027022619443b08db5008e003402c804300ce27d4041801302c60f1c4b4406780ce044c0544027804e) (ReplayFast.packedGroup 5 0x580c1f48c64802f197c1424007801a07fc8928007002e001400180010182010c089803b00322c043b388cc803300740d64017a54208140028003002e03cc0679150802f03049688e2f001a0014076838106420142006c01725a2000400280030036007c093803d00820064281879b02ba539c15992a10019006600b801b007a000c96880e1003101060008017003600f400192d10a0a011400cc01929cd006e01e801725a2001400180c101160c8416840198006293c464802701d602142ea8340801b00bc0064017800a000c87e80810b5a1c4c26d886480271c4c26d810280230014b3740018016001400180150036016c2da8001008e015c01180430226006405380130082015404f855103aa1794a83864321da189400880a508e64bbc00b405b8006006c01582d1000a07ec34a827b007a009a015c0050055006e002808b0001003600d800c800300040a34033800200ca02cc00113ed00260048064801f000400740558002045a028c0011519013e004813a809b00240cf40498002288a023c0011401010600088da807f000425b403b800251da01cc009114500de00090da806b00043c24025800250e2011c0010161005e00089ca802300044e84009802200060018025004601bc11a80c5287e000423c80228003005c0118025161611dc54d80a3000200d446291ff001100d60118025002e55ec11a806f23fe062c3d74001804601bc01a8d2d0832104c71e80011c7d00d600b8025004611dc1ad8a5e806301bc5d6402d89a600144c7402b8a320122004c0170012246434b94e100560026004806f2055009600b80730c3d006600280190006390a00cc02d1c06009400c83eb0c3e45b43888060805b00641f580311a6e00d4018801907d609840164035867600c400c83eb1a6e009c01a96128063592c018801f1cf500c672192a1062237aa017c04f0b1900b6a00802700aa0304004809c804b0c3c73d4019804a397400c8e2f1c05006673d8019063237aa012c7b31cb9008e00480c08017187c002c0170022000c01e80050ed2002c012864d029600dc0118238801700f40058026800b00b400b80050016004411a80470c3900b6002800b046a18b400b809b086a004402387610dbe0352002c02d001603d40128db5000a1264018402da6de002c03d80268017005c001800b2cbe000404b94550909002e0168037004a18b4af38017005e13cc3e88003005e00b400b805525fa00dc01d84690bbe52cc9b780252c5e18b440495e7019a50e401c84e52d4615dc00593c2807700b401b8025002e0154001817c805b000c01d802504e200b4717803b000600fc012802f2ae6))) (q (ReplayFast.packedGroup 3 0xec0018e2f004e00dc138808a806f000413d8503006d00ee0018e2f0f5d00ce0018273011600ae060802b007500160028032808b00140254041800a59f201dc1012055008600282db004100e61a481408013000c01c801f0ebe002400e87188073000400a850500fa022c00f800314b9007e35980070072028200ec0030179006e00285868033001430d40178006013a009c00300ed003600285b4800f001c0028058800f00340098017000e00142da93cd000a000c06080f5007610949729116802f4bc407885050001004e00380031196001c00680170032005438380050ad64f348fc80230026013200cc0050ad6) (q (ReplayFast.packedGroup 2 0xca4022820700a6003401a80f7044d00369048653225e4bbc31c96c90dce13fc27a849680131d8c00180130b3606cc0038019003e0024007845f001a005a00cc7630026166c0d9800700820082009c7170e0200b4009801d0012006c01c401580160054021803d00460ccc3038018804300ac01080330056) (ReplayFast.packedGroup 1 0x800b0ec648ac001803d00260024018803f000e1c4c00f829f005200140b240078012012401292d1245600fc01787630006004c0038011002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36412 : (runProg 6 (evenMask 217) (s36412,get4 s36412 0) p36412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h38 h76 h86 h88 h90 h96 h100 h102 h104 h108 h114 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36412 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R Z7500 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z913 u86 86) u114 114),Z4898,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R Z1812 u100 100),Z6104,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z6909,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4046,Z7659,(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R Z5087 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2046 38),(R Z6322 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z7039 u88 88),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4296 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1296 26),(R Z5350 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2271 108),Z6598,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u118 Z3211 118),(R Z7154 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z708,Z4700,Z708,Z708⟩,⟨Z1478,Z5685,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6783,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,Z7269,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R Z7522 u88 88),Z35⟩,⟨Z965,(R (R Z4937 u76 76) u86 86),Z965,Z965⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6142 u104 104),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2806,Z6945,Z2806,Z2806⟩⟩,⟨⟨(R u38 Z263 38),(R Z4106 u76 76),Z7702,(R u38 Z263 38)⟩,⟨(R Z1100 u54 54),Z5191,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2125,(R Z6400 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R Z7068 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4354,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1343,(R Z5398 u86 86),Z1343,Z1343⟩,⟨Z2327,Z6692,Z2327,Z2327⟩,⟨(R u63 Z3237 63),Z7190,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4743 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1502 32),Z5960,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2511 49),Z6820,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3498,Z7332,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R Z7553 u88 88),(R u65 Z70 65)⟩,⟨Z982,(R Z4963 u76 76),Z982,Z982⟩,⟨(R u38 Z1935 38),Z6196,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2878,Z6974,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z331 79),Z4176,Z7744,(R u79 Z331 79)⟩,⟨Z1183,Z5221,Z1183,Z1183⟩,⟨Z2156,Z6452,Z2156,Z2156⟩,⟨Z3110,Z7097,Z3110,Z3110⟩⟩,⟨⟨(R Z589 u44 44),Z4488,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1389,(R Z5414 u86 86),Z1389,Z1389⟩,⟨Z2355,Z6733,Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R Z7214 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4778,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6000,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6848,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3550,Z7392,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z139,Z3992,Z7629,Z139⟩,⟨Z1010,(R Z5052 u76 76),Z1010,Z1010⟩,⟨Z2029,Z6252,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6997,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z380,Z4240,(R Z7799 u104 104),Z380⟩,⟨(R u26 Z1236 26),(R Z5315 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2181,Z6530,Z2181,Z2181⟩,⟨(R u127 Z3154 127),(R Z7121 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨(R u26 Z1410 26),Z5490,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2378,Z6752,Z2378,Z2378⟩,⟨(R u127 Z3292 127),Z7240,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4805,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6058,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z6886,Z2645,Z2645⟩,⟨Z3619,Z7435,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7504 u88 88),(R u65 Z22 65)⟩,⟨Z922,(R (R Z4905 u76 76) u86 86),Z922,Z922⟩,⟨Z1817,Z6118,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6916,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4058 u76 76) u86 86),(R Z7670 u104 104),(R u65 Z225 65)⟩,⟨Z1075,Z5097,Z1075,Z1075⟩,⟨Z2050,(R Z6350 u88 88),Z2050,Z2050⟩,⟨Z3018,Z7043,Z3018,Z3018⟩⟩,⟨⟨Z455,(R Z4304 u86 86),Z455,Z455⟩,⟨(R u26 Z1300 26),(R Z5357 u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6614,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3216,Z7162,Z3216,Z3216⟩⟩,⟨⟨Z712,Z4712,Z712,Z712⟩,⟨Z1482,Z5825,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6792,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3436,Z7279,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7527 u88 88),(R u1 Z40 1)⟩,⟨Z970,(R (R Z4945 u76 76) u86 86),Z970,Z970⟩,⟨Z1913,Z6168,Z1913,Z1913⟩,⟨(R u127 Z2834 127),(R Z6949 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,(R Z4116 u76 76),Z7711,Z284⟩,⟨Z1141,(R Z5200 u86 86),Z1141,Z1141⟩,⟨Z2134,Z6408,Z2134,Z2134⟩,⟨(R Z3094 u44 44),Z7081,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4366,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1366 u31 31),(R Z5402 u86 86),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2339,Z6716,Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z7194,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4751,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u26 Z1507 26),Z5970,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2530 113),Z6828,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3510,Z7340,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,Z7567,(R u1 Z92 1)⟩,⟨Z986,(R Z4984 u76 76),Z986,Z986⟩,⟨Z1978,(R Z6206 u104 104),Z1978,Z1978⟩,⟨Z2884,Z6981,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R Z7751 u104 104),(R u79 Z341 79)⟩,⟨Z1188,Z5244,Z1188,Z1188⟩,⟨(R u108 Z2165 108),Z6460,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3114 108),Z7106,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4498,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1394,Z5436,Z1394,Z1394⟩,⟨(R u38 Z2359 38),Z6737,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3264,Z7218,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),Z4783,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6028,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6853,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z7403 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4020,(R Z7636 u104 104),(R u36 Z160 36)⟩,⟨(R Z1017 u88 88),Z5070,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z2034 38),Z6272,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2958 113),Z7006,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4256 u86 86),(R Z7820 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1282 u90 90),(R Z5322 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2211 u44 44),Z6540,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3165 127),Z7128,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,Z4664,Z691,Z691⟩,⟨Z1429,Z5501,Z1429,Z1429⟩,⟨Z2386,Z6756,Z2386,Z2386⟩,⟨(R u127 Z3298 127),Z7247,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4810,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2667 36),Z6891,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3680,Z7444,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7511 u88 88),(R u65 Z26 65)⟩,⟨Z948,(R (R Z4921 u76 76) u86 86),Z948,Z948⟩,⟨(R u36 Z1824 36),Z6126,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2744 113),(R Z6932 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4070 u76 76),Z7686,(R u65 Z233 65)⟩,⟨Z1081,Z5137,Z1081,Z1081⟩,⟨Z2108,(R Z6364 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3045 127),Z7049,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4312 u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1304 26),(R Z5390 u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6628,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u118 Z3220 118),Z7176,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z716,Z4720,Z716,Z716⟩,⟨Z1492,Z5836,Z1492,Z1492⟩,⟨(R Z2476 u44 44),(R Z6796 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3456,(R Z7293 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7536 u88 88),(R u65 Z62 65)⟩,⟨Z974,(R (R Z4949 u76 76) u86 86),Z974,Z974⟩,⟨(R Z1922 u102 102),(R Z6178 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6956 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4130,(R Z7717 u104 104),(R (R Z297 u86 86) u102 102)⟩,⟨Z1167,(R Z5204 u86 86),Z1167,Z1167⟩,⟨Z2142,Z6416,Z2142,Z2142⟩,⟨Z3099,(R Z7085 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),Z4454,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1375,(R Z5406 u86 86),Z1375,Z1375⟩,⟨Z2345,Z6721,Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z7203 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4761,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5982,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2534 113),Z6836,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3525,Z7356,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3976 u76 76),Z7587,(R u65 Z116 65)⟩,⟨Z990,(R Z5032 u76 76),Z990,Z990⟩,⟨Z2015,Z6222,Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6985 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z4196,Z7765,Z353⟩,⟨(R u32 Z1193 32),Z5293,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2173 108),Z6490,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3119,Z7110,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z646 79),Z4512,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1399 32),Z5450,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u38 Z2363 38),(R Z6741 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7227,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4791 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u32 Z1623 32),Z6036,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2622 113),(R Z6865 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3595,(R Z7410 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z179,Z4030,(R Z7645 u104 104),Z179⟩,⟨(R Z1021 u88 88),(R Z5076 u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2038,(R Z6294 u88 88),Z2038,Z2038⟩,⟨(R u26 Z2978 26),Z7012,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z406,(R Z4268 u86 86),(R Z7831 u104 104),Z406⟩,⟨Z1287,(R Z5326 u86 86),Z1287,Z1287⟩,⟨(R u108 Z2218 108),Z6560,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3198 u54 54),Z7133,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z696,Z4678,Z696,Z696⟩,⟨(R (R Z1444 u76 76) u90 90),Z5628,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2395 u102 102),Z6763,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3320,Z7251,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4877,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z6076 u104 104),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2682,Z6901,Z2682,Z2682⟩,⟨Z3686,Z7458,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R (R Z7515 u88 88) u104 104),(R u65 Z30 65)⟩,⟨Z952,(R Z4930 u76 76),Z952,Z952⟩,⟨(R u36 Z1831 36),Z6134,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u118 (R (R Z2801 u86 86) u114 114) 118),Z6937,(R u118 (R (R Z2801 u86 86) u114 114) 118),(R u118 (R (R Z2801 u86 86) u114 114) 118)⟩⟩,⟨⟨Z244,(R Z4096 u76 76),Z7693,Z244⟩,⟨Z1088,Z5186,Z1088,Z1088⟩,⟨Z2115,(R (R Z6376 u88 88) u104 104),Z2115,Z2115⟩,⟨(R u127 Z3056 127),Z7057,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4340,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1308 26),(R Z5394 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2312,(R Z6650 u104 104),Z2312,Z2312⟩,⟨Z3226,(R Z7181 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z720,(R Z4734 u76 76),Z720,Z720⟩,⟨Z1497,Z5865,Z1497,Z1497⟩,⟨(R u108 Z2493 108),(R Z6805 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3465,(R Z7317 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7545 u88 88),(R u65 Z66 65)⟩,⟨Z978,(R Z4958 u76 76),Z978,Z978⟩,⟨(R u38 Z1928 38),Z6188,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2852 127),Z6970,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4160,Z7738,(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z5209,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,Z6438,Z2146,Z2146⟩,⟨Z3106,(R Z7092 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R Z562 u76 76),Z4464,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1382,(R Z5410 u86 86),Z1382,Z1382⟩,⟨Z2351,Z6727,Z2351,Z2351⟩,⟨(R u127 Z3256 127),(R (R Z7208 u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4769,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u26 Z1519 26),Z5990,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2538 113),Z6842,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,Z7374,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,Z7611,(R u65 Z127 65)⟩,⟨Z1000,(R Z5039 u76 76),Z1000,Z1000⟩,⟨(R Z2024 u104 104),Z6244,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),Z6992,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z372,Z4228,(R Z7779 u104 104),Z372⟩,⟨(R u32 Z1200 32),Z5297,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2177 108),Z6500,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3140 63),Z7115,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4634,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5485,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2367,Z6748,Z2367,Z2367⟩,⟨(R u63 Z3272 63),Z7235,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4795 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6050,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2633 113),Z6878,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,Z7425,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4038,Z7651,(R (R Z191 u76 76) u100 100)⟩,⟨Z1046,(R Z5083 u86 86),Z1046,Z1046⟩,⟨(R u38 (R u36 Z2042 36) 38),Z6308,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨Z2994,(R Z7019 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z437 65),(R Z4288 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1292 26),(R Z5346 u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2225 108),(R Z6574 u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3203 u54 54),Z7142,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z704,Z4692,Z704,Z704⟩,⟨Z1452,Z5636,Z1452,Z1452⟩,⟨(R Z2399 u102 102),Z6776,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3372,(R Z7258 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z864,Z4881,Z864,Z864⟩,⟨(R u36 Z1770 36),Z6092,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2696 u100 100) u114 114),Z6905,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3710,(R Z7490 u88 88),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7501 u88 88),(R u65 Z19 65)⟩,⟨(R (R Z914 u90 90) u114 114),Z4899,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1813 u100 100),Z6106,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6910 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4052 u76 76),(R Z7660 u104 104),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),Z5089,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z2047 36),Z6338,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3015 u90 90) u114 114),Z7040,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4298 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1297 26),(R Z5351 u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 Z2274 108),Z6600,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u118 Z3212 118),(R Z7155 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z709,Z4704,Z709,Z709⟩,⟨Z1479,Z5688,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6784,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,(R Z7274 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7523 u88 88),(R u1 Z36 1)⟩,⟨Z966,(R (R Z4939 u76 76) u86 86),Z966,Z966⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6946 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4108 u76 76),(R Z7705 u104 104),(R u38 Z267 38)⟩,⟨Z1129,(R Z5193 u86 86),Z1129,Z1129⟩,⟨Z2130,Z6402,Z2130,Z2130⟩,⟨Z3068,Z7071,Z3068,Z3068⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4356,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1361,(R Z5399 u86 86),Z1361,Z1361⟩,⟨Z2329,Z6706,Z2329,Z2329⟩,⟨(R u63 Z3238 63),Z7191,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4747 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1503 32),Z5962,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2514 49),(R Z6822 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3500,Z7333,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R Z7556 u88 88),(R u65 Z71 65)⟩,⟨Z983,(R Z4964 u76 76),Z983,Z983⟩,⟨(R u38 Z1937 38),Z6198,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2880 u54 54),(R Z6975 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z334 79),Z4178,Z7747,(R u79 Z334 79)⟩,⟨(R u32 Z1184 32),Z5239,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2162 u44 44),Z6454,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3111 108),Z7098,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4490,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1390,(R Z5415 u86 86),Z1390,Z1390⟩,⟨(R u38 Z2356 38),(R Z6734 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3261 127),Z7215,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4780,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6002 u104 104),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2550 49),(R Z6849 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3566,(R Z7399 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z4000,Z7631,Z141⟩,⟨Z1011,(R Z5054 u76 76),Z1011,Z1011⟩,⟨(R u38 (R u36 Z2031 36) 38),Z6256,(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨(R u113 Z2953 113),Z6998,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z390,Z4244,(R Z7800 u104 104),Z390⟩,⟨Z1273,(R Z5319 u86 86),Z1273,Z1273⟩,⟨Z2182,Z6532,Z2182,Z2182⟩,⟨(R u127 Z3162 127),Z7124,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4652,Z688,Z688⟩,⟨(R u32 Z1411 32),Z5491,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2380,Z6753,Z2380,Z2380⟩,⟨(R u127 Z3293 127),(R Z7241 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4806,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6059,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z6887 u88 88),Z2647,Z2647⟩,⟨Z3620,Z7436,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7505 u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z927,(R Z4906 u76 76),Z927,Z927⟩,⟨(R u36 Z1819 36),Z6120,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2738 113),Z6921,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4060 u76 76) u86 86),(R Z7672 u104 104),(R u65 Z226 65)⟩,⟨Z1077,Z5098,Z1077,Z1077⟩,⟨Z2083,(R Z6354 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z7044,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4306 u86 86),Z459,Z459⟩,⟨(R u26 Z1301 26),(R Z5358 u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6616,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u118 Z3217 118),Z7169,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z713,Z4714,Z713,Z713⟩,⟨Z1483,Z5832,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6793 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,Z7287,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R Z7528 u88 88),(R u1 Z41 1)⟩,⟨Z971,(R (R Z4946 u76 76) u86 86),Z971,Z971⟩,⟨(R Z1918 u102 102),Z6170,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6951 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4120 u76 76),(R Z7712 u104 104),(R Z294 u86 86)⟩,⟨Z1142,(R Z5201 u86 86),Z1142,Z1142⟩,⟨Z2135,Z6410,Z2135,Z2135⟩,⟨(R Z3095 u44 44),(R Z7082 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4440,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1369,(R Z5403 u86 86),Z1369,Z1369⟩,⟨Z2342,(R Z6717 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z7195 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4752 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1508,(R Z5974 u88 88),Z1508,Z1508⟩,⟨(R u113 Z2531 113),Z6829,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,Z7342,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R Z7571 u104 104),(R u1 Z102 1)⟩,⟨Z987,(R Z4987 u76 76),Z987,Z987⟩,⟨Z1983,(R Z6208 u104 104),Z1983,Z1983⟩,⟨(R Z2885 u54 54),Z6982,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4190 u86 86),(R Z7753 u104 104),(R u79 Z343 79)⟩,⟨(R u32 Z1190 32),Z5245,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2166 108),Z6464,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3115,Z7107,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),Z4500,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5439,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2360,Z6738,Z2360,Z2360⟩,⟨(R u63 Z3265 63),(R Z7220 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4784 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6030,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6855,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R (R Z7404 u88 88) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4024,Z7642,(R u36 Z161 36)⟩,⟨(R Z1018 u88 88),Z5071,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u36 Z2035 36),Z6284,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2961,Z7008,Z2961,Z2961⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4262 u86 86),(R Z7822 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1283 u90 90),(R Z5323 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2212 u44 44),(R Z6544 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),Z7129,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,Z4668,Z692,Z692⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5503,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2387,(R Z6757 u104 104),Z2387,Z2387⟩,⟨(R Z3316 u96 96),Z7248,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4811,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨Z2669,(R Z6894 u104 104),Z2669,Z2669⟩,⟨Z3682,(R Z7446 u104 104),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R Z7512 u88 88),(R u65 Z27 65)⟩,⟨Z949,(R Z4922 u76 76),Z949,Z949⟩,⟨(R u36 Z1825 36),Z6128,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2745 113),Z6934,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4072 u76 76),Z7688,(R u65 Z237 65)⟩,⟨Z1082,Z5169,Z1082,Z1082⟩,⟨Z2110,(R Z6368 u88 88),Z2110,Z2110⟩,⟨(R u127 Z3049 127),Z7050,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4320,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1305 26),(R Z5391 u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,(R Z6638 u104 104),Z2295,Z2295⟩,⟨(R u118 Z3221 118),Z7177,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z717,Z4724,Z717,Z717⟩,⟨Z1494,Z5844,Z1494,Z1494⟩,⟨(R Z2477 u44 44),(R Z6797 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3458,(R Z7308 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R Z7538 u88 88),(R u65 Z63 65)⟩,⟨Z975,(R (R Z4950 u76 76) u86 86),Z975,Z975⟩,⟨Z1923,Z6182,Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R Z6958 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4132,Z7722,(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,(R Z5205 u86 86),Z1168,Z1168⟩,⟨Z2143,Z6418,Z2143,Z2143⟩,⟨(R u108 Z3100 108),(R (R Z7088 u88 88) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4456,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1376,(R Z5407 u86 86),Z1376,Z1376⟩,⟨Z2347,Z6722,Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7204 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4765,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1514 32),Z5984,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2535 113),Z6838,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3527,Z7359,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R Z7590 u104 104),(R u65 Z117 65)⟩,⟨Z996,(R Z5033 u76 76),Z996,Z996⟩,⟨Z2016,Z6230,Z2016,Z2016⟩,⟨Z2912,Z6988,Z2912,Z2912⟩⟩,⟨⟨Z365,Z4204,Z7767,Z365⟩,⟨(R u32 Z1196 32),Z5294,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 Z2174 108),Z6492,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3124,(R Z7111 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4624,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1400 32),Z5481,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2364,Z6742,Z2364,Z2364⟩,⟨(R u63 Z3269 63),Z7228,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4792 u86 86),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 Z1624 32),Z6040,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2623 113),(R Z6866 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3596,Z7411,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4032,Z7646,(R Z188 u76 76)⟩,⟨(R Z1022 u88 88),(R Z5080 u86 86),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2039,Z6302,Z2039,Z2039⟩,⟨(R u26 Z2981 26),Z7015,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4282 u86 86),Z7839,(R u1 Z415 1)⟩,⟨(R u26 Z1289 26),(R Z5340 u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2219 108),Z6566,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3199 u54 54),Z7134,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z697,Z4680,Z697,Z697⟩,⟨(R (R Z1445 u76 76) u96 96),Z5629,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2396 u102 102),(R Z6765 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3325,Z7253,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4878,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6086,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2691,Z6902,Z2691,Z2691⟩,⟨Z3688,(R Z7461 u104 104),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3765,(R Z7518 u88 88),(R u65 Z31 65)⟩,⟨Z960,(R Z4933 u76 76),Z960,Z960⟩,⟨(R u36 Z1834 36),Z6136,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R Z6939 u104 104),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨Z247,(R Z4098 u76 76),Z7694,Z247⟩,⟨Z1090,Z5187,Z1090,Z1090⟩,⟨Z2119,(R Z6380 u88 88),Z2119,Z2119⟩,⟨(R u127 Z3057 127),Z7058,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4344,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1311 26),(R Z5395 u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2318,Z6670,Z2318,Z2318⟩,⟨(R u63 Z3232 63),Z7184,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,(R (R Z4735 u76 76) u86 86),Z721,Z721⟩,⟨Z1499,Z5869,Z1499,Z1499⟩,⟨(R Z2504 u104 104),Z6817,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3467,(R Z7319 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R (R Z7548 u88 88) u104 104),(R u65 Z67 65)⟩,⟨Z979,(R Z4959 u76 76),Z979,Z979⟩,⟨(R u38 Z1929 38),Z6190,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2855,Z6971,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z4164,Z7740,(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z5215,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2153,Z6446,Z2153,Z2153⟩,⟨(R u108 Z3107 108),(R Z7094 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z579,Z4468,Z579,Z579⟩,⟨Z1383,(R Z5411 u86 86),Z1383,Z1383⟩,⟨Z2352,Z6728,Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R Z7209 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4771,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1536,Z5992,Z1536,Z1536⟩,⟨(R (R u113 Z2540 113) u114 114),Z6844,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3538,(R Z7379 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3986 u86 86),(R Z7614 u104 104),(R u65 Z128 65)⟩,⟨Z1004,(R Z5040 u76 76),Z1004,Z1004⟩,⟨(R Z2025 u104 104),Z6246,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),Z6993,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z375,Z4232,(R Z7781 u104 104),Z375⟩,⟨(R u32 Z1202 32),Z5304,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 Z2178 108),Z6504,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3151 127),Z7117,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4636,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5486,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u38 Z2368 38),Z6749,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7237,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4796 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6052,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2634 113),Z6880,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R Z7427 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4040,(R Z7653 u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨Z1048,(R Z5084 u86 86),Z1048,Z1048⟩,⟨(R u38 (R u36 Z2043 36) 38),Z6310,(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨Z2997,(R Z7021 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),(R Z4290 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1293 26),(R Z5347 u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2235,(R Z6576 u104 104),Z2235,Z2235⟩,⟨(R u118 Z3208 118),Z7144,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z705,Z4694,Z705,Z705⟩,⟨Z1465,Z5640,Z1465,Z1465⟩,⟨(R Z2400 u102 102),Z6778,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3392,Z7262,Z3392,Z3392⟩⟩,⟨⟨(R u26 Z875 26),Z4882,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1785,Z6098,Z1785,Z1785⟩,⟨(R (R Z2697 u100 100) u114 114),Z6906,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3716,(R Z7491 u88 88),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7502 u88 88),(R u65 Z20 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z4901,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R Z1814 u100 100),Z6108,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6913,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4054 u76 76),Z7663,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z5094,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z2048 36),Z6346,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z3016 u90 90) u114 114),Z7041,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4300 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1298 26),(R Z5355 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 Z2280 108),(R Z6602 u104 104),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3213,(R Z7157 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z710,Z4708,Z710,Z710⟩,⟨Z1480,Z5703,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6786 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3433,(R Z7275 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R (R Z7524 u88 88) u104 104),(R u1 Z37 1)⟩,⟨Z967,(R (R Z4940 u76 76) u86 86),Z967,Z967⟩,⟨(R u38 Z1873 38),Z6158,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2815 63),(R Z6947 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z268,(R Z4112 u76 76),Z7706,Z268⟩,⟨Z1130,(R Z5195 u86 86),Z1130,Z1130⟩,⟨Z2131,Z6404,Z2131,Z2131⟩,⟨Z3071,Z7074,Z3071,Z3071⟩⟩,⟨⟨Z512,Z4360,Z512,Z512⟩,⟨(R Z1363 u31 31),(R Z5400 u86 86),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2330,Z6713,Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z7192,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4748 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1504 32),Z5964,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2518 49),Z6823,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3501,Z7334,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3881,(R Z7563 u88 88),Z87⟩,⟨Z984,(R Z4979 u76 76),Z984,Z984⟩,⟨(R u38 Z1939 38),Z6200,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2882 u54 54),Z6978,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u79 Z335 79),Z4180,(R Z7748 u104 104),(R u79 Z335 79)⟩,⟨Z1185,Z5240,Z1185,Z1185⟩,⟨(R u108 Z2163 108),Z6456,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3112,(R Z7100 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R Z591 u44 44),Z4494,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1392,(R Z5416 u86 86),Z1392,Z1392⟩,⟨(R u38 Z2357 38),Z6735,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3262 127),Z7216,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4781,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6018,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6850,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,(R Z7400 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z4002,Z7633,Z158⟩,⟨Z1012,(R Z5057 u86 86),Z1012,Z1012⟩,⟨(R u38 Z2032 38),Z6260,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2955 113),Z7000,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4250,(R Z7802 u104 104),(R Z400 u88 88)⟩,⟨Z1274,(R Z5320 u86 86),Z1274,Z1274⟩,⟨Z2187,Z6534,Z2187,Z2187⟩,⟨(R u127 Z3163 127),Z7125,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4656,Z689,Z689⟩,⟨(R u32 Z1412 32),Z5492,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2381,Z6754,Z2381,Z2381⟩,⟨(R u127 Z3295 127),Z7244,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4808,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6060,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2664 36),Z6889,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3654,(R Z7437 u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R Z7508 u88 88),(R u65 Z24 65)⟩,⟨Z940,(R Z4917 u76 76),Z940,Z940⟩,⟨(R u36 Z1821 36),Z6122,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2739 113),(R Z6925 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4062 u76 76),Z7677,(R u65 Z227 65)⟩,⟨Z1078,Z5100,Z1078,Z1078⟩,⟨Z2084,(R Z6358 u88 88),Z2084,Z2084⟩,⟨(R u63 Z3025 63),(R Z7046 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4308 u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1302 26),(R Z5359 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6620,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u118 Z3218 118),Z7171,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z714,Z4716,Z714,Z714⟩,⟨Z1490,Z5833,Z1490,Z1490⟩,⟨Z2454,(R Z6794 u88 88),Z2454,Z2454⟩,⟨Z3451,Z7289,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7530 u88 88),(R u1 Z43 1)⟩,⟨Z972,(R (R Z4947 u76 76) u86 86),Z972,Z972⟩,⟨(R Z1919 u102 102),Z6172,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),(R (R Z6952 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4126 u86 86),(R Z7714 u104 104),(R Z295 u102 102)⟩,⟨(R Z1153 u31 31),(R Z5202 u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨(R Z3096 u44 44),(R Z7083 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4444,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,(R Z5404 u86 86),Z1370,Z1370⟩,⟨Z2343,Z6719,Z2343,Z2343⟩,⟨(R u127 Z3250 127),Z7199,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4753,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5978,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2532 113),Z6830,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3519,Z7345,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,Z7577,(R u1 Z104 1)⟩,⟨Z988,(R Z4988 u76 76),Z988,Z988⟩,⟨Z2001,Z6210,Z2001,Z2001⟩,⟨(R u118 Z2886 118),Z6983,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4192 u86 86),Z7755,(R u79 Z344 79)⟩,⟨(R u32 Z1191 32),Z5288,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2168,(R Z6466 u104 104),Z2168,Z2168⟩,⟨(R u108 Z3116 108),Z7108,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4502,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1397 26),Z5440,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2361,Z6739,Z2361,Z2361⟩,⟨(R u63 Z3266 63),Z7224,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z758,(R Z4786 u86 86),Z758,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6032,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6856 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z7407 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z162,Z4026,Z7643,Z162⟩,⟨(R Z1019 u88 88),(R Z5073 u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u36 Z2036 36),Z6290,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2965,(R Z7009 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4264 u86 86),(R Z7827 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R Z5324 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2214 u44 44),Z6548,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R Z7130 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z694,Z4672,Z694,Z694⟩,⟨(R (R Z1442 u90 90) u96 96),Z5504,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2390,Z6760,Z2390,Z2390⟩,⟨Z3317,Z7249,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4835,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 (R u36 Z1723 36) 38),Z6072,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨Z2678,Z6897,Z2678,Z2678⟩,⟨Z3683,Z7450,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7513 u88 88),(R u65 Z28 65)⟩,⟨Z950,(R Z4924 u76 76),Z950,Z950⟩,⟨(R u36 Z1828 36),Z6130,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 Z2781 118),Z6935,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4076 u76 76),Z7689,(R u65 Z238 65)⟩,⟨Z1084,Z5175,Z1084,Z1084⟩,⟨Z2112,(R Z6372 u88 88),Z2112,Z2112⟩,⟨(R u127 Z3050 127),Z7052,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z492,Z4322,Z492,Z492⟩,⟨(R u26 Z1306 26),(R Z5392 u86 86),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2300,(R Z6640 u104 104),Z2300,Z2300⟩,⟨Z3222,Z7178,Z3222,Z3222⟩⟩,⟨⟨Z718,Z4726,Z718,Z718⟩,⟨Z1495,Z5847,Z1495,Z1495⟩,⟨Z2478,(R (R Z6799 u88 88) u104 104),Z2478,Z2478⟩,⟨Z3460,(R Z7309 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R (R Z7539 u88 88) u104 104),(R u65 Z64 65)⟩,⟨Z976,(R (R Z4951 u76 76) u86 86),Z976,Z976⟩,⟨(R u38 Z1925 38),Z6184,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2849 127),Z6959,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4140,Z7729,(R (R Z299 u86 86) u102 102)⟩,⟨Z1171,(R Z5206 u86 86),Z1171,Z1171⟩,⟨Z2144,Z6420,Z2144,Z2144⟩,⟨Z3101,(R Z7089 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),Z4460,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1377,(R Z5408 u86 86),Z1377,Z1377⟩,⟨Z2348,Z6723,Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z7205 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4766,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1515 32),Z5986,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2536 113),Z6839,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3528,Z7361,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,Z7596,(R u65 Z118 65)⟩,⟨Z998,(R Z5034 u76 76),Z998,Z998⟩,⟨Z2019,Z6232,Z2019,Z2019⟩,⟨(R u49 Z2920 49),Z6989,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z366,Z4206,(R Z7769 u104 104),Z366⟩,⟨(R u32 Z1197 32),Z5295,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2175 108),Z6494,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3127 63),Z7112,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4628,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1401 32),Z5483,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u38 Z2365 38),Z6744,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3270 63),Z7229,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4793 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6042,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2624 113),(R Z6868 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3613,Z7412,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4034,Z7648,(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,(R Z5081 u86 86),Z1023,Z1023⟩,⟨Z2040,Z6306,Z2040,Z2040⟩,⟨(R u26 Z2984 26),(R Z7016 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4284 u86 86),Z7850,(R u1 Z426 1)⟩,⟨(R u26 Z1290 26),(R Z5344 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2223 108),Z6568,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3200,Z7136,Z3200,Z3200⟩⟩,⟨⟨Z702,Z4684,Z702,Z702⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5630,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2397,Z6767,Z2397,Z2397⟩,⟨Z3327,Z7254,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4879,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6088,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6903 u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3697,(R Z7471 u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R Z7519 u88 88),(R u65 Z32 65)⟩,⟨Z961,(R Z4934 u76 76),Z961,Z961⟩,⟨(R u36 Z1837 36),Z6138,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),Z6942,(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨Z261,(R Z4100 u76 76),Z7696,Z261⟩,⟨Z1093,Z5189,Z1093,Z1093⟩,⟨Z2121,(R Z6390 u88 88),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z7062,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4348,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1314 26),(R Z5396 u86 86),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2319,Z6672,Z2319,Z2319⟩,⟨(R u63 Z3233 63),Z7185,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z722,(R Z4736 u76 76),Z722,Z722⟩,⟨Z1500,Z5954,Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z6818,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,Z7320,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R (R Z7549 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z980,(R Z4961 u76 76),Z980,Z980⟩,⟨(R u38 Z1931 38),Z6192,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2859,Z6972,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R Z7741 u104 104),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),Z5218,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,Z6448,Z2154,Z2154⟩,⟨Z3108,Z7095,Z3108,Z3108⟩⟩,⟨⟨(R Z587 u44 44),Z4482,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1387,(R Z5412 u86 86),Z1387,Z1387⟩,⟨(R u38 Z2353 38),Z6731,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3258 127),(R Z7211 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4776,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5994,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z6845,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,(R Z7380 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3988 u86 86),(R Z7617 u104 104),(R u65 Z129 65)⟩,⟨Z1005,(R Z5042 u76 76),Z1005,Z1005⟩,⟨(R Z2027 u104 104),Z6248,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6994 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z377,Z4234,Z7795,Z377⟩,⟨Z1205,Z5307,Z1205,Z1205⟩,⟨Z2179,Z6512,Z2179,Z2179⟩,⟨(R u127 Z3152 127),Z7118,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5488,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2375,(R Z6750 u88 88),Z2375,Z2375⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7238,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4797 u86 86),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6054,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6882,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,Z7433,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4042,Z7654,(R (R Z193 u76 76) u100 100)⟩,⟨Z1063,(R Z5085 u86 86),Z1063,Z1063⟩,⟨(R u38 Z2044 38),Z6312,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3003,Z7023,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z441 65),(R Z4292 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1294 26),(R Z5348 u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2241,Z6580,Z2241,Z2241⟩,⟨Z3209,(R Z7145 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z706,Z4696,Z706,Z706⟩,⟨(R Z1470 u31 31),Z5647,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6779 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3394,Z7264,Z3394,Z3394⟩⟩,⟨⟨Z887,Z4886,Z887,Z887⟩,⟨Z1808,Z6100,Z1808,Z1808⟩,⟨(R (R Z2699 u100 100) u114 114),Z6907,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3719,(R (R Z7494 u88 88) u104 104),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7503 u88 88),(R u65 Z21 65)⟩,⟨Z917,Z4902,Z917,Z917⟩,⟨(R Z1815 u100 100),(R Z6114 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6914,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4056 u76 76),(R Z7669 u104 104),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z5095,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2049 36),Z6348,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z3017 u90 90) u114 114),Z7042,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4302 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1299 26),(R Z5356 u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6604 u104 104),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u118 Z3214 118),Z7159,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z711,Z4710,Z711,Z711⟩,⟨Z1481,Z5706,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6790,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7277 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7525 u88 88),(R u1 Z38 1)⟩,⟨Z969,(R (R Z4944 u76 76) u86 86),Z969,Z969⟩,⟨Z1911,Z6166,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6948 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,(R Z4114 u76 76),Z7708,Z275⟩,⟨Z1133,(R Z5196 u86 86),Z1133,Z1133⟩,⟨Z2133,Z6406,Z2133,Z2133⟩,⟨Z3086,Z7078,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z517 15),Z4364,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1364 u31 31),(R Z5401 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2338,Z6714,Z2338,Z2338⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7193,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4749 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1506 26),Z5968,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2524 49),Z6826,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R Z7336 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R Z7565 u88 88),(R u1 Z91 1)⟩,⟨Z985,(R Z4983 u76 76),Z985,Z985⟩,⟨(R u38 Z1942 38),Z6202,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2883 u54 54),Z6979,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u79 Z340 79),Z4184,(R Z7750 u104 104),(R u79 Z340 79)⟩,⟨(R u32 Z1187 32),Z5243,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2164 108),Z6458,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3113 108),Z7104,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z618,Z4496,Z618,Z618⟩,⟨Z1393,(R Z5417 u86 86),Z1393,Z1393⟩,⟨Z2358,Z6736,Z2358,Z2358⟩,⟨(R u127 Z3263 127),Z7217,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4782,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6026,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2594,Z6852,Z2594,Z2594⟩,⟨Z3575,(R Z7401 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4018,Z7634,(R u36 Z159 36)⟩,⟨Z1016,Z5066,Z1016,Z1016⟩,⟨(R u38 Z2033 38),(R Z6268 u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2956 113),(R Z7002 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4254 u86 86),Z7804,(R Z401 u104 104)⟩,⟨Z1277,(R Z5321 u86 86),Z1277,Z1277⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7127,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,Z4660,Z690,Z690⟩,⟨(R u32 Z1413 32),Z5499,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2384,Z6755,Z2384,Z2384⟩,⟨(R u127 Z3296 127),Z7245,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4809,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6062,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2666 36),Z6890,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3656,Z7441,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7509 u88 88),(R u65 Z25 65)⟩,⟨Z941,(R Z4919 u76 76),Z941,Z941⟩,⟨(R u36 Z1822 36),Z6124,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2743 113),Z6929,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4064 u76 76),Z7684,(R u65 Z232 65)⟩,⟨Z1079,Z5135,Z1079,Z1079⟩,⟨Z2107,(R Z6362 u88 88),Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z7047,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,(R Z4310 u86 86),Z472,Z472⟩,⟨(R u26 Z1303 26),(R Z5362 u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6626,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3219,(R Z7174 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z715,Z4718,Z715,Z715⟩,⟨Z1491,Z5835,Z1491,Z1491⟩,⟨(R Z2475 u44 44),(R Z6795 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3452,Z7291,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R (R Z7532 u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z973,(R (R Z4948 u76 76) u86 86),Z973,Z973⟩,⟨(R Z1920 u102 102),Z6174,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6955 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4128 u86 86),(R Z7715 u104 104),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1154 u31 31),(R Z5203 u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2141,Z6414,Z2141,Z2141⟩,⟨(R Z3097 u44 44),(R Z7084 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4452,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1371,(R Z5405 u86 86),Z1371,Z1371⟩,⟨Z2344,Z6720,Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z7202 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4760,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5980,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2533 113),(R Z6832 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3524,(R Z7355 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3974 u76 76),(R Z7581 u104 104),(R u65 Z115 65)⟩,⟨Z989,(R Z4989 u76 76),Z989,Z989⟩,⟨Z2002,Z6218,Z2002,Z2002⟩,⟨(R u118 Z2896 118),Z6984,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4194,Z7758,(R u79 Z346 79)⟩,⟨Z1192,Z5289,Z1192,Z1192⟩,⟨Z2172,Z6482,Z2172,Z2172⟩,⟨(R u108 Z3117 108),Z7109,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4506,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1398 26),Z5441,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u38 Z2362 38),Z6740,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3267 63),Z7226,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4787 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u32 Z1617 32),Z6034,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2621 113),Z6862,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,(R Z7408 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z173,Z4028,Z7644,Z173⟩,⟨Z1020,(R Z5075 u86 86),Z1020,Z1020⟩,⟨(R u36 Z2037 36),Z6292,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2977,Z7010,Z2977,Z2977⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4266 u86 86),(R Z7829 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),(R Z5325 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2217 108),Z6556,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3187,Z7131,Z3187,Z3187⟩⟩,⟨⟨Z695,Z4676,Z695,Z695⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5506,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2393,Z6761,Z2393,Z2393⟩,⟨Z3319,(R Z7250 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4836,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z6074 u104 104),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2680,Z6900,Z2680,Z2680⟩,⟨Z3684,(R Z7454 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7514 u88 88),(R u65 Z29 65)⟩,⟨Z951,(R Z4929 u76 76),Z951,Z951⟩,⟨(R u36 Z1830 36),Z6132,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6936,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4092 u76 76),(R Z7690 u104 104),(R u65 Z239 65)⟩,⟨Z1087,Z5183,Z1087,Z1087⟩,⟨Z2113,(R (R Z6374 u88 88) u104 104),Z2113,Z2113⟩,⟨(R u127 Z3051 127),(R Z7054 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z503,Z4338,Z503,Z503⟩,⟨(R u26 Z1307 26),(R Z5393 u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2304,(R Z6644 u104 104),Z2304,Z2304⟩,⟨(R u118 Z3223 118),Z7180,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z719,Z4732,Z719,Z719⟩,⟨Z1496,Z5850,Z1496,Z1496⟩,⟨(R Z2479 u44 44),(R Z6803 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3464,(R (R Z7313 u88 88) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R Z7542 u88 88),(R u65 Z65 65)⟩,⟨Z977,(R Z4953 u76 76),Z977,Z977⟩,⟨(R u38 Z1926 38),Z6186,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2850 127),Z6960,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z4142,(R Z7734 u104 104),Z300⟩,⟨Z1174,(R Z5207 u86 86),Z1174,Z1174⟩,⟨Z2145,Z6434,Z2145,Z2145⟩,⟨(R u108 Z3105 108),(R Z7091 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4462,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1381,(R Z5409 u86 86),Z1381,Z1381⟩,⟨(R u38 Z2350 38),(R Z6724 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3255 127),(R Z7207 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4768 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1516 32),Z5988,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2537 113),(R Z6841 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3531,(R Z7370 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,Z7604,(R u65 Z126 65)⟩,⟨Z999,(R Z5038 u76 76),Z999,Z999⟩,⟨Z2022,Z6242,Z2022,Z2022⟩,⟨(R u49 Z2932 49),Z6991,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z369,Z4224,Z7770,Z369⟩,⟨(R u32 Z1199 32),Z5296,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2176 108),Z6496,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3128 63),Z7114,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4632,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1404,Z5484,Z1404,Z1404⟩,⟨(R u38 Z2366 38),Z6747,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7231 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4794 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6046 u88 88),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2632 113),Z6870,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,Z7423,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4036,Z7649,(R Z190 u100 100)⟩,⟨Z1025,(R Z5082 u86 86),Z1025,Z1025⟩,⟨(R u38 (R u36 Z2041 36) 38),Z6307,(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨Z2992,(R Z7018 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),(R Z4286 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1291 26),(R Z5345 u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2224 108),Z6572,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3201 u54 54),(R Z7138 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z703,Z4688,Z703,Z703⟩,⟨Z1447,Z5634,Z1447,Z1447⟩,⟨(R Z2398 u102 102),Z6775,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3357,Z7256,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4880,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,Z6090,Z1765,Z1765⟩,⟨(R Z2695 u114 114),Z6904,(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3706,(R Z7489 u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3774,(R Z7521 u88 88),(R u65 Z34 65)⟩,⟨Z964,(R Z4935 u76 76),Z964,Z964⟩,⟨(R (R u36 Z1840 36) u44 44),Z6140,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),Z6943,(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4104 u76 76),(R Z7698 u104 104),(R u38 Z262 38)⟩,⟨(R Z1098 u54 54),Z5190,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2122,(R Z6398 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z7067,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4350,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1341,(R Z5397 u86 86),Z1341,Z1341⟩,⟨Z2321,Z6690,Z2321,Z2321⟩,⟨(R u63 Z3234 63),(R Z7188 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z723,(R Z4738 u76 76),Z723,Z723⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5956,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2510 49),Z6819,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,Z7321,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R (R Z7551 u88 88) u104 104),(R u65 Z69 65)⟩,⟨Z981,(R Z4962 u76 76),Z981,Z981⟩,⟨(R u38 Z1933 38),Z6194,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2877,Z6973,Z2877,Z2877⟩⟩,⟨⟨(R u79 Z328 79),Z4172,Z7742,(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),Z5219,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2155,Z6450,Z2155,Z2155⟩,⟨(R u108 Z3109 108),Z7096,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4484,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1388,(R Z5413 u86 86),Z1388,Z1388⟩,⟨Z2354,Z6732,Z2354,Z2354⟩,⟨(R u127 Z3259 127),(R Z7212 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4777,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5996,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6847,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3547,Z7387,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,Z7627,(R u65 Z130 65)⟩,⟨Z1006,(R Z5051 u76 76),Z1006,Z1006⟩,⟨(R Z2028 u104 104),Z6250,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),Z6995,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z378,Z4238,(R Z7797 u104 104),Z378⟩,⟨Z1235,(R Z5314 u86 86),Z1235,Z1235⟩,⟨Z2180,Z6522,Z2180,Z2180⟩,⟨(R u127 Z3153 127),Z7120,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1408 26),Z5489,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2377,Z6751,Z2377,Z2377⟩,⟨(R u127 Z3291 127),Z7239,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4798 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6056,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6884,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,Z7434,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z4044,Z7657,Z194⟩,⟨Z1064,(R Z5086 u86 86),Z1064,Z1064⟩,⟨(R u38 Z2045 38),Z6314,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3012 u114 114),Z7033,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4294 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1295 26),(R Z5349 u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2269 108),Z6588,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3210,Z7151,Z3210,Z3210⟩⟩,⟨⟨Z707,Z4698,Z707,Z707⟩,⟨(R Z1471 u31 31),Z5650,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6782,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z7265 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z912 u86 86) u90 90) u114 114),Z4891,(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z1810,Z6102,Z1810,Z1810⟩,⟨Z2700,Z6908,Z2700,Z2700⟩,⟨Z3721,(R Z7497 u88 88),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36412 ok36412)

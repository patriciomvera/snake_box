import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s31036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 417827) (lf 7822239238048180518958) (lf 417827) (lf 417827)) (node (lf 102158438002440724053245970) (lf 1099000916571226162) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584210991) (lf 8560199054298754662412) (lf 7584210991) (lf 7584210991))) (node (node (lf 92368641532036) (lf 3441021) (lf 92368641532036) (lf 92368641532036)) (node (lf 7315365933) (lf 9150593980134220103758) (lf 7315365933) (lf 7315365933)) (node (lf 135804250415255) (lf 118760544919622) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880247) (lf 8707809040083765051412) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 963856087935844376) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 1004384090159480844) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890928797) (lf 7305541231908302716936) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224522429) (lf 990895278289027128) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8043618171440365453450) (lf 981870488190664732) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023044231) (lf 1062930883168428052) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 990910674404868104) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 8707908141265799938108) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 117659958689846) (lf 127005875314855) (lf 127005875314855)) (node (lf 1744981) (lf 129757338239032) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 6936723450620822208532) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 1597484) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1135026961187209306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1117015867454570708) (lf 1004423676739420234) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641238745) (lf 1044926379994841126) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981046450943836164) (lf 1135007169977434136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 891817738975625228) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 8559955857719852957704) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 945866977925742648) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 95668786282536) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519692063694914) (lf 909818390569893926) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15503777959) (lf 8707529812508821061644) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 1044953873959944260) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1155205) (lf 3162467) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 116562057658446) (lf 7046897705) (lf 7046897705)) (node (lf 119311307530389) (lf 990895278490615868) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724936101522781798484) (lf 909808493555810324) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 702640716170477700) (lf 117655261069347) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289668611578869858322) (lf 860285394489851912) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003407790235) (lf 120960775348316) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 846770192461004842) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659603) (lf 756690502258327580) (lf 5838659603) (lf 5838659603)) (node (lf 16980091067) (lf 1062954524816015372) (lf 16980091067) (lf 16980091067)) (node (lf 827427) (lf 8560090965708674318344) (lf 827427) (lf 827427)) (node (lf 9445859000902036996286) (lf 1062970465587003448) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 95665028186156) (lf 221199) (lf 221199)) (node (lf 1941701) (lf 105014769418282) (lf 1941701) (lf 1941701)) (node (lf 128108541542568) (lf 8560090967907697573900) (lf 128108541542568) (lf 128108541542568)) (node (lf 3326257) (lf 9003056051943247773766) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 14630649946) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470204565) (lf 122610043617348) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 7305793440084505690132) (lf 16980549845) (lf 16980549845))) (node (node (lf 1140957193) (lf 95667175669776) (lf 1140957193) (lf 1140957193)) (node (lf 2007219) (lf 1004418174752014344) (lf 2007219) (lf 2007219)) (node (lf 68725718556701) (lf 1099000919389798492) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 1098997067743658026) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 113260167282716) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 1004406080929234964) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 8707709954294892953608) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8707755018878469062716) (lf 3227907) (lf 3227907))) (node (node (lf 1826967) (lf 16912449580) (lf 1826967) (lf 1826967)) (node (lf 16040714439) (lf 1098983323848310826) (lf 16040714439) (lf 16040714439)) (node (lf 15772246187) (lf 972880883000770572) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 8707908158857985982556) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548869) (lf 3440975) (lf 548869) (lf 548869)) (node (lf 15302197380) (lf 9297996778346138517550) (lf 15302197380) (lf 15302197380)) (node (lf 118211795902611) (lf 107758515421240) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911055) (lf 9002956940865608237068) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 3154468903) (lf 8265123246295321624660) (lf 3154468903) (lf 3154468903)) (node (lf 135804116066455) (lf 1044943978019749958) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 1062968269248233492) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1134992876326060056) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 860280996711710732) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353237) (lf 8117197971152999383048) (lf 16980353237) (lf 16980353237)) (node (lf 139104127525053) (lf 891820483057057848) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 9150593952646429409308) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575395639430) (lf 1098959680724262932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 8707854069482969071624) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 7748524331441874059332) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 1035927981531660455) (lf 138550679928886) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 64327135158341) (lf 882808887433527356) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 6936741465019331723284) (lf 16443662515) (lf 16443662515))) (node (node (lf 80999653353768227677749252) (lf 13087752250) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154452497) (lf 14967046207) (lf 3154452497) (lf 3154452497)) (node (lf 1794139) (lf 1062972121162809418) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284696) (lf 8560136018197622521894) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14295408787) (lf 917528) (lf 14295408787) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 909804096918732812) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348640) (lf 972868788104249352) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105583) (lf 1062960569982206008) (lf 2105583) (lf 2105583))) (node (node (lf 121508719763613) (lf 113260972589096) (lf 121508719763613) (lf 121508719763613)) (node (lf 99740291233317385788735498) (lf 122610043371558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032807) (lf 7305658327697637818380) (lf 8121032807) (lf 8121032807)) (node (lf 3309863) (lf 8707854102468317904964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1613957) (lf 3342691) (lf 1613957) (lf 1613957)) (node (lf 11342766217) (lf 13825343566) (lf 11342766217) (lf 11342766217)) (node (lf 134704470319301) (lf 1062972120223285308) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114419) (lf 1044916484390191124) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301985295) (lf 9663873040) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 860290892048072712) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 127558315868264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 1062942977796014122) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 10469343260) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 1098955282677751820) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 891787497708126216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 1099008059235991608) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 954863182198259756) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941645) (lf 1004410480452206634) (lf 1941645) (lf 1941645)) (node (lf 1925227) (lf 891789696731381772) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 1044953874899468370) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 102266259726474) (lf 136354475212896) (lf 102266259726474) (lf 102266259726474)) (node (lf 9002984002601856041108) (lf 1044942878508122180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147507) (lf 8560172037099036901396) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956873) (lf 113259361976336) (lf 9731956873) (lf 9731956873)) (node (lf 16443220117) (lf 990866691188293640) (lf 16443220117) (lf 16443220117)) (node (lf 123709890978005) (lf 1099005860212703327) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792886373586534460) (lf 990889780730855474) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 123155772080156) (lf 6107144219) (lf 6107144219)) (node (lf 5704818693) (lf 891794096455729172) (lf 5704818693) (lf 5704818693)) (node (lf 7852630117) (lf 8117450172732132589576) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8560199080687033729084) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1008922871206674476) (lf 1318945) (lf 1318945)) (node (lf 1695889) (lf 122607492333618) (lf 1695889) (lf 1695889)) (node (lf 68727060930661) (lf 9002857861673805905932) (lf 68727060930661) (lf 68727060930661)) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3277139) (lf 286739) (lf 286739)) (node (lf 56628003266567) (lf 123156980039726) (lf 56628003266567) (lf 56628003266567)) (node (lf 133605361377491) (lf 122609103093816) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584211053) (lf 1098997065730392076) (lf 7584211053) (lf 7584211053))) (node (node (lf 10403029131) (lf 1597475) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 9150593983432754987092) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061472918) (lf 1098987168514957382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 9003001981259928535060) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7748434236364146507923) (lf 95660598984728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 105012756152332) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 6124985639985762959368) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513899808129212) (lf 1044942872669356088) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 783718697226567720) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047012361) (lf 1004400584578973734) (lf 7047012361) (lf 7047012361)) (node (lf 16040927463) (lf 666609714423037964) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 9002902928456405270596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 1116992771199991862) (lf 1384489) (lf 1384489)) (node (lf 51132995510293) (lf 909830485197799484) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 8560054943508725055508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997286160605188) (lf 14631329882) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583670313) (lf 1004379691844468744) (lf 7583670313) (lf 7583670313)) (node (lf 67626072694859) (lf 122610043732050) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 8707755006783841157158) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295408773) (lf 1008919572671741976) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 118760074739724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305049) (lf 6936741458422261956616) (lf 15101305049) (lf 15101305049)) (node (lf 2056431) (lf 1044950569250865208) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 11275206696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314800843) (lf 1044926379995160614) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 6936741460621285212172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260715) (lf 9003074065242245660740) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 127554691580040) (lf 14227996756) (lf 127554691580040) (lf 127554691580040)) (node (lf 134705007239381) (lf 891820491177246788) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104933028069) (lf 7305757411287486660628) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892722831) (lf 92368640737296) (lf 13892722831) (lf 13892722831)) (node (lf 16308920467) (lf 1004410478170505224) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057755) (lf 134154915668084) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 8560136020396645777450) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759301653) (lf 6862972507520915324956) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564859) (lf 1004393986301149204) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 1062924286098341896) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 8117450201319434911804) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 981886979388424236) (lf 1564833) (lf 1564833)) (node (lf 15906611341) (lf 1004418177033715754) (lf 15906611341) (lf 15906611341)) (node (lf 16040960235) (lf 990868890009927692) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 9003002015344788996178) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2751668233) (lf 3424633) (lf 2751668233) (lf 2751668233)) (node (lf 1053944579064422538) (lf 138555109113976) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12618104422856248672326) (lf 1062972120760156228) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986896951) (lf 8117459186528457113620) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805715081) (lf 123154966773776) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 1062954524547579912) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853205) (lf 1099008066416705644) (lf 14832853205) (lf 14832853205)) (node (lf 139105067180253) (lf 8560181060790966075442) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361547) (lf 8043708243428550230044) (lf 10537361547) (lf 10537361547)) (node (lf 1026937276495052932) (lf 945837291984273428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 972886380290555912) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 9002956967253887303740) (lf 3178765) (lf 3178765))) (node (node (lf 6509830169) (lf 1008926169741606956) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 1004410480989077554) (lf 1728595) (lf 1728595)) (node (lf 13429788193594314407980) (lf 8560172032700990390284) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 102266795671606) (lf 100617059377319) (lf 100617059377319)) (node (lf 8043744303020015894674) (lf 120959097602104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323242088) (lf 8707908114877520871436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 13087604776) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 9298140915524447191126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136904298930391) (lf 118760813355082) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554777) (lf 7231889380094826070054) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46730922074117) (lf 819750793317302296) (lf 46730922074117) (lf 46730922074117)) (node (lf 94902964506261946789871642) (lf 1004406080392364044) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 7305577260705321746440) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 990900775847247928) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 1008898681950535720) (lf 86322065875085) (lf 86322065875085)) (node (lf 180326886834184) (lf 882810541465698342) (lf 180326886834184) (lf 180326886834184)) (node (lf 16040911047) (lf 7748299120674179547148) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 8560235113882099269700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 136351925076026) (lf 31338833174537) (lf 31338833174537)) (node (lf 12544308438262509879316) (lf 118760075132988) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434676557187077582389332) (lf 9002812830075578630164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321394720901) (lf 1597552) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369155862459154472) (lf 747672311309844488) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 138003542139091) (lf 1062972121699680338) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 9003074048749571244070) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910023) (lf 119854284357656) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860061) (lf 1004423672578670604) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005191840) (lf 8560054936911655288840) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023647) (lf 127557845188664) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615890572) (lf 1134999473396514856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1941707) (lf 1098983323579875366) (lf 1941707) (lf 1941707)) (node (lf 136904835915945) (lf 8560054939110678544396) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211569) (lf 1044953874094161990) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 58827831894059) (lf 14362214486) (lf 58827831894059) (lf 58827831894059)) (node (lf 134704738771093) (lf 1004413780731969604) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114405) (lf 8117414150532183326740) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706439) (lf 9664036880) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322962) (lf 909832137216704520) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725718605853) (lf 1044956066809110620) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558109) (lf 8560172049193664806954) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330320810210796666888) (lf 8043600157037493141532) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 581699) (lf 1004400583371014164) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 7748479262460251439112) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 7453376421863937851452) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 14630469676) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 1004423674591936554) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943819) (lf 7231970430594467725324) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 1098999269853921372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124898317) (lf 8265105228598277226574) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311441748167) (lf 909835989198389318) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 9002920916466635718676) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 8265123208911926280208) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1098953083654496264) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 6567671468958578475016) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 882808885621522488) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111123) (lf 9298113862040845713436) (lf 14698111123) (lf 14698111123)) (node (lf 5302181895) (lf 122610043224084) (lf 5302181895) (lf 5302181895)) (node (lf 1941733) (lf 972892977360420872) (lf 1941733) (lf 1941733)) (node (lf 3293453) (lf 1098997068951617596) (lf 3293453) (lf 3293453))) (node (node (lf 15100813457) (lf 1135030259721961516) (lf 15100813457) (lf 15100813457)) (node (lf 50033618214931) (lf 122610043469874) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484325) (lf 8117459182130410602508) (lf 16980484325) (lf 16980484325)) (lf 3539273))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 90117) (lf 90117)) (node (lf 1384581) (lf 8264961095818015064110) (lf 1384581) (lf 1384581)) (node (lf 102158438020455122562727954) (lf 105015977410616) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449731119) (lf 8707773006888699510796) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 7315234829) (lf 9298167932724164952142) (lf 7315234829) (lf 7315234829)) (node (lf 135804116164807) (lf 122610043633734) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 9002956945263654748180) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 981870486713761816) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 860278797688422412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980386013) (lf 7453115184498247565320) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527069) (lf 1044938474622779448) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 9150566931048665137180) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 1062972117538930708) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449944167) (lf 1044953869933412360) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 9003056046445689634876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 123157516910646) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995625029) (lf 134153237332024) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 8117315071340380995604) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740152582149) (lf 119852807585827) (lf 24740152582149) (lf 24740152582149)) (node (lf 3154485289) (lf 9298276025712291807322) (lf 3154485289) (lf 3154485289)) (node (lf 136354006221012) (lf 1044946177043005514) (lf 136354006221012) (lf 136354006221012)) (node (lf 141303956185305) (lf 1062940778772758566) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981046451145187332) (lf 12482723864) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103916399583387) (lf 891789698409218060) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 8707529810309797806088) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 118760812396600) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638229) (lf 783718701655769128) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175256455500754599946) (lf 1004413778718703654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266164902) (lf 9002677717688710758412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 1062968272469459012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 7046766601) (lf 117661569302606) (lf 7046766601) (lf 7046766601)) (node (lf 121510330785989) (lf 1004423675799896124) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250566740) (lf 945837291111645204) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1171471) (lf 1117012562409111587) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 1004400582565707784) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 122610312216668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 882798990016839722) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 92369446043676) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 1062926485121916940) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 8707664918298619166728) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 1098999263142838328) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 1116988373152940076) (lf 778267) (lf 778267)) (node (lf 1613965) (lf 860290894329774122) (lf 1613965) (lf 1613965)) (node (lf 1117020816129425576) (lf 8707664920497642422284) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162419) (lf 9003074066341757288518) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 136354072559706) (lf 129205167055019) (lf 129205167055019)) (node (lf 9003002018649834406084) (lf 990899676335603775) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547861) (lf 7748515297854340235284) (lf 16443547861) (lf 16443547861))) (node (node (lf 10035172900632860393480) (lf 783705507516235792) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443138197) (lf 118760074706952) (lf 16443138197) (lf 16443138197)) (node (lf 12839492374438441861204) (lf 1062977068226936936) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 8707908131370195288106) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 116558702215196) (lf 1946378259) (lf 1946378259)) (node (lf 1663171) (lf 882810540257738772) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9002857859474782650376) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 9002902924058358759484) (lf 3252619) (lf 3252619))) (node (node (lf 1564815) (lf 1008919572671741996) (lf 1564815) (lf 1564815)) (node (lf 13893165199) (lf 1098971775352168490) (lf 13893165199) (lf 13893165199)) (node (lf 9224444023324234301610) (lf 8117414146134136815628) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 9003056064037875679324) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 113261375242286) (lf 1368103) (lf 1368103)) (node (lf 133605361361107) (lf 122608700391480) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911023) (lf 990910674673303564) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033385995) (lf 3408255) (lf 5033385995) (lf 5033385995)) (node (lf 3154468879) (lf 9150566961834990714964) (lf 3154468879) (lf 3154468879)) (node (lf 9076798002144061571270) (lf 1062958376529264710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 1098997066267262996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 92361929850904) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 765688908842614796) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832803997) (lf 8559919828922833928200) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131228) (lf 945863679390810168) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569877) (lf 9298167905236374257692) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 1099000914557960212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927719) (lf 9003001974662858768392) (lf 7449927719) (lf 7449927719)) (node (lf 3408153) (lf 972886384317087812) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3244381) (lf 872488965) (lf 872488965)) (node (lf 1035923583082487942) (lf 9150539923744552026166) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 46734814781461) (lf 1004410481660166204) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 7231889370199221420052) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 13826023502) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583686697) (lf 14497079391) (lf 7583686697) (lf 7583686697)) (node (lf 51133398278219) (lf 1098989367538212938) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933528) (lf 8707709970787567370278) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10537312389) (lf 16643981336) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 945860934504169484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 8560036922513145774088) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 1098989367538040888) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 117659019165736) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698537163) (lf 990883183862710310) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 8560036924712169029644) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424553) (lf 9003002007648207601732) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 136353267253326) (lf 15637749927) (lf 15637749927)) (node (lf 117112149942421) (lf 1098983325056270396) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1062930883168108564) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956875) (lf 85771570872336) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 1004406080123928584) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 129756869156972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 7231970447087142141994) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 981870486713892892) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 1099000914021089292) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 118756383064072) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 7305793462074738245692) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 963870381587218476) (lf 1319067) (lf 1319067)) (node (lf 15906611397) (lf 891817740988891178) (lf 15906611397) (lf 15906611397)) (node (lf 7315742795) (lf 909804095509299212) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 1062968273408983122) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1677795335) (lf 3309941) (lf 1677795335) (lf 1677795335)) (node (lf 128655344124075) (lf 138553498501216) (lf 128655344124075) (lf 128655344124075)) (node (lf 9003002017000365523092) (lf 1044942872669577284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 8707745989688981749780) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520417976457) (lf 116557896908816) (lf 88520417976457) (lf 88520417976457)) (node (lf 2007189) (lf 1004423672310235144) (lf 2007189) (lf 2007189)) (node (lf 15101305051) (lf 1099008059235991615) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245805) (lf 1044932977064607794) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107127827) (lf 10469900316) (lf 6107127827) (lf 6107127827)) (node (lf 11953940565910645915652) (lf 1004411578487455764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 8560172030501967134728) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 8707773033276978577468) (lf 3326211) (lf 3326211))) (node (node (lf 2214830105) (lf 116555749425196) (lf 2214830105) (lf 2214830105)) (node (lf 15101190289) (lf 860290894866645042) (lf 15101190289) (lf 15101190289)) (node (lf 68727060930605) (lf 7305793435686459179020) (lf 68727060930605) (lf 68727060930605)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 11677859886) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605092909203) (lf 122609640030264) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584194665) (lf 8560280119092047478796) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476770955) (lf 13087408144) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 9298167936022699835476) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 1099000917913403462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 8707908119275567382548) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1220629) (lf 360472) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 122604942196748) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 666607515399782408) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 1062957271447273528) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 11274649640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7046995977) (lf 105014500982822) (lf 7046995977) (lf 7046995977)) (node (lf 16577798375) (lf 6936642381429482881036) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 8117477227315245695044) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 3825541159) (lf 113262180548666) (lf 3825541159) (lf 3825541159)) (node (lf 64327672045589) (lf 945860937725395004) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 9002776801278559600660) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720907) (lf 15033983072) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583670289) (lf 666607518017028104) (lf 7583670289) (lf 7583670289)) (node (lf 50033349713947) (lf 990907373118521426) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 1044953871946678310) (lf 8389615723) (lf 8389615723))) (node (node (lf 954848892909928580) (lf 1135020364117164056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 118756651819020) (lf 1548349) (lf 1548349)) (node (lf 123709890961569) (lf 7231889363602151653384) (lf 123709890961569) (lf 123709890961569)) (node (lf 2056415) (lf 1062964968028782648) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939732) (lf 136350717116456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8634058124478159274122) (lf 1062954526560845862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584161833) (lf 7231889365801174908940) (lf 7584161833) (lf 7584161833)) (node (lf 3309867) (lf 8117477228414757322822) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 121510599237781) (lf 891820484734795844) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104933028053) (lf 7453331363877431509012) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745222795) (lf 756683909751963664) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 891817738707189768) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 134154915053663) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 8707709972986590625834) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 31337759301641) (lf 95667980976156) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564855) (lf 860280997248581652) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1098953083654176776) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 8560172059089269456956) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 13825065004) (lf 1826977) (lf 1826977)) (node (lf 1062970471896088716) (lf 118760074985514) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846266603) (lf 1044912086343680012) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 9003056058540317540434) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094009387) (lf 8043735292514105196622) (lf 4094009387) (lf 4094009387)) (node (lf 12617996332616565440534) (lf 1098986074036666436) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986798647) (lf 8560181044298291658772) (lf 7986798647) (lf 7986798647))) (node (node (lf 720655664502898824) (lf 9664593936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772698647) (lf 1062924286098661384) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103053766869) (lf 5460866824533992112136) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180221) (lf 8707755013380910923826) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550643867) (lf 9298086840443081441308) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 1004418175557320724) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 8707754990291166740488) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 990910677894529084) (lf 3195149) (lf 3195149))) (node (node (lf 6509830161) (lf 1135026961187029036) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 891817741525762098) (lf 50033618231379) (lf 50033618231379)) (node (lf 13429788191944845590572) (lf 8707745985290935238668) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 7822257256844736544822) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929188018558074372242) (lf 122610311200824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 9003056020057410568204) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 107214597963820) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 9298167937122211463254) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136904298930389) (lf 118760812568650) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775456473) (lf 846767993437749286) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83418980732527781374738436) (lf 11677319192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 882810539720867852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 7748299118475156291592) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 1044943972181000248) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 92366493286440) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 882796792805621798) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 972858892767887372) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 8707809066472044118084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 57728185999399) (lf 138550948364346) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510599237843) (lf 118759873044540) (lf 121510599237843) (lf 121510599237843)) (node (lf 13724936103172250681444) (lf 846758097833099284) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731940485) (lf 16644595832) (lf 9731940485) (lf 9731940485)) (node (lf 11216124825265393434640) (lf 1004393985495842824) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 138003407855819) (lf 1098993765584724050) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 7231925411090868355114) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 1135026961187029016) (lf 3691192343) (lf 3691192343)) (node (lf 68723570745373) (lf 1044940126306500620) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 8707628889501600137224) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 129756868476984) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 819750793317302316) (lf 270363) (lf 270363)) (node (lf 1663117) (lf 1098969576328912934) (lf 1663117) (lf 1663117)) (node (lf 136904835899561) (lf 8707628891700623392780) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 1062968272603676742) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 136353804124246) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 134705007206597) (lf 945863680263340100) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 8560136008302017871892) (lf 16712114389) (lf 16712114389))) (node (node (lf 13892968591) (lf 1008885487811002384) (lf 13892968591) (lf 13892968591)) (node (lf 1548467) (lf 909801897895477256) (lf 1548467) (lf 1548467)) (node (lf 68725987057749) (lf 1062970465587028060) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 8707746001783609655338) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598996) (lf 9297978754052024352796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 614467) (lf 105013293023252) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 972880882732335112) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 972886383780216892) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 15033172012) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 1044940128319766570) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943787) (lf 7305757406889440149516) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 1062977069904658536) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 79174032212100) (lf 79174032212100)) (node (lf 59927477723179) (lf 9298122896727891165262) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804250415315) (lf 909835982755938374) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 972892978165727252) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 1008885488885170192) (lf 3422773267) (lf 3422773267)) (node (lf 135801968320663) (lf 1099000913752653832) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766813) (lf 630578718380752904) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 891816085010481208) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627467) (lf 8043744272225569259548) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 990873288258060308) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 8117513223126915891208) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 8560280145480326545468) (lf 3326221) (lf 3326221))) (node (node (lf 123156108116112) (lf 136347495825452) (lf 123156108116112) (lf 123156108116112)) (node (lf 63228026183699) (lf 1004423675128807474) (lf 63228026183699) (lf 63228026183699)) (node (lf 138554371817700) (lf 8560181039900245147660) (lf 138554371817700) (lf 138554371817700)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (node (lf 1876137) (lf 9150404811357684154414) (lf 1876137) (lf 1876137)) (node (lf 120410953392339) (lf 122608163455032) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 8560235083095773691916) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 8265105231896812109908) (lf 59927477723149) (lf 59927477723149)) (node (lf 118211661586583) (lf 990900776048754758) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 990910675210174484) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1008892084880637976) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 747674510333100044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 7748263089678137262088) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527037) (lf 1062952873400696888) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15944730714125) (lf 9298140883638609985564) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 1098959680724000788) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986815079) (lf 1062968268442927112) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 9003074060844199149628) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 12214730806) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327672045651) (lf 134155384815672) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 9002758786880050085908) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 13087653934) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485265) (lf 1135030259722092640) (lf 3154485265) (lf 3154485265)) (node (lf 136354476007638) (lf 1044946171204460618) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445854497302812360920) (lf 972880884745601062) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537312403) (lf 14630469656) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 1004411577950584844) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 9002677715489687502856) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 990902974870536248) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 100066832859176) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328513094792527882) (lf 1004418176765280294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1908841) (lf 6936723446222775697420) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 1098997069488488516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3260771) (lf 1220741) (lf 1220741)) (node (lf 57728185999369) (lf 119860592590926) (lf 57728185999369) (lf 57728185999369)) (node (lf 134705007206611) (lf 1044940129527726140) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028083) (lf 118757188370452) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 1135043453861691459) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 105012487716872) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 127557845901416) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 118758664765482) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 819740897712635932) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 1062972117002059788) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 846751500763332616) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 1062977062656868408) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 1135002771930857516) (lf 188431) (lf 188431)) (node (lf 1941725) (lf 882810541734133802) (lf 1941725) (lf 1941725)) (node (lf 136355080093864) (lf 846753699786588172) (lf 136355080093864) (lf 136355080093864)) (node (lf 3195187) (lf 1062968272872112202) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 129204361715851) (lf 138553095848026) (lf 129204361715851) (lf 129204361715851)) (node (lf 8117540287063797563540) (lf 990899676537126980) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040563618513108) (lf 972885281584218132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548437) (lf 118756383383560) (lf 1548437) (lf 1548437)) (node (lf 12839366271999406669852) (lf 1062977062656868447) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672121417788) (lf 9003074050948594499626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946378251) (lf 117658213859356) (lf 1946378251) (lf 1946378251)) (node (lf 1728707) (lf 882786897200971796) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 7748515291257270468616) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 972888582803505212) (lf 3285391) (lf 3285391))) (node (node (lf 1826959) (lf 1135020364117164076) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 1099000916034355242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 8560136003903971360780) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 9003074085033454960744) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 116559910174766) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410819158163) (lf 108864469516344) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040714415) (lf 1044953870201847820) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 7449468971) (lf 9298140914424935563348) (lf 7449468971) (lf 7449468971)) (node (lf 8191327264458147414166) (lf 1062958370959122502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259515496) (lf 8560280123490093989908) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161240211) (lf 11274616856) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 801717705861644300) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053717661) (lf 8707493781512778776584) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 118760409694264) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569869) (lf 1134992876326748188) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047012421) (lf 860280998456541222) (lf 7047012421) (lf 7047012421)) (node (lf 7986798631) (lf 8707908112678497615880) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 8117459212916736180292) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981128999046) (lf 9298140897932261146678) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327135158293) (lf 891816086688284732) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 7305676346494193844244) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652990688889487364) (lf 14228676692) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686673) (lf 860264503768612872) (lf 7583686673) (lf 7583686673)) (node (lf 67626206978123) (lf 1099000918181838922) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315186392) (lf 8707745999584586399782) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 117108525670533) (lf 16912449560) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029082) (lf 945832893937762316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 8707610875103090622472) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 118761349333048) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 119858042454056) (lf 121508719730829) (lf 121508719730829)) (node (lf 15772377291) (lf 1004423674323501094) (lf 15772377291) (lf 15772377291)) (node (lf 7584161893) (lf 8707610877302113878028) (lf 7584161893) (lf 7584161893)) (node (lf 3162411) (lf 8707908145663846449220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 119860995244116) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470319253) (lf 1098981670956818492) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549875) (lf 1098959680723943444) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 756683905188560912) (lf 9731956871) (lf 9731956871)) (node (lf 12550824083) (lf 882810539452432392) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 129756868477023) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 7305757423382114566186) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 1008892084880769052) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 860278798225293332) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 990866690986672136) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 7748515319844572790844) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 1135007169977434156) (lf 1319063) (lf 1319063)) (node (lf 14832672909) (lf 909820589593149482) (lf 14832672909) (lf 14832672909)) (node (lf 7315742763) (lf 945832893065134092) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 1098997070428012626) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1677795333) (lf 3252619) (lf 1677795333) (lf 1677795333)) (node (lf 128654538793098) (lf 16643981424) (lf 128654538793098) (lf 128654538793098)) (node (lf 9003002018649834291348) (lf 1062957277017636932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147479) (lf 9002893894868871446548) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 117657408552976) (lf 9731940489) (lf 9731940489)) (node (lf 134153036513428) (lf 1044940126038065160) (lf 134153036513428) (lf 134153036513428)) (node (lf 139103322218715) (lf 1099008064269221996) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 972880885550907442) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 136349911810076) (lf 6107389979) (lf 6107389979)) (node (lf 15369674949) (lf 909808494965243924) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 8707745983091911983112) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8560235109484052758588) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 1135023662652096556) (lf 6509830173) (lf 6509830173)) (node (lf 1843345) (lf 1004406082942500914) (lf 1843345) (lf 1843345)) (node (lf 13429788193594314408036) (lf 7748515293456293724172) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 136351119769646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361344659) (lf 14497079352) (lf 133605361344659) (lf 133605361344659)) (node (lf 8657969261) (lf 8707854071681992327180) (lf 8657969261) (lf 8657969261))) (node (node (lf 13624254603) (lf 1597464) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 9298276022413756923988) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622509781) (lf 945866978798223434) (lf 123709622509781) (lf 123709622509781)) (node (lf 13872528070710125199416) (lf 9003056024455457079316) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46730922074131) (lf 123151745122328) (lf 46730922074131) (lf 46730922074131)) (node (lf 33539064422427) (lf 860290892316508172) (lf 33539064422427) (lf 33539064422427)) (node (lf 794719) (lf 6936642379230459625480) (lf 794719) (lf 794719)) (node (lf 9445872510601273245884) (lf 1098986069003108408) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663780156267462668) (lf 954855485616783400) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 180324605132808) (lf 122606687027238) (lf 180324605132808) (lf 180324605132808)) (node (lf 15638257863) (lf 7231790286609372577804) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 972892981386952772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 2751782921) (lf 123157785346106) (lf 2751782921) (lf 2751782921)) (node (lf 64327135043605) (lf 945859282216828988) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 801722101290909716) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940491) (lf 917539) (lf 9731940491) (lf 9731940491)) (node (lf 7583637521) (lf 1004384089891045384) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357961242) (lf 1004423677276291154) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1062968270456193062) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 1135024762163740696) (lf 1237015) (lf 1237015)) (node (lf 33539064438813) (lf 122610043158540) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821465) (lf 7305676339897124077576) (lf 17248821465) (lf 17248821465)) (node (lf 2056383) (lf 1098993765584617528) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939724) (lf 138549740404776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663173) (lf 1062940778773078054) (lf 1663173) (lf 1663173)) (node (lf 8121032745) (lf 7305676342096147333132) (lf 8121032745) (lf 8121032745)) (node (lf 3359023) (lf 8117513257211776352326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 138552693194836) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704738771141) (lf 1004411581708681284) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980582645) (lf 7748479269057321205780) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706443) (lf 783705503087034384) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 891787499385962504) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605909) (lf 134155385634932) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019261) (lf 7305793452179133595690) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759285257) (lf 9297942725255005323292) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 1004396185324437524) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 7231970428395444469768) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 8707746011679214305340) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 14227767340) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 122610043404330) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1062926485121597452) (lf 15906726091) (lf 15906726091)) (node (lf 3178809) (lf 1044956074325377116) (lf 3178809) (lf 3178809)))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 92918464454791) (lf 92918464454791)) (node (lf 3020251149) (lf 8265096221399022469198) (lf 3020251149) (lf 3020251149)) (node (lf 12618104422856248672278) (lf 1098986069003329604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 8707754996888236507156) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 1062972116733624328) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733455517) (lf 6124949611188743929864) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067049149) (lf 1062968271261499442) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698127515) (lf 8043735265026314502172) (lf 14698127515) (lf 14698127515)) (node (lf 5839118407) (lf 118760074805268) (lf 5839118407) (lf 5839118407)) (node (lf 1908965) (lf 9002902895471056437256) (lf 1908965) (lf 1908965)) (node (lf 3244301) (lf 1044953873423073340) (lf 3244301) (lf 3244301))) (node (node (lf 10805813393) (lf 123152819290156) (lf 10805813393) (lf 10805813393)) (node (lf 63228026200147) (lf 1004411580500721714) (lf 63228026200147) (lf 63228026200147)) (node (lf 13429788193594314358828) (lf 9002893890470824935436) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 113261912113206) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206032956583854226) (lf 127556167467064) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 9003074034455920082956) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 360483) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 9150593986731289870426) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1117015867454570708) (lf 122610043666506) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 141303956283625) (lf 118758396330022) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046451145187346) (lf 1008901980485435416) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124558541550600218) (lf 882782499154460684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 972858892499451912) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 1062958370958917688) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 1116985074618040360) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829979639883) (lf 1004410480183771174) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 8117234002149041668108) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 9002956971651933814852) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 9298140900131284402234) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530437) (lf 122610043551804) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724936103172250681428) (lf 882786895388934164) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537279629) (lf 16913031292) (lf 10537279629) (lf 10537279629)) (node (lf 1369155862459121680) (lf 860280996443275272) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 120410684874907) (lf 1099000918718709842) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 7305712387385840779306) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 123152819290136) (lf 5838675991) (lf 5838675991)) (node (lf 1423205656064000028) (lf 1044912086343999500) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 876645) (lf 7305712368694143107080) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 134154915053624) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 11677319212) (lf 778273) (lf 778273)) (node (lf 13624713357) (lf 1099000915765919782) (lf 13624713357) (lf 13624713357)) (node (lf 136355080093924) (lf 7231925394598193938444) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260721) (lf 8707854103567829532742) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 138552827412566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 1004418178778546244) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 8707709960891962720276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7600842263877932630150) (lf 79172353753104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443220147) (lf 1004413776705437704) (lf 16443220147) (lf 16443220147)) (node (lf 53332555767837) (lf 1062972122370768988) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366077) (lf 8560181056392919564330) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598984) (lf 102265050841116) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 680003) (lf 860290892853379092) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 8117414143935113560072) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 8117459208518689669180) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 917548) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 1062954526829281322) (lf 13893198023) (lf 13893198023)) (node (lf 16846250187) (lf 7453331359479384997900) (lf 16846250187) (lf 16846250187)) (node (lf 3326269) (lf 1099005866923688040) (lf 3326269) (lf 3326269)))) (node (node (node (lf 92368171745412) (lf 3391869) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926403964941) (lf 8265123242996786741326) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441748119) (lf 945864779774967878) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 8117513229723985657876) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 10469212184) (lf 5570453523) (lf 5570453523)) (node (lf 855784546461073558) (lf 860268902083624972) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 6936606350433440595976) (lf 15101305045) (lf 15101305045)) (node (lf 141304224653533) (lf 909830483788398648) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111115) (lf 9298122869240100470812) (lf 14698111115) (lf 14698111115)) (node (lf 56630151012359) (lf 1004423673115541524) (lf 56630151012359) (lf 56630151012359)) (node (lf 2007269) (lf 8707809033486695284744) (lf 2007269) (lf 2007269)) (node (lf 3457297) (lf 8707854098070271393852) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 138546787516460) (lf 319523) (lf 319523)) (node (lf 102158438020456222141603906) (lf 1044940128856637490) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 286725) (lf 286725)) (node (lf 1876101) (lf 102266258800686) (lf 1876101) (lf 1876101)) (node (lf 133605092925651) (lf 107764957872184) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 8707809035685718540300) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 3359103) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 963886876006727764) (lf 1433647) (lf 1433647)) (node (lf 135804116164759) (lf 1004423676470984774) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 1044953870738718740) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 85769423388696) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 1004393985764278284) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 972854494452875272) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 1098981670956531768) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 1008892085954936860) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035941177349128326) (lf 1098983322371915796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 8560280116893024223240) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 7453376426261984362564) (lf 3326229) (lf 3326229)))) (node (node (node (lf 873778601320824964) (lf 3490139) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 819750800968704134) (lf 136351656640566) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 51132995624981) (lf 882810542942093372) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 765693304271880212) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957888517) (lf 13087719478) (lf 24740957888517) (lf 24740957888517)) (node (lf 7583686701) (lf 9298276029010826690656) (lf 7583686701) (lf 7583686701)) (node (lf 136354476007636) (lf 1062960569982378058) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153058410315284712) (lf 8117414160427787976742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 117108525670547) (lf 15033171992) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109995) (lf 909832137485139980) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337444088922204) (lf 747672308692598792) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105591) (lf 1044946171204288568) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638221) (lf 102265856147496) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175328519691862294538) (lf 118758396649510) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584161895) (lf 7231871351402665394188) (lf 7584161895) (lf 7584161895)) (node (lf 3227943) (lf 8560280149878373056580) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 123159127523406) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121510330785941) (lf 1062954528037240892) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641320661) (lf 990873288056438804) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301723143) (lf 79167790186512) (lf 5301723143) (lf 5301723143)) (node (lf 12550856883) (lf 122604673761288) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 127557845188703) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1044928579018096682) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 837755296490553372) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198940) (lf 1098983321835044876) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 882780298319167496) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 1099005860212703288) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 12214255660) (lf 778263) (lf 778263)) (node (lf 1810573) (lf 882798991828877354) (lf 1810573) (lf 1810573)) (node (lf 136355080077480) (lf 882782497342423052) (lf 136355080077480) (lf 136355080077480)) (node (lf 3277107) (lf 990910679370924114) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 15033303136) (lf 129205167022219) (lf 129205167022219)) (node (lf 9003002018649834406036) (lf 1004423676336767044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 8117450179329202356244) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 102264245534736) (lf 9731956877) (lf 9731956877)) (node (lf 2007229) (lf 122610043125768) (lf 2007229) (lf 2007229)) (node (lf 12839492374438441861148) (lf 1099005865245966440) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852565098911132447113276) (lf 118759201636402) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3959660571) (lf 119857237147676) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1004410478975811604) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 972885280778911752) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 8117477222917199183932) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627507527822) (lf 981901273039798316) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1843407) (lf 105015306289202) (lf 1843407) (lf 1843407)) (node (lf 68727060930667) (lf 8707709956493916209164) (lf 68727060930667) (lf 68727060930667)) (lf 3260741)))) (node (node (node (node (lf 155659) (lf 3227987) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 119858445107246) (lf 56628540203047) (lf 56628540203047)) (node (lf 133604958691475) (lf 122608834625592) (lf 133604958691475) (lf 133604958691475)) (node (lf 1076488969238724782) (lf 1062968268711362572) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 1008922872280514644) (lf 3154436111) (lf 3154436111)) (node (lf 9076798002144061571222) (lf 1062972120894373958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259515448) (lf 8707854076080038838292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161436819) (lf 981877083783626776) (lf 14161436819) (lf 14161436819)) (node (lf 1405189058262908968) (lf 1004400582834143244) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16980353181) (lf 9002641686692668473352) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 990899676335603768) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 9298275991627431346204) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4765294601) (lf 860285396503117862) (lf 4765294601) (lf 4765294601)) (node (lf 6912794663) (lf 9003056017858387312648) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 8707755023276515573828) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3342685) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1008906379606097974) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327672045637) (lf 1004411581171810364) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 972870987932844052) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997285959254020) (lf 14362894422) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3020234769) (lf 630578720997998600) (lf 3020234769) (lf 3020234769)) (node (lf 51133398212635) (lf 118761350226002) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410180968664) (lf 972886382303821862) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14295474325) (lf 981897974504865816) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150619963546) (lf 1004418175020449804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585337444088922144) (lf 765686707202113544) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 990907372917112888) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 123156577386536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14698504331) (lf 1044940128051331110) (lf 14698504331) (lf 14698504331)) (node (lf 8121098345) (lf 765688906225369100) (lf 8121098345) (lf 8121098345)) (node (lf 3195179) (lf 9003056050843736145988) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 4764803079) (lf 4764803079)) (node (lf 15637749897) (lf 123159530176596) (lf 15637749897) (lf 15637749897)) (node (lf 121510599237829) (lf 1099000917242314812) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662549) (lf 7231970434992514236436) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745239183) (lf 6420223621556246741008) (lf 11745239183) (lf 11745239183)) (node (lf 16308986035) (lf 882780300131205128) (lf 16308986035) (lf 16308986035)) (node (lf 53332555817045) (lf 129757339123820) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 972880885014036522) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 1134992876326191132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516143) (lf 747678908379611156) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1044909887320424456) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 972885284268572732) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 12482723884) (lf 1319055) (lf 1319055)) (node (lf 15906414733) (lf 945860936517435434) (lf 15906414733) (lf 15906414733)) (node (lf 7181262891) (lf 118756651499532) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 8560280157574954451026) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 1677860873) (lf 1677860873)) (node (lf 128655344099466) (lf 16912449648) (lf 128655344099466) (lf 128655344099466)) (node (lf 1761367) (lf 1062957271447494724) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 972886381095862292) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 119856431841296) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1044909887320743944) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 1099008059235991647) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245757) (lf 8707746006181656166450) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 138548935098396) (lf 10537361555) (lf 10537361555)) (node (lf 14295801989) (lf 1004413777510744084) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 9002893888271801679880) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 8707809062073997606972) (lf 3293449) (lf 3293449))) (node (node (lf 2214797329) (lf 1135024762163740716) (lf 2214797329) (lf 2214797329)) (node (lf 15034073232) (lf 882810542271004722) (lf 15034073232) (lf 15034073232)) (node (lf 13429734148749317144620) (lf 972885281047347212) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 138550143057966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056162730178) (lf 14967046200) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8657969257) (lf 9003001976861882023948) (lf 8657969257) (lf 8657969257))) (node (node (lf 11476787339) (lf 13087506460) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 8265123247394833252438) (lf 131403384971407) (lf 131403384971407)) (node (lf 136903762043093) (lf 1004418179181199434) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775554793) (lf 9003074038853966594068) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190542357) (lf 7516553240) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 846753702135431180) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 7231790284410349322248) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 118760543928376) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 963862685005742120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 180326886850568) (lf 860290894061338662) (lf 180326886850568) (lf 180326886850568)) (node (lf 15638257831) (lf 7305577262904345001996) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 8117513256112264724548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 7046766631) (lf 12483166266) (lf 7046766631) (lf 7046766631)) (node (lf 12544200348022960848916) (lf 1004418178241675324) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727597867093) (lf 8117369114535909539860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246859) (lf 917571) (lf 10537246859) (lf 10537246859)) (node (lf 1369119578441187344) (lf 860278797419986952) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 104576584825608357357895706) (lf 1062964968028889170) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 8707908129171172032550) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 1008926169741606936) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860077) (lf 990868890211549196) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272225) (lf 972870987127537672) (lf 15101272225) (lf 15101272225)) (node (lf 2023663) (lf 120960775323704) (lf 2023663) (lf 2023663))) (node (node (lf 8117414155484147122316) (lf 1116985074618597416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1810635) (lf 1062972118746890278) (lf 1810635) (lf 1810635)) (node (lf 108807751488355205487820840) (lf 972870987395973132) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178801) (lf 990910678565617734) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 10134560903) (lf 10134560903)) (node (lf 32438747488267) (lf 123159664394326) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311307415701) (lf 909834883244310596) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641205973) (lf 972880883537641492) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222791) (lf 819734300642869264) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 1004411577682149384) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 1044956072647655516) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558125) (lf 972885283060613162) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31338296188937) (lf 100066027552796) (lf 31338296188937) (lf 31338296188937)) (node (lf 565315) (lf 860285395295158292) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 7305757404690416893960) (lf 1892547) (lf 1892547)) (node (lf 141304157634784) (lf 9002893916859104002108) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1269903) (lf 14362001452) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 990896932791222314) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 1098955282677432332) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 1062970472834891868) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315234859) (lf 9298113889528636407886) (lf 7315234859) (lf 7315234859)) (node (lf 12618104422856248573974) (lf 1099000917779185732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 9002902902068126203924) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 1098983321566609416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 6272523563778688778248) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 8707908135768241799218) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 8265096193911231774748) (lf 12550627475) (lf 12550627475)) (node (lf 6912860231) (lf 118757188689940) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 8707773004689676255240) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 1062968271932588092) (lf 3260685) (lf 3260685))) (node (node (lf 15100813469) (lf 1117015860944044076) (lf 15100813469) (lf 15100813469)) (node (lf 63228026216531) (lf 118760075051058) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980484331) (lf 972886380558991372) (lf 16980484331) (lf 16980484331)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 116560447045686) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206034056095482002) (lf 129755190755384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 747678905762365460) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 548908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 9298167939321234718810) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159866687700) (lf 990902975072010314) (lf 123159866687700) (lf 123159866687700)) (node (lf 141303956283609) (lf 990883183661088806) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182981044251920580612) (lf 12214255640) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124557991190806554) (lf 1004410478438940684) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827035) (lf 8117233999950018412552) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 1098987168514752568) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 1134999473395957800) (lf 103914386186381) (lf 103914386186381)) (node (lf 50033081278475) (lf 1004411579695415334) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781927) (lf 8559955859918876213260) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 990910678431400004) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 3825541129) (lf 9298167921729048674362) (lf 3825541129) (lf 3825541129)) (node (lf 134704738771155) (lf 990896933999181884) (lf 134704738771155) (lf 134704738771155)) (node (lf 13724918087124272316500) (lf 891794094777892884) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537246853) (lf 116555749425187) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 1004396184519131144) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 120960776134748) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 8560090984400371990570) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 1135030259721961496) (lf 3691175955) (lf 3691175955)) (node (lf 12685107357) (lf 1044957718492545036) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 8117369107938839773192) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 1044956066809086008) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 927837185984806956) (lf 221207) (lf 221207)) (node (lf 1810629) (lf 860285396771553322) (lf 1810629) (lf 1810629)) (node (lf 1117020816129425576) (lf 7305712370893166362636) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309873) (lf 8707908146763358076998) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 123159932829786) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134705007206549) (lf 118760409915460) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 9002857866071852417044) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 1116971880478507024) (lf 1187857) (lf 1187857)) (node (lf 1466517) (lf 945830694914506760) (lf 1466517) (lf 1466517)) (node (lf 68725987057693) (lf 1098999263142862940) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 8707755008982864412714) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345582600) (lf 9297996768450533867548) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1614019) (lf 846758100181942292) (lf 1614019) (lf 1614019)) (node (lf 1089999768121016514) (lf 8560136001704948105224) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3219847) (lf 8560181066288524214332) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 16643981356) (lf 1564823) (lf 1564823)) (node (lf 16040714443) (lf 1062942977796333610) (lf 16040714443) (lf 16040714443)) (node (lf 16846250155) (lf 7748479264659274694668) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 1099008065946943596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92368641532038) (lf 3416479) (lf 92368641532038) (lf 92368641532038)) (node (lf 4094009357) (lf 9298140911126400680014) (lf 4094009357) (lf 4094009357)) (node (lf 119311441649815) (lf 1004418178912763974) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 8560235087493820203028) (lf 16577880279) (lf 16577880279))) (node (node (lf 82814444134824463330082835) (lf 927827290380009496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161190) (lf 666609717040283660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103322218709) (lf 7231754255613330292744) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653501) (lf 118759872757816) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698373275) (lf 8265123215508996046876) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 1044916484390510612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876165) (lf 9002956938666584981512) (lf 1876165) (lf 1876165)) (node (lf 3391763) (lf 9003002003250161090620) (lf 3391763) (lf 3391763))) (node (node (lf 352291) (lf 100067235512366) (lf 352291) (lf 352291)) (node (lf 102157552558725185994768402) (lf 1062972119552196658) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211023) (lf 9002902897670079692812) (lf 7584211023) (lf 7584211023)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p31036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcaa194c35106513fbe04b8fee883f0d9420f441986ca10621c4c3610711124e290849289231484248448f8a42123a17ec35305f90c061a98300870f0d841c3438386c20e0a1c2c361070910761b2841c89171484245448d8a42123229cc51d0a71132e28f84ca898f147c26344c58a3e1312264c51f09910e2e1b0838aa1af15e482f509986ca4262812c521204940b61a9902c8f2b1454295883510fe1e541a581672046064c06180a101e543560ad90d3906e1e36439878c80f3033c03c479d8f3a07223d5c8730f55207e41e881e8f9f21cc3e750d18c7e1fa443550cf8f0a21aa866c59f0b2e1a9a1c5c0650b420e2a865c6c10d760b62864c0d701a6009a00dc01b0aa20822863c2af056223ca73dce7b085a10a47324e7b9cf610d47ca50c58076426c861c54b041143062cb9063002a08b285fc167032142f62168f96a17710d42168f98a17305f406581e6a16f1d3426e906f03da42d641f81910f331f843cc50b382da1ae41f984b4a1631b04195452f8a2a14ba1b8c03d06e142be0f684dd0d1b14543a6852b0d1a42b641b887190e621c2837c51503da13742954d5d9aba243418589a49abb0c34184891e9a133574684818b031a33ca684cd1f030e34222dfc5970b7d357668a8cfd031235727e8c57f20dd3eae7488fab08563f42855c7270e5e1c2a851d0a3125542a6849896c9ee3397c7b8842b1ead429e1b185e10abd424e84989de865b0d4419650a58076016403c50a393660c1c51350a1820a107284fd09721354276290851d0941426e02c822ca133147c2908416a12f167c2cd87408587080416150958856359a849c3351471106e1b2810508354246360832ca11f0d9420d476f90621dba846c55f0ba21c32845c3610b2a0e1a844c5970451421e0fa83430a1e420a197c351065d42161a886c1065d420e0b981b49b77178404e826e853f0d5414f4db19b7636c413b8de69b770a041398dba9da709fc7695081853641fe30586070abd097e0ff808504bd41f683e8fa107223e2a83ec393071e3ee283dcdcf02aa366a83cc72f0e4a1ab283bc03320eb15ac1b547e990621fa23c2c8310f0941ce186863ea0e30d5c0c4902920a21fac3c3c7df0f0d41be02482089af735ec6c584291ad141b62a985550d993fd62d08ff4909715a4425506b8f861e02834d0570ea21d02833c08d04b91f0e43b87c2a0cb043c20f42f7869a0bda831c575041141861b0805f01b60e2a82fc041041141762908ff9004e05bc0f347b591121ed2296c5150a5a063c82dc83520b321fc3ca50578d7a1aec2af44b782d212da41dc83d1075415601f8101004d414e35c816d063506e628e85010a7106de0db81cb037140e62a490390be5414621a80f7024140de04c85570aa609c40bb80268edb21e43b646af8d5e40da3add04b1a951abe3ad8d4b0afe412a355c6af0e4e1aaa827c3b51e19413640b88890f11412e1c98f0c8ff71b6c2f9475b8eb615fc3fd50478aa2152c1c350458a9240e6428887710813b9e30985ee90ab1b6c21986408ec7172c2f7475ba072154401d80270afe3c342be8f3d0ac241146e7803320961d6c1ab902906d6391421481051e591d6e2bc8f3b0aa200ec01380f51e7a15842a687e30fca1d6c3b187c310aa411c16d8ee70402187c162831104de3b142e6827d0bdd411e2bc8f3b1e7a3bfc82386dd0be1412e2bc90498c263cea823ceff0af20a0479d5045a07200ec8155043818206640d081e6a0830e34786503f8646079a81ec7e5207721b442a503980b63c5c1c6857f1e1940c636e86408ff71fec78647658eca21a4320502d8d0e053418047fb8ff640c479147fba06e40b481c87e30eb61fec1ab854b0106009400e838d1e2e0e1c1ea83a50b9615e479d502d806600bc8165039a07215f479e503986ae15841b58421205210bc2148e451e6e3cb481d90391e2d40b66a5902d1b9d40ee012854f004610740be841b0a96007400b8c15182e0e1c24280d503ce06940995039871a40de2ba8f38a06b1fec43b87e2a06703846a550318a96009400e85751e720e3478b83dd070d40be00e801700f540b600e8017205703b403d50298ada00d421a836aa04f10b407c8120a04b1a1c0a6848ea04707b40e4852b0f362224419478390ba1e0a810c7fb10ee1dc280fc6970d3a1d02058c18901614076349901b8f2220f443a5019869a04ec33782f90d261f34444886ea02f1afc26340818126030203fc081002a01fa80ac5bd20271a6c35187408beb018411645f18bea14f42f850118b9617ca71cce3b05ce3932081c2e705b638e2080c1030202079a805c277201540063e1887710cd0a761aa829c8e2b148c30683e48e271c4c39287148f5b40043d6500f90ee1fea3f6c75b0fd9403643b87aca017001c00185cd04b9212e36e85f290231d94408475f8ebe212a3e3c7650f8d1fbe3af87eea0131ffc436880ea00f1da43d950058be6400e3fd900190ee21423d2c8790f49200e2ba857f0af23eb214cc35505311da63b488029fff1d2c3474ffd88ae3fea3d1c8770f453fee1af83708efb21943be4ff9828e052c0134ff7829205140134ff580ca08b27f9c7d7111221ea7f8c07500ee009a7f7c29304d13b4e14182751da53fb60e681d503693fae0e781d703693fa621784231e6935c61c683931ae13f9e02e806103cd) (ReplayFast.packedGroup 6 0x7c48dbc52f05f21f4e3e9883ea36b3fdc01382c9060146ce166832ca363153482f5055812641528d7c3e913c543960f6816909a6439486d45c783da171a8ccc30b233146b61f4838685f30c2c09d866f05f11a362d781ed09ba18dc34651ab831606346cd4f5b9eb63d3c1c68f749297252c4f984d3129d252e26884df129546a66dd84cb013205e4137855b004d469e02c91a5807601f28d1c5eb0dd1410679c90411e2d46860a6849292131344484519f8d6a428a8cec1f102b9466e336868e939704ec09e89caa33304ec8c5519782de06ba8cac10d0212079a8c9c03d00f9464609781aea10706d4841817104dd463e02c909b0aa609bc00b807ca31b005c00e807ca3171d34883c1f1220d408e02080c0825b142c09681b5036602dc811518986a205cc0f3518782e60cba8c2c175075a1322896c06f2259460e285812d024e009a8c0c74f0bd61ad426886e4a2ff0864150515b8286456a8bec16d063945ee0d18100a2f3024c8bbc5d704d9455e28787108b8f059c35c84d3063a455c0c945c58b8a152c2e3422381ae088c14f5175880a123a828c515027a4144297515f8c1a457a8b9c06f02b945c62ef826ea2df1ad4372516d82ba1e443e8516b807201ea8b4c80b1071049e0b7812703611b8e26d81f10dc5459e0a684908dc7436c84086e2a2cb107c23550a38e92428a8b1d0c9053d4586398829ea2bf036c14f515d82e606ca8adc67505ed45661d7817d099144268848808a2af1e5c3ec47998f321b8a8aac03f0181454e1a587d70ed60c6c09a82bf0601453e10c829b05321cdc8a7515184320a7c8a7c1dd060545362d080650711437e06d90dea29702b48a4c77b0fd5451e30683eea28b01a410585a504a1450e39a8710a28300e48218026a27f3de472b84351e9d44f684090daa27716741c450ef8d7e43ba0afc1ed022e057c837513988c23fea277c17509de06d289bc81b106d44d640b88330a5d0b4e11182d3004d44ce0b781711fe144c605c905ca227059c889512f82de05c401351138672444a896c13b02b944ae297815fa1a6057a894c7270e5e1c42893c77b10b544963a986c10e21448e33f8740a243180c1ec511f8ed21e6a88ec05b00f5446e41b87f5072d44663a490daa22f1cc4197511582ce444e35b831ca223175c135510f8af63fea3efc7df096944363fb8838a2172114884c81b08ed07ce0f9806f220f14bc869815c825b02fc09681b0a20b0a6414f860704dd440e40283a6a2033fdc18150ff81920f6a87ec6cb099543ee1ba88858cea050c23b42d78d8a05dc16b83308f331e6444250f982da1ae418e50f785a60bf287ac13d02b943ce0ba84c8a1e31f7c44150ef87561322876c17f0d961322875c117032143a6067829ca1cf17e432e870aa1cb416c0c945c38ae2170a871c167032543862ff837507b5437e306829ca17320443f350b38d6a12d2851d0db0dca420642e8834a0eb02f40d850718fd21e6a833c843106541463b58832a087015402b81e6a047049c01347678ece1e6a80cc1c9108d223e4248548911b1d24445c4df21b5222604080c101a60a62443c7db107d21fe37185690dc91e560f6879490fb00fc82148798a2a408a43bc355210114b60f6852c8a571d3429540b1806202c2439c30b203121562b488548ff715a43fd486d8a3e42e2434c517216521966ae90a2907b0d5c83a4831806a41c2413c5cf20cd12de28b84b68fc300d4828410385ca040a160c2010581096e0ff825a84bb07fc12e43a986b60ea217cc34d05f1085e0fe8216842b07f410a43a586b60e92148c34f05210b1610082c486d70d5c1b5440186ba10021bfc35906fd0ff61ae83fc87ff0d741ff43d98a360f623bfc7e10efd1f6e3f087da8fa71f843e947938fc21e4a0e4c83d03911e5e41e87968fbf20f44134791907a1e42009c7df00251f763ef87dc8f831f7c3e0477b8fbe1dea3e5c7df0f951d9e41887668ef320c43bc48139062204a431c86510c5202e432880a8fef21943fb481590e6205240dc87310351fd643987f481ff21fc07f485d90fe21f2412c87f1049210e44488428ed722243b548239112208a40bc889102d201e44488068faf22243eb47cd91121f32424c85d10d120b642e882c905721b441547ff90da1ffa3ddc86d0f751dd643687748f7321e43dc47a190ee1e823acc8770eb1203643b880c8e47222c3914847911e1c8a422c88d0e45210e44387228a9321142a44841908615223d0c8410a911e7e42485488f37211c2a441c98f3e07223bfc7a103911dae3cd81c881ff1dfc07f40138ed6004a3b3c76700251d863b080128ebb1d7400947598eb2004a86ec3dd07650c7e1a5831e86330d2c18c431b86960c6a18ec34b063912d628b84b488e3146423844758a3211d2239c51908e511de28c847687b7146c1ed43a386b60e8a1d3c35b074d0e861ad83a088070d7420150db8a2a14aa293c5150a4d14a628a8528a18b092486250c184964302858c35121610dc61af8370a02f147c80b50a584924292848c3512121421e05e9086a1430d9485050658c5e4192814c357205106e60fb81b8a08f016c82350538696414a86cc5731ff90a6e1aa829a85430d5415043e58a460f92261c51f09850ece1b183b285ff0d4c17f430386a60c0a182c3530609105e1b2841686630d44198432b86a2)) (q (ReplayFast.packedGroup 6 0x26ea5d9caf1179621aa595cb2b18662e646768bce968f0b6c1708b4718962e646768be0957b0b846739031157a2d0416d8c47173233b45ee4abd957a0b6c58a87c919da2c2255ec7c90c662e3c1a8872d0e76435c16f82db17662d4c5e78bc1178600d421a80f919ae409c08f8155157a093c3538bdb0d16424a66bc7830fce40a25d9c22706aa2ecc66b8c029767435c6768b5d044e0a248448ac902aa2eca844c6330e5a1cec1aa824f0d4e31143458a14a06331b43e48bc505b6309c676c22706aa335a645c22706aa322c2b6856918da0b6c3e48c2719ae2f12645cc8b0ad60b84673c22706aa33b416d87c918962f8466bc27315d9322e1708c728bdf17342f74c8986d631e681e85ee98a310a41b54bcb8fd240a2590c56f0b792bde026815500e52bc6216861d20612bb614489bc85730a2415c4ad98d1618fa569c0ed00fd2b1630d863e956f10ac1b54aad8b9a1fea429c08709560e9a40ec02305b11d7e21f86ac844f422455b82270ebe214c59d881d00562bb2429cab7103a089c3af8ab723fa214c0158b2090a72adc113875f18a215fc55691fd15a60d9c578802903c607440798ac50c26214c426903b15ee172c56c4af1844e2adc40e8bcb15e20f04628cc51005e00ac58d4c51959a00cc5564af1968200ac5784bcb87862adc40e9089179600bc8618aec97972adc40e908923fa2f2a113c2270ebf32243af4bcb98a231a23afc75f156e0f0c9084b27854a284a3afd089078631a2113c2271912422455b920f103a1d7c6348aed19c62cec024857f01c20a0c1df83b519ae328c2e58087015a1dec42d87fb19ce3fec22a8cc48ebf2adc0f181d1103a03cc5e5875f0b9a172c593861315b12c9e5849201164d2b6655b881d050623740708acd076a2b625e5cab723fa322c1c88af08ebf1d7c57bc563156e20748fe8b210c260a0c2f748538ac6161c7fd8af70c2616da3afcab7103a08c48fe885910a61de43af9211009215fc59092170ac6184c1418bcb0b0e16dc57b8ffa97972adc8fe8ad31796038490080ad010e31e257bc39115ee1154571521784fa184c4ee520f9912422490783c118d1483e1e0920e96432ab41c88b20a41f484455b4c51959a0e446284227844e2ada644cab7103a3222562c2411589322655b908923fa32249078aec9913422455b91fd07260e3c6445089956e0d4c1aa824b211148562b884551ff50cf6370833ca4271a842de5211a3fa314440e8391159908a618589c6844f0d4c1aa8227002a08a2861c81d23fa483a114c35306aa430c114520f871a0e4c569520d802a0822905c35106a60d548f9c26b23e609a240ec24923a9202e405881ca41304f48cd9207a036056a902c8490c7d2bde57b868b1589480e04280aca4030d441aa82718bc20274138481f903e211a8ffc73503b210f422784c6a3fb0d4c1aa91f78b42019411751f38aa6007411751f188f247be02d8388a1b302342e783a6a0e7021c057502b8a62127a5dcc709035a0d1a5d7c05b20552e5e1e781b09727189c3324b8f86a20d4c087862f05b12e3602390d8969b29b4581c30b14492ade1a88b0300822e645c68b9320c6093c55b8b4d05be0b945c78b97062609cc4e74b9396062e645c68b9306a21cb439d8baf20e62d3417582df05ca2ee43538b8f172e1a2c1898a38a0e72adc5818b99171a2ecc8f780ed20e547be5818b99171a2e4c1a8872d06a61cec4e789c70616277c35382e105ce47bc5c75073975e2c0c5cc8b8d17261cb439d835504e62e5c1738bb90d4e1a2c47a82a514292ece1a8835517652ade5818b99171a2e4c1a88355156e05545d9c923123609544894b9986a20d548f24b0397260d44396873b06aa2c0c83982e7177247cc5cc8baf0d4e1a2c51c8a1504aa2e343e4828317652e66581907305ca2d3401882e717720b6c5c78b9323e247dc7e89063173200ec2b68ab70612055448651f7a0e60b945a68b031726078c0e8824f156e03cc0aa80e1119147c62ba82e723e147ce8f991f6a3f701248fcc57f1ff547de5c9835323eb277c4e3830b122547ce581907305ca2d3401882db171e03dc1738bb90c3e2e4c396873b0d121a9c8f991f50c7e0c2443589930f0a093c08f8155156d47d61738bb90ada15a45cc83c1176547ce173872d0e761a9c2ba91f197720b945a68421086a2e640248ffaa0e72c0c0e881d9172e41cc8f882eb23e547c65818b9720e607440ec91f123e72d340d78187129147c65dc8b0320e62e4c396873b008a47c45d786a70d16277a8f8cb0320e6078c0e89063049e2adc07980e111b141ce142827917662e343e4c35106aa4442184c61f01ee0c2416187c90f861e144339073023d0c261838309023e433c31f51ef86262e5a8f6c5631dcd47ae3fd9127015d47a604280ae84bf0c4c2e6825ea273011c89c51e78ae63fea8f2c09304d1478e23c841aa3c311e48efc595071147762bd845506e144e62bd9138a3b7011c7fd51d98af60dc28ebc627214147561a9835500b2089a8e9c34b0d6e210a8e8c555070e104c24951cf8d6e1b9232ec64b0cba41fa890c0c92241473605e81f50369472e0bf86cb098d47263aa86a8a38f032c0668026a38b1d548e0431b82ce1adc18d51c38d0a0c128e0c1f70a7146fe3aa84fd0a71445619d8255222946f626f8192a37704f43368474a373) (ReplayFast.packedGroup 6 0x18745f882e318ed00a655084d3154900266388bc90b9a3b9a003c1410b5222fc1e28cc9006600a45628c51000e0efc62e4007877e158c01980090006001c2908c590b0a172c30982831dce214480787a1074e18741fb83f518ee117c5434c5198e211748fc48bf828216a445f8c51199e325e229924298f30b946244c51878a0502627c36b229202ba460c2e5189d22fe2d48cc9117e23042e585630a3a148c1418ee710b21de49189088951b16242c382eb24f523061758cac917f33240a085a9158a31e414188bf192e184c1df8c59085227aa45fccc90ac62b1462883bf0b96021c1ad86331992158c2908a8d18ba161430e86131dce214480787a1074e22fc1f988c098a3172c043851d0a3e1fac3f2877b18a131e60a085a908a642741418c78a13b172c64e4c79828216a422e84211992158c562909d192e31641ae861318f241da84ec1410b52114c22e8421199231843098c8898a340ec05785f303061b3c2884c4b85d60b943864b518bae09ba562c44724512a36395851d0a421ce4546849f0d492a361b58421213a318466a8c51196116a60a085a9077e2d9c1c68cc887f71d641fd87a08b5305046648b6b24a62ad41df839316cd05066648c4b02822df45b785a916ce2a345b58aa9a4a60e4c55a4a8d871a2d9a461c5210a4616242c38b5107162daa2d4cb8b19922de42b2851316e6187421288c316d6161c2d448c38a42148c1c185810b5300441e085cb1705144e290851f087a49620a0cc4b24ea2b1488585a907f2493c664872b0e721a94289851f1552335465884ab118649940a045a9a4ea312c562910b249e332492e8a8d19aa1594658861d084233242d4801124cb172c1e08cce951b3354399872b0a3e32c421284ab07821c2c5468ccea483490466a525d8d12147429084570939442e64e83f988ae490a1bdc3f906f61d62562cc4b24ca2b1236cc51d0a424972008c4ab06b6214c400876910221e6c00884028b0b148429185890b0e160e5ce838b18a9050621284ab0c3a15941ad885310021da442488110f3618e41fe84030b0616142c386d30db205048854ac598c21ce4625872b0d4a49d46648cd5158a49063458c16a1a314842918ba90716320a2a2c0330ace147428f85450b12161c93d90d1085e118c1b58a8b15221f9c2689240a1a300cc914842121a149ee2908523177a0e2c6494ac5958a3352915c5210a3e48aa562c0330ace147428f842f06d61f9c4248ac508c62a2c54884d10c852b1621785670a42147c0828ac5083d49d693a8cb524c2330a93acc4b24ea3324670927f24fa319c2b2842106d61f9c42487e30c3a4a1c34486390d9e328493b835b01420f4c93d87a10b9215e42fd5287989649d493e83f108c64a1628e92838a421292940d253190d49fe0198c6724fb115c661527b840249e616f8bfaa4ef148429185890b0e499e5d6838b190d312e62582eb24cd49d69218cc2a4e7108c938d24318c149b62eb85faa4cf490c5bc4c4b85d62df45b7926724da203421082e116b2312c5b9926f887e2de2936c0870ee20b9c5b0818d015e00cc5b3845516f1499e17582e704fe2d82625c4ab189549163708285202133269339245199249ae28e85210cb61292934c18b0241433e30e90cf204d25ee255897106ea25ea933ccc924cb1cac28e85210e7248e2931d0ad0d254346868836aa4c31104914525f827a07c43a490d521b5497634484a4a4b740d441e4a8d8db62a3292cc419213200642a78ffaa4af112491352558af611548ed52538a42148c91047658eca1f9a928c0f7023d493e2259228a49b10f41b84aad84fa2ab2925c559083d25e628e851f12f22a342698a92a493147c2919247813a17841d94bb9806a2ee481452459992490e28e8521093d49064248638a47f148428f9222a47b148428f852307060e142a9801d0765433e8678640927f0c0418182cb127708842af4903920624fc49b84df127524fe26984d9127d48ee1a2870ea4731a9c2524bb997721faa91bc2eb0e1548d607c861d0ecd48ce05687750ec148c606f83eea45f016403e522d85120852915c105083d48a6290851f24492cfe90f8b3ea44f189c84c5225820a1062911c36520c9488602d8384a43f1484291838d164a0e4c1c2805b156148763a486e8a4371d4c28391c092eb13444ba52198d9605fc1974c898b9624262b58c88920b0d04848490392062424482521788920dc2835c0f70c3e047c83582c4a423465421f908ea41f014c10a51fd8a8e100a861c6bf0985424e36f8978a113021c056503182ea132a802c4a70cf6127a673c589009a08521d2c0870b960e92578caf1030e21ac3c2902699af0e447dd4c8b8f4a1d725dcc787023d286e34391a08f77021c2e5900507491e9e3dd87a694030d445dc49c986a20d4c1aa8a1b140209544e44c4b81fa18842014a3f97322f1251ec5cd0be5257e51e8a3f09a6257a619c84910ad1f2e16287cb0f3d022609087830fce0daa028c1fd011201440094bcf820a04ca5d9c5590cc92d761a8835314312d1e255840295fb03dc01a811f20d60b0a55ecb4705b62af417082df19162e3c57e8b1b184e2e64595cced17892bf65958afd16ba2e646768b5296571cb42f287350e1a2cac5e78bb316292f3e5cc8bcf17862f7636e828113c12f3e113835504ee2bb25e5c35306aa))) (q (q (ReplayFast.packedGroup 6 0x49161f4860ea46f0f845de49fd8db627f28f4c54d0a9647a290fc9b50676250a90bc3931be54846090800f015d47f60fa80f2a3f303dc4db51e9852a08ac00e826ca3c702f44d888d10566264a004c35d0011433e21690ce918b231490851bf893646fa895c1f1225541460f8905095b3159456c51d58ad649120a0c56902812ade01a8ab695ef08e457b4af18ad22bc28cfc4d1233d468e3a391a2a37b07b48de46e38e921b8a896c1ef2259427e8ea909e97ab16445ea4b6183da2d82543c4d3150d2b162138ac4a3af00cc1b551358ad6404212fc27b04bd439e28490e68a571454295509d84fa44d25d2c24d213905260a48ba497231a1c5c851d18af6485a18dc3390635468622091e2a30b13e48c244ef83ee13ba446c1ed111943be27b90eea0ef0d5c83b482783fe209a773c03b1dcd459e08983f8a29311348eb5135810a173412e510ba20a09a2868c68722cd42762b886a10b7d40f62c885930e8113d627a903c85ef19bc17b50998aea0942838c093011e0a72832d0db22d20f6a81ec40519e13b9e127906299e305d42634ccf807a01ea656c071060e467263cc6c318f132a60318384991f07540e681b098f305d420884f9098d314600f814723a12f962ec83b297ab17442b7855e97a3142c27c841c977b16641c34bb780be079a5d2c21f06052e8e0fa80cd03cd2e7e2c48214972b148c06881e6972346840a6843f09212d8626990da96b320ac4074b5589ba3a125a3c6050abd2d16049826e967f1ca4398870a965f1d443524b078cb61aaa543c169150d2c060f68190950f07b40c949b78c3e0b0a4bdc74d03e244d48dd40078b06074c0ed85a5150e26dc92b8b01166a32c40038113077e06c42d2800719860624290851f0a460ed44bd8c9c96030f0c4db4ac581f22d1a554c80d08012a368ed83f4950f2a944dbc9b70022160c5438a8c954b11549214aa18e9a4392008c58315421694008800707862c1a008c58300222a82250c4ab23fa214a008caa5174a12845d488c1155211542278bbd175a159430e83c3160e0ed41e08ba3176e172c0084aa9a4862ea2552cba90b06144c550c38d17392a361c88ad0936f0e342c144a1936e16945468421154212846304aa1884210d42508cd4951b2a342108583244e2e942be8a2b07222b82546c9b7084210ac9384a878afa28ae01d8249041126de51584210a9e42642bd83bf136d28ae21083710b0610841c8924315cd26de4db8ce1085a32d24dbc433084e32f2461c42719611b660d7870d0a211286395851d0a421ce435384a08c7310848fd45838c72159c2c180490ac23fec31c856524f6159c55085828c7326dc36c85a507f2230c0aa863891872a1c546835f154a49ec51584210b4a0fe446189b70db200b408f878510d618fc3458638954b2a345438aa188aa4342546c9b70db20e4c2c14a878a3a148424f90d08b0714842918582918b10fc91348c381f203dc54388c30c5e2312543c5210a3e03d407c841f118526de92989b69457148428f861d0c3e230c83288c4936f2e7c4c6c059049246924afc42d0c7d2316290852317ea0e2c5c848c19182161c2c490d0918714842918ba5071631fa460c72b0a3a148439c85a52472147429084a5117f196c24f46d98a42148c56b838b157518e62908523181e0e2c5ca445f812609b21faccc9000e2c041fa83c316cd0fe61fc83c708bd16a61c68c6088bf0fe40038b011992078439587391626117c1818b0705d61a9c5a5868b0b52117490f8b1e8b530bac5a58ac5165e01142d48a2b05e20b7c58745a9885247e458f445f8a4614841c58b251626117c5a28cc90e561ce412086130b52092417586a716961a2c4db45a987222ac222fcb3f07962c7a1fcc7330e56117c1fc923707f2117c2d482eb0c7233c467086e1118118e631c86db0dbe31e231cccdd0dba0b9462145a987f2117c3958cc90e720bac3538a6f0c2633c4610868b14e1161665484ab19710fe65be845f17060fe45c586db0e661cac3858b831992184c53745458c262a82014c02913190fe6664845f1706158c5be88c30e661cac28e81d303b6147c17082e716b20cb40d98b610e22080437083f912be2dcc189835d0c422d549248b6f0b960a0481c445f800e0f2459f83c1163d0fe69379226801303f431087ca800f001c1dc800887ef063405740099992002400383f5076a2d9a004c3f7000e0edc1da8cc90ac6492436c800917b22f241ab8bd524c22f4421190770fce21241fc861d02810fe692482eb17c9050636d863880130ed466480090282186c91585a908bd050600486d9076a33242b187330e561ce4175870b0d4a05041fc854524ed0fe645f8cc28283173413e81ff0ac616146338c770db6231481c400984fa07fc1da8cc90ac6492493085a9150e0fe462e835d0282214400443f999920ed493085a9150e158c1fc88bf05d632f431082df18012a1e5468cc8917f00cc1ab85cd04fa07fc42087a120721dd43f191e909c241da2d4c5cd03fe158c45f83570b5249dc65a84290c3a41c483b48bf8b9a09f40ff856318ba16145438c668db30ed436c88be950f0d7436d861d207122fe924845f17aa318466185a986ae10bc556903d20ed117e1758cd487f30bac67043f79992001c5c1923d191e0e3466783f918e10fd6554838d16d505062e687a10c42) (ReplayFast.packedGroup 6 0x2894494806f02760be40f7916ca5bf0dd496ec66d08ed4b6e3a7852e8557045c19a82aaa5b3223c32052d78b5e357283ec9db122607c448989db138e277c3a791b691a741f446948738b5e21ca96ac8e11d6e2772401c9a110062772963c2a725864b1c50852d39252246e153891aa5a320c40f352cf8202053a966c3911dbd4b2e534927514454b2605d8ff6a58f07c42fe8d5ca58b19bc1858692a5870a9c2d78a149abb1d3c6ae852ea583360c3098d84a57f042c0f352bd8e9e441a95dcf1d071a3c4a95cc6e10dba3d0a95bc4a7080a129295acda7241e37aa959c58f06fd4ac60bf817708394aae042854304b94aa60a68302a543126435648738e9621ca840ce19210237ca6fece191a1a0e446fe4fbf9b1a3eb41c78fbea51b3b8c69d83931db5483e2c7920ea51739d41c88e9283770dd42d78fbe832b06540dd8196a4ff1ad442241b9892a06e25f2cbe507a542061c68dfc8557059c85b42a989be223484091a285470a8c155899b11ba0aa44e051e991a24a2c4ee4d2f870e035c14c4207840a081a593c4a7094a10ec24949a5856623aa4c8c2b311e90c260bb8ff0840f26941848207164e15d439487370afa00ec35382db132248bc17f8864932300ec46889a1019e34bc8f4899101e22342593c309134a03b446849a58612081c59389a49e8b0b6c18049a5840a2692697cd2f1baa09d47644b959bae0a0c7a449a58aea23445ca81f9039a07a439487370afe15f435389b3134a0c34763c7a705063b0e67d8dd30726371a697c28304ee36ba4d2c2b10e9626bc297883710e20b6c1808865134a19bc34986130f4d2c9e1028d2e91c32c9c15982a711c13a86533896b15422982186c9b1061a24a2693cea11a9e08dc6934ea1848608d47504d2f8aea081c18487370e5215f435382db008223442a88d2f10ca0c0405a8ff69a5f23442bf857d01de1cdc39486a70082268406785510e7e1cf469791e9012620c40f38ff907da129435749b393660ac45364d2f8f4e09dc7638d2f07263b0a3d3d27f1e890af65cf87a70579233e1f684a485470a8c15982a70562233a468d28d218e0acc468501d8e9a4a4a6b8c4f70e1526866b882a7056226826bac17f066135c695589b09acf19bc80e912c9347034c95448e38e621ca495048d39b0635c46b3483183ae20c414c42af9aea363c1c68d6e85470abc46982a311c50abe15282af13454abe031847f07112c9e59388f2a5570a8c509528da51a431c46945618e621ca42b050198e8a19bc09d901891ab016402b8304919b07c429742ab919a0aac15a88d4932301f439f873d003a410c9558e9a919b23341568990a5570c8c8824911918e0ab4488527d8e521cdc32c85bb0d4d49de4e9837513ad4436886852ea4eb1d2c93b4eeb87da276a418c323013244121c5c32304dd0c264ee830924ea081c95580df0aea15f439b87290d4e18542bf820505ca0b6c4ef838b24fa3d1c7888e491dd6374c01a8435106241dc79f87eb0ef60edc8448f268717200c30687370e521a9c4ef8913255a0e2c0768d4ea55b0c344c9438b9e224ab44e382ff205a0e2c1c78f1aa55b21cc11a8992a557081494552a981260a62953d0d50a5d3bde1ba84769007264c15589bc8ac3140c3854309840e49d42ba857d1fca200c2b082051e8a0b9416d8e931dee00d421a8309132516d62da899a972b2e54952c1dd01e54a8e1c883931f1d4a8627f870aa53f126c1f7529d878e1c2a94dc5af13bd4a663458fdea0cf1ae48335297855a270a94ac02301814266284870a9d6f26f415688d89373465420f4207840e26e475b827705020a0c394854d0e6215f42ba870d1e063794768809304da0a547548233213208144d8509985020a0c6f282b30bd626d447b80ed21313ade1038eb713714a4e931852ea51308641814eb78e521cc42be870d13ba2784394857d0e6e15d43538eb70dba3d1c4ef820524f93ade4f0857d0aea15fc2a785e71d6e08149444eb79f061b6c7bd83c71bca0edc7b480871ea600cc75b90890ee21dec80787eb074e41dc2548421085242847b64b958a9a152c39f927101e62e54067860ea52319bc349528f80b6422a946c2af136126d62f582b113694a2e46c9289856a264a90fc1f5017a03ca8f1c17306593ade7c18f531cb61b6c01a90291ef61fac1e383b70ef637948448f689373081c4dc857d0aea08147a287290e621c34944827f04e6386477191e91d6e08cc8f1921ea5133d1439b87290d4e4a1e4ef927d93260c3448952778cde1864349887110c149961e380f29d37033c14c4d5d9072218e4318618937315d47c042078afa081c6ae87310e521c341028613137209044d849b984ee0a0414186131e0e371476091e91d3608dc4dc86db078e3c026aec57d0c261ca42d287370d4e27ec30985b5040a266a103c57d24ea081493e8273040e26c4120927723d23b22103c57f0b4a1cdc39486a70e621c342a8873f0e7a0acc15382b124ca487c46889a1136605cc8c381f5019e0cb413081e7020e081c163802700ae357493fcf130726354293ec5a50e6e1ca43538f851e0a1a2c1208205136549d61029274a4f70a5430752758b4a1cdc394857d0d4e49d293bc23704823a8a93ac9dd132616c44ef52718396075c079526f83ea06ba932c9b5066e269a92ec05b070d496630f80f70589)) (q (ReplayFast.packedGroup 6 0xd343a581c10bfa4be495391b7106e20cc0fe87cf10e2474c42182f7137a1a3c35886b301ee083c31a889f0f95202e2e885fa8d1b45f40e087290d1a277c99193270372275c1f589bd13a6032496f880b21c14c9e99189df0d1a4c9c4f08661068a4232993c7312652273c4ed81f10e9614bc41985150bfa474c993866d13ad4ca60b9833f058e0cb2993c12f13b607c43a5852f10661f5c8be873109ea40b44ec82bf058e273c8298333017a4c9628581b6a64745f41f6894903d6277c34689db11424c8c4f0866113b646163988729230a4262991c7370a2a1d2c103873f0e621cf439485fd09be436c41987d7263e40b417f830113ae425c0ea866d0abe474c2ed8331139d46162fe9184a643176c22f531f857e0b1c18d89cea30b179496b508d8e621ca4284870e8d1b4614346917d211a3baa857c7310e520d14386508d93ae27544ef873112f60fc41f989d909f233c2346d18513ae277c4ea917d12921a343198eeb0cda42ba346d17d1dd627544a4811703d6277c8c289d7027a19b43a5906f106e1e3440d8159237601a41f883f313b21a3484650af8b5e42ba846c8a10382200c39887290e6e2784846825105fe2f5416d870ca11b081c39f87310e7a1ca484b908d0abe0ccc2ec90b702c2132a8c2d18525db276c1f6917ca55b39142988e46a47716442de51858382081c39f87310e7a1ca42fe87370e9e07c491d89490a5e20cc40392a9205a425c16489bd1142157c30289d321fe0dcc50d918508394236394873f0e7a1cc484b8207114242344f052778b5e1a4291dc1c10e5227540f8874f040e1cfc398873d0bfa1cdc26e811720de20dc4198835102a1f5c4039059255240b484b82bf058e26f445089cf0abe0c6c30285d113c2274c0b390ff03220dcc1998a1b0e1a0fc43198438a2fb070475b4b478cb61aa2304c609168d44b60f792eca0fb125483e4e6f859e0cb20e0c1c113b93996287923a9a3b137408b8529102f434c0ac4673829a19cc50d44759cca39bc1c78d1c838307041f684748f831cfc39e8101026511d639b847503821f04103860b0c0e4ab4896860d13a617f498789c7102e2362896c4991def19248e4489b9d12184c7434875843249dc17f47c183820fb43e08912902f031407189d68f83277c3a585af040e182c30392ad08ea1cdc9878ce7138e4a4443a8791225a23623dfc17312091ede40b92de8ce718bc18241c193b6070448943d98a220f4a0e0c737040e18343058607050e451c06787b703e24b6c41b878d103611d444d92ad0aba04ec41987d701be08c44e982b721f61efc3e089d70ef231440e0894903ea487c0348ff102b202cc0b88113036206bc1db850f09f20ccc19f809f13c227644e782530d6e45f20e0c1f125b620dc40d90fb13ae227c44e861b02760d343c6883b0e9e145439887290bfa1cdc324915b0d52169424b8d5d13aa179408b815900da0704199870d13c21b542f485e7108e19cc3cf41c189ba20d482c8833100e42d40ca81c121120f6244dc1f125b6033c306873711363bdc83f531d8e6e4c3a77bc833100e1f5c41b881b13a6271c10c93191d360c0c17f89d704a604d415f82d521c23bdc4e781c10e3a0c7a44dc0251136086488282c705fd4c6e3988737080e193c31847b79226081c8a389df0c1a274c30585bd01be0a1c23a82310c0e1cdc0f892f9106e206c43892df13ae4c4467387b6a6230864988814d24ba0c1490e8a1aa61f0864987531984324aa298bc40b0c614c5601f8132a62718cc318531184320942987c2cb05fd4ab6450855ea0fb101c0a5c48f0916052c1c34ce78452277a3dbc74f056e271c83e87b723324a443d18ce6a4ef0b2c163907f004a441290ec3650c5e157a8a2d1b92332451494845b385960c0223ac9dd23d20fb448982070c16170430689930b6601c445089db20fe07c496d88370fea21c41cb839906e649dc23a89df22b71ca439b86490d4d11d610392ad0d22466490e89c7086a456c4ea41438cea050c398873710361f3c23a50d583e2045c86a906e90df0dcc86848178cda205c4378692a2b7286c1b2840720fd1c6620384a68d2b031407145b58b5e16d223ac47522b60fc415f86308d231a5438c86908cbb1974986c509167d4c2e40b88330a514c261bc8758a60f13dc26450b583da137485a4a87a0b22a1a973c49125ce122a982c09704d94c069808436995b04ec65653038192038e0a183750cea038a97dc4a525f6129a980c3f114354bfe136809701e54bf621e8492a5f7101450d44fb89f643ca976c06f25d9481e903868ea5f31d3429750b5a16a14a297bc023003e037297ac2c720594bce0a68304a43b1d34895513d83d61d1426f913d24394bc61c68dbea4eb050c23a516d93464412884d05b21b522de26f916e916b16bc93a477d8e521cdc35343db8e92136c86d40fb8396131a071d10907b5028e47980c50a3607bc45b88b5144a45b41a6813b225a1e243c787cd100e1dac3be82f707b20f6c07d808b01c60de490780a319154bbe8cc8a24a5db04f496f904da09a0572975c4ff08d94ba60f88d5c9d6f238475b52e7828e1072965ca2306164b2a48dd2c712354b7e09e92dea5cb0b1c48252e382760bda3aec76d0eb9438e15f82f6927307b419a90e2920f24f448390e512714b863a691b8840f15e4103516d91e6) (ReplayFast.packedGroup 6 0xa1c1868a2503e24be441b88710e9a46648dc929100d60af2186c163040e1a446d84163829636c4067808b040e1a3c83f84b502c6487c03492ee82c70c340f892f9106e1f3c51281630276438a25ac20701161a3c83f830d019e1cdc1658163243e23548d241638e9a058c4d88a5912d601c498d815f14a1052e103808b1b62179c0f892f9106e206c91d85250c1618342fe8737096a0c2c34888a7143a41fc2d792d725be17942f582831442052c5144691819e1cdc43a44b58a4a07c404592f9106e21c43a68207247617f425a85af25ae1a4494885e50bd60a0c3198ec9145112d6103808b03e24be441b8871096a4c742f344b58e9a41fc2d78795252212d445345e783e24be441b881b056248ec292860b0c1a17f439b85e7135216bc96b907f25be17944da82831356052e0a58ec99cca2cfa0a5c6270c96129c0a54e65878e14242538e0c9b6314948a34ce780820202580cb01050209cc7644b019d8209dc782497b8c9a1c3243cced31b61218e39887290e1a0f443874839867e21e2154c5eb0e9e0cec44682a910721a2c4314899882213dc26342ef868a0bba43fd0d5037e1f5243cc2cf23c5202620582cf0c61058e0f892f9106e21c4398873712f6058c8cd47d5822e42da09cc30b02711e563a68895115e07c497c866d24c51c6645c82b311251a3e45c85e78562226225ac4b514360d8483f44b586ca41fa21bc509093d0de61ba813d21fe20243c687f5103605641ca842b08e50dde1ba852f22d243fa1b4c3450e210c562aa85590c1d0c3e09d866f240d0bbe05e850f239a05c40b78ff124e109660b9868e841f05ec13641c18e32124209cc1f125f242b409c408b811627720b1c3f12625050e0a1927e82731d348a24119826a124a045c08b1225045624d865b2391022e8be83ed01160704401816322fa07d410787290e6e196c09786a70b2202f428583e9024e06c4307817124e2156c7f8408b82c6083c398872901161954732408ba2fa0fa40e089db03e2058c3a7852f13aa278421b84b502320454089813909b620d442e8833100e1ed48be81f50a2a17f417789c7069a26f444e889f13a6032487f91210ed60de41bb808b02c2004c34789cf0d6e474c33882f505220c5412c887f0f3d0bbe0e089db03e2200c0b1874f0a5e275421b84b5023204541078833100e08c4344917d0e6e05241b480770e6e0bbc2fe89bd1142227444f830f13a646d43ea90ff01064c221b4c7370292487c0ee80cb04060da225ac1390382278440189db03e2058c3a7852f106e1e348be81f50bfa0564034806d07d2487c0eb82031142471c07a81250bcd0da639f87310e7a1ca439b8303236a425c0ffc55b0c1d00261008008827310dc0e089db13aa278426d8803041e07c40b1874f0a5e20cc3eb8837102a08c434482070e7e1cc439e87290e6e04d40df813b027a04dc09c8151138e275c0a4932906020c0c4e782bf0596425c35b831f03fe26f4450889f061e095c2af87d50c0a1d645de8369260110de0e089e113aa276c0b1874f22fa07d42fe84370226045408c84b5138e04ec883806907d2487c0eb85e78d1e273c4de889d113e179c4e9468f8e620cfc8c39321035d12d60e089e1086e276c4ea880303e2058c3a7852f22fa1cfc398873d0e521cdc0a484b5220e01a41f4921f03ba032c18190970c1e156c10191b48bcf01ac1a581f10e9e14bc41988070a2a032487f91210ed60e44045816d25d2004c2f39102896b07044ed88330e62058c99489cf0d6e1cdc40181490232045426d8823100e1f5c103873f0e7a1ca409a81bf027a04e4180830313ae0afc1659097063e26f4450889d113e096412b855f0026181440289d3070e448450d83f1096a0e9a21bc1c113b6275426d880303e21d3c2978833100e20dc40a878d040e1cfc398873d0e5217f439b912b02b6497c09d89d7138e40b495481490596425c4de88a10abe18144e9838721fe10dc50d41958e621ca48ab416393b6058c4a4820f0e5217f439b865b0d521a9c24b85a513ae4ba42f28195261a27820cac1c1041e1cdc39486a703e21d3c29788330fae20dc40d917d032a271c87d90e0832b200c98f824b05fd058e4a489db0e9e275408b84dd20de20d482c8163041e1cc439485fd0e6e195435385a525d21794386833306822c040b389ce82c707044ed894913aa1d3c837883520b220cc40388370f1a137408b81f122fa037c4f091850d1e0ccc5808195037e058c0b280a102b201a407980d1137a227444f91b713a51a3e4ea917d0d1e43840e089d5138e26f409d834d09ba1d3c0648ce702c221e2347c74f20de20cc3eb88370f1a137408b81f122fa1cc439b931f0d1e04d40ea8159065a01a44e783390f2946164ed8949230a27828dbc02b0bfa43fc0279232a30b27543a7906f0e6e20cc3eb81cd0d1e072c8be8ce721c30fa44e94ce7838227544e389bd0e9e41bc41b878d022e07c409d8159069a20cc403881509ba1cc42fe80c921fe448443c839b02d22764265843787e20e3c21b468fa63e0c02346c339139d143639887290a1a192c385420fa2fa070410786358aaa1564922420f93be1a3467389c725da19bc3a587310e5207c410789e10c6a252497c883710e20d1434786330a1e1c3a31ac74b027643544ea820f13c219840f89184841f07c428a866f0276)))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc39e8295052e4b42096c73f0e7a04b4982903e84b3384413a8ee0832f017c1c3418f8bb609b20b1c09903cd049e16d833081470f0c235406b811601ac969806b1006049c17b88b901460bbc17b80a303ea022c187812714da0d3c0358a6f0e8a063c0978259146e1adc19b816314ce095427a41638e5217f40dc8a5907d6146433681631491063e5368a6f0e8a07d43988a510c6e0fb453381f109b60c3486d8a37106e05cc19f918726521e342ed8b030551028e045830f0e520bdc0938a6d12d601ac1f6818f14de1cdc53380a314a2198439885090e1617dc8468341146e059c12a833303d60fa428a834f1492183c064859b25f220cc3eb876b063204d409d82bf238628920c7c08b0e6e299c0518a510e9a07ac19d84df060a436c51b8837106a206c42e818f14c206fc1f8840523762962051c0a31606065c5378629055628da314c2c7120a18660ea8300832f1d34837883520b2137408b81eb067618dc89e8283032d13d60f8874d0e6217f41f48a4906ee4be452c883309ea1f5c87c8a608bcf0e4c683450d84ee38ba25ac02302650da613b8e5c861f049c0358a12861b1adc19b86e2860b137c88a83050fb20a0c3cb8938860b0cec88a8ff3239d0bde03588e101150b5600e8386857b14548338b6085531cfc39e826d0126032c0f380f3026a01a40ae41bf89e2472a0c7c4df0e9a2a84141916e8287137c88491bc81471d34051412780d63adc1f6808b00d60a9c50a81271d6e28440df814301160a9c18589ff0e9622944d0818f05de254a0c7c1f109ba41bc08b883520b20aa43ea827f031d0aa60b0816725ca281a0dfc06b01160a9c0df8953024e3adc0458207017a421c096923b25864b1c14181c184ee36e20a1c143141906fe04582a700d628543a58a110146283409381438cc2142459f85e5123504b62ed826a824f049c03583ed1d6d049e035808b054e285c2f5891a814707c426e887f022e41bc86a827f106a06fc82c818e80d7028c49480a300d6022c159892707da2322051c0a307da04b2051c12714da022c39b91e9040e1c6483f8143218e182c30682870bfa2924479806f225a028c52c8219029a19cc182838705aa06ee00e80d72209050e9878b02825b049c0358a66824f04b41f6812700d622cc0a1865d011601ac5348143040e22cc83f8127247607042d782831cca193459f4143840e022c0358a690e96183452382b1135e181c30585fd0e6e179491d85af0c32218440d92df14ae4c44965412d81160acc035860b0c1a081c39b899123d21c6447488f10e9641fc0a1812d20fa16bc3db88ec825b1cdc04582b3132247a4103871920fe050c03588f1024e1cc439481bb1196141c1b4820701161c6483f91e9056617f439b812c8377022c15988eb040e1c6483f874b23d21cdc0f58117037615840a186330c520c3c90488e511da086497941bb81160acc39b91e9040e1c6483f81430bfa04b62f288b50259050e185812da61e2392093c08b056201ac103814303760fb4067880b135e29ac2f581c1116607d405e850b01e6049c03a8ff102e204b417281b0838329a491d84a70b5e3f6a0ddc143040e202c04582b300d6182c3068729132223a447888f70bd607040dc923b11da0e0c0dd41c181160acc0a188f7040e1c6483f806b11e2202c15988eb0bd626443948505247647042d784a31fc231e426a88ee8287022c158806b040e050c0e083ed0c1a1cc439b8a6912d222cc4d78a4714d61d2c19d907f0a3617ac327930f14460c2c09d82a90d6e1ad451a880914bd0aa6337834d0e6217f439b8843108a21ec3e786e505ee136415f931714bd0706045806b02860fb43988a6912d229ac52781eb0676045c31b84e12346220444188150f2e10e40c883f102c205a452f84cb076e131a0a1c2071016022c159806b0c1a1cc42fe8737132247a438c88e911e223dc465874b20fe146c2f5833b03822694327930f11ca0d34337830b027613f41548347059e18c498d840b11da050c47742a99f0a3df4337834d0e6217f439b84d90da623bc422840b0f9e438c31841c183d60cec08b863709c2468c4408883102a1e5c21c819107e2059c0b488e711de13ac8e54163903e4b7a035c06b125601ac494806b040e48ec04587310e5217f415882b3121a2254464907f019e1a4448f866f02c60aa40e088fd243e20e415e824922090af615988c9038223f40fa817105790aa62d7874d0a2a1cc42fe8333055223f441c8345124624b42f591d310be1862154c5fd03da0aa496b892d0bca0a0c3268aa1167e13dc49242bd8b5e0acc4648525038223f40599191094e3dd413f8e0c838307b415492d7125a17944bd41638cde16bc3a685250bfa22d49498f390bca17ac0f684a7125a143447e414b83da059c96d8887063101ae0358a6d0c1a01ac0f8820724761494305808b0e6e1d3c0a588bb1322292c83f852f106e206c3488a27027643ec52d81c124ba058c0e681d503e21d3c29788370f1a01a40ac8113106a217441987d701da0af463c8c8f035e298c2878333230229c215ec1f10e6225b468e8a5326360afc1678a3921520c6c8298a711132298a0e0c60d0e6e314406782510406086c5de802702c6073405a80f282c70704249414b9366022a035c14b1b62081c0b1806b06161a44512406b82c608c40a58db101be) (ReplayFast.packedGroup 6 0x34ce76a8ed9072234ca87fcdef1bee0e3470650eb8b420e1a248c6830921438e1929170a1b7436c14d497386ea25ca870c62d0c561d027d4ce6b1f52109c7cd50db81a609ba311c6250c461d0260bc1250256432260acc17182a079a86ac6790cee157a863d08920420e9285bc13d25b942d60f79172a1631d443854b2f8c8a2cba857c48500c60e22856c67b092142662ea83b2a11b0e0c339907d8b3a1d02837d03d0b793c7e837804907a522064408f1ea0df0f4c2bf8ffb07a5419e8a6829f0c1a19ca7e9c423085e3f4a829c0272192016414f503f86c60d7c1e94f4d8bf60f4a6accf4d1eda0e4c6ac4bb38aee2ecc2fd4ff38c4e105a7e1c5970b793f062aa85bc9f6f16542de49a593aa26945284d1d9a3a3eba4c8c9df132229b27c7c555032d3bce23684650c9e107a777c54b0aa617ea34ac5ff0d29048e2e985fa823b14243894007800e3322002c123000a0472770c59124253b4e3a7874914dd3b2626e84cf12cd3ade4b48a6b09b2297a57bc02d15ed2bc60188af08b37176c2cd47d98e961f62758c681261d3abe18592e29d5b180c87f4c518cfe314241cc6c5107113ee35f84fa87f71a1c954435d86ba0fea1bdc35906f51f2e10087ca9cfb1984235481783e2205a732c03b1a3538de2c8860e9c47293c4b184d3149937b60ea84c69b630dac6d4c4e31aff20ac3f24d43885a37b268ecfd308563a5268dc579041133d606780f2991f07c444a42439e72090c6a5475b8eb63ce250ec2c72161166e2cd927a83d307a450e8c798b22312e2ba85c08c77151c31d4b6188f204425aac59907c2183a581c3c50e1d2bf6038815c950f34041c68d0a94d30e4c1c78fc094c7198432a84a685230a443d94a5b885e108c6bf476780a61d9a52bce3d1c9a10a47214a3988822f3a51aca35086a10ac79a4a359e2a10b47854a239446345c68d84291a49288e5118435085635fa511cd6f085a359250fc61d0c811d7674e8f39047a352a0f4c1e90eba01aa4d5c5630ad63e823aec7290e6e25ea325cfa31fbe10a47e541e983d2288c1f6864b094e3b9c4d5464b94721ca40f48a2307da08c406f87310e6e0fa4253865524fa26ac386870b06820efc3258287019e127c98c8a3504960b6c8828083003a0094845907f0c36022c3ae828314ae33cc6878cfb19fe33d467c843505e2287a52bca6314ae36546f58dbd256a00b41ac820114b5295e1c78d971b7e37246ff8a571b51298e027804d1b511d763ae8d731a5a348c6a18d6d06b207f4029920f006a296e07b8c8a8ebb296c5318df31f1e3bbc7358ead1e2600ac1ac820101ee1d72531c38f1d623bcc73a8f1d14ae3f0a52dc04f009a3ac252bc2f102aa10d457e464b8e521cc40f483ed1446129c32a870b09ee133438683331356169485782ef0bfa022c4da864b0e9e436c1538d5d106a283c4a98283150d292e0aa92d2947307a439887291472195494e4a3983d20fb451184a6916b18bc45a4a358e621ca4625475d8eba2bda513cf8107263d5250cc33514311a46348896894471cc439488218cc242623edc479093d1f062ed860e8d2328d419a89da88e3080c013431d894e0c1697e84a485df1e5418241ffa32a10620f4c7310e5207fc06783c503d20bbc012806b0caa26ac387824d06824412177c1ff03d203c403b8075019e0f041e285f907da1ca42f287310bfa1cdc83f930f0c9a1c3c1778333068201ac4d586a90b4a093474d91050552008c8ac814f092e11f43e0864b063a1e546ae431d92d2293c49386911f56045c17bce7d0852399a0f4c1ff019e0f241dc83c50bf20fb43948731243e49c432e80f303d2287417b86550e1e0d0418e802514710c76199872905ee1cdc35485a50e62132430685d10bca17f483f893f1472027c129829505ca0b6c31883f1144e125c5258d5d12d2295c5118a5f148e28d41ba867502d21ae4238831d0fb62082525c96b149228945308a6714b2134c98590fa944f192c6ae8969149e249c5118691022e388c72382f11c6d192e51389290c9625aa51cc24b2209289e4b58a5114c2299c0b490b49443129446941ff87d20c540ff8bd5143b26ac03549b594220a9c53349b3871e37ea4d8c11716a926ae394873713531954353497b8caa1aa249dc0b5259116ce0a692a90b6624ea107d0b1041e424249cc4a70812129239fc73102ee1cfc1984887911a221c889491f871e37ba48dc053042d243609781b691eb04bc99248ef89c243aa445c745111523ae0e68538917713444b348b5821e107244cc4ed0e1522066a9838f1e2921fe0cb84928c330b1c30c832c90f7014c9594875806e01ea430c8f511920c2c472485f820a118a165c2cb0c612116225863085231de405640c981920a4239fc73f0e7a041c95f430982f60c22404d10714cd0e5e8868396869725a451a833914d50af61a582bc8fb31d3453347d589a6298a3e7c0cd00cd1ede79d86131e711e5e204848e8f2b07b40f888fc8e3305248da46e39f3e36041c78fb68da73dd47a783931ab51a4652784d714bd1a3e2b9923a8ce716641c1465d839a4a92325c11714a11576537896b067228da27ac7310e52192c386431992de134c532430f9f6e3f541c88d80861b16247574305924e07ac4b442f78ade48ea155c7310e6e1574318840f004d07fe2ab81fe811f024404781e68553)) (q (ReplayFast.packedGroup 6 0x1ddc3bd900f0eb21e0c42d83a700960134090913523aa12a457184210d9e32fc01d851107da01ea028c01305ce3342009c013085232bc5c78bf7086a2dd411381df03c607440ec82e5187201445988b9917a60c4c60a82f116b90146009843516ea10a465782e518721b745c78bf70ad60a140288c9924022f4c51e87ad04bd0146009843516ea10a465782e518720a1401986dd0e6a179439686330e1a2e3c5fb861f0ad60d5c11381fd03be078c0e881d906a6172c04391350f7640e442c83d50b02163c3bc8c151902497405682f115c601bc49040138ad60d5c1a8835500a22f4c1388c990b962e64598803320ee021c3f187eb0fce403c3c38849074e0e941ea801316ea20342e5822703fa2aac1a480fd17ee2e3c657861d01f2100450f84b106f61e8431f811f0cda42dc36b858b103d03f63e181fd0c3e03dc3d08759042626da009c22703fa2aac1a482df17ee187c3d0858f0b1216342c58c81198a4a3c571804d002603f40b5863f0c821d1436886db0fbe211a028c7e50b9a15ac555822706922dd4162907700a208445fb42c596ea17342b583671556089c1a48abd17ee40a4028c0f70c3e00d41ab81fd0fc61fac3f387c30f421e1c0288849136e0b142c587e1023e18fc3208167062e07ac80c47e58ad6089c3f2836b0512402c806885118e51f963f2903b18e7173413b884b05ca30e2108c5cd0ad60d9c1ab822703fa0b7c5c78abd16ea32bc019808520ee03e430e87e30eb240343d08211213910362909122837f10140df417982f210342624c6d80724452634c34d02761dfa633c1d50659310e1e48710984f1b147374c1b8a1e440a0b1c269012e058a52bc6550d5512e625c8416946b28d452b4c07916a286a5fdc0fd22252fbe70c868b1c392f662dc85bb0abd2f1696781e696fb15ac2b3856d1fc92d8e2a98b398a9a16f2595c67d06012c6e16482fc959b1cc41964a3fa25e06ba502c49b0d5508566458214841b08343ac491981c202b240ec91918da20741418277147e2c6a40ecc07044e0d441a98355137a271c59c82f104d609a45f785591039246648c87c9165524665028acd184e1f2459c8bc5044e0d4c1aa8b7d04ea2af45f782e516c6301c0aa82f112312df61aa87c9167226f2502cee7184e1f2459c8bc5044e0d4c1aa8a0504ea26ec60382db16f9281655e8bef18d2089c39683530e760d541738c070d4e31cc178868b14092eb61ee928e96fb0bc45f74b39844e0a245e24aeb8d42170a569ce891f4610ac7e548258c064c0a2c1c04520c509f62c18c6704fa3324919926115d52066350849c84fb160c6338ad3190e2094650924907762f6459c8085077233742b5907704fa173440c87e516fa40ec17582e50be6338436e8c42904b160c6338c8715a614742908bad1672021c40c8b7d05d633842b6882523ae1f9c424863f0d1212946614819990e0d5c40c8cb519c215b441290290fc61fac3f387c30f0e212408f81210c7e061c62182db17f6306c18589b6996b206417082e717f6310c100818702421e043ac92451dce2baa643c42124be3384175922716fa10ac65a4bad8b06319c931851d0a4603b41f74ad38b06319c017803315d62ce43b3c24f15a5160e1e183b507822ce46508cdd06b6021c2e5858319921d9c0188b7d171a330a3b3c0490ece338490a8cc28ecf499c6438569104a49fc5d6858f0ece20645be924f196a03f493c527f8afe230612586218b2e17022c1c3c119ba0ed465085cb07862ce4043835b00921694460856307f22064018858315d6494c643862119c220943b38bad24f70924917476783fa1d9a310d1dd1985160e1e18b390b4a0fe40188819078233742b188c1076a32842e5808706b6148428f8523248a0e44643858303fa0e0c1c280130aaa007c3cf841f104a32d4670862105c22fea933c5210a46481a931d23315d549861c69280a4bf10d42148cc316fa498465a52458a42148c026804f24cd48ce290852307260e3c6649207190d206607c80f71031209630f861d10332fec91f8cb488071874201448b8cf6122a32bc8251031191e32b86470abd48261aa860b0e81481e2ca8382a38713dc53e417d82fa470a5afcc41185210c45af4cf185ce0b8419648ef8c4a189c678417f82fe1b2c19645ef90a217ba3ccc4e10f3223ba8f8c5710cc9473e63791dd15e5470e0bc80269acf0c2c6b351c189fa29ca8dec1d7099546ee2ca8492a1fb05fc87e51b989ee130a8dbc6c30d8e157a8d1c51b0a2e145453e849514e512d600b84b48cff164c33f855ea337011c2258ffaa33310bc6605187831220048c2c82d09c945f621e8ffa8087010c7fd5171902621aa2e7cb2d22e22c8c557855522f90ea628d8517011a173c1d4517da3e22cca895d157225645a28b9c01f0265451e28d8517228d45c65968aff1646468459951698a2e14548b443fd8a2e146430e83fc96b3145c28c861d084a45c45ac83fca2e3145c28a86db084a138a85cc5170a3210a430e90b9107945a636d84e2a17342e41fe51578a36145c2e583a0a28f021c1d15009a01244da8a2c189226e2d64272513d8312139289bc5170a3203e41ff512d874644ae8078828a22b041401351138c420b0a886c5cb074d11de96d913708ed44261a9867d0e8143ae03290eaa2070d143894fe78cf61a9a76acfe7045d) (ReplayFast.packedGroup 6 0x319a0e4c72f0e4a1aa20e2c75112f504662c7891a818f39ec7d28e8b08563f32053c2e705d606da010c6610e25006e45c801b114a0a9c450401b8036224c01088bd018e22a435b80a71172225c45085eb13920fb445940c78036224c01088bd11721d1c1b2836321fa22c444b84d9014e22842f5916f110620ec1f6888d1165029e010801b117a225c19d88a08037328400d83c50042225c0e488b300361834455816909a607b42f2851b06be0d841b28529106620fc25988a1117217fc3a78d5d0b4e16b40538f9718c63e3425883d706ea210c3bf88af0cce0462053c4b3073a0e7c26981ed0a5220dc3c6889106c20d941c9838d1f6a41941e481c5018e37e444a8159014e2adc1ae87e28967134c0f685291066208c2f2835f06c20d8c7c98fb3096e0e3438f8d5d117107261f688928037224c1f68021112e22cc1af8365003622b4284903f195e028445884d302d222e43a7852d022639f200dc01b1166008444b84dd0842224c0678cb5014222cc1af836106c60d9407683c71172130c3a786e31162439419987110ea2129a00dc421112607a418b835f06c20d9400d8249049619744698025893e401424940219126008406780250036086418b91050e624ca2010c021112600942ad908704de07a487440219172008445385510ab622f42fd801b114217ac3a3834d039209fc44981f5019e0d7c1b080bd01e6093c84041c99126228430688ab004a156c1b0836306ca3dbc7b08f6b18920f5c0e4826f017a21e20e4c60d112622ac28d81f5019e0d8c1b290fd231222c409a86b5096612ac372888307da072464788b28043224c0678021004a155c65f822d067e441265fc0250ab632fc19f826e997f224c0678299197e07d40d6824901e532fe449836306ca43a4398903111621ca439b88b9019e0a6445085510ab607a445e85fb0bd6092c03586a706be0d841b2865b05d222b456984d51f521a847de838d1fc132d6012855b0e621b04137829c995f0d8c1b290c2912722e444982b311413286458836306ca1afc8dc460d8c1a0d841b180db07c932660ea81cd0365322e7e38f9f08523f62643cfa71ad20e447c64c81920a1b04171870e98e7036c38a4c399ca639642558e5482df05bc09281b2911718b420b47d383e2222c3e98eae97ef14242354bd3a2be2ef414f4b9f8e8212ec57146f18dfa1bc43a04b8f8aee207a5bac2c716552d761f490ea966319643554ae3a1c21072555c30314a7167434391ee947b1d3c2d783969403016c8d249c989be07b4851495587d248824a8ceef07d249724a3c59d0cf647ba4a2c5d10ba61d02490c13b0616467240fd07f0abe175c14e47e58ba2175c87447e1821e40923efc4f7202d1f1e313841c8f2f19ec3cb46518c8a19442af47afa5323f6a3d6c147091d1e7674484351fbd1d1613b87448f070b9c3554745851217345cf800b04b91b5e7ed82831c191b4683b80332295163614f858b840e202a1bdc5d706f50fde74e82891d890f2e17582e71cad0dee5a8826b012e0a7a1a4c13d209a42da18bc0cf053d0b1601d807a8583175c5a242bba2364b6a15cc2e1205909ee3d787b9057509e611b8613050601443d787b90571097e1ee90ea84b715542a785bc845303fc3ce421387ba0e1a108c219053d077e7bf84351ea1064e0b38339032505ae7ea86131fad0146144909c802705ac5fb801305be2dd2009c0511872004c65f816b17ee2e3c65787350e5a07440ec81130316109c0d982e119a21c3c23390928027004c1df881c82d7004c40e822703be1cd40f1872d03a207641a98051187205ac1758cd1182a0bc410883cd07962cc4665870d050a1b744e64211844e07440ec81df03c605ac60a82f10e5a0bac668805118721cd41a98cbf0e1e083636f8a2882d7014461c822703fa1cd41a8872d03a207641a9835516ea03dc0b58cbf0366062c1088bd304e21f245cc8c9919961c44598835b010e0a14370803101fa256c4aa820d0ee10846113835106aa08420b5c013103a0f340b5421186260a244a8416b96ea014461c8b31030e07440ec81af0026207411381df03c60d4c60a83cb05e2332c142894481fb021c1fb4051802620740ef81e30e5a07440ec83530e760b9c60a86a923ea01445988b9917a609dc1e78cca80a309d45e987c90506332a009c1df03c61cb40e881d906a61cec0098ccb0f922f4c02880fd05ce3054354827523e903f60b58bf701fa2dd402880a10026332c3e48bd306a207440ec8c39035e09e40c38313128d05ae07e8b7500a202840098ccb0f922f4c1b381df03c61cb40e881d906a61cec1708b8f05b633442348e7b182a1aa461c81af14a609e40c3822911f903f60098ccb0f922f4c17280fc80a3004c66587c917a6014407ecced187101461b38abd17ee004c6658b310f922f4c11381df03c607440ec82e705ca28046688b7508da305421a82f11391012e21791d68027004c668804b05c22fda025c01319a2012c5e980510f621f1c1738c390626089c0ef81e303a207641758b75182a03dc17882c080a3012c5e9801319a201441738c3880a31734113827b06260a2412d404b802633440e881d900a203f40258b9905d606ba07ec03317322cc2025c01319a20bac0288c3906aa0d441388c9916ea03dc5cc85cb06ae089c0fe8b31050a021c0c380af0ee2))) (q (q (ReplayFast.packedGroup 6 0x16fc3b386a1250a16fa3b3d26718aa303c1528421099a324c2b6876708d62dac91f902917ea1f8c3f380f70c3e1f0c4248bb923f20c2c31f47678ada16fc93382a50842110463f876706d61f9c42482e5143e1b7c6174767a4ce00cc0178b250ece2b5a2dfc1d3151a16fc0f2873d053e1cac39c8a65054a133454886a90b7a155496a8f71152b0f0c0794a9183a60a94266851d03b6147c33082e705d606cc2678902951b0a943958739049e2d1c2e24a8b817a4b522dfc24b14ca0a943958739168e16fa267c1e503c2074c0ed84ce94cb15c415284cd0a9e15cc7b84a4d95f61b6c57a49f3878606c24bec3c3166925ce290852312e625f24f3d24b0765262e1c78aba930b12ac4c249798bae1c142fd4403a21a003c201497598b249245e448ab87862d2a40cc5210a3e2ffc9118cb887e7159c01a836a854b147c28e83f3054a388a2c2c01522e5133e5738b7902aa30521f9c3f30a3a148426784270b0a22ac40c857b23b62de2455c3f30b0a15ec26784271519161693984cf8e66133c39584cd0b0a1c441f992271156317421882e916e5230e1c98cc891570fcc913857b1156476c5b948ab87e6489c55288c28b0b0fcc913858513ce133c1f98705244e161461b82a5099a1cac0ed843116e6320428e851f1d921a422c2c3c124e50fce3958733099a133c1f9870a899f0a94267858512f1133e28e851f115625d426784d5131525d628f851d1156261426d897e87e725d453289f32452293421983f2949b2e2c2188a4c94cb10942118a4d878231da4f9ccbd085e279e1e08c5c92eb0a9428e851f1c451616152851d0a3e16144ba89768b0b147428f84df09b22a22289d22318250fce2898b78854b279c152922724860fcc4618b7887e7147c1f9858514990fce1f9834514a9161628e84d1149d0a9692182a48a272e2c212842f16e6144c5b342a587e60cfc1a284cd03b6074c4f381b1017a02fc2c281e503c21cac28e87390a3e1aa466a8c1516f210cc16d830110c20a94664924115222a2c2688a94854b0794831824b22da0a9450649e785ca0fca2c2c3f30a3a279c2c289f309aa0d144fc49f38b0a147428f89f08b0b279c1f9851f068a16124f3c51f13ce27cc4f6834507e527ce28e84d113d1161626d84cf13e50fce62183f30a3e161426d84cf14c9161662183f30b0a134452a45858a3e29321f9cc430b0a0fcc7c984d51efd161662184cd03a6076c0d99229036a147461b8f9307860eec1e48c5d0b0a1b84549842f05d632f27c9c51d0a3e297a7bfc51d149d0fce28e85210a3e2a6c54f83f31525310e26681d303b606d4399872b1885327664e84ab19613dc6236922b08c53d4e30e861f18ba48fc5f847498a12194c85541f38e9207ca7a8c2191d62080c10281451892337278dc67524e93c262fb85f9197d3bde32c86490abd3b860d38080880303e421584008ecb15b421786db0eca20f276ec3a520061d8a6b8c6bf1ae13abe33d86a89ac713e40ba8d629cfb15bc2fd4bb780c62eda73dc1f5017a142c737ccc3036137e604e85e104d9358e0fa90749abf11646a7c6550945352606c802699c34ac4848427b84ea09ec84e40678b2e165403380269027204c42c460392ae23f44b4813912d9032630180c8903f13a424a8539039a45d232bc5970ae21a7480f86230bbe157a2ccc59920f912de32b84b68037006c40f4b8f80362e3a328c01b0ca1337600d916298db006c6364bd980362f62323c01b0c8d334600d91b68cff006c33f417d803605f251fc01b147d332e00d9052998b006c8984cc3803644ba65fc01b21a9305e00d8c16996b006c880493b803624ea49fc01b127d16ce00d85b288e3006c238430980360c22657c01b22651c6600d87188c13006c3044bd580362f52650c01b238d323e00d91b498cf006c8c14c6380364152624c01b20fd0b4e00d82d2965f006c8a04877803621da58dc01b20d12b1e00d905c956f006c82b4a1d80363fda4e4c01b1ff126a600d8ff0804f006c013455f8036157a452c0b10db61ddc3bd884910b619042a387fa82832ab461981408f9703dc30f87ca8013161c004436183b20d820a1c1ed02851e5e03a88a4855315c4770412d855204b2316c4970f2d12e631684b892f71afc983404b8ada012a0a2c145163519de33b8b2e92370d0450e48c58126438a45fc01b21910de63018378825b176c09648bd8bfe4ba245cc627118921a633b8ef68e2f14147f546578cae21a2374c6bf0e1d1b9e37487170dcd22ce2cb824d213522c623c914c915f1a6434f8740915b19e42d148ab89ae138426e8a9e915305343438b2721a1229e4538d5507223d4a453c38f071a357a452c21b0f9d12c63a784b091430e44784489780f6094244ac38f158d224e6a4838d1a9d22461c783931e3512de33a84b6910714c41e9482387ca0fba3bfcfe7093e1aaa38fc75113511b96398870e8d6b0e4c76e460d917e1a9a2d6c33b2301169e33e83028ab717fc96b42e38d821d4c1a185070f7e07dc0b9870f05c606ca2abc7e320511546397870e8a5b16bc788452b871e358a1b1c74b06c514a62168f70896f0fcc93a44b383d20c5a258c1f1254d0e7e869852a873b033c10843778c060dda1b2c33f22b90d8e2d78d6686730ce485f436183b61d021afc67d05fd050e3a4814286bb0b1c17f82fd0e5e) (ReplayFast.packedGroup 6 0x9f2046c51d0a460fba003c08d0a3a1484003849f18c1133e043808512e90236002827d011a050222dc61f05e247e48008ad8869307ac1a4436f984e157a161c00504fa0dbc227843b058631da1fcc005078e09f21b7c00504fa1ccc395851d03a6076c28f86d8858730ac5b38b1f18e22bc462e42a586ae0d6462a423d889e47ea0a0c00504fa079428e81d30a4649941f7411b800a0efc13e408d88b64762008c57712f1001e002827d08a2116c6304005811a459c002808d19920a9421084cd07ea046c0038141247e08f42368cd5099e2fe41b780f70c3e2b6443387c305860bc493d8010847b147404687390e56001c3539282800f0a94935811b011a3324003823b07ea001415284210a42148c267823d18c21d7c1f982f10fc61e8c08c9221190508f6046873903c2001c105830324ae023439587390d5a0fd4002811b099a074c0ed851f07860ed40d88b35193a06244c1830b12b1046e04683f5054a1334290851f023608f42368ef301ea0b9c1fc423d8a3a148411e84a487f3023415284211992046c60583f30fd61e1c01a9269180908f604682a50e561ce432d86a682370234152872b0a3a148439c811b03ca07840e981db1829001611e808d054a1cac28e85210e721e940028ad115ce046e22a9238800b023408d800719921e948b383f90a26062426681db03a602840d8873d181608ec1528421000a1e043d1925305c231542df8bf08e7b1484291925323ba240447f83751905144e08d851323ba25f2289c73903c2023408d800704160c0c1fc91670f4a133439e81e50a42074c0ed852305ce06cc615829f0316255c4b28953104a258208dc08d07f2459c3d28cc9054a108426681e10e72046c605846b18ee48fc1808bf10c3e2b6443387c310a9046e04687390e561a9c66482a50842147428f811b0a261f1440c88ab0aca1a2c32184d909be2a7240cc7c50a26046c45582a5011a0fe466484210aca1a2c56c80050c86187430f87810dbe1b6c3e18895079e20623e2c4cd03b602348b381d3014206c439587330a3a147c1e0870b1205144e929808d07f2459c26687330e56074c0ed8c25181e0f0c58981b103120f043858c210db625ca08dc08d07f221ac3c288c31166046c1e18b1282370a9421085210a3e0624018811b0f8a03e42898be8918721ac3c2808d07f20a9421085210a3e0f0c5a581890062046c3e280f91802488c65e48b390d61e1443387c3054a02341fc8421000a06240c583c3112b02341fc8cc903c21ce458c82db06022c3c42ad1f905e2431400847a5811a1e9401a83f88f4b02348b382a506ce1334395851d0a421ce43d286a7094a11b23e2c2a5084249423d2c08d07f233242b382a508420dac3f58787000a062c170925105ce2fb23afc2a5099a119491f8bf88b7f0bc408c423d811a0fe404682a50e561ce4089823d0b7e1e943af86a68f4b044c11e85bf247e074c0f0802d011a3324152842103ca147429081db094a2fe460a80f7023e0e4c3c28c6110d6495c66a861f15b116fe04682a50282230c62e8455196108f60348113011a332415283f10282001c11e85bf09561e9432d808d1992147429084a5247a0e4464147a5811a0a944618c5908aa32722dfc08d000e082c28f8251121d050604682a5099a1cac28e85210e721a9c2528466811b02341e08ee70b7e0a94046845710aa050444a8af482831e942df82a5011a115422b8ee710aa24cc45987c5028224d41da8b6e82831e9430e85bf0a3a0a9404685211dce1294344842115ba49241de8abf02822ac249ac155076a3042499cc25136e2e2a459c8551dce16fc152808d08ae115452688950db630940aa8b8a912b2e0c0aa8c2090ab16fc152808d08aa1cac39984cd0e16074c22b851d03b6147c4f989028f4b16fc152808d08ae3b9c21e845524ce1334399872b0a42148c63f8b7318262b840aa88550f4a1c2c4998375126921562df82a5011a115c21e8b7318263b9c570815508aa32f40e984cd0a3a076c28f86cf0db6240c5cb8cb88f8b16fc152808d08aa1cac39984cd0bca1c2c22b92670a42147c29184ab14fe2a641ba8c9316d61874562917110a91e961e0808c8ecf403c40684a0811b0a94046812f0b7e11643b38c771816133439981e10e5614740ed87390a3e225416f82e506062e745f8870f18560cb417886df069628b4269895a8ecf3b9c2df82a5011a11643b387a5011a1f1444ac0450496418a3e2c76713161f1415285bf011a11043b388950dbe15b4152842105be0e3c5708ac3143e0bc443387c317f52256046876705ca0e3c56547c58ece3b9c44a408d9dce023210bd0290fc61f0c07b8216811b023415284cd14ca11ac3b38a8d0f8a0e3c55a47c5912a48fc3e280f7071e2b0a3e2c8b30f8a0a9421087810fc6047c81489b782aa2bea459c2a508422b0c600815517711f163e182a508421e9410bc61f042e47e23d2c38f15f5085e2b6902917721f9c1859204811b078439c82a5099a2994235923f06021d9c1ac84210a3e148c6058b6718ee2fc410080f70c3e2a4410b8ad1009e0554835811f06221e043c2875910d6020c42a8c7121323164043808d163e0b045e4421781ee302c3b388b3173a163c02982f1136e1f143d28233042d2a467738a8d951a00d40178ab4951b2d9c0168ad094cb16fc35092848ecf)) (q (ReplayFast.packedGroup 6 0x1ac14f80d70536025c2388b19028a218457a4b839ac209dc6984b799d9609dc7aa4ac395860cbe19786c906dd2dce14f8cdd03ba025c87b826e96df35841418cfc9113010444448cb91960acc5b34b6b95b21cbc38f4b6792d60cec19a8a6f146e1b0456c4b4d9b4a0a0c7554af195e23b3a5a5cab1168f0a7c66e81d705362cbc1bd82cd12092ac63058ab092eb34c413a8cfc92570d641ad8f5880fb25d403e892a93e715e459a801b15620a7459785d713e61aec2878a15036e1c3c09782df024a21843938b190c62456420c8b4704fe35147818eff08f20e4477d4b479ba633ec6e784790722372259ac1d7039e305c0d74b2f8af249b21dec3bd162611c258ccb1908e12c96140827f17dd00b60168f7695eb2bd4140827f1ba925d64ba8de4963f232c159855c963728542fd4ae795ce09cc13f8dae96332d44589c17715752c3e0aa8e8892530bdc0aa8a22879705541e548c991920acc494486192320acc4304afb82aa395a57acdc505063c12578c2751bc101f603e81551b252b9e6e282751d812b8e69881551c512b86343814d011e323a565cacb1231292e140827f1baa292c6d04ac395860a9c5034ac3958625aa503ca07066a254a565c973054e2b2a56ec20b044e074c50e851e95b319543a8870c95af081c55f4ad19e923d042198e4a95970c2c4ff4ac386760cd45379085146d2afe035915b1891248e18588fd066a248a55dc26306dd286650c895686df08141b74ab5803e332a490c497229919160eb81cf03650fe639787250d4d0b4e06786448173033c1aa80b902e61efc1fc82d300ba2724490496394aa0cec4b148cb91960cec47b4ab18e6e1ca4103806b0ba2202c32886a68b1b163414f87290e6201ac305865116052a9602d90eb17a52a6639882a90e1d2a461aa8577171e27cc2fd4a658ade175c5324a8d9ebe0e4c6ab486390c6376a532ca1f0bf5293621084a7227d287e1aa82950b2e287a516c3931bb1218e1c68dd88c8b163414f85f900d631243228862943f16f450accbf03cd27ce37b852293df148c2af498583161b7c4c249e588fe0e124e6c595164126e61c68f60936f11fc1f4838493170c545ea497d83c23dda4bac68b1bd121d602d887492e728541538a6c92cb075c0ee811092b72adc385495999a212fa4a2c9c90925131e0be84c6926b027c013493399a2130a3c2c0310f0a1de49084921820e053a48ccb4d1251243e2d383030b2616f244ac1fd1129240639a84c891ff3cbc0c48dcc8e4700c404385cb23d50ffe2f086470b79093e1278fd081ff03fc391400fa01e2034886800f07fd23565cc845f2642154c2ef81e091871cec39686a8916707a41a34377942629241bb8a588983130425fc5dd07650d8625f83608e931d240f348af93de27944e28825139922ae66884c8912b172c1ad85690c3a41143b1484181f21e060c480310ece1e0409045498db615a40c48031219d100e2b485cb06b612ac30e88410a921ffc4088402875f3284013841f016a05f41d7809e81ef3ba407b8e4690fb05dc013486786a21cd4385834690ab00ac48c4489891244ea1d8c3b10d8e46f41f2416982d21d1c19d84d922de43c485943bd84c205ec88b829c86e31d4c2818538823f22fc150402d809215fc0168ffd1cb900b60168f0480c33ddc5c68f05005a397202ec06100ba074a016c57f005a35841b891dd084210f42278f851ede3df407c83bd1bce21543c08767023d0ef60168d6123ba3e142bf8371087a3dbc30e844f1efa10841de8f6b158a20344338ad91dce3e0242ac0310312409a016c855005921ae22a91fa90ab1e0440691fb08aa10f42278f851ede3df430e8ac5023f0ed47b5402d805a05548fd8421087a047c07c8f6e903306640e942f785ee2064741842f1cc5206621184251cd90bde17b8e908f8b1d34962901b12411e9604c81d28f3f03bc1fa475f9f821992002c005176d195e00286568b3300142cc4741800a22ba39ec00512891ce60028b9e8e67001457146f1800a1bc2395c00517891b66002901282c700140b14623800a48220ffc00503fd16fe002906e811f001404745a9800a4382291c0050c451486002908c8a3f001476a451d800a4422289c0051745133e002903c880300148bd43f9800a46221fac00518c50df600291948693001459742c3800a410a152c00510f909f600290968403001484f41e7800a2c6a0f2c005203d078600290148203001408041db800a1d020e9c00503cd050600290e11371046e0028bb7070d023600286eb0dee17dc84b855e80fb36941248cfc800f24143324005811a01f4290851d093e001c66485230a420504910838d0ace046c1fa803500fa01a4002827d0842114421d83f3192631fc3f187eb0fce187407c880d0f0e212456c8bb90802409c1a4863e8237144c03ec07d000e0d9c29185210282488464185a919921cac39c86a90b8a093c0a0407d80fa0bac5bc407d8226001c1b385230a4205049108c830b5233241fc8b3503ca07840e981db0e7200ec1278c1500fa48bc17082e711aa2ea45fc8c3d035e0bc40c38956811b3b9c0a04007823631841fc8b1f0a262d9c0188141011a037c267925318aa0a940038c771ea6001413e83b7078a316463885690b960a0c16182db015a431c5f887710ef6080407b879f06fa1d62289c005192e) (q (ReplayFast.packedGroup 6 0x243c1e0827f07d616e42ca8a8d091333ec6e3838f1b910fae010824b040a0f247738267062e080c58c927117462b0a133c1e9101501f60318488805b1cf42fd81e91635008603e88e104ce008412487a707d62d3403e820300ea03c407483e9005a18323cac2831bc118366f082831eed00b60fe88791bf218348fd802d077e477421e84210506378c6f48ddf1bca25d46ee460d90f218341418c471f023d544a889b88c1b2c544a887948a032a341fd84a487d701f4470826705021e9c13f8e0f00fa008403a82670f4e09fc1408b4110f237e41248203040a14041f5908123ba1df445643eb81e203a44db81d300ea0924101894712a2259c23f83eb0e4a18324dbc1d50612058a4b3c1d3171611fc95780230aa6053c1ae826a915b03a40788e0316820fa44a89081115a47ec1df8457087a23d470a8da11c0e24cc0c584ab12cd25461c2925d08fe40dc0e94501a5a60a0413f8e1915ea2b2c4b983fb06ba2c942d784a50946261428080a684cf00843d38267140e2d744a883c117520e3450c8b1e92a31e9c1338a0716ba00841248ae700fa01d41e08ba9071a2c7c57889b715562a344a3871f12a12c2658a827517852b264d48ca1013d281e3d3802104ce09cc13f8db9140e0f046d9838d1b6a286602d82c4940f1e9c139826704fe36e4584802100fa01d41e080f101d236cc1c68db51b6e26dc0e98caf0612281c153898592d60cd451b4267804201f48bb8267205d0dbe77f8f750d163de2133c021049201f42eb826b22ee02641b780970f92099c07881d30bae09ac1ae9177003a008c0a78683165e07a438f85a3151a11fc77f42678042092403e85d704d645dc04c836f0f4e09fc2eb826b06ba45dc04b8099004600743e48b2f03d2241436082e101e20f140e9870f029e1c9c3a885a3151a11fc6e7402180fa23843d3807d040649c458c826710f237e40108b6f143247ec01683bf07d210841418de31bca37741c88ddb1bc243ac21e8455169a377c6f481fd12eb16242014021850209fc6868e031c320e4c7078df323f60efc0108457087a115470a8da11c0e13144c28e1c84cf1e9c938807d07822edc453826712ea2d741c98ba884cf45dc2eb826b1592099a5dbc7a7078209cc13f8bb719ee36cc1c98db8976f1e9c03e85d704d609fc9388b2f25a60f141f4890525ca1b0417082510e1e43ac3a88acb19f637241c88dd29753376413a8eca96bb379413a8ed0963f376c13a8ecc963349c48fe8ba924dd2b8676782771eed2a4613b8f608f4f1e9c03e88e08f4f03b41e487a700fa2a4404883c3114e289c134817708e201941284a2797062de45138393176d2a463d383c301ce03bc36988a71522074c9578ac98b420942548c81d15920e4c6224a8d95964b4a3d3c07d11c21e9c0768250949b272465447a780fa23841e48249050201f4101820b044e0f0c07787a7112f3efc431d2a31ada0e346b946b59a66218c35a8d3490c70e341c78d388f4f47dc8a6806515c11e564318de480fb01f41028abf053e035c18b85298406225a169c795111101f6169852904921e9c5b78af5041629348fd802d050637941c88ddb1bc2453422a8457092e01f2526c2d30a5209243d38a2d96de28665138283145a37923d3c2d3049214a4140827f1c3234343d383931be623d48fd47a785a614a443c8293043a086c1de828104fe09243d38a1923f60efc0108b1e94330b4c294828104fe0924491cd0d242e38623d3cb5d1bf91e561e3816e8a53086c1028abf20e211c412482030f2a14a487490df053a030487581cf02de0f3445345298f2a086c1028abf20e211c412482030f4e0494661892307860f1c36988a7193222c40888d5905c214a2491c20304921e5405e87a7878602045ae88a68f2b0924169827305021e5477190df1a7643ac966479587860a4c10e821b077a36ec1408205157e41c4238821904920b4c1018795024a330c3d380bd078e06cc64c81f711920fbc38a914d0c5a269449188b11e7627ce5878d8492470444170892915a11e9e10c824905a602f443087a68f2b41c413785df05260a041aa808114320fb407783e90f3e1a441be90eb0f2a42a45b5892303a6042c17687410cb62b4c4b14923820e0bb43a088d28f2b1e54491866f25764072422c2df10890f4665f86a685a7081455f8203168e2ac410d8219043a09241698355040a0f4487490df053a2b9c4f990eb03ae0cbc4308b1b078217dc58f88a7914e2a347a543d19562086c10c821d04920b4c1aa82050526175c59783bd1632006c5488b1b1b76008c04c897b149a27cc1e08ab706aa2ac458d8a9100360f1438787270ea60fbc38a83d10da622c43188d5905be14a623589a50a520bda2f3ce0d0bce37ba526c205156e092410180f307da0fa41e083c503ea43ac387872707a22f241768a4d243a11ac2538e231ee52f2616f81330c62110446943d184fe42a450c89231d850b4e1018ad717920b4c14f8cdd07a222225e4d0710406087410d8b1908e243a414e80c107a3073c1e8816e978b033c14f82071892082400b803b220a49c46134bb784ee3b425d4c12519412e3e5c7812519b92e8e8bb826706f5239e47382b314de0cdc51b48e791ce0cdc47b4b9f8e1e1cbc5cec5a3156d2e5e938926e971f0a7c66e81cf232d099e133836e971711c48d98268828b) (ReplayFast.packedGroup 6 0xb6c172835500fa49c4079865d23fa07e41a3826304c2157c2388111081e104c2d4849f0d561d5a03ec00704a20a4c10d821d05ce081455f820305ca0d54838847100fa05bc05188e581de0df20b7c007033e0b9c355829302de0fb424f4483925221120b7c355139205ba0cfc323033d01f6149800705ce0b941aa807d090607e41be80a289070f0c235893908d901f600382db05ca47ec1f68007118a0d543ab84a703b6234c8a6807d081a120c2af811104c6067e0cf834691a30a4c10d821d05ce081416d8355068e07ec131826106460c940e9855f197e11c40848630919736741418e8e915b2b441418dd71b2210cc6e84845908a21e643c843108663c5243ccf0f086a3d0a422ce391c7a20e62178e46902f38c413a8d9e8fa3365413a8e2a8f83362c10b8d3e8f5310d42198f9e8f3b38bc13a8d9a8f2f3b1413a8dce8f2b16641c347918f2239a4690838f1ce51e463c88393071a34623c8cd17072239823b7ce711cce0e3c68f43bd800e0b942bc835505b6080c55f8f51168e082c10e83bd21d20a740eb81cf0eca157458d83c9078a06c42fb8346877b080c2bc8abf168e08741058f5105a215743b782030af22afc5a38355000e2cbc37986ff043a175c2af840d229a0b441e083bd11a51dbe01d824916951d96198834102451a0634286810abd18360be84c88bbb17740ed460b91ee0acc53742d3a5c20b4c5334607902e23322c8c79d1f4511961e384648b1b0f1c236455d93222324430832710e60be409d88f30fa21e4485a454d86f60a6a1f5c5d70abd0ef606783550bf20fb400d840d09490da6011814e864f23941598a2485a70acc47842d186aa175c14a8b1a8503074c251872b029e0df4235427f86aa09bc4e4814484e70c8c04c8b50828b0c8c0e9406d83ae077445f8b6120c1018637986ff03b5001e003814504fe01842ba906320be005c43c826d0aa61702030c27f028a001c7e882a300c200ec104854d231a09b4036887880c309fc0a280071fa2018451382811459018613f8145000e3f440308273050346c422f427f800e09fc2ba905f0b82165c5e288d084ff001c140807904fe05147e88a2d000e0a0403c915f04fe3f4482f854b040e0a7c0cb88a68503001c8d3827f028a001c7e88a27114e01947fa914d0d0e28b40208093191d09fe003827f050201e601d8209040e337414f801f00f10a0613f915f050205140038fd104e6225c82f854b040e065c14f427f800e47a48d380cf05020d540a280071fa209cc44b804120be01b40328ff50a9a024c5a28a1d004e05dc0b7c0ef03a505160a28007134105160a280070af217042cb816f11a1051600389a1000e346c00b85791cca435c7e88ab123d22f143f2814521d217ec13783e9078a0b8419382c721d61c3c3a888a710ca09fc76141458fca099c0a285fa84e70a0413f8922842b2c840f085d3163505be06787e50b190516874927121222d42036c06d01da289a036c27305023b8c76d839301da34ea030c27305024a32010c33b1259001e03092d500420fac0038af510f201841258ee7040608148af82d1028a05bc5b7806d0e6e1ca430382971dee1aa41f7929f09323fec833855d071e1832036c3eb0042092c00382031dce018443c8af505a205bc5a681fd16de01340a2915f06aa0a1c118829f19ba025c0cb80f5162618346dd826f11920d642c785df00da1b6410a8de1010e3d92168c5530b2216e45b9886082df00841f58007049601841018205028a05bc4658b8f189220e4473416f956e2b62003c06111c20184010824b040608144d18889000e16f4169860718920d2c77b8299117e305c16882ec800f154c2aa85910b7221dc14f8cdd04de075c0e78c1702de0b34285800705d90b4e14f8cdd039e0b4a1a5c607189220e4137406187d600841258ee7040a0d2c1b48af50cba243c1de80610b722a32030c87907d201842ae87c10c1501867738b6f15ea47ec030828325a605546f084571b25182e2de8ee710f20fa45b7838f0c1a065c84580f3003a074413685df0db21e544be43bd850209fc6d68d0d14960b7c6e182f1144a0a9c4ff436986960fac0108ee706d2154c2ca845f077a1d945c1838f07862de21decee704e60a0476f8d3b071e0f0c76d436986960fac0108203040a16f41de83692642182a1b4cb0115c23b9c5c183c316f20e3c3b280bd07d20e0c8458497003e4b4c099815506d22b8a3b2ca911d99182e1e18ee71732117c2ef81e50db23bfc9698d5b15f601b416f8f4f1eee3de4776861f078e1d947b943bd804208142de834b07d616949698281017a0fb41f48b67054e284445e8a0a8697037c1f5802104963b9c2d28203040a08c4143915f062e3a6c39b85fd0e521cc4035860b0c0e31240f48ef70d520ef40dd8b45177a2bd458c83ed05de0d2c5b78b4d0c1a483c3d4876f15ee0e3c2ae91fb00c221141418d928c1b3d841418dda8abb3d541418dd886970a041a58d5d0ab90ef606783bd15760b3c0ea86310f2e11e41c143eb87d64b54010824b040608145a387370e5201ac40581c5078a2a621f5c3c90042092c77382050cba0f044878267062e0fac30685b90b2a2a343d3cd451df20e3c77d460d87d600841e48ee704960814133831724e22c845d18b0916362bc42e981e087d700841e48ee70496081413383170cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2441e780b5079a23c2048c323000e0b9c02085c700da268422f809107920f1c478d0ab0e31117e1918353008201b447089a10bea053450e8093079223c48a6825086470f0c03688e1134209440368007041647dc11380ef079223c4049845f04d2154c191851e8b8f01b447089a1000e010416d825104160f2411385c7205a45341e1800711e2024c0cf8a1d0be9171e03689a111c209441e48041078601b48fb800711e2024c22f819f0b8e03bc2a98adc92a7001c19982a711ca25cc5088aa1141d250e035875703b524ee76282771e75081e1038a50924725ac472c2a712a51dfe00383331d4225ca37ac6f511c9171e90581cf0b8d17d607780e703a5171e98285530a3d081e1538a0c80db01b410391e915ae43a228ec68103b50d0e00e892285f725d4543839313650ac62aa908e840f081c03691e9019e26e400382b1068602f42878dbb23fa0f4c8c9805903750ac603691e9040e033c4dc825305f636ec0f4829f0a3a088c2e383e921d61c048d391e907da49c42fa897b05611c0633e871e8beb0a0c7e888968b8f47a400381e91b760fb412980a1118a02ec13182b102fa25ea158c007066617d415889a7128626b42e389ae8beb001c1998a6112d629b45508a668a3b01b48f480cf040e0bec0f4829f1372463c8f4851d000e36ec1f682e71fa23b1c46883d310ca1c043bf451da3622d1217dc2070682001a131c7510a39081e03691e9019e001c1038347017a47f48c691a72215081e03691e9019e081c394829f0e4e001c1908263060224ec8d3865c84c7001c03691e9019e081c394829f06460c844dc8ff504c617d482f82e505ce3f448628791112e0bec7634623808e3ff22fac06d23d2033c14f8ff5000e0d542a58659213617d40e982e51fa2281c0778791112e0bee141853312ea10d450c426387da1d5a103c9b9000e0c841318323064a081c17d8cbf0c463bdc35342fb80da47a4067806b241a2812103c355040e076c505851d0d0e01b48f48355019e081c14f82fb03a607e4111854b1fa20e244ff8a20941701b48f480cf040e0a7c1aa81db0a96001c11682011fea01740fc8a0b1dee0b947e886ab140e03bc44b8791200a0a0c21089750a66286610b92f10825282e432857f140f47a40778ec6940b0d540ed829f0d02167c11649ffa13603c417d81d2937301b40038d1b002e2d441a08b2e92fb09f411649759bd637c41c88cfe92cf10c417b494785ee10d47d549298ba61b142af4923802a2ad2206c40d0d06157a48cc47b08d523de2538fe7093d23ce1c983911f123e442128f8c8c0728a478d8a5c850314dc2988495050115762518537077b12040e9407d8b5211aa036c07d0c060ef400382e505b608141018abf05ce3d44874829b053a082c10e81d703ba22fc088855d0d5601b48be88f18d6a09dc44b460384922b5c14d45458ca21df2299cdff1bea0e3c68744aba0f6341a233c533172a119c1418f411e52210479944679baa372c6e88dd31b9a12ac36d8544882b3a4c73583931a45104e6f882171b810b4e6cf82831d25020617b8a2302aa28d203ec007040a080c55f807d068202041248317037601ea040c07d1ea2081455f8203077a0944105821d05262adc2098080835310ac21a8e088103001c1a28081068236ec17382e506aa180c0d482d30e16113c46842d38ea21d4c16941a98102001c4d284670e0206a40ed841508f6239e2d488ad86fa423a301c6ab10c21eb220ac081134a119c46483bf08290b4e464899105a60c9a233c70b115a1d444304415944628d40aa8415050639ac74084291d2d10566ca8da308523662209c00704a20a4c10e807d068236ec1a28f51040a2afc17283bd06aa104c2338415087a110c3a483ed07861eb41f489190c0643ac0b5889b031237f43098e0c882b086c20a88d091cb1c040ed48d18a120f4a233c205043a2adc10d82e704060b6c172835511a21d2428483ed2156119c31884a50abe099423889c902220f0c93848d185ce0b945fb47ad9b9e0a0c79d4413a3f601f4102800704a2087455b8abf06aa104c38081db05260f1c07981f9200a0fa438ad0eb11a514ce6c882831c95120e0888470882701f4102800704a2087455b829304360d046dd82e7157e0ef438590ab0ea21d4c8fd84a708260f4c20ac35520e223942384413a3f601f4102800704a2087455b821b05ce0b6c318855f04ca234c23887ad229901f61028abf040601f4124816f99ba0c5c051c01f058901f60038f5105ce0944105821d04360a4c03e80a302de15743558497229a104a0b7c00704a2087410d829300fa028c3058f5105ce0b941de91fb134a082c2ae88c90d5605bc45884138a620fbc1db8714835306a429981fa82df288c51a806f02aa23cc2f58e6b07263a4a051c20505b60b941e3927101e619748fe81f9068e098c130855f08e2044420784150a2101f603e800704a20a4c1058f5105ce157435580a3140a125c468914d067e36ec38a83ee814705bc00382e71ea201f4128820b0aba1aac464821d040a2afc1de835523f6028c1e98dbb214e0cfc2d4853511a105be00382e71ea201f4128820b0aba1aac46482930436081455f820306aa41c40408ee108e20cfc1be8ac71b76453438a929f0147001c17382e5066647ec24189a480fb001c1288293043608741738205157e) (ReplayFast.packedGroup 6 0x4ba496d85eb106e206c30143158052299a182c76f02aa1f046b440298052137c268898084eb1a8c05e83c301de039c1e383e907da2354433849f079a11ac459873f062a09d420f41bf833e0584467419f833e002400382e7049606fc18b82558e6e1ca435441bf800e0b9417380bd25a6248c1e183c707da11b44da89b1040d067e03580090aea092c18b80b5017600245b185bd04da164c65a8a8d127505860048ee702c202f41f681f501e6033c4da92d3000e0ccc172833f068a358c76988cd106620d43eb885d090209520b0c0091dce001c00481bf033e058410f83cd11661cc41f492710cba1a8433d85bb0b72092c1828e9b04c231241908c510c6211e43e78470860b1cc4003860f0bb6049a0dfc0091dce067c33d80090b72058432e83e907da42b41778373032e43ac00485a5000e0b9c35482e50e861ca414f92d3136a1eb41cb84ab05062c3a0cfc161037e067c1f684a7037e19740048b6300d615d412585bd0cfe0fec18b8595151a0c140b141bf9dce00220cfc0090cba0ddc2ba85bc82c303b40cf80bb016a27240048007037e12642dd84970d461a847fd83c707d2219c2fa83cd11662cfc0b080a10012001c199824b05ca20c418a92d3124626d49588143010229521e6c5bb0d3616e40f386d9068e09fe36286c917b106fe1f6806b033e02d405d80a10012001c07780e7078e0eec0df845f062e43a413f821d167106fe25392b7037e130c35f8346877b1f84816419f817602d44e483bd0cf642b41b980090b4a001c173824b2392230c35482e5038a0bbc3a18729062e4b4c4da85f5072e067c49d8b0f02aa14321dec0bb016a00244e483770b7a15d400443778b2a1242180c129004d0bee17284ab05f60a0c744416389120a0c7898d51071e3c720a2c939022101b60a281628013002403689a0854f32fc352409189be22ea004c06d25aa02440038783077a02441f6800705ce08143be80090ea21c7c47b873b0825002600482490122001c16d835f05ce0fe417280e901e20ef403683ed136a01d41e6845b06020d1c1a883090662074c6fc84c91e3e0024034806d25a63b4c003834706a2233441a885d106e1fd407480f10666125c0a7837d08d60d9c1cc83e906ee0a9c4728613141e22dc50b445b8122002400382e707f2081403a845b06620d1c1db850084ab119c5098255146d14060488009195e0f341de83ed07f21df407480f100ee01d42f1809f197e1a9c3968ac70a16127a22dc06d01224b4c1f689b51da6233441a885d10661f5c1fc800901e2001c19982531bf2116c19f850b093e23dc396816308fa40c42338481854e283c8c08a1688cf001c1998a6121f228da22dc06d01224b4c1f689b51da6233441a885d001203a40788007068e0d4418483e903a6116c24f851108fa43f222dced300da125c2788377054e239450785ad142d0dde0f8806d06ed104e33c8748877b0fb40488009079a001c03b82e70af20b9403a80f101d20f041e28301077a1c943a88b2f079f0cc41a343bd8efa23dc3538fe708d61cbc39d8cbf028217543064301995e06c212cc73d0bf507060598cc4812301b496a83ed000e0b9c1e6825901220c0453687ad0f5e0a0c0e0430180da4b0c36b40918012092403692d3079a09640348501094a0fec1808091258629b43ec83ce860309641e6806d001209242808413094a129c00382e505ce4b4c0358069060203c407489b7077a074c1a2813508fa1204177815d0dea076c3c7846b0e861fdc1b3910707324b0c533441396220a0c60f43cf901204ec51243bd936e0ef44a143018bbe0c021e6c00901da01b496a42758d9635d212cc06d25aa0f04036800708ce1bfc37987050e120f3c004824905ca0b6c1a0911104ea0fb40368009079a09643cb879d151a1ea4529841284eb01ac0ed82ff151a2c4413a8bc08827116c40b841304ea3b6410b8ebe88b7171c3e8868b04ea3aec22d8e988d1736f422d8da68b8f0e342e382171d7a09d46df45c79c5a09d46cb4467800e002403a8579165e048c19882e5079e0d1c65783c50645117e4a9877e879f03b400443cd894a2464253433185b60cc40bd817708e10da60bb81d3020e0cc2192c01d06d10c06192826a85a716a4847421f83a2078c07941c19c1a1a2c70840918122070470c409184ea0a0c771408f8bea023c0c0400980da001c47080910cba002410f83ed07820fa416d82e516560c0481686850706129496982d30f5a0bee25581550506361210fc00900da2384048865d1342001c16d820504a20c04816821f04421a041c482fb079e09d42eb86b4801301b447080910cba268400383cd23f60fb41e083bf05ce09448fb8009068242ac8f9871f151a0c143cb400980da02441e688e10782001c4d082e504a247dc16992d324e20efc19191fb08420b9c16d83b5068e0c44876845f0d5610f423381550b8e37f468185cb0011171e1418d891afa21046bb40099bfa342c6808cf91a0a158c00442d385a6171c1418d23072239d22e3cd97072233ca22fc06d08422a34233843d0f590f36036809113420f340368007068209448fb82fb079e09d488886b4879b01b404888e1000e0f341e791f700da09444d043cf912e0a0c17d43cda4e20f142bc8b2f05ca0c8c1a382db0ec90c8e0fa81b0812301b447089a1000e171c02082e70646)) (q (ReplayFast.packedGroup 6 0x91612282391d65060600e818100b91e9e34082fe8c7b18f477b479f8ae618823cec57d20bd190e01780351a2518f62ed85df03c914fe08093148603190c29f863c826304c418045b5933a16d42e28f388f33033c982432b86560cb4130887c8d5b15643564797a1622cfc5ce478f92c627520d7c1d5035d18c6401808b062d042e35382ed020f041c08545ad930a277217bc5ad05ee10cc31846a78e761cb435347838aee1cf437585fa8b47184c7d1436186c2168a2eec7510d4d17662ec85dc8eff022c87488028ecb10cc45246f181161bc233bc08b100643a43f2926d0cee312415343d18ea20f4239fc7510e1d14761a9851c8e57330c49a47099c16061c74246d783d21bc203cc03b245e01e210bc435042d1b2e86f8dbb18e50c1e4c989c7060e244a364cfa11d0e10d47ee407980f2200a362c05b246d1ad627e846c8bfb108c7e6440b881624ca194c5fd25620ca2153c751054d1ab62a785fa8d4b312414f468b904e401c86c41af839a06ba316c0e70f3d02362fc808c8b671a1c2d94605800e47b215bc007056d17f636285fc876318141d84147828e18b213ec20b04f919e60f587988c6b10fc5c9408b800e022a318c42712ce3e72064c7b5100e032489082530736178a307c6810605110e2658443115518367878f19071e3532204c6510d51019e2c98595094e12944e484930812019a085c10b03a5182e84491270ec5180e16683288bfb0b3c195427b851209ea2fac5a91265171e03b89a913920df424945ad9f56251c85e82f68b470df4399458b81e203a40e9440d881a076a153ccbf054e1bac0ed422b80ba08aa2b0c4a5094e110450d45338f4e1b74440450da5ea273a280c2c7041d12ae398871089130494095802684fb089c13e448182fa1312234c1d91201119e213884088b7075404f8a1c8827330c39542758a2609d21c5c10102650cde34185a282f7027c661817b068d0c9e080837d08d10b5635391dd0d590ace45484a48557152c2aa86648507026c0be83b284ef422c1c18015092e3fea139c5df04d5038e071895d066e25ba0ffc5df03b506b600289e503a5058e6c28cd71fb5046e00e908a81c70cec19a8a3a810309ac134855305a9002607880ed195e4642003c16300123b9c003402d86822d42014d29f07de12640ff4007805a046c00380090496104c1aa90df05360a648a781bf0e6e17f4394858b01861c1435481ad093200a41598a2514b2038c524402980520c9c47480e311d900b60038029023600242b785d724da1bfc3e486f3099e2384464870912f209cc1728b21163600b414b81ad0932126c4d291fb010207fe1dc853712f607fa093c127068d05a604c838a8237046c0b1c02923d1058632b86a8823700a4209800908b616ec003824b023623240b4816118921cc434d86a122be0b9477382db0c62069c0d684990ce6058c014845b093626940038009082605848af84990ce61a842b0860b0a6209dc24484ab119509de299848105063a5a0d6c0090052104c125845e834f10f48fd416186aa0a7c14d86d901a6438a08dc413000e0024125883122be116c2dd82e51dce16e41aa80290666268c173804111120b6c1a281a7035a0cfc464860b023606ec233816118920d2c15589a523f6211413b84890ede12ae21786db1cd512260aa8435086635a213bc4811c6609dc74b448182aa362c2188d6e82c30d540b0829a88cf00a48e283ee88b7001c209806b0012092c14d829f01a6035c233915f21160774418857505ca3b9c22d802916c6243c13788610642058c8fd843d0905119e22d8029119205a600480071dce05a222dc007005201ac20980090496116c444445fa2be0fba22dc29b067e2d8c5a2441380524b5203ec52300f900a620980cf0052002463c829f0b2e312a209c02913410f3604c826e866315bc12c43058e961a4a103c5710dde16fa0cfc5970a3d00a60048ee7005100b62eb926d12f232fc37f86a88053067c00480290ade001c10f82070fca17ec37f86f3099e00b42df42fb9a0e247c6fb4207833e087c00480290ade001c10381bf0b721a6c351873d0abe18d458d41bf8ade06fa103c029033e002417d85b925a6001c1e2821f24e20b941918923078a00242b783e907da0f044c589b5163626c42e9820703ca11b217dc19f043e0024014856f000e06fe5908eef0dfe1bcc2df402d997e00b20cfc3c90051058646286d881ef19ec0e2402980123b9c07b802902c20024003927107d20fb40cf80cf23fa16ec12583171d361cdc3948731189222cc130832119e21aa4318849f087a102c21d8be4833f00a41f68161001203dc2dc83e90706087c938865d000e092c3e7819f093e06fc0fa91fd04eb032c63341bf8b720f3439888b30c1e176c198419f800e4b4c0b4c2fb0f5903de0048ee700d600a40b080090cba0fb4252857504961eb44878317151900a6076819f017a02840b08009000e0b9c2ba824b05b60b940df869b06be09d41aa80cf20ce0c5c418916d0bfa1cc462481e90c620fc41e183c707da0eec2fa90ed093e04d421082ef060a220401489031c8e03dc5dc8f0e805300242d28029082629ac4b48a5f0bd605a2014ca671da600a48838f19071e3c3a182c2ef000e0ccc182845b125a249449385eb233d116e5338ed3120d0c1617780090b4a0c1418a8eb70827) (ReplayFast.packedGroup 6 0x25a630089be92cf06344a44895995e01e2195c1b70e12252216bc2d70116153216bc2d7040647a216bc57906aa0b5c4b387290e62312440582970c9a0b3c1a0870f120a0cac28481d5112a0bb24b3c57905ae33740bb8939120a2cba373c4cd0dcd25963f1836a92c719f48a8426384c61aec35e8bd90e01258603c823a827b04f457e439f80ea01e20adc1f1073e056a204c7511e1217dc204495d81162c6a4a2c67b1289255e48f8929022e24b233fcb630ade2c8433f91ba92a73b146fc8f2292a307c41cb482593a626f44e3882513ad12ae39484aa903f01fc11d44e98ade285459042138b2a084a07dc4e9080a207c29c872f01f5253e37085f2929b1a843af414f88fe053a492c50f036d23ce23c8336861b24941868fb891030abc3c884350866321a418c7530a0617e444047e1906223cc3f042818a6e017414043018db60c046199010928f143c38942758cba49c40fa827523f9250e229845707a5250613682690bbe478a485c1f5036a0494095890a8e1325048d587089283395c6f081891ee524ee00389da867729c419d896c91af1bfc37988d6829f018c0a7493980460b345a8433593a6258419a8a32926b0bdc29880c69267184c6c3492d800e25220a0c47d02811a3634689e09253001c4894927830e37ca492c5870b1e3aca491c5091232234248fc00713a924666b884bf0e15242e650819c8b3316641c449078a220a0c1e94901980e40b247ec8a7055e2f7444b44e189c2137426d894e91ef19542fc88e491e3019401344e193f213844a648ed9f7a0e447f048e98d421712472cab70e7d238641c84928fab2df43ea8faf0ad23eb23eac5630aca3ec22d1c5a31f411e0e39691428ce7083c936409b821a026a25ec72f0e4a1e0a04dc09b097a279a2dac065070619cc2a9826f0b69130e8e58dbb04de1b1c26147658ad21d9226cc94b09b10c663ea896c8123024418c42118116084496a48df8432457a467c8cf11bd235e2fb840c91ab022c96a835503b5233e003929713f512de4eb89c713b212dc4e74745804e1d1406048cb86ae0d647c348618a2a146428d8a78908b059c18f46cd92521b323f0c861108916d61508965023d169e2da85a68e5706dc7f581250e551d166618110846f08dc3a245db8eaa1f8214bc5db052d130604d84c08503126c14043ff8ae20ffa0bdc01d02f5157602d895081731574802408f81de023a059c0b30171110e03b8ac88697334422142778b2a09da103c6fb040d063e1a5818e8807109420148c995760cba3afc5710ebd14061a0850089b327e44f884d9129904e68fa87d10271106e87686bf22b22d420bac1750a9e106a243c4871312263c2688982813f07540ee809e918f230c0c6818b1b21231694481dd22fd121e24384df09a62a8a461ce3b1e0206246e248bf9fd23c5245dc08b0a9a4b52107c5d7041e4442374c08b05364b52276c75309da1ba214bc2972609224e45f8c49053920e63938838906320c46bd45f58d0224fa23dc2ff05fa1c9c47544698aaa11a42fa4175a44a05d444942c38346066c161436188fa11ec1b048418e4e210489d4463871a34f220fc46310be107a295cf570a563d8a448c3e7070921de86f889081af419c06b80db07090b5e43b82d70531224644890eb0a9634ba45bc445172522ce24a9164915b1bac37b85be90bf217c23648a583ae0f92450c189031a396a14cc8bf0531121e2438aa6882704ac2094295843a0a5450a422f877231ca06cc0d9045d22560ce85849127106c91285551155224686f90eb10ee3e3c14c432986520bda445c8bf0539211e300884681ab03546a446e58e521b922a8c7270aa1069641c848e833b06940ce81d2813f027c4e4488988523f22440cab70e1d21f635f888a90f3061c709486789320e12430cfd310c117f62fe8c8a90c33e642128fae908b3f8c7d384291f9d20c652d8d65084a35ba2fec5fd085e20c22fec5fd1f490ca690c88b50651077e0ef8e5890470ee441148418e5e1cdc20648398e5e1cdc39d840c906310947ca48179a3a42ec73f84291cd10abe1578a691f220e447d741a98352350c6fa4815937a3ab44e9480993b629ac19d89688fef0384863470d956e1c323d2c0970f491f9600c92948fc319ec9504021804223f23e8d0331b9d17562ea889111251ce623d87388f9f4ae47a486df1e811f0600391f48f6b0e3c78b47af87763c8a3d6c8791c7a20e47264139918e237c46d813911ad07fe5cc81ff16891d6e4ab88fd061625b233bc5891129175678888a11a8d116e17f82fd0d0207742ea845a8b6b077422d410785da041c238448789b22a7220bc5a9082d11ce6a882351d4510e62b991da87b7011468d4181803e060211dc23b077b0fb48f4422b84fa08aa181c48711590ae68758302848716541f2423b800e1ea412186ab166218cc32d86550c9208ec4cc890b133626544cf81f109b60f6c41b881b102a47a415c83071fa2234c1b9843902aa054484a81171b0235e42398941132e0ef45e8443988720fc4812914d07d20c0a15cc0131e7219dc824423b84861ea4355800704763f443ad83070572453446942438f52001c94382430b691ea68f485750b82165c318436186c2074a3aec4cf0abd0c0e1fd838319521674181423b84761d72122c2df1de908ee11d82451a5108ee11d82391b05))) (q (q (ReplayFast.packedGroup 6 0x309c1f4805d0f823bfa09fc5d70f9202cc2bc926d04ce1bcc37f8061068232fc5a8837b003a09f41e0813f1642234a0a7c3c901e502ce1f68b2f066a02cc06780110bae0f04045829f079219742fc83e9143e053c875800707a24a1c2ea4335965e02cc160c079049212ca0a7c3550bae087414a90eb0036129c252840711c102ce5979111068202cc19a85f90bae09b48c680110582444404c80230f92083c37283ed094a16cc167855f049212947738337029e162a19ad1110582004436083348167444436082c1002202cc19ac3410e7d06fe46388c31ba2061c72340b3a2220d0410782df00220b0405991790f920cd41a483c1070207340df84a5094e11ac3e084790ba906fe25284a7037e2c8433f859508821f0449688c70c190d260fc838085830b0419ac5d704da026497291108583175c3e4826d058225d40fc843685831f2436b86fd0bae1cdc34182e281672cbc0599087222102ce5978335068a033c59781f50022175c84186e5058202cc14f43358a1e2cba008cb2f0aee175c008864d0abd00462bb85550dee1bac13e82f300220b8433942f3819e1a92171c5f9156e1032148c72f0e4e17dc4104273891e12342ce838683772cc45838ffa8207252427089ed09be27a207fce8b01fe39b419a8d2502060b8c712410381fe39b419a8d2507263a542ba820b02062e1c1c78e770b2a17042de81578b2a022c0f0827f04e606ec8af908a820738cc1798e2501fe39b419a8d25005e055c74b800705120e3c73b88770206368c042909d01c20a42081c1571d2e0cd469280ff1cda0e4c74a85751c4a0e3c73b8595255e243c7268007170e022c4dd823905e20f1c08189c51d221b8472f42f3866a349407f8e6d05c70e4c74a82778aea230211ccab703c108a61ee925c82af0cd46928e4d047e0b8c04583c91b46055c19a8007170e092c1148e330bae2cbc274859300c21bc472f892512ce3a42114ce251a4a368c0708e4d047e03fc736802f000e480c14487730f720ada0abc0ff1cda0cd42838d24827f17e42fb884100c103fe07f82391c9903fe1e08e97076a39e42e5835b06920f0c6d180871dce349401583bf1d222e245c2813f1cee013c7e880ff1c9a092c2a08e25000e0384863908907ae1dc43b987a3201e1d643b68119221a214c03982f105e612bc0ab8228827f0d247738d250786368c01583b51cf20f0474b85730b2a16f400380e1218e0f5413b8e8a81ff0f0474b83b51cf2172c1ad83490786368c0438ee71a4a00ac1df8e9117122e140278e4d1fa2092c71281fd0b1e001c070860b2112185430887710f46403c3ac87a102324434429813f0ce20bc425684af01fd08e61a48ee71a4a15cc11882390c4238921a4c349066a34921a4c3491d2a156c1e08e968ab7184c2b180e10056001c1da860b1cf1141e1c98e9486930f0c6d1433580f2001c4ee8ee71c9a3a543098e97078239b41c68e7700b625b41624299876e31ca08dc89319ba08741f540c18236256202ec2ef21520cd4348855b0b5900fe02e803f0181090e91d82430b79049625a915480bb0b7c172805d0b06092c96a812503420664106803f182e265c1fa829880bb00fc09280b7004e08340cc81a100ba0d244cd82510a0d0d260cc81250342083405b8348917f267445f8f42933b267479784291e1d26767f484251e15266e0d0820d0332049416f82e5007e265c05b8026932f01740dd8acd19b91f863f089a490cb21942ea499588ae47ea4c7c6a723e90c4e1aa92d4841b0f1c4c78b9901420f0c55e82eb044e1cd41a8872d06aa0b94387820d1846300c5e08be70dbe0a241898a08841b2e641138353000e26541788bcb05122f841068bc2932b2fac6768bbe931f2e645eb82e519da30fa3e7c7cf1e0e3c0436d8f04931700cc6274089831610c401a8088915b15dc45643318ade3bbc19885bc92172e5c938865d12150a5e04b829686631a8c34d833093133e6c7d8842d1cd5261674281551b01260e2eb87a504dd0ebe1be83ae924f249c735498182fa10720f5c1eb122525e61a689c692eb0c943d2495f8c3a257a0dcc1b916d5047e011801704c2047a4b9c57b08aa010a4b6c00700ea3b9c1f4838705721674777871f23e920c62ca87838ae2484a3aec0391471093612680788687022c162834325a91c5e00389e081830304045907125a91c3612482d725a9141e31882a28703175c8bc92fe85c7001c4c941b38ae21a8422881b323e106e63a885b90b761c320d9c6f90dda148c3ae40dd85c6486c28383450e2613ec06e921b0a6e141c1a281b305c644a425581b70ea602fc661871103ae1e0c3898c99037212641b08381092513ee3308d4e8703198432f84a307022ada260c70b02e21af435d8bd885c70d1406e8507054b0f240db41d9800e25b206ec0dd07720762150c3e7248d076606e83bb01ba486c29b87530a0e0d140da871107ce13020d5cd7f06d505c61fc870a81bb13ec90d85370a0e0fb417180dd068a1c5c0da883103b205c417583db0dca0a8496a40dd87da0f9c28381ab079202dc3c18713225245244b9803f1392124c15281970702305c06e49738a0e06ac1e4921b1abe1c4a14bd0e3052e076a418c71324aa0f4a150c7530bee17e45a882a1043a27bc418496fa37e0fba4b6d1f50ba925ae1518a0118e517f6210908f0bf9) (ReplayFast.packedGroup 6 0x1a7434b85b90e7a194412c4147a29a051c478408d842a393c1138e5b1dce3454003808d1cba0f0c1df8d93076a47ec72c80e10056394c2e58297211203fc3b88449201e214c72a4237889203fa113c2151c9e089c1e18d92844f089c68a808d1cba158c00382151c9e00ac1da83491ca5089e0468e5d0c26158c00382151c9e15fc1da83c3077e394c6c985cb0ec6021c428900f074e30e49268e56843f40343d18236842b085468a821f1cb60e34728803b00b6055c03d421f842a3b9c68a421582ae0e3c1c98e511cae396c2ca857504ee16f496a915f01ae12641f7420d885e03fa0f1c02b0691055e0458007011a39740f18e4f0ad6037c0ab8d151dce03b403c82491cb6364c11883171c42184c019827b0c1638a46fc8e5282af004c045800703c6393c1c98e5b0aea0e3c13b8e511cae388418b86310b2a16f40ab8aed1c51078e003820d07860fb41df89f51cb206dc0f189491cae137422a89ea841b001c06f808d1cba184c72d8ee7078634546c9802b076a394c8fd82971c7603fc49484550795078e07f808d1cba396438989fc811b0f141e08e4f011a022c10683ed07ce4b540f1829b214a3452106c08d1c9e00448f483e703c61c3468a408d811a396400383c907720fbc6c981b71ca60f540438949041a0e8c26988db13ea038468a82b5000e1c344cc420d9ca6021c00388050ef6215468a870d12d502360098e4f1cb2001c2f280df002238a41e483b907d2364c0db8e530066480c3b8877b201a403c3f5882721b2012c144828d095230e407f8e210c4e43ac0468e51062a240c1c692e91d6d078e1c9838f1cb6394472b8595240e126459041d180260852051c34f108d004e1aa92d501460744773873b0e5a0b5410f820d0092001c39a835307da01d48fd91f512763064009845508ae47fc73d894b07821c2a0e8c0a303c607441aa8a9525a9087e1aa82a3014615fc82f837a841b0efc051c20d103a0d441a98355043e0c4c1c6826b04d20fa42ac802301020b6460680a317e5087e003820d0b4a089c1aa838106aa001c1138353014647d435389bd05c20a245df420d86ee207439a83510e5a0d4c39d8355079a001c1068c4517b609c46518b99167600cc888826b04d2338c2ac80230ad60f5c46a82d901be24a410f83ed17fa182c09d80691276028c95e437b80f2087a106c00706aa0fac5e1831306f6083454583c716a625240c58bd687d70d545cc837b25a90f5e1428353138d0f361138289000e0d544de437786ee0f341bd8312879b0ddc17280a117322af477383cd16b6028c5ab43cd92520f340aa80a315810f361aa8007044e0e065768bc08147001c113835305e2271a01cc03908a6028a1bdcee7043d0dde0038353183a0b9c4c740a3814604ca1b4c3691cba36840c68e8e86e306246c4425d8b9209721b4c3690316061c70a43699bce06247be435b9ad235541e3818719fd0d2630980e10c150cde19b818b0312379219bc8791ef50c0e0c38302866b1e1442c432588ce3daa181ce150dba385a180cf731eee3de47b282e38ad20c02167c0310c150b2e6cf8e8d000e22844a442c19ce20e4474642978b9642243bd885b0ff60efc72c429592320f4a004c00900f10a060f1829684db15ac3b1426786a20da20b4c55502d1053e0e6814e844b0834316420f841a0fd208dc7530235017626d805c81f7125407d417782ee180a0ecc35b119505ee0d0820d1031005e00b817a83831ce416941a583ea07020b4c54f0815053e0ee83028043008448941418572434208dc6bf113102e66579270816719f438c405d83e24462014c05d0116140c05c83b9083600b429b83e70782125401487530bf2004408d90eb01661f8205cc7c90bae17e441c87530dd6022c0ed405d81161d4c2fc802d0f92175c02e826d22221b0428e853712e901762fc802d0f92050429b814f052601743608ab716a208944ba405d8782140c3a985f9005a1f242eb870f03b6147402e8169050202e20a7c14101ae00a428187530bf20dec1a08b9e828313ec016411b8ea617e43e485d7081a0b8c19b86c108fe14dc4c140b38f92175c2cd85a90abe09f436089831fde050202ec5d7005217e41e840298a061d4c01687c90bae0f9c29b80b314ca046c1e68b511306034c01487310a9900a61f387530bf200442df84cf0caa1a6c24c802907d60b2c192402d805a073c597875307ce01740598a650f9245842fc85bf099e102208dc5f90d820d042df84cf11ed02ce3e485d7222238dc36084cf09d1017601681cb165e07341e285f90ea60f041f383b9083602cc2eb823b0f92080c09f826b029e017417582e50e1e1aec08d414f8b36094209fc6c1068233c438740b3804624e44828b5080bb08ec2fa875300ba1ccc0d288d30a420e1436090cb003a16d202ec66125d500b61b88b2e80230fb402e857924da004401681e90dfe1bcc2eb81690f92235c28e83250b15004602e83c50af249b400885d7079202cc09f82c104d504fe03c855101e2420c77386ab0612241431482df0f8206fc496405d8af202cc11d813f24da175c3cc8011029e072c0e685f500ba09b48888df9041e008c16786c112f60f041e2855f0e7e07641bb841f0bfa247a0ecc23b04a247dc0ec405d8bae02cc11d8799029e07342fa81f5039604fc93687c90bca12cc14a821d07d6)) (q (ReplayFast.packedGroup 6 0x40ac66d400588f20f741c28861013614dc002404b8006003c2b684290a9a0ff46538811076e1f9c0258cda8713000c1c68ce5071e3b9c5794311876e31920e8c3b70056315c28d82c482eb0ee48a38c5680070f04001800f077215742c583c9163a0c445b283c518ca451c40087fd102220b43f7817518b610941fe41758af205d46298c65071211a42208105083a05d4629855f19a2174487981d10eba12f66358391159d11a628d85190b020dfc0278053159e2e6c03c822121890e2628b85150ab2153c1c48acf0eba060c27384198d9e17ea1c4c54f0ab215541c88c6b097a096a0bac1050882468423c85650aaa15642a7838308320f8423483f50a6a1272001c58b0aba0ee4007856d000615342108429085e0f140578cb3047a32148d084790aaa0e240ba8584847b0e341c78cd900173b9c57440038b16157418883c9001e2bfc001842f078a2cda001c51500062cdc2988453149d000e28d85170a32145400187e30fce1fb4807880d105a0e8c1d083fd09c6002c2a18b2d0d9e0dfc2b28b22800715b428d851706d6000c17283a3162e200436f882d0479162e2ae83c10792003c1e28c5f0ada46642a68b328adf06341728c288abb0c441e083b90792003c5948c5716da15741e28c9e8abb157436f82e51861159635691a086230f041dc83c9001e145c28a83110aca315c21a85988acb003c1e483b907820c442b785650b1616ac2b785650622162c2cd43218a2e145489e43118a36145c28a8b1d165210d41e29029166e1f8c3f387c3201e20b41d483a30742139458580830b92062c1378b1706220c8492c8b0c8adf16b42d48b1d16522cf42b783c520522cdc3f187e7201e20b41d4823d16161b3c93645a98b5a145c28a85a918ae16661e29029193e16643f345ad886a16ae21983c518c916a62cd856d0a99166e28b8515078a451c8c38c648b3306248c2458b886a15322aec5170a2a012c2178da88ab7021c8a3902110a915368a3903523ad15062108429015e32cc66081050a6a070213cc4990eaa3aba11ec5170a2a138a057c42f086a2dea007c00f19de0f0463a8007001e33bc1e283c90772337c5a48cab010e00cc8a388050ef602bc07e8189189a0b9407f400f8a3608f47738af9001e31d41e183b5169232ac01582c4801f003c11e8ee715f215d428d856b005e334c00382791956172c8ab900f0fc6214441e82c516920f1c66f894f041a0b9462642c5800e1fda13cc5950b7a146c28a83dd070612644f1423d99d208f41e18c75000e184c2a0826d84da455a11ecce90bca146c5a4823d15f20e4c6698c75076a069c8fd8cab197610844a183a5201203fa11ecce90ac6003c28d803b00b601e41248bbb000e184c13c8be3047a31d42a28cab07ba02742f08a4d0506106c1624545874a09b6801826c847b146c1da8edd1955003e28b85190a2a32442a28ce9071a31d466983b523f60f0c11e8457087a32ac2108b49001e337a2a2cc910a8a2d241e18c75071e3b9c57c45459922145c28c85151dce2be41c78c7519a647ec1df83b508ae10f42108cdf1956003e07f8cbb0312003c41484e48a830eec655453f8bbe0e9a1bdcf090e3d08ae05e837b046201e40fa865d24e213748fe80cf1e8a0b6c393872f04560bf21bdc231000e0c1a0cfcee719ea067a0b9c53f07060dec0b9906c8a7f00141c2452397b241e2290cef70bbe0f320d2c1a523f9147e4998d888a3b15141fa45078a0e19848fd451381160a7496a45078a061d4c1e0857f07da3f4438586bb0d7a1c4c1a0895b167e4b54138c21d04e10e2e07080b086e3348c1b88d0c86c7277c48989dd06c6271a009c013071513ee0098974875f004c1d7433180260cc211cc013047113a600988ac89bb004c48542c380260b0a26dc0130f4906ce00981b2899f004c46b44bd80262572259c01309d112be0098598895b004c29f4275802609d21b0c01306c1104e0098412833b004c0ce41c18026070220bc013082d041e0098106829f004c0a7422b802608aa169c01305a5060600981808953004c31e432780260c9a0d2c0130349123600984bc886f004c2ec40618026018220fc0130b8d106e009858a881b004c20642a780260a9a0d6c0130359102e00986f4840f004c103408f8026023a03ec01300f9067e009819e8813004c3ca4407802625f2200c0130e910fd60098a1487d7004c2ae4005802600121ebc0130cad0f3600987408797004c39943a780261b621c0c0130b510df6009852286f7004c29043778026147a1aac0130a250d4e00984ce86a3004c200431380260df2185c01310d9079e00981e683cb004c0f241e180260782080c0130201076e00981da83a7004c0e942d98026239a151c2a30552046a15ac6a1087e1d7a151c0130a6a1afc08d84cf0ae207820d0d175080a37b20ccc013033212240d0800483db05cc678419389be07b4446905b03250836218820c85371154887429783ba21fa138d0db0d49038e0718270851b092416b42718d1a252212ccc4921d1058611f82331a21056e00987550bb612640b040a3911a20dc4388601107620cc26f85150e960c2c3e9866f02764b8496291d31ffe028c0ad85890b561acc3e5412d802611e445c406d802604b414f806c844f08c403c822704b234ac1198d2684b309046934227847e349a10ac0130ade) (q (ReplayFast.packedGroup 6 0x12c02b8aff00062d0c01b800f086644ac1da8b2880af012c01c8057165a000c5a18037001e0efc5ac8b3680af00dc22591fb006d012e1e180378072003c02581ab006e015c58e8c65086600fc5b240a5a2ae315a02bc0370356012c01c800f085e02bc01f8b36806f012c02b8037005e03540d5803f0096015c01b802f01aa06ac001800f0a2e1454052817b071e403c40683fd077606448148ca719b61f9c1d4882d17be13940c18ce682f7015c01b802f001e15b44b240a58006003c5bd80a51701015e02580390006003c58e8c6f02f6319201bc04b0072000c0078037163a31bc632805702f744ac1dd8c5680af00dc567804b18ca00e458e81ab001e10cc2128c5f16ca015c62d40378356012c007823d006e10bc21480af23322ba46598057a2d61d7402b805502f500de11e81ab009600dc0ce803f16f50676001804b19b600d4027819c806f08f4001800f062200d40528af30006003c01a80a503560e8c672824d176a00dc1d68c8d05861fb42ab43ad835644721d1c037001e00d40528003071a44746464311847a06ac001800f07460c4401f8b77170245a45ac882916e2403c1c6915716d200145b643a3835608f4773803f15650c4601f8b7e847b003c0d5804b0072000c5a18b37155e10bc5ac916901aa20a401a87ed214a2c1416185ce8357146c28a800707da46ba0cec3bb193d02962b680a48323003c2b6836b0fce20b402791691966327c642800519810356007856d0072000c5a18b37014b06ac8b4409b805e00d4559404fa4b6455a025c0390006003c1e383b716862c7459485cb22ae403c3f1885120522bfc1728b17000e212a01cc00f009615a401c804f006642e41b5854d0fce20b48b4809b192a0edc659409b8072013c007804b0ad2153428b85190a2a029406a83b716da111c64d853115122a1427c809a831f3b9c56d40d5806615a41b587e7105a45a42a680d4814b003c0258039009e00cc2b4836b0fce20b48b4854d014a035664f80d519810296007804b0072013c0528569022615341b3851b0a2e0edc0c781910a620f9c35a8a728323145c28a8a890876326a0c7c51509d613c427c819112ee0fa420e89e8814b00cc2b4836b0fce20b48b480a501aa0edc66040d5800a0edc11e8c84814b00cc2b4836b0fce20b48b4854d0a2e145464f8c9b087614c454484f71525013e02780a501aa0ed40d38c9a81ab029402780390096003c06a8c9507fa203c4159169077e327a06ac3b5014b013c007804b18ae02940278c570072012c001800f0a36146406a8c650db645a4414882d0fda215c5568bc7031e0a8408d83ab14f6101453b418f831e0eac0c8c51b0a2a21842028a74831f02742f085170a2a491c86e83e918a623e41618b9b126e42940378ace81ab013c06a40a598b62d64188404f8072003c025851b074a20044169169009e31941cd80a10006145c28a80a511a2142c27884fd153e25fc53e83e9083a27c2052c51b0a2e029427583e714e5029628b8515151213dc5478a930bd627a2027c51b074a2004416916910220ff402783bf034e32ca027c3bf0a360e94400882d22d2330201cc00f0842013c01c80a5233247ec63240a58072012c052800e81ab0edc62b40a5814a0efc62f40a58ad2146c21a8b7701aa0edc64d87bb0dba029206ac285014b0b9461d4039801e012c2b48639031e064401c851b076e029462b4039831e0644298800f009615a428d8033217210d41d183ad00720edc06a8b6d014b001c3dd40398a62067463e8b710072143c28d85170a2a0edc1f484f7192a23e44bf80a50f7500e6298819d0a2e145454f838f09f20fa401c8ade875b146c1db8479192a2dc43dd828505ca30d21d1c5170a32145454d84f7152d0b0e28d851910f503560c88421205611f406a80451471067628d85170a2a470c54140d5820a14c40ce82c302560352161c51b0a2e145427c8a7c8323063c31c804f001e012c0508c65015e00cc85c8cb303222ba43ae8003220631940078515000e022c4fc854107a50646019851b071e321400282c5193d063e31c804f0842003c02580a100061b7431b818f18ca02bc6208033217232cc0828c6507a60014642819107da0b0c1c78ae885871d7481782c318d906460028c850a2e14540c883ab07be2a741e5838d0d4633620c8c005190a146c28b851510c22a0453e8411071e0e341d68ae919b22f6403c418f8a3614542988a470a62003c025804f0a2e14541f4818f09f2001c4f8418f8a621b7428a818f0746045c0c8841d00de236a20ec5eb014a23ea1d1c9490bd6261a0c8c1c3037a071c0ac878b20b20644496418f8a2a001c48a409b8eba11e456d838f18f5013e210800f085e1094219809b009e47ec62d409b885e10848fd8c5e809f012c00784cd0142013c8fd800318a600141e9404f8db61334050851b0a2e14548fd8b650ade139c414882d0fda403c42b8aad178e013c1d28c56809f013c567875d013a0b9416f80791fd625041248205031e0a7a027c04f0a3614641c8837f18d6163c13b8b9a8097000c0258c6f0c72026a1c4c0870a36145c89683208137000c0258c6f076a329c2bf80870006012c637800f0a36145c1d18801102220b41fe8cb723362e0419083bf19b5012e0018ccd001e15b40018389191a012c65b8479000a329c2a68421085e) (ReplayFast.packedGroup 6 0x3400287f10ffe33348ab8c9a800b1694006838f05860012007cbd50ae22c8401b855e801b00340078ee702e9003e02b838f001a04b4007812105861fc43ff9157031d04867738ab880af000c00686a10ae203ec05287fd0fde0b0c7e18b9a801b000400683c901f604ca006c00102f603b409680fb001a315c02b8120801b00040bd80ed025a0e3465291570ffa1fbc161800c82f705ec1c6838f15dd05ee07d84bc82eb03ec0ba800b18dd05d61c7800b15e504ce0ba8c6e814b00041e483bb014a31ba096c3bb0001003e007800282430b0c5cd8c6b0722429456740fd878e000207dc3c3000102c61e18b64810b0f1c660400f8ae21a847e1400da14a2ec2005c3c9000100165728ba7049a331a000c085076e05ec000800b0a360f9c002800d01f62902006c17b07ce146c28c8a42800b05ec1f3851b0a2e2912000c00b010a003c00085170a2a03f400680b103121394414882d101a1f9c0d59077077202146468005196d02c601c800100062da40968ab3072620c45bf400d801e00040428039000602c40068b7f07722e0483b81910fc5003600780010066146c28b85190a2a06242728829105e20b43f687870fce475c29d837f001a048207ec00b010a000400780fd025a32141c68cd9033a1fb41dc87e320ee336a096c17b0a6a021400183dd00b648dc910904710ce10241be849523461afc33240fd95d2000407e839319b103f60018ae90afa000435085bd0b2a0e3c642400b800203f4218842b198232cc0968c850266000407e8431198210ac659812d190a0e3c005419d80060e3c1618ae9174a2eaa07ec0390002000c5bd8b7708462dc40968b6901622dfc07e882903231fb41c782c315662e945a7412d800a021207ec003007200045bd8b7708420d9c28b8515129a1b3c273819105ce2d7a042c19d0072003c00080030a2e14540428c9f16da326c0c4843101fa139441687e707e641dc6528ca70d4213a415a4085833a00e400780010066000c8a38801105a0684096804f010a06f435084e9066106f6000800f0a9a159c01c8cd906422dfa096c17b0a6e067401c8001000610840de8b7b08462dc40e18b7f07262acc1c6812d16d1070e0ce800106ce070c00141bd884206740008367000610c42158cb3037a33640e1c94d0d4213a41e941bd82f614dc0ce800100060e4c574838d190a04b623c922107c604b20d0c0390002003c6608b7708620c820cec17b09d606740bd851b0a2e0f9c8e0419d833a05ec28d851707ce14144b8419d82f6000c31987210a36145c0e1871b033a0ccc38383e714fe19e4497419d82f614c401c8b77001e061c61d417b800e05ea0c8c039001e061c0c68b7a82f714544ed4175871a3392099c0b119b103ee07d8727034102c61c68001801e00041da80b0810b02145c040fd8a2e145464f8b6d228a3252058c003227202c44358b768163000c1df863900920a6c64d83891981021666d8389194d00060008c6b033a003c0588085105a31941dc8c6f032208f461440b181622e6c007819d000231ac042882d000615c46328c57228e03f43fe8acf07a61fbc0de82c318a616543628b2103ca18942e98cd10d9902c60008c6b000615c446040858eee1fcc400914718ae02145e380b10b2e000c62f824b15d502c62f0809d000e000c2b88c6517360b0c6298213175a16541ee8015003e2b3c85383b301c223bc05883ff02662d92042c801228e315c3d88085173601440bd4085810a1ddc003824d10aa2b3a000c19d001e00041428c6f038e20040ba41c7905a108463280030a2e1454272818d038d068639281a0850b0004210819d18ca003c00185170a2a0a14416819109ca30a40c482e916c90a1642b819d18ca000c00386130be21b840e34001833a3194007800118de08f461486e1050a064441688570c2617c211ec2e7000500060078001159e0ee407e8c5683a3123440583cd176506f600185170a2a1b3c38284e7031a30a207ec0070ab5000662f819d18ca003c0de8c530b0e146c28c83b902ea315c40287fd0ef61fbc1bf80010006001c07e81c785ce30a20dec06906e60e543fc879300b606f462d84791122127a0dec0690a3606f40e3851502ea200440881ab16ca05648b583e907da24c20d5c427226d06760ce800f0a36074456783b718ae0e942e5900f10a23b9c3028c6a833b0f1463741918a2e14540c686e109cd05ee1dc8c6e80730bac001400f8006003c1758afe801f000c28d8517001e108401c8b1d006a05ec5a183b916522ccc21f8b2d226e203c40887ff0fce0e8429e836a82f700e458e8035001e1084001883d0fc6203489b8b2d087e2cca01cc00f0842000c2248b2d226e203c3ff83b51652455c1e08b42801f000c0078b37166600e459e894d0d421b3c2748b43015e2c7406ac507094d02be28b8515086200d42b58db0807300e459180af071a2c72057c00323b20e4455740578fe21ffc8ab403980722abc1c991fb163900e6599800f166e000c28c851523b22c7421883f30fc6203489b8b2d08f248841f38a84801f003c1df8b1c801f003c001842b165a2ccc01c8b3d0ae2253435086ed0df2012e1a985bc807314c40018393071a2abc59186c508f212e41e6849c806f174c0f2400f877e2c7401a83b716520f140278b42800700e401b804b00060efc59b40038072))))) (q (q (q (ReplayFast.packedGroup 6 0x3d1c79580310312172c00390730ef6216c3024073877e3d0c00683c31bae03f41df83c1078647ec1da8f2b1e86375c7a485cb0ee2403c4298f35087a3cf2026c0f90941003600f800d077e38f2006c01f001a0f14725400d803e00341e38d90801b17940068073009a03d4689404d801a0132039c00d1c920e4c0ca8d12801b3b9c689803306ce007c266838f1c7e39149568595076e1e0c720800d20ee1f8c3f5900f0ef60e941ea83ef01be001c844404d8726392200fc1911b22391c003801f009a392c1da8e41010e172c09e8ee723f6344c42a87710ef6403c42d88530ff608dc721404d8782007e71e80c101fe344c1c98e4904ee06446c88007018203fc6898e3d0772390404388550ee61db43b887a3201a03843ba803306ae387c0b081fd009a007c3b080731c4e04dc008815e818338f40c883d3033a39240c58d130aea38f41c78e3f1c8a16541ee80c1011607820c5c18b033b06446c885a50726344c07a819594020e3471f4191879239141e18e3d1c8e392c00383bb1c8206440ca85cb1c7a15ac808894f0db638e20cac8590fd23b9c6898643107a0e3c10688311c7d064672483931a2603b41c688751c7d057e597815f005212c446d415f800e237207fc3c11c7a057c07f818b9dce392207fc0070af20f246c883b91c82021c01983c506ae159c1b5898b0fc61f9c0df884905ce01c407f824905b6387c71a81fd0b12187c3d086410b9210620afc007078a0f243d682e7036e06fc4a440f5827a38f40198e4b1c92092401d80070c260e347228e3f00b61b140af83b707ba08a472383850aa623cc237847f0506390c20d8423205e41dc48480270fc6151c07a8aa882bf04f471e8e491c9600cc3098e45000e02842b18e4107a61514305853107aa48c209ece491c960ed41df8e411c8e172c8fd860510a2403c4298e43087a391200fc007245a0a24955400d8b2a108451a87ad08f214c4006801e80e3001c4ee91e9000e3bac00389931252200c04581f10e9e4b6c41b878d032206544e38223027a47a4401891f0a4a24a44b086310efe0a4c03c8007093e01c40d2815f129104f60038993031624a44b08497027a275a0cac007132632b44944191800e264c0c591e90efe094c03c822b048208fc18389490f521c0438b888709be273c6c38b75078e19720c5c007031627720c7c00713b9062e0038993000e24a494383bd127605ec0f885b125b620dc3d5892923d218c41058071048d05fe97089c682f7001c4ef416182c2344c11a8e1e82eb11cc119823f1a59007e8f08479003e0b4c351849c829307bc48941399dce08ea099c5f90bee1472097c01121d104b62b486db0b6e213c4268849207618ec2f640fd800e0e2a07dc29907dd02fe29f8bd8816f02f413a40b188fa127a057c40b0109029e245862725cd029602a83e481370b9c195409586ae0d647c540938ece1dc483940898b66128a02cc6a105522d8c12d81b2806f14dc0fd400d87c20e0a002c005001a0bac3ce8036800b003400287030e0a0bac1524001800231a202bc00123a5013e0009152808700043b540398002210a005c6fb0dde076a002c00d0cc2143c1a29129009e00140a4800b0a1e0d148948629007245448f2800d0cbe326449f86bd0bc6025405f8718800b003432a800723ea015c06e8043009e143c1a2800505d6010432280b70126430402c80f514c63bfc7228f0d1e763cdc4d5808880b311c402c88f10ba9024e8b692d480af003436081ec8087013c006865f0085013e28780a7001900e61a28194801b143c8818345054a440c1a286e50aa2015c04d91110126001400680dd07923fac2fb85f907720f9401c85dd07720f247f68045025e1cac49f84a700b6013a04dc2df0f7d024e00280dd07dd02163a884c0803715e400d40578a1e003400280dd068a440c2a886e522a2081414683c905ae243410e88e5094e013e0038138807317dc2ca84b2801b00e409780790476003406e8c1b06f6129a006c00d068a160c4924039801a00de1a28924801b0d1486b8946801702dc2444005817a0d140fa850f1fd606d444a91fc80070a347324001800600342b880050b2a000490980368003000400580850016000407d8003001615ac00080070776326c8ab85cb201e21444a782e71875002e00680051062000a002c003000a00041e18c53001632341738039185a2da40498056801b000c173800d006e04b461480b101fa31940c5804f014a2014003800b0fba0cf48e7404f806e04b40588c0902aa24a2006c00d0726013c00040938dc202ba006c001001a013e01c83bb16fe329401a800b078e339466c8431009d0036000800d0776326c0bd80fa801b0004002809302662b5455c88b100722b7c12f809b156610ac00641338126002c4c68001176a0eec0bd8ba0812700041e4820b000615f400082e7008204cc049905f05c209440c7817b02ea36ec6fc85e102fe457c1d9418f800a00045d78c8c82f7001c309826c82eb00140008baf18f504ce000800702662f7c1dd861304da2f32099c0070002145c144813307761a2c6534133800e159c10f86130bdd04b60018973000102c60008039016104862268bce80af0f1c642400d87922b6c0278af2800b015c002800d071a331a07dc3c91999015e006803781f6317a002c00d01f6317c00083bb0016) (ReplayFast.packedGroup 6 0x1c467a9071062e086c874801901d601040138313041e044423240eb841e0f5c1e180eb0b190296038808b062e0e74860807101160c5c10e801921d2041c132864703ea09840718347013a03bc0e5812f01be001c35581110afe0d2c22b844f09b202940ab410781de006407281f5039a072c038808b062e086c1ce90c1020e2c1c088c01901ca1084038868900fe0d34045812f01be0a1c1188007092e035c44b89dd13b60adc4f089d70c22185446687bd0bd219d432d8833109200e415786b10c7d041e038800712920124583813108e2051c227843d076a04440bc82db09b234240df8155058103ae35180930d3607fa00cc07f027601c40458317043a086c87480cf073a001c0758113003207d409584130912083c661867b034a09940cf815b00d23bdc7f387430c0e276a00cc08b00e243a418b821b01d608940458071073a033c8748317043603ac25a80f303f2072c10e812f020e006408290c105d60b9446491fb07f236ec8d483d8820f12d4238807081e7040410789a901e503ae1f6891f00e2022c067800701ca487c4a48103022e47ec067921f21d20c5c1f490eb0f2211d43b783a7017e1b0c28840e58116263418b407f811601c41ce807b800e271a02ac655037101463a589dc807b47ec028845700f600f41f7807f199e00c402a849b04221f0201ed1fb00a2477422b803d01ca0e7c0758079016a041a01ec3ed23f6014421e844f007a01e41da8075090247ec028844f08ae06dc06f808d07824774389843d049e029418a812d0c263db46f284671ed104b67b783251bcd02960038f7d1ef6378c09c8f6680a347ec1278b0700f6093c8fd80a508c20dbc22e83c1131a01e411882df1dda01447ba8f771d4a04b41788613057228c2096cf751eee3dcc7bc830d0c2604b209cc5630c260b3a052c3bf0786001c195407b827200f41da83e9014a01ea09cc3d5078247ec39b872907c20f7c4958139078618241df83e70c3605a427a8ee7131a0b540b088f502be3df46f18f5d1ece3a9c2b185870b960e940fe911e82c3186c49583c123f63e046f28f691ebe3aa42e583a503fa163c3b4879b0ad2193c7c1415f862a16bc243413986da47ea06accaf2399029602d80a481531a843c180d50555026e357802f1a9628ac028c09b005e352c02883c11e1a1abc01d82091dce3ce41c68f1700b614a204dc02f1a96014404580071dce3ce4076831700220fdc4e085af13861aac1e282eb013501460178d4b0116001c74e8ee71e72162411381fd1e761edc2b180511e1a02a46e780330272037c18b827b0c16254a09cc02f1a963b9c74e81fd1e72162479d80510d5e410402d803b0a520822054c02f1a96001c076803f077600347918035191210c41e38f3680a300bc6a586af076a00c41df8f232272466c79b8f3d08063cb2017c0a91e1a057c79c8051005e0eec79183c71e6e04e42ca87b4827304e479d80a91e1a001c0af8f390d5e16f434484a91e7a10bc171402f80a21ebc09c8f3b1d8a17340af8f3904ee0fdc0548f0d0ad600bc0038051104e1a2c3d9900d078e1fa44288f3706d613542f9413987920142054c3c300a3001c0af8f3900a23cec6e7802b00d21f4409c86af078a0ee479b8f230302021c4a480a9000a1dc49368e7d201a3b141fb825c80a3373c015815f1e7201a43e8816100a23c320b0cdcf02c20efc77f8f3705ca0b9c00687651e7901460af8f39027200ac028838f1d8a3c5c0c683d507ba0b14791418d81163c5c2ca86af0b7a12a490381971d5e09e414f8743127624a4466818b9066201c40a40518056057c79c92030ee2403413b80511d3905866e783bf00920ed479b91e71e4606342e590730ee21dec807885b10a6212c79684491e79057e0af8f3b0ac6001c1c981611e1a3c8c1e181e31b9d057e2f2815f209506060c4818d001a0b9477f41618726413a0afc3c11e7504e61258138827b066c0d181d2826f07c43a6852f106e206c85b878d0cda43d41c8901c81ff0f0c2b991fb1dce09dc24b80ff07d2022c18b865d121e001c41240ffa3f609dc94f915f25a903f6488891681f312240d840f583ea39ba070c33b13bd03062e28b630ae616f42cb825b0d1e007c02491fb25aa09c466e8129059a0bb200fc3c30ae63b9c32e85c50b7a2d8c12d85970b2a164c2fa82f307820efc8fd83ed07d209d418e8491003e1c4c3e080070f9e22ba00fc2e50f82007c79b8dcf031224b2049c27f074d01ce0c0822c80630f0401e800d018201cc1df829b23b247441e18421076a373c01880e1000e024a070cee7001a03847928f27000e062430983350be21b841738efc81c300340188ee723a2172c0708f3f000e181442c877920e60b9c0df40e18b9600c40c480e108ce181479840e190b21de40039072812737547948f331e8203e404940c18c66001c1da83c3078201cc07083bf0182069c79d40e1877e01cc1e183c1001a030407081a71e6d038607081a71e45038636d8569202221643bc80e1031200c483940e1834e373a060c00d018237347998f2f11fe3c8400387228183003407c842d01823d046ea87811e51024e0c48092818300340038ee70ad2030479f8dd11e4a184c018860b01be429433b8e9e818315a430e86db0a92372c8088813158901ce0398d53001a0efc7a183c11e920f0c77383b51bae)) (q (ReplayFast.packedGroup 6 0x491c0138313098d00866f886131be500260148009004200a403c80f1000a01dc074866100263b9c1f684a7000e277401cc957113500a617080f10052001403c807701d2198400980110aee0084076898d08b6001c05a4029804201e403a807701da0bac17383c5176639ec070402181d201e4003865b0cb2195403b80f11252022c48f8021078a0ee4008812307da03541e684e10026012a010c65500130b9c1f6800900f201d403b80ed01d203c40348021093e129c802869f005224a438b808b1276247c0f8805d01de20dc249878d026a05640898a3f12ad00a61f4807900ea03a4078838700b606b2010c3e907da002405c8ee7000e277449487171276247c04d85a300ba07c441980211eb600a40bf4021900e001c4ee8747003224a47738069137a274c40a834f0c020de41c689d71fb6050436a898d138e00e417a8eb2801301e403b80ed0cc6196c173800901ca008409088b701c10396173800901da196c228845901c30fb4773800713ba24b40bd87171276137c2d783371d19008617380090cb602e407283ed00f203b4773806901fa038c070880900420c243ec90ff083624b409a81870c0d03f67738f5a81cb01e432d807507da0fa4910902504e604d405dc069000e05ec49d892923ea462a05cc2e700f201dc2bd91dd1ff603b403a83bf01e244e4737865b007a1c24071898d06ba05a202dc3e9244216740ea805b23ba4744247405b8b3a0fb41f4922103aa01e407680b900b601dc0be80bb0aa60a0c2a58f4c817714442228451091d00a61f483ed0aa601e403b80ed01e2016c210910f1dde0bac1738a3f005205f4483402985d603c407483e9035a02ec0ea805b01d216845e9842100f201dc07880290aaa154c2a5910f01da1b14773806906e6001c1f683e924420394332817113ba24a449d8ad30e9e184c4a840e5800e167421080050fbe002c19585530a9604c437c840c8177108403c807700b603a407880290b3a123c4aa40298aaa00a40ab40a98ea2065202cc06d0d91012e4a481171d0900be5b186bd03c9003e47480e5028a0f9c3c18597005e01642b886a1247602ec054800f0a6a14dc02580fd023e472c36084bf0ebe0f4c22c8365204503f60a2878311d215c4350923b04b62d8c13840e58d4200bc0cb80fd01c9065e3c180bb10621a842cb857124762d8c0cb4145805e4b5207ec6a1094a05143a685a50d4200bc41884a7000e2e4446c89dd01fa0ab46b389ba828b001c01788db0f06165c2b886a124762d8c05d8831028a065e073829e828b16943508831094e0514252893d0fb22e446b38a2e828b16943508831094e1d2c15684a5123a2e446b38a0281cf077447084a48177189c350843f0ae218d44748831001e00bc3c18b632476081c2cb80bb116a1f1c670802304de1ba205dc2a307de0eac45290ee805f1a8401785c4816b47d4033c957001900be77386a10f0600bc05d80b507da039c033402f8d4201642b8923b16c6003c4188ee70cba49c443582eb05c20fb41e98145094a298c3ab802f11c1065612a86a90392033c85541918caa1b041a08b0315b1063e2dd8b30831b1d4432a805502ee2c0a0c2d27d1891060607183290f1d035605e807500ee225407480d501ea0d44221417f9eb6497436941798ae63eda0bbc6bd0d762f641fc41718af217ec5aa82a682df05bc2318d4082df0e3c1c98ef082d31d6c04d400f82d23bbc5908649001d05a610a84e882130c2c08441618d0e0534480830b191d02ce003801901662514412415f8a5e1d3418c415d903e1b0c363852282b73f74036c613031d00ee01d898d011605bc96a898d0076022c0b780791dce01a403a80e901e203b4036810187da24ea036c007137a001c4ee8fe50b5e24a40bd8e1d0c2e3ae41448ee500da0ccc080847109b604d43038113030e06bc4a4406d9d720a24772828f1252233441a885d106607c470e800719d63e1403681350c0e010c08981851292001473786e70e2d055e0e983131301053e093832e828f1c9c3e0872f0522439c3404139896a011405941318dda1442097c41b08fa40aa084c355091100a6084802881531154054412d8c56053a095d0ab0f2d042e459846c8203040408541118ea205c2083c5f9099d03be1b082d881d70b1c17e402f887e0702014c485056242ba001c003165e03aa001c07125aa0b5c10c821d0416000c2bc80eb05a200a4017899081d7022c00382eb008a03ac96a888b025204144ea83c523f622fa075c3b907b600fc045800705d6011496a85130dd2437c10d914f11162cd40eb80d3049608748fa8129020a05dc4a483f913aa132c1c389d9128a135c25b40e5800e233a067c7511e12076a03fc1db20f212a4354402f925224ec003817e80330fb4038808b062e0e748608019000a0bbc077807f00e2022c18b821d0436082c067839d025e001c07291f501d600bc2538107089e115454a90ab039a46b418e4107a35a1752072c0710032022c18b821d073a04bc003820508020392077c019000a01fc0458317041601c41ce812f000e01a477382ef01ca0104075c00723ea24a409d815d0f121f3417c89fb257a27da072c0a523ea129c04d40a58e3e401452b40418ca614240424019803224a4045807f062e082c00389dd10e6277a00cc92907da03940528cf507860294067808b01ca) (ReplayFast.packedGroup 6 0xefc1da83c3001249c426291fb016e040400680911e7e374479280131a99007e010886b01fe007a015d0ab02220c72010c09b009200ac0dd80210f8100ae01087c1001200ac02491e708420f0c1df803d0ae6022c93883b507820fb42dc802f1156196c0e480351252001c26c8984806b1a2417282df065a001c07183008057002411d4021804215cc1e1800904ee1974487402180422c1c8fd402187860024015857316c6008432e860e8057002411d83ed07d20ae41df83c3076a0f04004800724e21974128820b044208648fd857f115601ac05b830f05de17d4019893b137a136435e80c91066057a006c3c107d20024006802b008200d43e082b902c5012e12880708083002401a83c1001a00ac355913913e641e41df83c3076a0fb493884c906463f5c52b8902806b15fc01583bf07860f041f4800900e2188c938832304a243ac00389491bfa0dc44768189251500ae01580ff07820efc045857300e200ac01a802f8b72021401783f4806b00ac00483c3077e01c41da92710ae616e4455803d07820fb400384d91fad00ae00483c30cba001c01a800d076a0f041f680df0042005c0bc8593063a3eec6c28fc51c1e3ad40158087015a1dc43b987a30eda046457b82f1048a3a2201ed271016e10e419140358782002411880350f3e05d201ac00d07820024120823f1b190036006886b013500361df83c3076a0f0400480df1aa23ca46ea802b013626540438f41001a2b440c480ab0ee2403c40681a7009a3cca018c67b014d00a602889de804315cc7e140178ae616f2009c5630056001c1a440098042002403c807500ee03b4773806900621aac00389dd12520fb449d874f002624b4657841b026a00d2009c183000e277407480091dce00c403c83ed12761d3c49486ab00ee03c4034898d002e044c00982df0c0e125c1af89ca802f26340c1800701d200840048ee7006201e43be829d07da0fa41fc86ab00ee03b400b83b7078a00a42d3803b068e038c0468957092e209200bc183000e2774074802100123b9c018807907da24ec3a78929119a20dc3fa83e90d5601d403b80ed01e201a401e849724420104235836707820ed41cc803b0166005c0368368808308141fc83af0ab218bc1e883cf05d900f61f68007001200c4773807907f2008403a80a5123e47ec08183cf0302077a01dc041014900d6303811301ea0edc73d809f093d00c600389dd07d200cc94d80308067001c4e9403180320fb449d800713ba1d3c49481f10a5e20dc3fa806907320d9c15d83731066201c07688bd06ea17944de80072242277c4eb839b0f8a0f4c45489c68053008403c80ed01d203c418482670885009e0f885af25ae22f44b44021802201e407480f11dce0fb401083bf076a001c01483131352026426d802713ba00c4002897b006500c600389dd07da008401480f100f203a418989a909b6009c09a83bf002201d403b80ed1dce01a449d89290e2e1d3c303816b0226137c07a892c805300a47738021077e0ed403c807700ea120400383ed002200c400289dd006724ec496816b09a62762018c07900523b9c01083bf076a01dc03a8481000e0fb400889dd12761c5c4ec84d102d500a601083bf01da01e403a807700220ed4014894301ea0db407880e907d2012c240800707da00247738069131a00c4095849713ba24ec4948717125a1364059874f09b613ec09a835f0c0e0b6c181803c806303c4074807900ee0fa402583ed094a286c0108011076a03b401489430f8200c2014d1fb0041009e21e80b0804300847738011000e27742d1800713ba008477380f101d203b403c807700ea002401483e907da0044034804b004e108424f9005006a124c49d8929026a1d3c3038113102e01b44c4402781e203a4076807900ee01d4014891f087603c407480ed00f201dc03a8029076e0fa402581d9000e0084266801107da234428584f108a6252401382b3000e2774773817b23ea14b2013c00713ba002477387d507da03b40348689127607ac38b874f0a4e20dc3fa83950732161c036803b124e39ac7cd919f2146257c30e88a30d66223a010c0211dce03c4074807900ee01d400480110faa0fa41f680df0066001c00c8053009601641b587eb0ef602b4041802704d20c4c184841b139202cc252405981e203a403c807707d2014c025800713ba3b9c0768075001200a41f6801100d2108424f9005006a124c49d8929026a1d3c3038113086a205c036803a80a7008477380f101d201e403b8075001200443ea83ed00a6108402d84db026a1aac02e812d013a01642c8409d931a0b7c17f80ba80bb192c036888902b5016e01380f30626031a029c0070066037c1b587eb0ef602b40418027064e247a025caa507d500d603c80e901e20c4c09780991351008600880ed1dce0084707806d1c19008600389dd0032008421080f101d203b403c807700ea002401483e907da01a424f900507d6107c49d89290132136c3a7812f026a06a43034021800e3b9c076801113ba00841ab898d00f203c4074807700ea002401483b70faa0fa41f680190096386c6d58e011c3207f42e58e0d07d637ec029858f1276247c468850b08a610ec38b89491b3e381436e8143006a059491a404b80da42041f58e0e80530fa400883d30052027492384bb098500a61f483d3013a))) (q (q (ReplayFast.packedGroup 6 0x142448f403d831a01c2005c00b00790176138855e80b70d8c014403d80c202ba016c02d0009006e01e8070801b15dc0e84005800a003473e85d700aa0082006c0050d5a3bbc006807100ae43ac01080db00350036006807100ae010610c8020801b001477780710116015c015822f01b20102002c005001a273402e4005878a0034038800500ae001c04589dd129200ac02d914d020e000c0bd85af07920cdc165405d8056016e1178020801b01c43a8805b00ae17e42fb8133001a0f4202dc071042a05dc04580ce80b300944694057804a094202ad0df005500661da8c7300550006000801880a7000422f405180020572001c0010005013e000896e809b000497b404b80021ba2024c00101f5011e0008124806f000401b40418002208a01fc0010a2500f600082108077000446a4039800222ea01ac0010e8900ce00087e4805f0004817402b80020fba014c00111b1009e26182a0804b00041a1402180024b5200cc88307dd004e000803e802303144e9400d8dd609f2004c49b160d000603880070026009c008825300020fb41778019001227744a4802902024b6c41b88331226277c43887d70b5e4b144e38f51004200341a086c125ea18649728501094a051c0e581d724e22d8c2568038801b009c12989dd000225241f682ef0026040448989df25b620dc43888330fae00a42d792c5138e00847a8800d001209ac0128b6311a60fa404040218b5e04dc18289d70e3a4bd481689cf057e2112009c0270022094c00083ed05de00640f4802104c6004c0e285bb01ee00ac02a8667197e0ccc00389dd13b624a44e592db10661f5c41b881b139e271c4eb90f908ee43ec78d89d906e6274c1f883b080571d440c84027803207a4874800107da0bbc013802104c61d4432a8013038a064475785bb0cce32fc00389dd1292276c96d874f106e206c4de89cf138e275c4128601110a3c6c15e837307e20ec44ec4027800e00041f682ef004e276c4ee92db1066201c00c81e921d226f41a791f5123600a44a4892913be273c0b3802500560a2c021905102a6275c4378a3c805700340048d371dae0e3c0174025800225244ee89bd139e059c4ef83ed05de0094036892913b64b6c41987d723ea179400c8a63094a129c81682bf059200ac0a5831f06661ae438984f313b100ae1f684a7084212940a692db106e1fd4419834f0012037c1458257008605440a98a3d07320dcc368856125f6023c679402780020fb4177801903d243a401289dd005225243678929127601b44668837106621c43eb889d13be227c93b81370d264a442b489d70e3a19a433589c7123640b404d89cf057e129c0b3831f0842173496c402593ba0fb44ed89bd0c024b5c0bd40138026006603880191252001c4ee83ed127601041f480250bca0cc4013802b02f500961f6893b0e2e0004003894907d200ec4ee8033006a0284494800d0012011c1e9802510c622f2012c00713ba0fa401985ff07da24ec38b8001129200ec0208009006a028432e888d106e21c44198ed30c26009401e8b270cce015a012c00707da24ec38b800112920fa401d8041111a20d482c88330fae137c494808b05de003400480250126003c0718347139e14cc29583390636055410b835a808f001c00c83e9006600044a4888d1066201c1cd9121137901061f483ed127624a400c8009006a028432e8001000e25244ee8717001a00cc01d809500820dd44de89d721a242b44e380a302f501060c5888c8077223441988070032001c020403587da24ec38b8001000e25244468833100e137c00c800d00120fa401a803b00830dcc40a403b8dc60f1c17d40358002001c1f6893b13ba1c5c4a48193006a184c4e7803b111a20dc438808b012600f649d8ed31252001c01e403b800e277401a861307da24ec4948717000225240c9888d106e21c426f8ed3001a002401d8025007b12940bd92c50a1a271a01dc5e7078e3f5201ac019000e27741f4803307da24ec494800d0012009c45e817b0b4a009438a8250800302f400491fd019a032c93881f5000a001c07c84cd09ba0cfc19980c309f200d449489dd07da24ec38b86110c2a07c42938833107e27644e786b700ae199c0b6804f0002271a01ac92907da24ec38b81f1233e428c35b89d0805f0fa440a4025804200340048025005624a400c802f00da0fa487585d5006a1e440aa803b0cb60b9c4ab8a8b09b900ee6b580350f2217546c788fd042e0b6c0b7403585ca0bac47e402f805600940068009005e225c0388019001a00248a691f7092e04e44ab8414805f0094004802f21d6453403280d1034900be015800d0012225a015c02500420034004801107923bbc35692710cba0fa48758071040a080c09182590056049c0a780e3114d00ae1f490eb07da00240fa80b706aa0ddc0b0849e804b0024025402180120084025865503d20e9c0bb8070804307a40098597003f15d411c401386f601c41f6803a801b008400686230a9e0f041e183b51286011c00492710cba004c51c90a103ea0422009c009078619741f6802107820ed40068943093e4014311854b07d2009414b838723fa1612006c101000e47ec010886b034e00341df83c3076a0f041f483ed001249c432e80b7098a3f444ee801f04a243ac015894b0026147c494806d02aa3a32009c021034e) (ReplayFast.packedGroup 5 0x175200ec01f003900ce019801c80ab015400e406592c6007200cc0190039014e029801c8093012400e406391be0072030c8770039017e365801c80bb31cc00e404f9ea20072010c2870041013606b801c80973ac400e4047a29e0072022d0df00390106069801c807f086c00e403d843a0072017c29d0039009e10c801c8027004c494401f830a19f405f88c4803b001c4de4017803a47ec00b82770ae60b8432d8b63003d007600b82770ae600745b180c105b6007e3d387c10135007600b91fb04ee0954010802f22be073c0274017834e0ed400b802b01fe15cc0bc8b6301ce090a00bd1fb001e09dc2b9849b0a6a005c91d80c10b26007a001c0030226001c03889dd12760084494874f1ea201ec09d8607002701bc014400385ca0bac0128007002a004c1058071000600841258f51132a23f400e803680270b940098025008a01c404580030042012c128802f22be337404b8b8d0a6200040828026803b126424d8755002a00f401f801d0b0a07dc0cc84ef07ce05ca01fc3e710cd00f617480390b0a018c02f813c8073477c1fc84ae806f277403d817b10e624a2019d15b030900b621088810fb60bda011c06b11a50056281801500461c4c32f87530e221af43269125095601c402e8020804717dc2fc802301ba0f2400a803d000e25248fa8003037d008e0388015007a008c3a985f5011223aa00ac015005a1bcc011808b00ca041c251402d802a1d4c29c81cf068200b401f401f805e0a04025401580461d4c06e850707ce007c01b850700461d4c00a865501521264036401580661f0401b8507002a008c3a983fb094601b416e847a806f008c48f403380461d4c06e850707ce007c06e802300cd007e1748047096a0a5200ac01505ce008410e8036802b007c01187531fea00cc32a86ef040e101c1008015221e2192019c01f0ea61c2c360811b0a0e00cc2e2807900d100ce3a980dd0152433429b8072803f008c3a98033039a053429c84a30caa04448668b3f003d00de3a9820512b500ce7a290ab0cfa1a1434380410b86141c01184a3229a01e446940238cc2008a017c29f0041008e27f875301ba141c1f3802f10be00dc0118033124617dc2fc812908d60c4c207810d021e01342af8c49027e0bb4030859f007100be28384ff0ea601d403b802f0bee17e43798341007209f42af808b00f901de17280758a0e13fc3a9811d09da1c3c35d8003021501b6385887d05ed00be27f87530236238c2358381021500b65a8802f005901ae29888808017002c52b40699fea2192032c6550ea2140c067870a801700f40328421011601c4802800a80cb01c40028655010a)) (q (ReplayFast.packedGroup 4 0x1a544e98045214e0172004c001004200ac02980632181000e0008003000e2d8c02d80058042006c013804703ba0104075826e800700040078003002e169400389dd0b7216ec34d86a312520084045803b003a024c0f38cd112f200a44f0807b002605243a3813b139e27640b68005127609e424d8417126a247a002c00713ba4b6c1cb883306e6010c02f80108003000404d800100122c1c01080050bb601348fd8058800b001c00089dd000a009400992c080131f04010804e8003015c1058021009e002c00c801f002a015c01e803f000600cc00487550bb6196434c8ef70a420f340068437008a00bc66881dd00823fcc101886b05c200d400040198042013c02b820b0032007e0038036803300640058057004200fc00487550bb600e48fd801e8033002c02b8021007a00fc0278003000e47d401980090bb6275402680190cb20f342908cd1005e3fcc0eb81dd00820b842414019804a47ec011400b80ae0084027820b000e00dc00380190042013c005807b12521c5c49d813b03e600a200cc057004200f4027800723ea00cc00c852100a90066010804f000e47d400589e100ae009401691fb12420062016c00723ea000c02589d5005a004c51188b10091012e002800713ba24840098049112e0abc36d851e803b012c00e401f804a) (q (ReplayFast.packedGroup 1 0x26c3e08b630009001e045802100ca01ec00085b90006063c0038029001221a43aa800b0cf609e408a803b00fe014403080308017001c4ee804d13ae) (ReplayFast.packedGroup 0 0x1c40008003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31036 : (runProg 6 (evenMask 217) (s31036,get4 s31036 0) p31036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h44 h76 h82 h86 h88 h90 h92 h96 h100 h102 h104 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5436,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2107,Z6448,Z2107,Z2107⟩,⟨(R u63 Z2815 63),Z7013,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3876,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1091 24),Z5833,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2225,(R Z6582 u44 44),Z2225,Z2225⟩,⟨(R u127 Z3057 127),Z7161,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4915 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1390 u92 92),Z6032,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2387,Z6722,Z2387,Z2387⟩,⟨Z3219,(R Z7639 u92 92),Z3219,Z3219⟩⟩,⟨⟨Z669,(R Z5184 u120 120),Z669,Z669⟩,⟨Z1811,Z6163,Z1811,Z1811⟩,⟨Z2594,(R Z6874 u44 44),Z2594,Z2594⟩,⟨Z3412,Z7730,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,(R (R Z5602 u32 32) u96 96),Z952,Z952⟩,⟨Z2136,(R Z6488 u92 92),Z2136,Z2136⟩,⟨(R u49 Z2932 49),Z7057,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R (R (R Z4272 u32 32) u86 86) u96 96),Z247,Z247⟩,⟨Z1181,(R Z5867 u120 120),Z1181,Z1181⟩,⟨(R Z2291 u76 76),Z6616,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3111,(R Z7340 u92 92),Z3111,Z3111⟩⟩,⟨⟨(R Z484 u26 26),(R Z4990 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1478,Z6066,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6745,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7661 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,(R (R Z5211 u32 32) u96 96),Z708,Z708⟩,⟨(R Z1892 u38 38),Z6263,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2636 113),Z6899,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z7760 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3765,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z988 24),(R (R Z5725 u32 32) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2166,Z6519,Z2166,Z2166⟩,⟨(R Z2990 u26 26),(R Z7110 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4681 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1256 u26 26),Z5978,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2341,(R Z6675 u44 44),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R Z7423 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5057 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1533 90),Z6094,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2513 49),Z6815,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3263 127),(R Z7683 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5324 u86 86) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6302 u92 92),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6968,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3551,Z7795,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1063,Z1063⟩,⟨Z2182,(R Z6552 u44 44),Z2182,Z2182⟩,⟨(R u90 Z3010 90),Z7128,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4802 u32 32) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6008,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2367,Z6700,Z2367,Z2367⟩,⟨Z3197,(R Z7482 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z618,(R (R Z5140 u32 32) u96 96),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6128,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6837,Z2541,Z2541⟩,⟨Z3321,Z7703,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5372 u32 32) u86 86) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2009 104),Z6346,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2745 113),(R Z6987 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,Z7849,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z5453,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2113,(R Z6455 u92 92),Z2113,Z2113⟩,⟨(R u127 Z2849 127),Z7026,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1130 24),Z5843,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2235,Z6590,Z2235,Z2235⟩,⟨Z3071,(R Z7165 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),(R Z4920 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z6042,Z1403,Z1403⟩,⟨(R u102 Z2391 102),Z6727,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3223,(R Z7643 u92 92),Z3223,Z3223⟩⟩,⟨⟨Z689,Z5188,Z689,Z689⟩,⟨(R Z1815 u100 100),Z6167,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),Z6879,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,Z7735,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨(R Z965 u81 81),(R (R Z5607 u32 32) u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2144,Z6495,Z2144,Z2144⟩,⟨(R u113 Z2947 113),Z7071,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z268,(R (R Z4472 u32 32) u96 96),Z268,Z268⟩,⟨(R u24 Z1188 24),(R Z5934 u44 44),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2295,Z6624,Z2295,Z2295⟩,⟨(R Z3120 u92 92),Z7350,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1494,Z6071,Z1494,Z1494⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6774 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R Z7665 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z713,(R (R Z5260 u32 32) u96 96),Z713,Z713⟩,⟨Z1897,(R Z6276 u44 44),Z1897,Z1897⟩,⟨(R u36 Z2655 36),Z6923,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3505,Z7764,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3774,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z999 82),(R (R (R Z5729 u32 32) u96 96) u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2170,Z6528,Z2170,Z2170⟩,⟨(R u90 Z2995 90),(R Z7115 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),Z5986,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,(R Z6680 u44 44),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z7432 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,Z6099,Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6820 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7687 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5345 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6312,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2700,(R Z6973 u92 92),Z2700,Z2700⟩,⟨Z3560,(R Z7834 u44 44),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5748 u32 32) u96 96),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2186,Z6558,Z2186,Z2186⟩,⟨(R u63 Z3019 63),Z7134,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4851 u32 32) u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1333 90),Z6015,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2375,Z6707,Z2375,Z2375⟩,⟨Z3203,(R Z7574 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5144 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1727 36),Z6135,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2546 49),Z6844,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7709,Z3326,Z3326⟩⟩,⟨⟨Z758,(R Z5399 u86 86),Z758,Z758⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6404 u92 92),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2764,Z6991,Z2764,Z2764⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,(R (R Z5460 u32 32) u96 96),Z936,Z936⟩,⟨Z2121,(R Z6464 u92 92),Z2121,Z2121⟩,⟨(R u24 Z2863 24),(R Z7030 u44 44),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3930 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1155,Z5848,Z1155,Z1155⟩,⟨Z2240,Z6599,Z2240,Z2240⟩,⟨(R Z3095 u44 44),Z7169,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z455,(R (R Z4937 u76 76) u86 86),Z455,Z455⟩,⟨Z1447,(R Z6054 u92 92),Z1447,Z1447⟩,⟨Z2397,Z6732,Z2397,Z2397⟩,⟨Z3227,(R Z7649 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z694,(R Z5193 u86 86),Z694,Z694⟩,⟨(R u36 Z1828 36),Z6244,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2621 113),(R Z6889 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,Z7740,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,(R Z5650 u120 120),Z970,Z970⟩,⟨Z2154,Z6503,Z2154,Z2154⟩,⟨Z2961,Z7079,Z2961,Z2961⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4536 u32 32) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1195 24),Z5956,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2312,(R Z6656 u44 44),Z2312,Z2312⟩,⟨(R u63 Z3125 63),Z7368,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z5032 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1499,(R Z6082 u44 44),Z1499,Z1499⟩,⟨(R u104 Z2491 104),Z6782,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3254 127),(R Z7675 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,(R (R (R Z5265 u32 32) u96 96) u120 120),Z719,Z719⟩,⟨Z1911,Z6283,Z1911,Z1911⟩,⟨Z2665,Z6935,Z2665,Z2665⟩,⟨Z3522,Z7768,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R (R Z5735 u32 32) u96 96) u120 120),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2174,Z6534,Z2174,Z2174⟩,⟨Z3002,Z7119,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4773 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1271 90),Z5992,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2351,(R Z6686 u44 44),Z2351,Z2351⟩,⟨Z3182,Z7441,Z3182,Z3182⟩⟩,⟨⟨Z568,Z5090,Z568,Z568⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6108,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6827 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z7693,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5358 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1970 102),Z6328,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2727 113),(R Z6978 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,Z7839,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3860,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1075 u81 81),(R (R Z5752 u32 32) u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2210 u44 44),Z6564,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3031 63),Z7141,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4855 u32 32) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1343,Z6022,Z1343,Z1343⟩,⟨(R u102 Z2379 102),Z6712,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3211,Z7602,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z646 79),Z5167,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1762 u100 100),Z6147,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2569 113),(R Z6851 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7722,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z765 15),(R Z5408 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨(R Z2777 u38 38),Z6998,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R (R Z5587 u32 32) u96 96),Z948,Z948⟩,⟨Z2131,(R Z6478 u92 92),Z2131,Z2131⟩,⟨(R Z2880 u40 40),Z7034,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4212 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),Z5856,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2274,(R Z6610 u44 44),Z2274,Z2274⟩,⟨Z3100,Z7297,Z3100,Z3100⟩⟩,⟨⟨Z474,(R Z4953 u76 76),Z474,Z474⟩,⟨Z1468,Z6060,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6739,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7656 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,(R Z5204 u86 86),Z702,Z702⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z6254,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2632 113),Z6895,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,Z7756,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,(R (R Z5661 u32 32) u96 96),Z978,Z978⟩,⟨(R Z2159 u44 44),(R Z6514 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2986,Z7106,Z2986,Z2986⟩⟩,⟨⟨Z284,(R (R (R Z4544 u32 32) u96 96) u120 120),Z284,Z284⟩,⟨(R (R u24 Z1204 24) u32 32),Z5967,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2327,Z6668,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z7397,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5048 u76 76) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1510,Z6088,Z1510,Z1510⟩,⟨Z2503,Z6790,Z2503,Z2503⟩,⟨(R u127 Z3258 127),(R (R Z7679 u44 44) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z723,(R Z5311 u120 120),Z723,Z723⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6290,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2682,Z6943,Z2682,Z2682⟩,⟨Z3546,(R Z7788 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,(R (R (R Z5740 u32 32) u96 96) u120 120),Z1038,Z1038⟩,⟨Z2178,Z6540,Z2178,Z2178⟩,⟨(R u90 Z3006 90),Z7124,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4788 u32 32) u86 86) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1287 u81 81),Z5998,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2358,Z6691,Z2358,Z2358⟩,⟨Z3189,Z7450,Z3189,Z3189⟩⟩,⟨⟨(R Z587 u44 44),Z5122,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6120,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6833,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7697,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5368 u32 32) u86 86) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),Z6336,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2738 113),Z6982,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z7845 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3868,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1084,Z5824,Z1084,Z1084⟩,⟨Z2217,Z6570,Z2217,Z2217⟩,⟨(R u127 Z3049 127),Z7151,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4894,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,Z6027,Z1366,Z1366⟩,⟨(R u102 Z2383 102),Z6718,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,(R Z7633 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z657 79),Z5177,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1772 36),(R Z6152 u44 44),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6869 u44 44),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3378,(R Z7726 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z793 79),(R Z5414 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2096,(R Z6432 u44 44),Z2096,Z2096⟩,⟨(R u102 Z2796 102),Z7005,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z904 82) 90),Z5439,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2108,(R Z6450 u92 92),Z2108,Z2108⟩,⟨(R u63 Z2826 63),Z7014,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,Z3878,Z194,Z194⟩,⟨(R u24 Z1092 24),Z5834,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2229,(R Z6584 u44 44),Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z7162,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4916 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1392 u92 92),Z6038,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2388 102),Z6723,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3220,(R Z7640 u92 92),Z3220,Z3220⟩⟩,⟨⟨Z671,Z5185,Z671,Z671⟩,⟨(R Z1812 u100 100),Z6164,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2595 49),(R Z6875 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,Z7731,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R (R Z5604 u32 32) u96 96),Z960,Z960⟩,⟨Z2141,(R Z6490 u92 92),Z2141,Z2141⟩,⟨(R u113 Z2940 113),Z7064,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z259,(R Z4293 u86 86),Z259,Z259⟩,⟨(R u24 Z1183 24),Z5868,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6618,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3114,(R Z7341 u92 92),Z3114,Z3114⟩⟩,⟨⟨(R Z485 u26 26),(R (R (R Z4991 u32 32) u76 76) u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1481,Z6067,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6746,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7662 u44 44) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z709,(R Z5219 u120 120),Z709,Z709⟩,⟨(R Z1893 u38 38),Z6264,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2645,Z6900,Z2645,Z2645⟩,⟨Z3498,(R Z7761 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z989 24),(R (R Z5726 u32 32) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2167,Z6520,Z2167,Z2167⟩,⟨(R Z2991 u26 26),(R Z7112 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z300,Z4701,Z300,Z300⟩,⟨(R Z1259 u26 26),Z5980,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,(R Z6676 u44 44),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z7424 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5062 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,Z6095,Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6816,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R Z7684 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),(R Z5325 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6306,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2697 u100 100),Z6969,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3553,Z7796,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,(R (R Z5745 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2183,Z6553,Z2183,Z2183⟩,⟨(R u90 Z3011 90),Z7131,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4810 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1324 90),(R Z6010 u44 44),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2369 u38 38),Z6702,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3200,Z7486,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5141 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6130,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6838,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,Z7704,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z754 79),(R Z5393 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2010 104),Z6347,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2750,Z6988,Z2750,Z2750⟩,⟨Z3632,Z7850,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R Z5456 u32 32) u96 96),Z917,Z917⟩,⟨Z2115,(R Z6456 u92 92),Z2115,Z2115⟩,⟨(R u127 Z2850 127),(R Z7027 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3882,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1132 24),Z5845,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2236,Z6594,Z2236,Z2236⟩,⟨Z3086,(R Z7166 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4921 u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z6043,Z1404,Z1404⟩,⟨(R u102 Z2392 102),Z6728,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3224,(R Z7646 u92 92),Z3224,Z3224⟩⟩,⟨⟨Z690,Z5189,Z690,Z690⟩,⟨Z1817,Z6168,Z1817,Z1817⟩,⟨(R u49 Z2607 49),Z6880,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3433,(R Z7736 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u81 81),Z5636,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2145,Z6496,Z2145,Z2145⟩,⟨(R u113 Z2952 113),Z7072,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4524 u32 32) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1189 24),(R Z5935 u44 44),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2300,Z6627,Z2300,Z2300⟩,⟨(R Z3121 u92 92),Z7351,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1495,Z6078,Z1495,Z1495⟩,⟨(R Z2477 u44 44),Z6776,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),(R Z7666 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R (R Z5262 u32 32) u96 96),Z714,Z714⟩,⟨(R u102 Z1899 102),Z6279,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2658,Z6929,Z2658,Z2658⟩,⟨Z3510,Z7765,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R u82 Z1000 82),(R (R Z5730 u32 32) u96 96),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2171,Z6530,Z2171,Z2171⟩,⟨Z2997,(R Z7116 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4757 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1265 90),Z5988,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,(R Z6682 u44 44),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z7434,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5083 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6100,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6824 u44 44) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7688,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5346 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1967 102),Z6314,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2706 49),(R Z6974 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3561,(R Z7835 u44 44),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3848,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5749 u32 32) u96 96),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2187,Z6559,Z2187,Z2187⟩,⟨(R u63 Z3023 63),Z7135,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z390,(R (R Z4852 u32 32) u96 96),Z390,Z390⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6016,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u102 Z2376 102),Z6709,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3208,(R Z7575 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1737 u38 38),Z6136,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2547 49),Z6845,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7710,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5400 u86 86) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2065 104),Z6406,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2768,Z6992,Z2768,Z2768⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z937,(R (R (R Z5461 u32 32) u96 96) u120 120),Z937,Z937⟩,⟨Z2125,(R Z6472 u92 92),Z2125,Z2125⟩,⟨(R u24 Z2872 24),Z7031,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4008 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5849,Z1167,Z1167⟩,⟨Z2241,Z6600,Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z7170,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z459,(R (R (R (R Z4941 u32 32) u76 76) u86 86) u96 96),Z459,Z459⟩,⟨Z1452,(R Z6056 u92 92),Z1452,Z1452⟩,⟨Z2401,(R Z6736 u92 92),Z2401,Z2401⟩,⟨Z3228,(R Z7650 u92 92),Z3228,Z3228⟩⟩,⟨⟨Z695,(R (R (R Z5197 u32 32) u86 86) u96 96),Z695,Z695⟩,⟨(R u36 Z1834 36),(R Z6246 u92 92),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2622 113),Z6890,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3439,Z7744,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z975 24),(R (R Z5655 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2155,Z6510,Z2155,Z2155⟩,⟨Z2965,Z7081,Z2965,Z2965⟩⟩,⟨⟨Z275,(R (R Z4540 u32 32) u96 96),Z275,Z275⟩,⟨(R u24 Z1198 24),Z5959,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2313,Z6659,Z2313,Z2313⟩,⟨(R u63 Z3126 63),(R Z7389 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z5035 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,(R Z6083 u44 44),Z1500,Z1500⟩,⟨Z2493,Z6783,Z2493,Z2493⟩,⟨(R u127 Z3255 127),(R Z7676 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z720,(R (R Z5266 u32 32) u96 96),Z720,Z720⟩,⟨Z1923,Z6286,Z1923,Z1923⟩,⟨(R u36 Z2666 36),Z6936,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3524,Z7772,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R (R Z5736 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2175,Z6535,Z2175,Z2175⟩,⟨Z3003,Z7120,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z340 79),(R Z4781 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,Z5994,Z1273,Z1273⟩,⟨Z2352,(R Z6687 u44 44),Z2352,Z2352⟩,⟨Z3183,Z7442,Z3183,Z3183⟩⟩,⟨⟨Z573,(R (R Z5091 u32 32) u96 96),Z573,Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6110,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6828 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z7694,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5365 u32 32) u86 86) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1975 102),(R Z6330 u44 44),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2731 113),(R Z6979 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3579,Z7841,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,⟨(R u24 Z1078 24),Z5818,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2211 u44 44),Z6566,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3036 63),Z7142,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4856 u32 32) u96 96) u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1349,Z6023,Z1349,Z1349⟩,⟨Z2380,Z6713,Z2380,Z2380⟩,⟨Z3212,Z7603,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z647 79),Z5171,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨(R u113 Z2570 113),Z6854,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3373,(R Z7723 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z767 15),(R Z5411 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,Z6414,Z2084,Z2084⟩,⟨(R Z2778 u38 38),Z6999,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,Z5591,Z949,Z949⟩,⟨Z2133,(R Z6480 u92 92),Z2133,Z2133⟩,⟨Z2912,Z7035,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),(R Z4264 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z5859,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2280,(R Z6611 u44 44),Z2280,Z2280⟩,⟨Z3105,(R Z7332 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z481,(R (R (R Z4955 u32 32) u76 76) u96 96),Z481,Z481⟩,⟨Z1470,Z6062,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6742,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7657 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R (R Z5205 u86 86) u120 120),Z703,Z703⟩,⟨Z1871,Z6255,Z1871,Z1871⟩,⟨(R u113 Z2633 113),(R Z6896 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7757,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3762,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z979,(R (R Z5662 u32 32) u96 96),Z979,Z979⟩,⟨Z2163,(R Z6515 u44 44),Z2163,Z2163⟩,⟨(R Z2987 u26 26),(R Z7107 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4548 u32 32) u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1205 24),Z5968,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2338,Z6671,Z2338,Z2338⟩,⟨(R u127 Z3151 127),Z7413,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5050 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1520,Z6090,Z1520,Z1520⟩,⟨(R u49 Z2509 49),Z6791,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R Z7680 u44 44) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5314 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6291,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2688,Z6944,Z2688,Z2688⟩,⟨Z3547,(R Z7789 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1045,(R (R Z5741 u32 32) u96 96),Z1045,Z1045⟩,⟨Z2179,Z6547,Z2179,Z2179⟩,⟨(R u90 Z3007 90),Z7125,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4795 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5999,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2360,Z6695,Z2360,Z2360⟩,⟨Z3194,Z7451,Z3194,Z3194⟩⟩,⟨⟨(R Z588 u44 44),Z5126,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6122 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6834 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z7700 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5369 u32 32) u86 86) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),Z6338,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2739 113),Z6983,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R Z7846 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3873,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1085,Z5827,Z1085,Z1085⟩,⟨Z2218,Z6571,Z2218,Z2218⟩,⟨(R u127 Z3050 127),(R Z7158 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4898 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1387,Z6028,Z1387,Z1387⟩,⟨Z2384,(R Z6719 u92 92),Z2384,Z2384⟩,⟨Z3216,(R Z7634 u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z658 79),Z5178,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,Z6155,Z1783,Z1783⟩,⟨(R u113 Z2575 113),Z6870,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z7727,Z3380,Z3380⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5415 u86 86) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2102,Z6436,Z2102,Z2102⟩,⟨(R (R Z2801 u86 86) u120 120),Z7006,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z905 82) 90),Z5441,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2110,(R Z6452 u92 92),Z2110,Z2110⟩,⟨(R u127 Z2846 127),Z7024,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,Z5839,Z1096,Z1096⟩,⟨Z2230,Z6587,Z2230,Z2230⟩,⟨(R u127 Z3062 127),(R Z7163 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4917 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z6039,Z1393,Z1393⟩,⟨(R u102 Z2389 102),Z6725,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3221,(R Z7641 u92 92),Z3221,Z3221⟩⟩,⟨⟨Z676,Z5186,Z676,Z676⟩,⟨(R Z1813 u100 100),Z6165,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2596 49),(R Z6876 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,Z7732,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R (R Z5605 u32 32) u96 96) u120 120),Z961,Z961⟩,⟨Z2142,(R Z6492 u92 92),Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z7067,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,(R (R Z4328 u32 32) u96 96),Z261,Z261⟩,⟨(R u24 Z1185 24),(R Z5870 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6619,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3118,(R Z7348 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1482,Z6068,Z1482,Z1482⟩,⟨Z2454,Z6747,Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R Z7663 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,(R (R Z5236 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1894 u38 38),Z6272,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2647,Z6921,Z2647,Z2647⟩,⟨Z3500,(R Z7762 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3771,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z990,(R (R Z5727 u32 32) u96 96),Z990,Z990⟩,⟨Z2168,Z6522,Z2168,Z2168⟩,⟨Z2992,(R (R Z7113 u44 44) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z4731,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),(R Z5982 u92 92),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,(R Z6678 u44 44),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R Z7429 u44 44) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5075 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1545 90),Z6096,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2515 49),(R Z6818 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z7685 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5326 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6310,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6971 u92 92),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3555,(R Z7810 u44 44),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,(R (R Z5746 u32 32) u96 96),Z1065,Z1065⟩,⟨Z2184,Z6555,Z2184,Z2184⟩,⟨Z3012,(R Z7132 u44 44),Z3012,Z3012⟩⟩,⟨⟨Z380,(R (R Z4827 u32 32) u96 96),Z380,Z380⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z6011 u44 44),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2370 u38 38),Z6703,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3201,Z7488,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5142 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6131,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6842,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7707 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z755 79),(R Z5396 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z6348,Z2029,Z2029⟩,⟨Z2753,Z6989,Z2753,Z2753⟩,⟨Z3635,Z7852,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R (R Z5457 u32 32) u96 96),Z934,Z934⟩,⟨Z2116,(R Z6458 u92 92),Z2116,Z2116⟩,⟨(R u127 Z2852 127),(R Z7028 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1133 24),Z5846,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2237,Z6595,Z2237,Z2237⟩,⟨(R Z3092 u44 44),Z7167,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,Z6051,Z1414,Z1414⟩,⟨Z2393,Z6729,Z2393,Z2393⟩,⟨Z3225,(R (R Z7647 u44 44) u92 92),Z3225,Z3225⟩⟩,⟨⟨Z691,(R Z5191 u120 120),Z691,Z691⟩,⟨(R u36 Z1821 36),Z6234,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2609 49),Z6881,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,Z7737,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u81 81),Z5646,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2146,Z6499,Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z7073,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4528 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1192 24),Z5954,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2303,Z6628,Z2303,Z2303⟩,⟨(R Z3122 u92 92),Z7360,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z503,(R (R (R Z5011 u32 32) u76 76) u96 96),Z503,Z503⟩,⟨Z1496,Z6079,Z1496,Z1496⟩,⟨(R Z2478 u40 40),Z6777,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R (R Z7673 u44 44) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,(R (R Z5263 u32 32) u96 96),Z717,Z717⟩,⟨(R u102 Z1905 102),Z6280,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u36 Z2659 36),Z6930,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3517,Z7766,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1006,(R (R Z5733 u32 32) u96 96),Z1006,Z1006⟩,⟨Z2172,Z6531,Z2172,Z2172⟩,⟨(R u90 Z2998 90),(R Z7117 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4768 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1267 90),Z5990,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,(R Z6683 u44 44),Z2348,Z2348⟩,⟨Z3175,Z7435,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R Z5084 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6106,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6825 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z7691,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5351 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1968 102),Z6319,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2707 49),(R Z6976 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R Z7836 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3854,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5750 u32 32) u96 96) u120 120),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2188,Z6562,Z2188,Z2188⟩,⟨(R u63 Z3024 63),Z7136,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4853 u32 32) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6018,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2377,Z6710,Z2377,Z2377⟩,⟨Z3209,(R Z7583 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5146 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1755 102),Z6139,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2549 49),Z6846,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7720,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),(R Z5402 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6408,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2774 u38 38),Z6995,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R (R Z5462 u32 32) u96 96),Z940,Z940⟩,⟨Z2128,(R (R Z6474 u44 44) u92 92),Z2128,Z2128⟩,⟨(R u24 Z2874 24),Z7032,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,Z5852,Z1168,Z1168⟩,⟨Z2269,Z6607,Z2269,Z2269⟩,⟨(R Z3097 u44 44),Z7171,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z463,(R (R Z4948 u76 76) u86 86),Z463,Z463⟩,⟨Z1455,Z6058,Z1455,Z1455⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6737,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3229,(R Z7651 u92 92),Z3229,Z3229⟩⟩,⟨⟨Z696,(R Z5201 u86 86),Z696,Z696⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z6248 u92 92),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u113 Z2623 113),Z6891,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,(R Z7754 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z976 24),(R (R Z5659 u32 32) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2156,Z6511,Z2156,Z2156⟩,⟨Z2976,(R Z7095 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z277 102),(R (R (R Z4541 u32 32) u96 96) u120 120),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1201 24),Z5960,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2318,Z6660,Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z7390 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R Z5046 u76 76),Z512,Z512⟩,⟨Z1508,(R Z6084 u44 44),Z1508,Z1508⟩,⟨(R u104 Z2497 104),Z6784,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3256 127),(R Z7677 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z721,(R (R Z5267 u32 32) u96 96),Z721,Z721⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6287,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u36 Z2667 36),Z6937,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3536,Z7783,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R (R Z5737 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2176,Z6536,Z2176,Z2176⟩,⟨(R u90 Z3004 90),Z7122,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4784 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,Z5995,Z1274,Z1274⟩,⟨Z2354,(R Z6688 u44 44),Z2354,Z2354⟩,⟨Z3186,Z7444,Z3186,Z3186⟩⟩,⟨⟨Z579,Z5101,Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6112,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z6829,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z7695,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5366 u32 32) u86 86) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R Z6332 u44 44),Z1977,Z1977⟩,⟨(R u113 Z2732 113),(R Z6980 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3581,(R Z7843 u44 44),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z173,Z3863,Z173,Z173⟩,⟨(R u24 Z1079 24),Z5819,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2212 u44 44),Z6567,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),Z7143,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R (R Z4857 u32 32) u96 96),Z406,Z406⟩,⟨Z1350,Z6024,Z1350,Z1350⟩,⟨Z2381,Z6715,Z2381,Z2381⟩,⟨Z3213,(R Z7625 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z648 79),Z5173,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1770 36),(R Z6150 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6855,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3375,(R Z7724 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5412 u86 86) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2089,Z6416,Z2089,Z2089⟩,⟨(R Z2779 u38 38),Z7000,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,(R (R Z5600 u32 32) u96 96),Z950,Z950⟩,⟨Z2134,(R Z6482 u92 92),Z2134,Z2134⟩,⟨(R u49 Z2920 49),Z7036,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4269 u32 32) u86 86) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z5864,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2289 u100 100),(R Z6612 u44 44),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3108,(R (R Z7338 u44 44) u92 92),Z3108,Z3108⟩⟩,⟨⟨(R Z482 u26 26),(R Z4962 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1471,Z6063,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6743 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7658 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R Z5206 u86 86),Z704,Z704⟩,⟨Z1885,Z6256,Z1885,Z1885⟩,⟨(R u113 Z2634 113),Z6897,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,Z7758,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,Z5701,Z980,Z980⟩,⟨Z2164,(R Z6516 u44 44),Z2164,Z2164⟩,⟨(R Z2988 u26 26),(R Z7108 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4552 u32 32) u96 96),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R u24 Z1207 24) u32 32),Z5970,(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨Z2339,Z6672,Z2339,Z2339⟩,⟨(R u127 Z3152 127),Z7414,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5051 u76 76) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1526 u26 26) u32 32),Z6091,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u49 Z2510 49),Z6809,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R (R Z7681 u44 44) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5316 u32 32) u86 86) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1957 102),Z6292,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6961,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3548,Z7792,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,(R (R Z5742 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2180,Z6548,Z2180,Z2180⟩,⟨Z3008,Z7126,Z3008,Z3008⟩⟩,⟨⟨Z349,(R (R Z4796 u86 86) u120 120),Z349,Z349⟩,⟨(R u90 Z1321 90),Z6000,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2361,Z6696,Z2361,Z2361⟩,⟨Z3195,Z7458,Z3195,Z3195⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5127 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6126,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6835,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z7701,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5370 u32 32) u86 86) u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),Z6342,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2743 113),Z6984,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3604,(R Z7847 u44 44),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3874,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1086,Z5828,Z1086,Z1086⟩,⟨Z2219,Z6579,Z2219,Z2219⟩,⟨(R u127 Z3051 127),Z7159,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1388 u92 92),Z6030,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2385 102),Z6720,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3217,(R Z7635 u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z659 79),Z5182,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1784,Z6156,Z1784,Z1784⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6872,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3395,Z7728,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5416 u86 86) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2104,Z6438,Z2104,Z2104⟩,⟨Z2806,Z7007,Z2806,Z2806⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z5443 u32 32) u96 96),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2112,(R Z6454 u92 92),Z2112,Z2112⟩,⟨(R u127 Z2847 127),Z7025,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R Z5840 u120 120),Z1129,Z1129⟩,⟨Z2231,Z6588,Z2231,Z2231⟩,⟨(R u127 Z3063 127),(R Z7164 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4918 u76 76) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z6040,Z1402,Z1402⟩,⟨Z2390,(R Z6726 u44 44),Z2390,Z2390⟩,⟨Z3222,(R Z7642 u92 92),Z3222,Z3222⟩⟩,⟨⟨Z688,(R Z5187 u120 120),Z688,Z688⟩,⟨(R Z1814 u100 100),Z6166,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),Z6878,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7733,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3739,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z964 u81 81),(R (R Z5606 u32 32) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2143,Z6494,Z2143,Z2143⟩,⟨(R u113 Z2946 113),(R Z7070 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z264,(R (R Z4428 u32 32) u96 96),Z264,Z264⟩,⟨(R u24 Z1186 24),Z5871,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6623,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R Z3119 u92 92),Z7349,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z492,(R (R (R Z5008 u32 32) u76 76) u96 96),Z492,Z492⟩,⟨Z1491,Z6070,Z1491,Z1491⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6767 u92 92),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R Z7664 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z711,(R (R Z5247 u32 32) u96 96),Z711,Z711⟩,⟨(R Z1896 u38 38),(R Z6275 u44 44),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2653 36),Z6922,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3501,Z7763,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z994 u18 18),(R (R Z5728 u32 32) u96 96),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2169,Z6526,Z2169,Z2169⟩,⟨Z2994,(R Z7114 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4735 u76 76) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1262 90),(R Z5984 u92 92),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,(R Z6679 u44 44),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z7431 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5076 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6098,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6819 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z7686 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5341 u32 32) u86 86) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6311,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6972 u92 92),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3559,(R Z7833 u44 44),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,⟨Z1069,(R (R (R Z5747 u32 32) u96 96) u120 120),Z1069,Z1069⟩,⟨Z2185,Z6556,Z2185,Z2185⟩,⟨Z3018,Z7133,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4838 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z6012 u44 44),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2372 u38 38),Z6706,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3202,(R (R Z7573 u44 44) u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5143 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,Z6132,Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R Z6843 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z7708,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z757 79),(R Z5398 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6402 u92 92),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2755,Z6990,Z2755,Z2755⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R (R Z5459 u32 32) u96 96),Z935,Z935⟩,⟨Z2119,(R Z6460 u92 92),Z2119,Z2119⟩,⟨(R Z2855 u120 120),(R Z7029 u44 44),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1135 24),(R Z5847 u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2238,Z6596,Z2238,Z2238⟩,⟨(R Z3094 u44 44),Z7168,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4932 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1416 u26 26) u32 32),Z6052,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u102 Z2394 102),Z6730,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3226,(R Z7648 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z693,Z5192,Z693,Z693⟩,⟨(R u36 Z1822 36),Z6242,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2610 49),Z6882,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,Z7739,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u81 81),(R Z5647 u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2153,Z6500,Z2153,Z2153⟩,⟨(R u113 Z2958 113),(R Z7077 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4532 u32 32) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1194 24),Z5955,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2304,(R Z6654 u44 44),Z2304,Z2304⟩,⟨(R Z3123 u92 92),(R Z7365 u44 44),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u90 Z504 90),(R Z5031 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1497,Z6080,Z1497,Z1497⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6781 u92 92),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z7674 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,(R (R Z5264 u32 32) u96 96),Z718,Z718⟩,⟨(R u102 Z1906 102),Z6282,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u36 Z2664 36),(R Z6934 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3519,Z7767,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1012 82),(R (R Z5734 u32 32) u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2173,Z6532,Z2173,Z2173⟩,⟨(R u90 Z3001 90),Z7118,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4769,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1268 90),Z5991,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2349,(R Z6684 u44 44),Z2349,Z2349⟩,⟨Z3177,(R Z7439 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R Z562 u76 76),(R Z5087 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6107,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6826 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z7692 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5352 u32 32) u86 86) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1969 102),Z6326,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2719 49),(R (R Z6977 u44 44) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,Z7837,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3858,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5751 u32 32) u96 96) u120 120),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2189,Z6563,Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z7140 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4854 u32 32) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1341,Z6019,Z1341,Z1341⟩,⟨Z2378,Z6711,Z2378,Z2378⟩,⟨Z3210,Z7595,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5147 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1756 102),Z6140,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2568 113),Z6847,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,Z7721,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z763 15),(R Z5407 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6410,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨(R Z2776 u38 38),(R Z6996 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5463 u32 32) u96 96),Z941,Z941⟩,⟨Z2130,(R (R Z6476 u44 44) u92 92),Z2130,Z2130⟩,⟨(R u24 Z2877 24),Z7033,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4148 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,Z5853,Z1171,Z1171⟩,⟨Z2271,Z6608,Z2271,Z2271⟩,⟨Z3099,Z7172,Z3099,Z3099⟩⟩,⟨⟨Z472,(R (R (R Z4949 u76 76) u86 86) u120 120),Z472,Z472⟩,⟨Z1465,Z6059,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6738,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7655 u44 44) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,(R Z5202 u86 86),Z697,Z697⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z6250,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2624 113),Z6892,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z7755,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z977 24),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2158 u44 44),Z6512,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2977,Z7103,Z2977,Z2977⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4543 u32 32) u96 96) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R u24 Z1203 24) u32 32),Z5966,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2319,Z6667,Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z7395,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z5047 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1509,Z6087,Z1509,Z1509⟩,⟨(R u104 Z2498 104),(R Z6788 u44 44),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3257 127),(R (R Z7678 u44 44) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z722,(R Z5310 u120 120),Z722,Z722⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6288,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2669,(R Z6941 u44 44),Z2669,Z2669⟩,⟨Z3545,(R Z7787 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,(R (R Z5739 u32 32) u96 96),Z1037,Z1037⟩,⟨Z2177,Z6539,Z2177,Z2177⟩,⟨Z3005,(R Z7123 u44 44),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z343 79),(R Z4786 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,Z5996,Z1280,Z1280⟩,⟨Z2355,Z6690,Z2355,Z2355⟩,⟨Z3188,(R Z7448 u44 44),Z3188,Z3188⟩⟩,⟨⟨Z582,(R (R Z5116 u32 32) u96 96),Z582,Z582⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6118,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6830,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7696,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5367 u32 32) u86 86) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,Z6334,Z1990,Z1990⟩,⟨(R u113 Z2733 113),(R Z6981 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R Z7844 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,⟨(R u24 Z1080 24),Z5822,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2214 u44 44),Z6568,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),Z7144,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4858 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z6026,Z1364,Z1364⟩,⟨(R u102 Z2382 102),Z6716,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,Z7630,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),Z5174,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1771 36),(R Z6151 u44 44),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2572 113),Z6861,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3376,(R Z7725 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z788 79),(R Z5413 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2095,(R Z6430 u44 44),Z2095,Z2095⟩,⟨(R u102 Z2787 102),(R Z7004 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,(R (R Z5601 u32 32) u96 96),Z951,Z951⟩,⟨Z2135,(R Z6486 u92 92),Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R Z7056 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,(R (R (R Z4271 u32 32) u86 86) u96 96),Z244,Z244⟩,⟨(R Z1180 u88 88),Z5865,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6615,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3109,(R Z7339 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4980 u32 32) u76 76) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1473,Z6064,Z1473,Z1473⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6744,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7659 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,(R Z5207 u86 86),Z705,Z705⟩,⟨Z1886,Z6260,Z1886,Z1886⟩,⟨(R u113 Z2635 113),Z6898,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R Z7759 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z987 24),Z5704,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2165,Z6518,Z2165,Z2165⟩,⟨(R Z2989 u26 26),(R Z7109 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4661 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,Z5972,Z1235,Z1235⟩,⟨Z2340,(R Z6674 u44 44),Z2340,Z2340⟩,⟨(R u127 Z3153 127),Z7420,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z5053 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1532 90),Z6092,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2511 49),Z6814,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z7682 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5319 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6298,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2695 u120 120),Z6962,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3550,Z7794,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,(R (R Z5743 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2181,(R Z6551 u44 44),Z2181,Z2181⟩,⟨(R u90 Z3009 90),Z7127,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z353,(R Z4797 u86 86),Z353,Z353⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6007,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2364,Z6699,Z2364,Z2364⟩,⟨Z3196,Z7459,Z3196,Z3196⟩⟩,⟨⟨(R Z591 u44 44),Z5137,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6127,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6836,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3320,Z7702,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5371 u32 32) u86 86) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2006 104),Z6343,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2744 113),Z6986,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R Z7848 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3875,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1090 24),Z5831,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2224,Z6580,Z2224,Z2224⟩,⟨(R u127 Z3056 127),Z7160,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z429,(R Z4913 u76 76),Z429,Z429⟩,⟨(R Z1389 u92 92),Z6031,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2386,Z6721,Z2386,Z2386⟩,⟨Z3218,(R (R Z7638 u44 44) u92 92),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z660 79),Z5183,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,Z6159,Z1791,Z1791⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6873,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3403,Z7729,Z3403,Z3403⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5432 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2105,Z6444,Z2105,Z2105⟩,⟨(R u63 Z2814 63),Z7008,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31036 ok31036)

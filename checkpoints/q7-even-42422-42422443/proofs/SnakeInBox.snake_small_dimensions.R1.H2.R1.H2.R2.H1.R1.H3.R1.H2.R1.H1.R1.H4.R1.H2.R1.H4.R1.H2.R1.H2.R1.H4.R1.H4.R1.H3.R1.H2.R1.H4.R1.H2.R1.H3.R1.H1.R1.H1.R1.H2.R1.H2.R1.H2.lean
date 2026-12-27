import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s12866 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 828755794488393770) (lf 90117) (lf 90117)) (lf 138551150198964) (lf 139105000128700) (lf 12215287862)) (node (lf 1224996691971784716) (lf 1974479) (lf 3162411) (lf 981896875395989580)) (node (lf 1237135) (lf 1925315) (lf 3162467) (lf 1099000915765919782)) (node (lf 32439284424723) (lf 1990771) (lf 138551552344150) (lf 76972793364488))) (node (node (node (lf 73733) (lf 909828285973217336) (lf 73733) (lf 73733)) (lf 581699) (lf 1958079) (lf 16107044928)) (node (lf 10182728842672787832836) (lf 12618104422856248672278) (lf 3408193) (lf 6375505928)) (node (lf 10805813393) (lf 7047274535) (lf 3424633) (lf 105015977476156)) (node (lf 134152768102578) (lf 16309182643) (lf 9664659472) (lf 7248314376))) (node (node (node (lf 1188959098322862084) (lf 7248511044) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 50033081294923) (lf 3219847) (lf 16912449632)) (node (lf 1946378259) (lf 68725987057693) (lf 3244363) (lf 76972190040076)) (node (lf 12282355879) (lf 16040943819) (lf 548888) (lf 12818645060)) (node (lf 1515577) (lf 66528440295481) (lf 786456) (lf 76973062258700))) (node (node (lf 1155085) (lf 59928551710733) (lf 3326229) (lf 102261024358458)) (node (lf 103914654638221) (lf 843877) (lf 3391835) (lf 12818645012)) (node (lf 25841409253391) (lf 16175194347) (lf 1335360) (lf 122609103339594)) (node (lf 7010609527555859234970) (lf 2072701) (lf 918820090991345692) (lf 103361341259796)))) (node (node (node (node (lf 155659) (lf 846774593728774194) (lf 155659) (lf 155659)) (lf 532543) (lf 974959) (lf 1474656)) (node (lf 1319057) (lf 1974417) (lf 3506479) (lf 1135019264605880396)) (node (lf 8191210140627507527822) (lf 8929278100447367282850) (lf 3195245) (lf 105015306387506)) (node (lf 133602945179827) (lf 7986896947) (lf 79169132363792) (lf 93463052107784))) (node (node (node (lf 4630618117) (lf 103360267583548) (lf 4630618117) (lf 4630618117)) (lf 1728707) (lf 8658067553) (lf 119860458373196)) (node (lf 1243008891927830532) (lf 104576584825608357357895706) (lf 3522881) (lf 14965833736)) (node (lf 1466531) (lf 16577781927) (lf 3187075) (lf 6375915588)) (node (lf 31339772796967) (lf 1675407238955417700) (lf 79172890787856) (lf 76972793430028))) (node (node (node (lf 5033271307) (lf 134148204101700) (lf 5033271307) (lf 5033271307)) (lf 99740291233316286277107722) (lf 3326211) (lf 918829986595995694)) (node (lf 12550643867) (lf 12839492372788972978204) (lf 3490127) (lf 76973062479884)) (node (lf 1515687) (lf 15772246187) (lf 10940022812) (lf 7248535620)) (node (lf 66524816023577) (lf 2056315) (lf 112162266251288) (lf 909804097791148044))) (node (node (lf 918813498284261508) (lf 59929625468941) (lf 3473695) (lf 113256140750912)) (node (lf 103364630364300) (lf 942183) (lf 3244381) (lf 1004396186532397094)) (node (lf 11745452199) (lf 16040943823) (lf 13825761358) (lf 14966128732)) (node (lf 9224227823600260169882) (lf 68727329366109) (lf 1134992876326354972) (lf 7248314388)))) (node (node (node (node (lf 1204357) (lf 97863783186482) (lf 1204357) (lf 1204357)) (lf 1564859) (lf 2105583) (lf 12214337590)) (node (lf 5570207763) (lf 63227757748243) (lf 3424567) (lf 131949449314400)) (node (lf 4362346525) (lf 7852630117) (lf 3375473) (lf 1004418177570586674)) (node (lf 8929043885775664726162) (lf 16577896691) (lf 100065222246416) (lf 101162317971464))) (node (node (node (lf 1105927) (lf 103361341620284) (lf 1105927) (lf 1105927)) (lf 1459221259480481796) (lf 8658034753) (lf 13825130574)) (node (lf 5838921751) (lf 1126021967331868826) (lf 3227973) (lf 12818645000)) (node (lf 19596607492) (lf 1621357445551800420) (lf 3359103) (lf 122609103093828)) (node (lf 135802102669491) (lf 16443547829) (lf 85768349646872) (lf 6936777489418304241676))) (node (node (node (lf 9597722763) (lf 111057923014730) (lf 9597722763) (lf 9597722763)) (lf 8634058123378647646346) (lf 3293453) (lf 100067638509622)) (node (lf 33537051025429) (lf 778327) (lf 3227987) (lf 12818350100)) (node (lf 1342130966965346314) (lf 68727060930637) (lf 11677491246) (lf 134155384815684)) (node (lf 33539064487979) (lf 16980599027) (lf 981896874993221656) (lf 91264028819476))) (node (node (lf 5301739535) (lf 43435743043599) (lf 3195173) (lf 119853210615872)) (node (lf 1319063) (lf 1925349) (lf 3318163) (lf 122606687141926)) (node (lf 16040452263) (lf 16040714415) (lf 1335392) (lf 134148203995228)) (node (lf 68723570860061) (lf 114852675792889672658288700) (lf 12081020974) (lf 134148204101652)))) (node (node (node (node (lf 1204363) (lf 101161244327992) (lf 1204363) (lf 1204363)) (lf 96718788228421268288241696) (lf 2056415) (lf 12483035194)) (node (lf 14161207443) (lf 2007251) (lf 3178813) (lf 12818571332)) (node (lf 6509830169) (lf 958565) (lf 3277173) (lf 105015709040696)) (node (lf 134702591025331) (lf 16577880275) (lf 113259361976336) (lf 4698177544))) (node (node (node (lf 4764852231) (lf 111056849027140) (lf 4764852231) (lf 4764852231)) (lf 12027736546106338197510) (lf 17249050865) (lf 138552290541646)) (node (lf 18143619751945) (lf 53332555816989) (lf 3162439) (lf 105012756250636)) (node (lf 56628540203047) (lf 1925227) (lf 3539327) (lf 12818546756)) (node (lf 9076653869361651925158) (lf 7986667575) (lf 12482723864) (lf 828739304498331660))) (node (node (lf 11476787339) (lf 59928551710789) (lf 3457297) (lf 119858847760448)) (node (lf 51129237020685) (lf 1585320401457348640) (lf 3424599) (lf 122609103093780)) (node (lf 1053937981793255562) (lf 13429788191944845590604) (lf 12215148598) (lf 14966128710)) (node (lf 94905178124558541550600218) (lf 16846315739) (lf 119857237147676) (lf 101161244229652))) (node (node (lf 13892968591) (lf 13893197967) (lf 3326245) (lf 1135039055815114816)) (node (lf 1269911) (lf 1990887) (lf 3473761) (lf 122606687322150)) (node (lf 1974447) (lf 1657395039200723052) (lf 1335416) (lf 134155384815720)) (node (lf 139100906021045) (lf 140754468946164) (lf 113261375242286) (lf 91265639677990))))) (node (node (node (node (node (lf 155653) (lf 93463186538538) (lf 155653) (lf 155653)) (lf 138551150198940) (lf 140754468896956) (lf 12483723322)) (node (lf 1224996691971784712) (lf 1695889) (lf 3309867) (lf 981896877006602316)) (node (lf 1826967) (lf 1925283) (lf 3342691) (lf 105014769516586)) (node (lf 63225878470707) (lf 7852679251) (lf 119859854639194) (lf 76973061799944))) (node (node (node (lf 4630585349) (lf 909828287046959160) (lf 4630585349) (lf 4630585349)) (lf 614467) (lf 9445859000902036996286) (lf 983104)) (node (lf 1243008891927830546) (lf 51133398278219) (lf 3440961) (lf 105015306240008)) (node (lf 10805805200) (lf 7449927719) (lf 3449251) (lf 122608163520572)) (node (lf 134153036538034) (lf 2007157) (lf 138548129792016) (lf 134148203773960))) (node (node (node (lf 1188963496369373188) (lf 134148203970628) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 58829174317131) (lf 3285391) (lf 16107110512)) (node (lf 3959660571) (lf 12839492374438441861196) (lf 3359055) (lf 122604942491660)) (node (lf 15503581351) (lf 16040943787) (lf 1597464) (lf 6980100164)) (node (lf 35737953558553) (lf 66528306077753) (lf 16107044888) (lf 1098955282677530636))) (node (node (lf 42333143965709) (lf 59929625468997) (lf 3424537) (lf 981896874993221696)) (node (lf 87971467575436) (lf 942181) (lf 3440987) (lf 14966128660)) (node (lf 61026049810471) (lf 16175194343) (lf 548928) (lf 122609103372362)) (node (lf 9224227824150620029098) (lf 68727732084845) (lf 85767678853148) (lf 4698177556)))) (node (node (node (node (lf 9518817189505810874372) (lf 97861233049650) (lf 9518817189505810874372) (lf 9518817189505810874372)) (lf 516155) (lf 115457138689183988937637950) (lf 1474680)) (node (lf 1204243) (lf 131955221430416) (lf 3522863) (lf 113256140816462)) (node (lf 1318945) (lf 7315726437) (lf 3244397) (lf 122607492431922)) (node (lf 133603213615283) (lf 8255332435) (lf 79171279847440) (lf 97861098684424))) (node (node (node (lf 172037) (lf 103361072889916) (lf 172037) (lf 172037)) (lf 1459221259950268482) (lf 8658067521) (lf 13690994764)) (node (lf 1237015) (lf 120410684874907) (lf 3547567) (lf 14965850120)) (node (lf 2392068) (lf 135255904018598) (lf 3219847) (lf 14965850180)) (node (lf 65424633258023) (lf 16980549875) (lf 79171280355344) (lf 6936723446222775697420))) (node (node (node (lf 2885804043) (lf 7248511046) (lf 2885804043) (lf 2885804043)) (lf 8634058124478226456770) (lf 3211529) (lf 927837185984954414)) (node (lf 14698127515) (lf 1826911) (lf 3539279) (lf 122604942622732)) (node (lf 1507494) (lf 1126030764498567338) (lf 13087506460) (lf 14966161476)) (node (lf 12416639157) (lf 8389615707) (lf 100061329932312) (lf 76972794019852))) (node (node (lf 918820095555379338) (lf 13758980237) (lf 3490079) (lf 113257751363648)) (node (lf 103364831715468) (lf 942187) (lf 3277149) (lf 1004400584578973734)) (node (lf 11745452175) (lf 16040943791) (lf 1335382) (lf 12818677852)) (node (lf 1548349) (lf 68727329366077) (lf 8043699236229295472668) (lf 134148203773972)))) (node (node (node (node (lf 1335429) (lf 846777889579302968) (lf 1335429) (lf 1335429)) (lf 1564855) (lf 2105567) (lf 12214599734)) (node (lf 3422773267) (lf 12470404365078690807826) (lf 3506487) (lf 1135039055815114848)) (node (lf 6509830173) (lf 7315693637) (lf 3482023) (lf 105015306682418)) (node (lf 8929061900174174208146) (lf 16846332147) (lf 102264245534736) (lf 103358656905224))) (node (node (node (lf 2617319431) (lf 6174588996) (lf 2617319431) (lf 2617319431)) (lf 11953940561512599404548) (lf 8657969249) (lf 119860592590926)) (node (lf 12282159251) (lf 1126021967331803290) (lf 3260741) (lf 7248535560)) (node (lf 19596607492) (lf 1621361843598311524) (lf 3383707) (lf 115461539381316)) (node (lf 135802102669463) (lf 1135041812513980596) (lf 11677319192) (lf 828739301813977100))) (node (node (node (lf 10403029131) (lf 7248609372) (lf 10403029131) (lf 10403029131)) (lf 8634058124478159274122) (lf 3326221) (lf 102266661503034)) (node (lf 51129237069845) (lf 778319) (lf 3277139) (lf 6375899156)) (node (lf 129205167055019) (lf 110016824881924623630630988) (lf 1474723) (lf 122609640030278)) (node (lf 67624059232307) (lf 16980599019) (lf 1135019264605519896) (lf 91266713174036))) (node (node (lf 5301723147) (lf 12322920488879339945998) (lf 3227941) (lf 1080983764853276736)) (node (lf 1319055) (lf 1876163) (lf 3375457) (lf 1004413778718703654)) (node (lf 16040452239) (lf 1974385) (lf 786499) (lf 12818677864)) (node (lf 68723839311901) (lf 114852675792889672121417788) (lf 102266258800686) (lf 801731997700866086)))) (node (node (node (node (lf 1335435) (lf 101162049634360) (lf 1335435) (lf 1335435)) (lf 11806492703664705601568) (lf 2023663) (lf 13690830912)) (node (lf 12013756563) (lf 1999058) (lf 3277117) (lf 14966128703)) (node (lf 4362346513) (lf 827461) (lf 3309941) (lf 122607895085112)) (node (lf 134702859460787) (lf 16577880243) (lf 9664380944) (lf 111055641018376))) (node (node (node (lf 4765048839) (lf 111057654333508) (lf 4765048839) (lf 4765048839)) (lf 12027736550504384708614) (lf 17249042672) (lf 786518)) (node (lf 31337759285257) (lf 68725718605853) (lf 3211591) (lf 76972189843468)) (node (lf 1324114369164197927) (lf 7315742795) (lf 10939924496) (lf 6376095812)) (node (lf 9076653869361651925142) (lf 16577880247) (lf 524312) (lf 909804095509397516))) (node (node (lf 13624270987) (lf 42336231399437) (lf 3490065) (lf 12080382016)) (node (lf 51131384569877) (lf 12987084341976450695200) (lf 3473751) (lf 122609640030228)) (node (lf 1053944578863022218) (lf 7584211023) (lf 12214362166) (lf 7248535622)) (node (lf 103916399648939) (lf 16846250203) (lf 10469769244) (lf 101162317971476))) (node (node (lf 7600842263877932630150) (lf 1071978770998050958) (lf 3162407) (lf 138546787582016)) (node (lf 1269903) (lf 1892547) (lf 3490145) (lf 122606687420454)) (node (lf 1974417) (lf 1657395039200723048) (lf 983107) (lf 134148204101727)) (node (lf 139100906021021) (lf 1153060609606975676) (lf 11677728814) (lf 91266444984358))))) (node (node (node (node (node (lf 90119) (lf 93465468239914) (lf 90119) (lf 90119)) (lf 138551150149788) (lf 1056879) (lf 1474624)) (node (lf 1187983) (lf 1974477) (lf 3359023) (lf 9298140910026889052236)) (node (lf 1564815) (lf 1990851) (lf 3211625) (lf 122606955561002)) (node (lf 1378164161762451474) (lf 7852679219) (lf 138551552344184) (lf 4563566600))) (node (node (node (lf 1409392645) (lf 101162318266424) (lf 1409392645) (lf 1409392645)) (lf 680003) (lf 2105473) (lf 16912449600)) (node (lf 1243006692703223812) (lf 51133398212635) (lf 3473729) (lf 12818350088)) (node (lf 1368227) (lf 6912794663) (lf 3506553) (lf 1004418178241675324)) (node (lf 134153036562613) (lf 68727597867123) (lf 79170609086480) (lf 7248510984))) (node (node (node (lf 1138699) (lf 7248609348) (lf 1138699) (lf 1138699)) (lf 99740291233317385855918146) (lf 3293443) (lf 16912449656)) (node (lf 6107144219) (lf 12839366271999406604316) (lf 3408207) (lf 122604942589964)) (node (lf 15503646887) (lf 16846250187) (lf 119859854393368) (lf 14966128708)) (node (lf 66524816023607) (lf 13872528070710259515448) (lf 983064) (lf 909804096717406220))) (node (node (lf 9887797112474035109892) (lf 51132458639373) (lf 3490073) (lf 1135019264605519936)) (node (lf 103364831715482) (lf 827459) (lf 3539291) (lf 7248535572)) (node (lf 11142328850567594852366) (lf 16175194319) (lf 1597504) (lf 122609640210514)) (node (lf 9224227824150620029082) (lf 68727732019293) (lf 85768349941788) (lf 6174572564)))) (node (node (node (node (lf 1106053) (lf 97862709444658) (lf 1106053) (lf 1106053)) (lf 516151) (lf 2105595) (lf 16912908412)) (node (lf 1812111379) (lf 1728595) (lf 3162419) (lf 981897974907617358)) (node (lf 2214830105) (lf 7047258181) (lf 3342701) (lf 105015306403890)) (node (lf 6863008549520194945170) (lf 8255332403) (lf 95667175669776) (lf 101159633616904))) (node (node (node (lf 4630683653) (lf 1098981670956597308) (lf 4630683653) (lf 4630683653)) (lf 1459208065340948484) (lf 8658034801) (lf 13691191372)) (node (lf 3691192343) (lf 1126021967331868874) (lf 3178821) (lf 115455096930312)) (node (lf 2392164) (lf 66528037642341) (lf 3391869) (lf 111063492804676)) (node (lf 93696104730989123407855638) (lf 16980549861) (lf 10469212184) (lf 747674508521160716))) (node (node (node (lf 5033385995) (lf 111057654480970) (lf 5033385995) (lf 5033385995)) (lf 8043708269824413548682) (lf 3293449) (lf 1135002771931004974)) (node (lf 14698373275) (lf 794719) (lf 3162451) (lf 105014500835348)) (node (lf 58827831894059) (lf 68727060930667) (lf 107212853674012) (lf 134153237332036)) (node (lf 12416630964) (lf 8389615675) (lf 6442975256) (lf 76973062455308))) (node (node (lf 918820095555379332) (lf 13758972044) (lf 3522847) (lf 6443155520)) (node (lf 86441664369572614215221262) (lf 876611) (lf 3293533) (lf 105014501081126)) (node (lf 16040452267) (lf 16040911055) (lf 14631067738) (lf 7248535644)) (node (lf 35738222026781) (lf 68727329235005) (lf 918820092333621276) (lf 111057654333460)))) (node (node (node (node (lf 1138823) (lf 101159767932984) (lf 1138823) (lf 1138823)) (lf 1564847) (lf 2056439) (lf 12214796342)) (node (lf 5570453523) (lf 12470512453668770955282) (lf 3359035) (lf 14965792788)) (node (lf 2214797329) (lf 893029) (lf 3506545) (lf 122607492726834)) (node (lf 8929061901273685835922) (lf 16443662547) (lf 9664200720) (lf 103360267517960))) (node (node (node (lf 4764803079) (lf 6979895364) (lf 4764803079) (lf 4764803079)) (lf 47834057990151) (lf 8657969217) (lf 13825212494)) (node (lf 100065692762246) (lf 53332555817037) (lf 3293509) (lf 122604941901836)) (node (lf 1368103) (lf 1621361844068098150) (lf 3473791) (lf 115455096930372)) (node (lf 135801968418983) (lf 8121147479) (lf 1474584) (lf 7453313345080875483148))) (node (node (node (lf 11476770955) (lf 134148204101736) (lf 11476770955) (lf 11476770955)) (lf 1679437) (lf 3375377) (lf 112162266251328)) (node (lf 51129505521685) (lf 1827035) (lf 3342675) (lf 14965833748)) (node (lf 837765199679471754) (lf 13429788193594314408036) (lf 1474627) (lf 6376095814)) (node (lf 32439015923739) (lf 16980599003) (lf 12080873500) (lf 93463052107796))) (node (node (lf 5301723143) (lf 12322920488879339913230) (lf 3260709) (lf 131948912312384)) (node (lf 1564833) (lf 1876131) (lf 3408225) (lf 1004418176765280294)) (node (lf 8781505959233624260750) (lf 62129856946281) (lf 1597536) (lf 14966161512)) (node (lf 1423205656064114716) (lf 139105067245757) (lf 11677466670) (lf 846767993974652966)))) (node (node (node (node (lf 872488965) (lf 101162318069816) (lf 872488965) (lf 872488965)) (lf 11806492703664705568800) (lf 2023647) (lf 13825065024)) (node (lf 14161240211) (lf 65426781003847) (lf 3350935) (lf 76972189384712)) (node (lf 6509830161) (lf 1999077) (lf 3252619) (lf 122607895101496)) (node (lf 134702859493557) (lf 16846315731) (lf 119856431841296) (lf 6174572552))) (node (node (node (lf 11208417415) (lf 111057922768964) (lf 11208417415) (lf 11208417415)) (lf 98531217821735768159698950) (lf 3162371) (lf 16107044960)) (node (lf 10330428900450345598996) (lf 68725987057741) (lf 3293511) (lf 122604942295052)) (node (lf 1324114368627269638) (lf 7315742763) (lf 107212852920344) (lf 14966030404)) (node (lf 9076653869361651826838) (lf 16577781943) (lf 13690830872) (lf 76971988516876))) (node (node (lf 13624369291) (lf 59929625469003) (lf 3277077) (lf 112162266415180)) (node (lf 51131384569869) (lf 12987084341976450695200) (lf 3490135) (lf 6376095764)) (node (lf 8633913991695749628042) (lf 7584210991) (lf 12483584058) (lf 134153237332038)) (node (lf 138001394393267) (lf 16846250171) (lf 10469965852) (lf 103358656905236))) (node (node (lf 1187857) (lf 1695949) (lf 3260711) (lf 8043708269816829296716)) (node (lf 1564827) (lf 1892515) (lf 3514795) (lf 105014501408806)) (node (lf 16107552912) (lf 1974511) (lf 1597560) (lf 76970377445384)) (node (lf 139100905971869) (lf 1153060609606975676) (lf 11677925422) (lf 91266713419814))))) (node (node (node (node (node (lf 155655) (lf 909820590197129258) (lf 155655) (lf 155655)) (lf 1564735) (lf 1007727) (lf 13691682892)) (node (lf 1187981) (lf 1679505) (lf 3457327) (lf 1135019264605683788)) (node (lf 1826959) (lf 1990819) (lf 3309929) (lf 122606955855914)) (node (lf 1378164162030886930) (lf 7986896979) (lf 9663873040) (lf 6174179336))) (node (node (node (lf 106501) (lf 101162318364728) (lf 106501) (lf 106501)) (lf 1663171) (lf 8658067577) (lf 113263388508236)) (node (lf 1243008891726479364) (lf 104576584825608357357961242) (lf 3506497) (lf 6375899144)) (node (lf 1400995) (lf 16040911015) (lf 3539321) (lf 12818366532)) (node (lf 1499191) (lf 1675405039932162148) (lf 79171280175120) (lf 747674506507747340))) (node (node (node (lf 2885787659) (lf 134148204068932) (lf 2885787659) (lf 2885787659)) (lf 99740291179273090748661770) (lf 3318163) (lf 98967723966510)) (node (lf 6107389979) (lf 12839492374438441861148) (lf 3457359) (lf 105012756578316)) (node (lf 8486322024707295297670) (lf 16846250155) (lf 138551552344088) (lf 12818677828)) (node (lf 66524279136281) (lf 13872528070710259417144) (lf 16912449560) (lf 909804097522712588))) (node (node (lf 702640716170477700) (lf 59928551661581) (lf 3440927) (lf 113255469662272)) (node (lf 846764701413228684) (lf 876647) (lf 3178845) (lf 14966161428)) (node (lf 11142328850567594819598) (lf 16175194287) (lf 13691543628) (lf 12818645084)) (node (lf 9224227824150619963546) (lf 70926889492573) (lf 85769960554524) (lf 6979878932)))) (node (node (node (node (lf 1138821) (lf 97863514751026) (lf 1138821) (lf 1138821)) (lf 516143) (lf 2105591) (lf 102266795671606)) (node (lf 3422724115) (lf 63228026216531) (lf 3277107) (lf 119853210615894)) (node (lf 2214830097) (lf 860261) (lf 3285391) (lf 122607492448306)) (node (lf 8929061901273753084066) (lf 7718199347) (lf 12080775184) (lf 101161244229640))) (node (node (node (lf 565253) (lf 103361073086524) (lf 565253) (lf 565253)) (lf 11953940561512599404548) (lf 8658034785) (lf 138552156323916)) (node (lf 5838675991) (lf 999919527894007962) (lf 3195205) (lf 6376095752)) (node (lf 19596607492) (lf 13282196226605860044900) (lf 3416479) (lf 111057050353732)) (node (lf 93696104730989123407757334) (lf 16980549813) (lf 85766202163224) (lf 747674510131773452))) (node (node (node (lf 5033517067) (lf 111057922916426) (lf 5033517067) (lf 5033517067)) (lf 8634004080183119200394) (lf 3260685) (lf 95665565466670)) (node (lf 1286173) (lf 778331) (lf 3195219) (lf 122606955347988)) (node (lf 1342130966160039946) (lf 62129722712141) (lf 11678277678) (lf 134148203995204)) (node (lf 1531963) (lf 8255135803) (lf 138546787123224) (lf 76973062553612))) (node (node (lf 3154255887) (lf 61028197556295) (lf 3178789) (lf 138546787303488)) (node (lf 1319067) (lf 13060808272824844976194) (lf 3342685) (lf 122606687125542)) (node (lf 11745419407) (lf 16040911023) (lf 14631329882) (lf 14966161500)) (node (lf 68723839311931) (lf 68726792364093) (lf 9298077833243826683932) (lf 134148203970580)))) (node (node (node (node (lf 1204359) (lf 909828284765208632) (lf 1204359) (lf 1204359)) (lf 11806492703664705601592) (lf 2056431) (lf 138550679928886)) (node (lf 12013723795) (lf 1089990970752647314) (lf 3522875) (lf 122606687084582)) (node (lf 4362346521) (lf 7852564549) (lf 3539313) (lf 105015306715186)) (node (lf 103916265447603) (lf 16443662515) (lf 112159850332176) (lf 103361341259784))) (node (node (node (lf 2617368583) (lf 7248330820) (lf 2617368583) (lf 2617368583)) (lf 12027664488512300269574) (lf 8657838145) (lf 13825409102)) (node (lf 13745439023113) (lf 68725987057755) (lf 3342661) (lf 1004393985764278284)) (node (lf 30239724199943) (lf 1621361844068098148) (lf 3506559) (lf 122609640030276)) (node (lf 135801968320663) (lf 8121147447) (lf 12214255640) (lf 828739304229896204))) (node (node (lf 13624254603) (lf 51132458688581) (lf 3440913) (lf 113261777895488)) (node (lf 33537050976269) (lf 1827023) (lf 3359063) (lf 14965850132)) (node (lf 1053944579064422562) (lf 13429734148749317144652) (lf 1597620) (lf 6980100166)) (node (lf 67623924949035) (lf 16980598971) (lf 10469507100) (lf 101159633616916))) (node (node (lf 5301985295) (lf 16040714443) (lf 3309861) (lf 138546787385408)) (node (lf 1826977) (lf 1925351) (lf 3440993) (lf 105014501277734)) (node (lf 1433745) (lf 70926084186217) (lf 16107462768) (lf 134153237332072)) (node (lf 103916399665309) (lf 141304224719037) (lf 112161863598126) (lf 846767996659007526)))) (node (node (node (node (lf 1409359877) (lf 1098979471933341752) (lf 1409359877) (lf 1409359877)) (lf 565315) (lf 1958111) (lf 786496)) (node (lf 14161436819) (lf 47834326425623) (lf 3375425) (lf 12817956872)) (node (lf 6510092321) (lf 7047274567) (lf 3375481) (lf 105015709335608)) (node (lf 103366442524850) (lf 16846315699) (lf 9664462864) (lf 6979878920))) (node (node (node (lf 13745036271621) (lf 6980075588) (lf 13745036271621) (lf 13745036271621)) (lf 1663051) (lf 3187075) (lf 983136)) (node (lf 10330428900450345598984) (lf 53332555702301) (lf 3162443) (lf 105012756447244)) (node (lf 1324114369164140550) (lf 7181262891) (lf 1335320) (lf 6979878975)) (node (lf 9076653868811560468630) (lf 135805928259766) (lf 13825064984) (lf 76972793823244))) (node (node (lf 13624500363) (lf 51132458688525) (lf 3293461) (lf 100061330014262)) (node (lf 103914386186381) (lf 1585337444088922144) (lf 3539287) (lf 14966030356)) (node (lf 1433647) (lf 7449731119) (lf 12482797626) (lf 122609103241290)) (node (lf 138001394393259) (lf 16846119099) (lf 9297942725255005323292) (lf 103360267517972))) (node (node (lf 9346855575561) (lf 13893214353) (lf 3309863) (lf 112156629188684)) (node (lf 1826971) (lf 1990891) (lf 3539297) (lf 122606687453222)) (node (lf 1466419) (lf 2105585) (lf 16912769148) (lf 76971988058120)) (node (lf 103916332548252) (lf 140754468946108) (lf 138550143057966) (lf 1098969576328691750))))))
set_option maxRecDepth 524288 in
private def p12866 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd442e141e78192079a46ac14102e91f260fd87c890c7047c431489981922262234c4690101234e019813e91a30d1c0ad4537898e13e21f8c2db0a6e0fc229cc4290a710abe1148227055d132e23384ca919f114c25b448382a200cc2228482919b136427b48b9917209ca43ec87d0c51232e0388080916b22d411848c989ae138627982de88d3116423444c589c213123e4c0c90f91231e08e82de918b103c20a83fe84830904461c35f04e50e6e1cd842291830d7c0b248bf866622f6220847087af0f5c1ff48bb887a11bc09948b183e622c245cc7cd010122de037808083b3030c1e681d8894310ac10d83f30a321282159c3d50565145628a83788a13110428448b588f212da459c3d108a90aa61e78241055109d603b82749103145c1bc449587a212544408164916310ac10d42b381960aca457c315115b21bc455c87706b122a606683df0565229e08982da912f0444445c4350435220620381d890fb116c2534875823e10dc10d8871894e13ee27d82de90c710dc10d485989f6122228bc4a90a2d145628a82de90830b6c28ac4fb0a291f3626184548f8b0d7c0b3453985b60fcc29bc51909e914d607685008a6701c40414531813e0e840c9452f844e1f12296c02110f914a6188887087d70c641f54523862221d212dc26104b51476133889687a7008c42040eb87a603aa289c20f0f9908ce10f8232845f087c1174505867e222a27ec2210a0913c60158862899300b4440421d841208720b2c20f02c912ae08d88588477088411d41af841a06ba0b3c20f02cd091e11182468433082410c42178412085a11bc221046d08e61108238847b088411e4293844a0a4a154c2cf055109ce169827288cf12ac23344a9895612a224bc4ab092d122e255848a81db13f4076449d89fa132222dc4fd08b5002e24e800a88f3127423c4453893a114a222c4f1088913b627884ec88a313c422844c78a26131a243c513090d136629184d88a3314bc29644e18a5e1382236c53308d9135e29984d6898714cc26144958a661252287c50f0a3113ae28784ea8937143c24d44e98a3a13a2260c51d09810bbe29482ee887b14a421e44cd8a521332205c5350815140e29c840a8a0314dc205446d8a62102a177c50105dd11ae28182ee81db11ac076446988d203b2233c46d01d9112623380ec801711240054445888a002a21ec43d0015076610581d8854f0b3c15342a185a20a8213ac2d304e909261118248848b088c1224295844a0a5216dc2cd05b50b6616682d886c7047c1b141e38422078a288c2d50a212266108889885bb047416e4629886e18a2242c227090912be1d084ae910f089c443486f862a21ba127c227049d21fe110887e82eb08540ba427b85ae09ea0aac12702a90566093815882af049c0ab42ad85aa0ab2129c22704a50936113824c8497089c12541b9842606e20dec213037906fe10981be83d308440f441e1842207820a3c125028d056e093815a831b04a40c641918252064214bc229052d06ee10981ba832b04a40ca418f8252063a0c9c12903250576093815c84a3089c12842b185aa0ac2157c2d5055d0ace16a82b28f83049c3e048a5817a13dc231c52308c5228e016823089bb13f426e44918a461242450c3a7046212d428d4231843e08c21b1c2cd086e0b6a194c11f0651078e1eb81e285bf0b3416f436186c60d84184489f89ee14862918520913b103c20a83f89137087c01680a5112608c2194c2cd086e0b6c442821a83cb08440f2432786520c9c211489987ae0792075c43901d51136278844c8f9b01bc0b341e78422079a3e4c21107ae079a073c0c901cd1f061a4805f02b50dae1b7836b06111eee3dd87c10f7a09643e647c18f761f2412b87c090830c3411847c984ba1eea3e2c27704a51eee3e487c504c61eea12dc25f04b6210244bc02904670c4c11944b589e212d244ac5250149117e278845e912712dc230c49d08c1224613182650f050b76166843305b9223e0108132911b0c5419e804710de053c240846e9117013c0a7448d8a521232441c62b06a21902424c319062a2122257c09f052d06b610681ac8897112c25746298412220a117c023045d121602b824c87a314cc242406d87a60f44184406b857218a2007c06b001e01b2127c057049d22261ea83fe910f015c1284885894e13ee27e84fa9107047c10e43dd84220f74075c361084503a607480ef01d5220604780a682630c3c098487f864a00ec11d487d825e21ee020852b88e2112e295844a90f310e41fc48778a1611ca43ac3e904d20d62439c43f095908ae10f822a90e30fa41d4486f804e04ca436c21f046521ae19e83568a17147428543eb87d60ea2223c4b5088e21a623b812e8887110c28c83a890cf0364032486580520c6c0974863863204ca430c0a70a4b11d422ec50f08b9119623284fd0a4914461ea82b0881b089c20644bf867609741ac440d8692017c127440385ae0dc413d44018802103420144bd89e212f21bdc40b06f614c42998510897314a425f443f887e12e2240c5290901217e19e814e89a7110c2694505863e08e2220c4410a09123e221848e8977110425d485d885a0f1223dc52908f51166289845890b70f5406582b090b301bc041421b8412086a42bc8571046099c40b485784c2096c40e422d843e08b210cc11f0431) (q (ReplayFast.packedGroup 6 0x89c1388765095e1c54047876901b20194227845d01411dde16a822704e21d942578715011e0b5c242877504aa1d14189802d10da0c6618c84b684e30b5416b82710d8a1ce6135848484e309c4371429f85aa0b5c02f834904a50a761cb819284e31dd41378745004a024411287390a3909be06c876880eb0a7c14e827104de14d2039c07300ea10f23aec2d50e2507fe0ed81fe837709944364189837606f40c4814506111c9e39387608e8301dc460473991260282393c2d505ae121436282670ee91c5e3ba82690ed11c4e11484ae871b0e341e681868e1b073c0ad413d807604f2223c04904be111a370c2eb05291b36430886e8d632184099469f86920942293c321006604f2281c31f006a08e2222c32111a5108618f83328633118405241318262063618d8420826301fc02082130e121b4418c81a90e3204c40c684450e9a06740e64445805601fc384808f02660e1422241318da200ac28187210e121b44047802b02610c66015808f06321d3414c8733071e061424784750a070634099431986320e140998185091a11ba235c087001d1116108847708ea117c28780a70a060ea20aec31b005e04ba09cc0410422085409c813708d610f419c804502b90fae0f78604871310c41e2852709520872197c43104390a961318232806f012c01b800a85230ba40c2423b88f604f203fc6e100fd063618a8746826311dc22f80a701b61ce203fc42100fd0416008801900d1005600a806880ff1d0438988f10e66089402083210422084c10a807f031a063c00c86d107020bfc015815d02621c0c23782ef067a1d1a03fc12d0e8e01041908471088211d428786b9020a0cbc1b9808700fd04160208135020a1d340cc814a820b23c439983c307061c640cb83eb0e410106358830f0d9a0084020813108ee12d445c82a50d71010636680410d620c3c082870d0e2e1c241c48864820b1a7c08285010d9a0084358830f11e204c42378477087e12d445c87270eee1dcc3a387330e06088418f823b088a0cf414841058d9a0084358830f020a0954396822f096e11e4098469f8d9a008402086b1061e012434f870d0e2e1d74384469f84461b3401086b1061e23c4098846f08ee10fc25a88b90e4e1ddc3a38733063e08ec21e833b05230a4417740938a16024a223c2a304910d5e096809590ee0d5a049c24900ca0aec25f407f842a05f2020c4470d3e1ac418782070d9a04bc237847708e210fc22684b5088222e434c87270d721ddc110831f00861dcc11d804106660454057843d00fe024c04a846709be2382366c69f0d620c3c097869f0d620c3c082825508ee12d443686a4888f1a7c22386a5054b1ac4393831f0d320184187810504aa081c01a812f08de11dc21f84b9089a08ec11c804300820454057807104d61d1c396873908d20cec152804d0491111e34f86b1061e04bc358830f020a095422346b18d621b343a088b9096e11e444748b98042041412a886c916b0c7c19847778d4a00d4393469f8056008434f46ed87de1bb23b9c04700921c0c280872c8897008c118844b00811d9e0e381c90c21041608286e1861e1b3618d8740820b041436644db898e136a232c0af1072119405e4043806a010a351c02b017614aa1d9c2ff0765041608284210e4e1d0418f86a5004204cc238844106660f0c0a4871885f30d3c1774105820a1b8417c86a30e261d3439386d1033204b4015871908ee1134352871f806a02ec0214713805e22d409846a38e121a8c38642f98e261c7c17c86a38e2e00bc09783890d451d761c4812e85f308441098215031e063417c8017028d1c7e10882130e9a23d438447138422084c38688f50eb91b8610882130e821ddc389802f072e063c0ca819901161b8438f813308ee117c05280bb0d61041608287410ee61ac4017812f08ee12d411782630ecd041608284210d4913f612c839e888f11dc25a886c820b04143938421805e0f4e45a812e8713008c23b84b5045e099c12c84fc820b0c7c01a822108420414103802107a61a643a3812f071211dc2388703089a11042808041066209ec03e837305150f4e0108221088e0f4a27ec31f006a11bc23b8471087e113422084fd00860104198811500e20dd445c4501842208541a4805f02b90e2618f8035067a04bc237847708e210fc177844d088213f411d838f071a0e24021833106660d6c470842d09bb137428044fb91d614a2249c4fb092522fe18788bf026123de01081308a4b023c2924869888a11da37ec02b01761492376c315026621dc25f46cd8dda1b3237bc04900c91bb637b802b0dda0c6c434831b005612d443682630df9140e067850291e30844109809f813e0e840ca450387c2080a245c48b0a051856108821511e1070e31181c30c2923d61cb818e91e7011c03248f180aa0552292c0a50a4a04c2477c31f006a08ea476c02b014a149409948df805e237a475c50f08e90e7e017844704550e6e1cf839a87e70f341f948e9805604aa473c077118514ae021852b0265239606683df05610fc621483f089c310dc26184e091c7047446548e1815e0ed4150417f82fe0e8c0d148df863608c246ec2b70d05236e441863c835f071c05683b7035d213e1e58538817f046405f4839876a0f1204ec7bb04b620e4133884e8133027404c810891b30d4432248d78b8e) (ReplayFast.packedGroup 6 0xf3426e436d80de17e20dcc125025206e2118c36d046113860f583fe83871d9c0e144d98a7e150c18444d78ae215d418444d38196038a262c07b0211016602c8158852b0a54262824085b3046405682d887a707241e944d18c0a07242da44cb83e6176a264c42f05bd0b6645282d889830b040f983e6835b02b40d641af885e04640d7449388660b7a0d7c493035d0ff60fe83fc897b0c7c45f43c7876e071c1e344af90ae1ee43d982590f690f8e1f1846c892f17d40e485b284ef09ac13b4467804223dc01a887a847708ec237413d864a04f2230c0cd03d1114e1db80ad0a69113e217811905bd112623f84bd10fd111e0e285b687a7045c1e9440b823e0f4a1f3c363110a08621e9c43710e208621d3c099052d031606282de874305040de4395876e0f1a1c7c89f05bd0e2e02a806884ef09dc1274387870a023c0c34009814e00240324357862a0d5a1c0c0270d990da61a0852e86a70adc427431980561492165c11709c10aa60158132837700a40dd424180ee090214ac0c705510a3e08d88b684570c6c115426f822222c210fc21f0a39086621b821884970b5442d4037806e1bea117c30d045d092618d839e808f011c42f41ad876e06b2119c08f014108c61b4830882b701540ad422d8822105c1fc41d9885e20e20c2c42f0232232447040d5856e174a069c091011e1c4203ac2d5072a0a5a026c04d00ea1d2a050c02b0d6101d6026830f05321cdc01b82330442029401c8091005604bc23780a10e0a01d435e822d0e62013c21e80350d5101d6026830f007200ac14c8737025e11dc22f809100ea029a050c02b05321cdc097847708be11bc26684b901220a7c398833b05de0e041c7870b01421af4069873c814300ac14c87370122028439180a701b61cf2050c0550336076c0c7814102a901d606c873c80e7135c28f404d861a00e401683d2806f00e437c82330dde00bc1868231096e114c25684cd097200dc37a80730d2e0b5416b80a1009a1bcc1268485008a1bfc35b826910cd013616582d505ae0a8c12b82930d020a5433e82eb071609242e88683009a04642178074814308cc377802f061a08c4258850b096e118425684cd097200dc37a80730d2e0b2c12a81850de60a8c149829505d60e2c1248245009a1bfc0ec80a101aa01d41bb83e706a5061601b86f50dde00bc1868231095a12e426684b708a608b412a80730d6e036406986f3053e23cc37440d385461b8422340378dde08cc110830d005e08c4259850f096e1184256848d05aa08a425786eb051a01cc34b82cb05321be43808385006d01ce16a8091011e1bd438986ea803f007c38f40378992228444d83a9030a034c06a8037058201ca119c03904661aac37e86f102921c72119c091011e08cc3a983a10e1d001e18786fd000e1a8a119c2d50116024414b8752829f1234177818706721c32052c233007200b417083d2812700ac05240398dce00e435a800b0daa024c11686d881270c3c27e40398dce0c64049800b049608fc34a826f0db60a3c36b8047004e0b2c112833d061e04bc2378471090210fc1778441029e0e2c1c3833106ea0ddc2058487098e059c473803904710a3e112833d008e009c18782cb05aa0b5c097846f08e212041778441029e0e2c1c3833102c2058c1bb840b098e230c319828f0c61092e049800b0496095436a8027061e21b425b838d88f221ba18cc093053e1b3a171c17d029205d2153c2e9074d09c608f8437043a22141b1426f863e1b5a11ac4cb04e508ce18f872a816310cc28a40938dbe1b64373804904be002c185833b0daa00a443684ad096e12c425c84530125002e37182330162002c07b80ff05aa038c2ec4233801609bc36240b18e8a002c362802901620a643b287690dc60a9c15180d90ec20a7c383877511e6233c119400b81621da414c8765045a1d84151822d0ec2002c3ac422d85aa0b5c39c400b81620a643b287450dc600b43b482a7045a12b42668091052a087c25b8319071a08d4005838b05c60bac138869b059601343ba81d98962142c25984eb03b20b14161810d07ce01d20ecc11903b201d21c6c0b105321d943a286e3005a1da4153822d095a1334048829505d612e416a82d70cfa0914135876086330b5416b83190e721d8218cc74501621b8c3b482990eca0244151829306321dd2153c74504aa095c39341d9886610a41a940b18162095416a82d70e2e1b1424287610eea09743b440b18e8a00bc058828d0535031644f83c6816302c43bc831710da12cc28784ad091a12dc138869b05960b543b28229095e1c543718037870a118418b821f0992023c1d483a7021a03141c68187030a0aec15381f1015a138c2728491092e119c0d7803703b102c63bc831710da12cc28784b708c212b4246821f04e21a6c16a844f0eca08a42578715070a1da437184c9011e0e9c08680d3030a01cc16083a880e70b2c16a82d70d1e1a3405888e100e61364224444f8ef20c5c4368383095a133414a80910dc509c613886e28633096419d84d109a613042598249000208ca138c745089e1d9413887610eea096401680910631113e3ba82710ec21d1412c82d5045212bc38a86e3005a023c18cc319046509c613887650496113c371424b85aa0b5c126824b0032117617f8296889f09543bb86c5004a0a7c383804705aa))) (q (ReplayFast.packedGroup 6 0x1582071c0fd01ea038a0ecc433114d00ee224803a83af0cdc1708334831307641ec418383b206220b1c1d9046105860ec836a829b07641b0406d83b201b2093c1d90611049621b850882270c3c15440ed823e162a064c4370a2d004e00980e9010e078429d856101920b3c063811b062601bc107853f0af210c40e4821d094e03b4057856a8193032410b8439111215b2033c11b08aa11641e884a50a26101410e401b889e071c17884f68027004c09481270192078c0f68560802715c42a481130252049c06481e30aba030c0c18013003615242b0831310c6127c1e885b10ad20bec13f856680370c4c0b0856b059a0c4c107830705ea0c0c17e856110c6129c07680af09b1004e2b885490252049c06481e30aba060c189814d0036004c29d8067042e0dcc09281630f62018c318880882c70c4c0b181d7059a0c4c107856b0ac210dc431849f066215e2092c3730026006c033853b0a9204943d580630c621fda0c1c57103c204a409380c903c60c4c182817b0ac215242bb81ed03060bec24f856707a21d0413f8568860b04a409380c903c60c4c2b085490a7607b4061806f10c6125424f42178626057c0be41e18252049c06481e30ab903262bf80c90ac210ac0f081c1042e128c2a981cb0ab214fc178857883c313742a940c98ac204a4093830503e607840648548869b0d341774305860a1582198c3b508d90ca6253849d11cd0c4e2b8854f02ee0c4c2b0853b023e15d40e0812502950c961d7839a8627153c0bc8576860b07bc2ae41ed8a9207b42ae4301882e0ffa17dc2bf06510bce217839485e30edc2488521035a05fc1e242b583f60f5a157c4ab1166144a156c3b7038a0f12114c117071d089e0fd822683b3076411485568543021c074422984520ebc14d422788720f5a0ecc1d9060a0bcc18082fb09ad089612b885083b30764114829a83b30e8c11285470b0a113c27b8521055e07642c04225874608942b282b50a96089c11481f309820b0415081c907920f2c1568544856b089c114854d03e60b0415083c907960ab42c14225844a10a418282f306020bec26c857d02320b6c27f84a90a861592112c225056e15ba157c1c90ac90a862e983f1023214f214ac1f30651012601380491175025618a8095025d00ee192803a84f30ad414a424d823a02020f8c35b016103e60f883f281e303e407880e4844b032c157421580f2100a0acc17902b1084e14e853101361442039c3b50392238403983c4817f02b40e380be840f014426240d185e20eca046c0d1011a029a0eac11d099106a61da80af06b601c413984db0541017e02f834902b1016e02d82790499060e0f6889683030c3422541578c1607242e44139861e04b2086c10d0a3904de189830d062e215203fc55f027204c43b980270da204dc03f8708826f010410981570c02060409b85550a5d055e10a85f0827304c411287090272023c3684139804e1dcc10981390ab6060a09cc2250e12157c34c8041040e08540c081a90e3204e4390819d0da204c43a6802b0ee613c423781570306088c2a8872d0a021c0c0ea81d702c605842a0857b022e10c422941838a6e01020abc041042a158c2fa8137087904e62af81830302084410a81d10e061f0430a81570e5a1d1c35c833904460cc418a886f004e22b4237847903de04e42fa42258da201fe1098211013e1ccc112804100fe009c3b980910a6f14dc352455f8082084410982150c1e1b44098802b0ee617cc2af8137025611bc21e808f01221c2404f87328c1f0844109860e8c630c5404a886e866308443e086150e5a098435c432186420cc22c5c1170236162a301c73d0c060c6c1cf82d505ae0954242875f04b21dba301c6c30c061dbc133873c8c07092439e45f9861e23dc45e8420847708ec09745d38582044c1f845758aea22141c743db80de11a20f2c8e90056023c44a40cd819a0f7c0f243d987b20f6c18441bb862e06ea122c2450ba60b0a2f2c2d305a20b3434542c3859e0b341f482c2848b0b4c167833b0489176616782d101220a4a2e9c4b909cd16de21f88ee82cf01dc0b3439d80be1a7a1cdc1fd0801077e0ef88d087330e6c0c74393873a0e64211439187260e4421145b180ee1f120dcc437037115d621988c68a87072431440e381c6018409844898f8205d20b3c35f11ce12240b3448b85a6083c1af848b02cd115e290845687d7180c1f5860c8a730ebc20041b9823e06e2244c49d09110136026800a815310d44408216814702a400180a28a6f00cc297c8690255145e21984290cf1109e217842689c710b427141ad838e06b213ac35f04e909de1a0827689d307ec44c423585a608d2258c4e909610de6219884106f1096e445851704b5149618783150636211228fc02b0f09044618a813280a70444029451d838616ea223c53711cd04360e184470b89014e0868052871f10d410e41b990e218a20c4c1cb0372062212dc43506f104460868117022216c210cc4a9043104fe217838f03b102763dd809d04b609a4132883c807700ec09f44278862109a284c11f05bd0d562848354818b10bc1da80c48a2b22f40964427884e19da27ec8270f6e099c40d44e586a214e2271c42f086219d2086c11f022604642d740538b9a04342f2405180a6014408443438686056226ec129033d0ff61d783fc879b) (q (ReplayFast.packedGroup 6 0x29607680a5022a169a028c051037d029607681db0b99022e30882710c25016e1da81a680b304541b0405180260c741bf837d00a205241fc889d027501461be837f050a0c6418e81970502004c0e581790292014402c80e1020a005407180b50019016609b805a80a30a14140820302460844052829b01d6049c195841500b20d0c0284059811603bc02c81e280b7072c0cb81eb0bca07041cc83350736034c106829b051a016c06781f704a608140c2863b0c3e18d431f861907722384118835f079908160c6823280b7080c108812305360274206820500b6022a151c40b05450c660e5831d050a0704009837f06fa052418c836b072606e4151431987f60c6419b439f8fa6099c3d3418583720af40c242338fca08cc40641858cf619bc0c285ce83b704740ed439386d609c430885bb0c46109c00d436b8c3e03b430f863f0462187c10e83930945051e0208146851f103c1b5406780ce0a3a199c30f0a2a0cca178c1c705e10e6e2fa81b90bf504061d0810111a90c0e0a4830302f905b60b68092873318440dc8612872b041400787c903290e4e2e082f10c250e460a0817c871f05cc0be41bf8c1616d4304806b0c09058e0df812702c6051419542f7831a1e7207fc42f078903ee1c7883e81df03ec07780fe84f309e432a42d785ae0bda1c7c83308ce1e721b8c40b0b5e178c0c285e686db09ec145436b88220caa09bc13710910d8610783da868b21642d8424f868a093a1a3c8910f4209a43be4225844a214a1a1c40d11510d062cf80630bb50716305865b038a194219bc06d07f5017e0bc805e866b18940dc8640866314cc1b68082864f21d42dd419184d606444434095867a02520ffc2670f39056e30a81ff02b50c262ca81b90b3d0bd612688e306d9095e12b830904c60bd218cc4150655095e40e882504ae208a189c3ab075a049a184c81904ba205a183c37105150c161b8821500f21222181c37100f205d20b6c16d06850bfe1ae80b0812f025c0c940ff81fe0a6a17ec38f043a138c348422d845a04ea06fc5db0186186206ec0dd01ae1f9204fc0e101be024204dc41b013d025e04b809a84a309440c8c34103210ab620384a085130a242dd41138c5a16f430d806b0c5500f601e8112844710c41564073886201ca020c13500810126111804885f718ac0dc861a85ef199416085e084f3191c32986590cb609e432b42f584b2208204dc09b01210bce179826304ca1b1a179c76b04ce1afa170c3ad02990b5e15e82bf0bd10b5644f82f28593134430542bb8b8218fc0e4861e853f183414f8604848f091c2dd42538b7617041238252857310e41ff42398472187a151c625057a186a129c25307cd0a7e0f985d4852f06e431f428983721702129c5c7057a16f2123c5c703de16e211cc4cb0c8108d60f78618846310c4215864481a718ac43a861a8083010406942078c1206e430240a585ee0bfc1df80a480ef01dc2454205840a080c0cb805083ff0d1c04940f58caa21d432e40eb81d603d20f6c34b024d078e10281e3040507a603b8234813f105404f41e3832e07a207fc099052d027e1a581be80d3027c14d405187be1182006c0df00a203fc0068068827b04f43fe41e1919a2382091c2890245076e08c858881eb03d414d41bf877a0eec09341a7876e172a0c8c345012504ee195806c81e71f5405d880081cb03ec07980e4822706dc05a4109861e0c543e7410780da0fe2012c4770013009422f84510011040e18b88a28017002c1cc40ff8016081a028c00b00a103d6005839281d7002c1c840998016026206ac00b01d5034e0058326814b002c1ee40938016108a048c00b0211022e0058393074d01d617582e9048e001411c406b839206e2026c471088222d201cc021117d00de13382488017180c01b800b009a00e405d806b04aa1aa407b84b708f2044a01bc06b04aa00dc124871a809b00e401b841d020602940268135037a002c18782a911da11dc045845f00ea034c048839701250296005830f00d6095401c831905360e7c0f140a3826a052a049c0930116034c0cd81908123024c051809103d900de0a48036814311741294037814a00dc00580ff033200e414c806b04aa034c187839f0142036c3914037806e002c0358255049203d435440a580d603fc081841d033a0a1c14281cd034e06fc052817d083e041c0ff8174814b0b54389800b014a00dc0358255083e041c067817d02be05d409d829f03b611fc10084b509da00e41f080f701aa0b220abc255049103fe005830f007200ac035825505361d741cf81330ea21d2c385847507d20e1422140f7861a00b443640d58e6e0a8c398406b83c218ac03581e105aa03dc07f80d50462072415c40ff81ee078415d81570ca903de0f080f701fe0b5416b82bb01ca08c40f5840a85af078430342bb8832104c1fe42b991ba1a22118c663056e1992035c23103c20b5403540d581aa1742118c1e10bda08c420c84130bc2138443a423183c20b5411886870d020aec2f64231846217bc15b85ea84630ae41608684842f021c08241ed81b61c9200ac00d0029078e3ae870a83c307840f1876304ae1d2a0f1c26304ba1cc20f0c2d505ae12140f0874b04d21af20f0c26304ca1b2a07ec2bd04e103d647b846f08f611140d381cc807702b4057803a802715c400981eb10ea) (ReplayFast.packedGroup 6 0xc40a5409388f6123414888d2810701bc04187cd11cd02463eb87db030a1f62042c6370b7e072430e407f823604542dd407b864a0b2201ac277006901b61be809280b307ac0744035812606240e840238b421644011859e805b11d4175844280330fa41f7882c802f008428f4011853e079c1f5400b802207ec00b839703fa064c00c818f04260fdc1fa8369006a002c0da814a802f00441cb81fd03f6064c0c7801700320fdc1fa80590362002c048802d00da0eb40b0406d872e04a4170402d82e600b41c74059802207ec1cb81fd032604a40c780b3075a016404d801902de055202cc397025200d40de814d02e100461d68010805b0d9403d4011802210e415a802d0a7223d2016c01101e2231406a8183037d0046074801102fa09ac0368169118a021402c8397025201fc07888c5010a0044135806d00b210940be816b04aa01841cb83a30a72063c29880970742042c0e0827d005a0b7c0dc84f908b202b409f866711c61692056c66b11c616a2016c207074602b40ed8389094e10241da845b093a1a2c01685aa815b19a4336866102ea169c33a85cd06b601c405783b50416031c1e780ac80db05f404283970252039405a806c80230e5c09480110f920ad40be816900ff054c1478126802323141cb80f100fe01541c58155002205a40ca829d033206f203fc085118a0e5c062839700fe0e5202cc2b502b5000e0018058817b000c07740ad800614d2054c00306f501ce0018468806b0fdc1fa8092805b01c41398081047e0184136867e8047161c0e380ad0232165401185a3005a01cc2318035017a026406d83d280e716542518542806b1244290858f03fa0542016c1c707ce0d8c0f584f7092214840a8858e8047071c2c780230b3a0adc1f3836303d613dc248852102a1008e0e384c10132032c01682b100460a342cd81e106c500b61ef859303de0f4a011c4c10132032c158828d0b3601cc47083ed0432137a001c003031a1d0c36980230e6a17640fc84d480071a9c001830d005a11dc25a81bb045500b615486a080071d5c00180230d5a000c0118735043a06da011c2990045000e00186d30006176426784bb05a61d0c28186a68007000c256843f099a176401a4003859e0b4401685d90526000c37282a50db900b626784bb005a00d60db86a0805b135423c831b055100a61a0862a804700a40168023042200d408182110eaa02a43ad40358422087c36e402983d200a410882cf059a1aec3a4873b07d2088c397803509ce08b201ac0290d7608443a4873b04461cbc1f481e9059e0b3401a822d858e033c07d403589da146c108843f0e921cec016872905a60b4401a823d05d214a2016c02d0d4d088e12e8244805b1abc1088223005a02a43594223842200bc10fc0a90dc907a60f4808700521a720f4c02903d2087a054c317015107a601181e8843f021c35d4103836e21cc08141e9810e084418b80290d921b04054c26301520b0a0ddc6af04c61aca012c0d9004a13c2014c21f042206ec014831103d1087e0dd8211043e1cec161838d09dd06ee3a4876d04220b3c16681bb04ca12cc27582c501b21b9210fc2690e750846108877a843b10fc25688de84231d3c0c28770836f0b4c1688035046d06ce0db81b3029507d618a88ab025d0586009817d02c20b8a0b8c17102f904060be80b586de02d203fc17d03960402006c07f0019024603f8090801701fc005419180fe064204bc07f012d074603f8250813f01fc04f40eb80fe03aa06ac07f01a9024e03f809282ff01fc009887901aa0c4a0a8c1ad02fe088a000c1d1062a0fbc19e81f50932126c240847502a20004099420f8fba083c3f082630fbd083e12487dc806301fc018420986ce0c1a0f6c1df108904c61e181a680ff04c403f806103d907e623c88f683db0bcc12441e9825e11dc25a821e83c709a43e1405180a20a2a066c39d019a1f020efc1df04b2097441f41df9076098c42640e382f6235a052c0e30149076e31482fc835305bc0be41a78fd61fc40d382490fd501f601a802100fa04bc29685f9009a0454237842d08ca16da0d3c2630fdd06064078847070e1f9a0bac24b0ce105be0b4814a82db08341048610820b108445a850311de06a4021404d861e013447b40fb84d6003a036c06d03d903ce040824d0149037e076821c818b04140c940b5828605d2055c17d02de052a054c4b110d90276079878880a305ec02840998b5a17742ed806b0bad02460ef816c811309fc324408588220c02005c0930362002a03ec0210a55006e217801a80bb0d7412d4031837e00c40e081cb02f60e6410384e30512006c02e81170c3d017610384e300360bc430f84a305f900c601881cb037d00c60508087011205dc042828703820a0c1cd81eb03b60d74103811300fa027405481fd03f2014c11f817b09c6076c1ae807d05360a3404c805d03c6024405580b501be00c415f80c501f6060417b40a9866a0d440d380a90546187a06fc20f0c6a037c0f44207852e188a102c2ed05ca0d62101c3f9113a08b20f1c3710bb5076e0bd85c30c7a190c1e98620834f1e94425846710a506161318248827704ec3df87cf04c61f2a09dc13b108a0994429413b84d2099c41f40a18382081a02ec05d05560282091c08f070103be1ba83e281c703b40ed40c5818a102c16f82d50cbd)))) (q (q (ReplayFast.packedGroup 6 0x1360218467022a12f428188ef116a01c41da885d08ae0202015c3e9005602b417581f4808b0e0c082404182be0042001c00300cd00ee0018078806b000c072402f8006045a014c00301f5007600180aa802b000c07a401180060102007c31f061623dc02682f908dd003606d800080070a040bc80030c3a17d4064861f023a16ec00684f9089e188a001c0a5050205e4001863501aa17ec00684a505760294197863e801b0dcc0068459098e14cc02682748007000c04c8285050205e40088487098e003c05d80b50b6204d40a581c1012e239c11f824101620acc07e80e2801f004422c828102f20bd421b80a5050205e400781b90382052c09a801504be0b6c27983d1015e16c404240158382052c09a828102f2042a007c00306e60a141408179001a189c2fb85bd06be01ac0eb850708a2003c02e82af0382028a007c01d05961bdc4734003850a0a040bc800f002a000c008845905ea018c0894003819e18d42fd85730c5600a42e0835f00b200fc22a83d1098616c43a088e704ea00ec19f804f00de000a00ac0cf014a0a040bc833108b21294137801102f20a04198845507a20dcc142846b001a18d42fd862b0052020c2d881090f06090c1aa8320802313e4092400f81aa034c03580c6801b003c008800d04aa0dcc19d835680230044007c00f10890046006825506e600441358015005e0cf4286863108f205743df401580be003412a82491009004642687ed062a003412a837300560aa41ab809508ee0ce44038451001a095404487c701b201940228158801f055c006c00d0382003c03081790069003e09d800d03820bea006c00f001a044a007c13b022500360a5817901820dfc1408015042e003c127840d00da051c01e81b5001a067c0088086818307b40ef822481431e343c881850f1d01be03780c30182038203cc0ab01d9004e135801280b3043c02c405786e6040a009c05700250036006846a805b0c54437802d115d01b61bf806c80a3092440d403182620242005c46b00a2002c018804102920c14050405180620104028819d0402034414c88e5110e08540504051863a00c4020814908d610ec028810701e201e4182827b01d60d240fb80e7039900c60bc8061038200d2011c0310045002e018800a81db00c408040a5806203b201ac0310149004e0098034822f00c40b84029806200a2083c03104110146018805081f700c41c8400d80620032055c031015503d6018836c81e700c407d40df8062037a078c0310605039e0098162802b00c400a40e38062168a06ac0310b3d034e0188586819300c42ca40c780621682062c013024d02ee018858c816b00c42cc40b180621672050c0310515025e0188596811301540ac407b8f2e1e540c2879280cf00c40d44041806205f2007c179001e05ec03081c10149003e0bd82850082003c06a82b902f20f544438061029601ec09a82570b2e17dc033861a80830224142817b001e052c0fe8227087205e40f58013008221e444e831d07aa06440838145050209e407a8875038a095a020c089050a05ec007814b002a10e40bc83f5028e0104140800d036605fa044c089033a0282044c149002610e418e8202801713a40fd800b0801021e418882b030a20ba02ec11d10fa14ca02cc0631195009e0ae812b0272009c3df405381760792018c1bf00a605dc1438059022600c409a828302f6039404c82bb015e021415f834503b1016602981490251014e02983af012d014e018805d04720164029861f02ee02c202ec0590062014c08d805d011209fc04381f10c7102260188059023601740298087011218bc15f837906ba05dc2ff40898062014c02c811b00ba021c0bb82ff0bbd021e04c82c103e6031a02ec05300ba0b5c1bc835d01690176029827f03e2187202cc11b0062026402c828700ba0d4416082950c35017614380e300b21894317806b11b101660bd828711b500c602c82a1033a00c202cc059054207ac0794059854207ac02c8087025201ec0bd80d304fe09b411f817700ba022408c887505be187422385f48113017430f85fb0c6a045c194821a80bb032430f842b086a1a4a02cc0f1010e04a403d812102f6039c02c861f022e072404480c500ba1a42062c12901e201640bb861f0392193a058c17b01ca01742fd4089846a190202cc08700b221d4094807b01e204640bb817b0112193417f86788113048404380f1023205dc0bd83530112134c3394089823202c4203835b06ba0314044864a81e3021c094807b01e1039e0fb80e681e304840bd80e50b7617040bb811f0b6603c402e4129810e05dc0bd80e507360a24141828705f612bc11f81290c3e18d41948228825304640dc8493088e1872069c17b01a5046e0bd80e481e70c9c2e040d381ca03cc069410b815e059c0424103886a138c31140ff86fe10ea079c88306a221d431240e381c616f201cc30f054e00e2078c1eb01ce091a06ac8c501a903be1db81c701fd03a609c815d11d21f9a072c6210c7a190c03585c281c3144c241816480d3066c03440cb868e032a052c0a50612081c1cd806f01e6116427c84a503aa0cbc30f40cb8efe07fc3d2402f862a21aa00bc02f002d0036070800c817b0ddc05e40c7855a096a062c2bd09c902d60bb85f481670f0c25e40af892e17f2056c4fb09e1026e01586ec812f) (q (ReplayFast.packedGroup 5 0x6a006c025000e052400b811108de11ec008815f0a4e1fcc04784730a1600240058019062a00343fc805507de07d410282e705d6053a006c1bf000e002c0d183a3004a00240308017022211c42208477089a11bc21f831503820134419880b001a200a00cc0190fe9002e004800b04aa06fc0ce8025002e04440a4801102be00c4237847b0a4e00aa012c7e7002e0444237847b029200643e84009831a00243be8785000e1e2c047802500f6035c1c04009806e07040df8025000e068c1d1802d004a00240038829101a03740914009802e044423b80d904d2002201bc017022211bc23d81490f7e00643d6402d862a1f9c03e87e2804b0094016879f006e1e02016c065037e06740168149002e0444237848d062a001c3df87fb0302203c01981cf011e012441d80110f82057c031402d8fce00dc3d44025804a032c0df8025005a067400b811108ee12d407b8066804b00b40a481bf033a005c08884730a1611dc25a846f08f6004401a815f0a4e00941a78039030a099c3d7403980721fe429187ac804b08bc03587f9004a1ffa01cc1e3108500b60a48017022211dc25a846f08f600440af802d0f0a06143c3402d8a4e1f441cf822e804711bc23d80198082149a007c801008e2072003c1bf0022003c00381cb029206640c6815f0802008c01a80570a4a005c099846f08f6070401c8289040e006c00c808b007e0bc430f84a301bd001e008814b028205bc0af800f009e001c1d1802d0b76034c03f810d0b8a016c1c4402d8a4a0634074847708be11bc240801702da070c04e80a101222074446885f016e02e40468005009601cc296400780f6083c043818d000e204a007c00f033606fa007c02d037e052c0078029005e00440b7814300d207dc0c581dd01e60172015c7f900561ffa01cc13d106d00c6423802b107d003e007802d832e06fa007c18d026e005c099806f005a00c409b813308e2110423b844d08de10fc40e881f0f66205427e82610442003c0228466805b005c0378137025e11c422084750a1e11bc018881d103e1ecc40a8051005a00e411088b5063e0e941a6403188ea143c23b844d00621f9c00f883480df02843d1879f01661e62036c77d0f42011c3c4406b8f8600ac3de40678efa1e843c287a3004a1e72018c007034e00c401c406582760922031c84500c61efa00dc6170b8e190400d864480c72234402402584d2009202fc19f037d01761a5831d018901660d081be809f06940df403f835e0edc10682dd09ea146427b85210922118c2798433038e06b405f82d901de0f1c1c2808f007e0cb4293847f08fa117c287848f014e0ea40c380bd01f1) (ReplayFast.packedGroup 3 0x11bc240801102be05bc005801f0d46001442f8802801700040b7815f004204ac238844108ee1134237843f09020e8c40d800f009a2052004c0010042052c0958477089a024401481c300861f8a000c18d00021e8401081490a4a21143fe8023026500060c6800b0f3a06fc00b811108ea143c004800b001a1e140ce807b0032001c3c5809b01b61e6c00080cd0f110066135879d01361e6a006c0070f161e8c1c285290f39002e0c6800b000e009400b811108de123418a8149001a021c39f880f0ff6023c01980930356004401a815f00ae08ec1748323030e074c054400d837e002c00381a3039600341d7803506a2))) (q (ReplayFast.packedGroup 2 0x40a58135001602843cc826b044222d418f879b0f3a0ddc199833b097e0f0417783e500ea01dc282878900070004001400b800a032c000814b004e11bc2408005049200440af816900d90026000800700b100160c68001000e001440887e900a62072002c18d0002001c02c8009062a00840958477089a) (q (ReplayFast.packedGroup 1 0x11ac0df81fd00060074017803b013e03fc00a803d0762004a002c00504aa09243d08315025a11c422084730a1611bc25c843f0902095412480050f3e) (ReplayFast.packedGroup 0 0x2001c02f8001000a00240a5800b042e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12866 : (runProg 6 (evenMask 217) (s12866,get4 s12866 0) p12866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h44 h74 h82 h84 h86 h88 h96 h100 h104 h106 h108 h110 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s12866 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7424 u98 98),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1548 u86 86) u96 96),(R (R Z3228 u110 110) u118 118),(R (R (R Z5327 u22 22) u26 26) u86 86)⟩,⟨(R (R Z377 u24 24) u40 40),(R u104 (R u100 Z2062 100) 104),Z3517,(R Z5807 u112 112)⟩,⟨(R u79 Z751 79),(R u113 Z2535 113),Z3765,Z6292⟩,⟨Z1247,Z2912,(R Z4692 u107 107),(R (R Z6728 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z7663 u110 110),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3261 127),(R (R (R Z5370 u22 22) u86 86) u96 96)⟩,⟨(R Z481 u42 42),(R Z2212 u44 44),Z3615,(R (R Z5959 u68 68) u74 74)⟩,⟨(R u79 Z786 79),(R u49 Z2598 49),Z3860,(R Z6494 u98 98)⟩,⟨(R (R Z1338 u74 74) u82 82),(R u113 Z2958 113),(R (R (R Z4797 u22 22) u86 86) u124 124),(R (R (R Z6846 u68 68) u98 98) u118 118)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z7764 u98 98) u110 110) u118 118),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1873,Z3320,(R (R (R Z5414 u22 22) u86 86) u112 112)⟩,⟨(R u15 Z619 15),Z2364,Z3665,(R Z6087 u110 110)⟩,⟨(R u84 Z948 84),(R u113 Z2738 113),(R (R (R Z4059 u22 22) u76 76) u86 86),(R (R Z6558 u98 98) u116 116)⟩,⟨Z1394,Z3080,(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R (R Z6999 u98 98) u118 118)⟩⟩,⟨⟨Z247,Z1934,Z3420,(R (R Z5659 u96 96) u112 112)⟩,⟨Z711,(R u49 Z2509 49),Z3735,(R (R Z6158 u74 74) u116 116)⟩,⟨Z1141,(R u127 Z2834 127),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z6620 u116 116)⟩,⟨Z1494,Z3177,(R Z5139 u96 96),(R (R Z7126 u74 74) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7586 u118 118),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u63 (R u15 Z1563 15) 63),(R u63 Z3241 63),(R (R (R (R Z5336 u22 22) u26 26) u86 86) u112 112)⟩,⟨(R u104 (R u88 Z399 88) 104),(R u104 (R u100 Z2075 100) 104),Z3542,(R Z5816 u124 124)⟩,⟨(R u79 Z757 79),(R u113 Z2540 113),Z3811,(R Z6410 u98 98)⟩,⟨Z1265,(R u49 Z2927 49),(R (R Z4740 u76 76) u96 96),(R (R Z6783 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7693 u98 98) u110 110),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u113 (R u65 Z1705 65) 113),(R u63 Z3267 63),(R (R Z5385 u22 22) u86 86)⟩,⟨(R (R Z485 u26 26) u42 42),Z2319,Z3619,(R (R Z5992 u68 68) u98 98)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2635 113),Z3866,(R (R Z6535 u98 98) u99 99)⟩,⟨Z1343,(R (R Z2990 u26 26) u42 42),(R (R Z4857 u96 96) u124 124),(R (R Z6898 u74 74) u116 116)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7768 u98 98) u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1896,Z3327,(R Z5455 u96 96)⟩,⟨(R u79 Z647 79),(R Z2373 u42 42),Z3686,(R Z6095 u118 118)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R u113 Z2745 113),(R (R Z4126 u22 22) u86 86),(R (R Z6563 u98 98) u118 118)⟩,⟨Z1413,Z3124,(R (R Z4970 u26 26) u76 76),(R Z7014 u118 118)⟩⟩,⟨⟨(R Z296 u86 86),Z1944,Z3464,(R (R Z5728 u96 96) u112 112)⟩,⟨(R (R Z722 u74 74) u110 110),(R u49 Z2515 49),Z3745,Z6236⟩,⟨(R u88 Z1156 88),(R u127 Z2846 127),(R (R Z4282 u22 22) u86 86),(R (R Z6692 u110 110) u116 116)⟩,⟨Z1499,Z3194,(R Z5147 u96 96),(R (R (R Z7135 u74 74) u98 98) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7595 u98 98) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3250 127),(R (R (R Z5341 u22 22) u86 86) u96 96)⟩,⟨(R u1 Z415 1),Z2099,Z3575,(R (R Z5869 u112 112) u124 124)⟩,⟨(R u15 Z761 15),(R u49 Z2546 49),Z3826,Z6428⟩,⟨Z1285,(R u113 Z2940 113),(R (R Z4786 u22 22) u86 86),(R (R Z6827 u68 68) u118 118)⟩⟩,⟨⟨⟨Z88,(R (R Z7730 u116 116) u118 118),Z88,Z88⟩,(R (R Z1736 u36 36) u42 42),(R u63 Z3271 63),(R (R (R Z5391 u22 22) u86 86) u107 107)⟩,⟨(R u15 Z531 15),(R Z2344 u110 110),Z3635,(R (R Z6018 u68 68) u116 116)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z2670 u20 20) u36 36),Z3880,(R Z6540 u98 98)⟩,⟨Z1371,(R u106 Z3011 106),(R (R Z4917 u76 76) u112 112),Z6960⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7815 u116 116) u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1922,Z3378,(R (R Z5517 u26 26) u112 112)⟩,⟨Z677,(R u63 (R u15 Z2420 15) 63),Z3701,(R (R Z6130 u74 74) u98 98)⟩,⟨(R (R Z1048 u17 17) u22 22),Z2767,(R (R Z4255 u22 22) u86 86),(R Z6568 u98 98)⟩,⟨Z1452,(R u127 Z3151 127),(R Z5024 u76 76),(R (R Z7058 u74 74) u98 98)⟩⟩,⟨⟨(R u15 Z309 15),Z1990,Z3489,(R (R Z5743 u96 96) u112 112)⟩,⟨(R u79 Z743 79),(R u113 Z2526 113),Z3756,(R Z6260 u99 99)⟩,⟨(R u88 Z1162 88),(R u127 Z2852 127),(R (R (R Z4298 u22 22) u86 86) u112 112),(R Z6699 u110 110)⟩,⟨Z1510,Z3200,(R (R (R Z5313 u22 22) u26 26) u86 86),(R (R Z7172 u74 74) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7648 u98 98) u110 110),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1629,(R u127 Z3255 127),(R (R (R Z5359 u22 22) u86 86) u112 112)⟩,⟨(R u65 Z447 65),(R u108 (R u106 Z2165 106) 108),Z3598,(R Z5915 u98 98)⟩,⟨(R u15 Z765 15),(R u49 (R u18 Z2550 18) 49),Z3847,(R Z6454 u98 98)⟩,⟨Z1318,(R u113 Z2952 113),(R (R Z4791 u22 22) u86 86),(R (R (R Z6839 u68 68) u98 98) u99 99)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7744 u98 98) u110 110),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1788 u36 36),(R u127 Z3292 127),(R (R Z5396 u22 22) u86 86)⟩,⟨Z576,Z2352,Z3642,(R Z6062 u98 98)⟩,⟨Z935,Z2700,Z3886,(R (R Z6554 u98 98) u110 110)⟩,⟨Z1389,(R u63 Z3037 63),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z6980 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z1930,Z3395,(R (R Z5537 u26 26) u96 96)⟩,⟨Z689,(R (R Z2476 u40 40) u44 44),Z3719,(R Z6140 u74 74)⟩,⟨(R Z1072 u86 86),(R Z2778 u22 22),(R (R Z4262 u22 22) u86 86),(R (R Z6592 u99 99) u116 116)⟩,⟨Z1471,(R u127 Z3162 127),(R (R Z5083 u22 22) u86 86),(R (R Z7114 u74 74) u110 110)⟩⟩,⟨⟨(R u79 Z346 79),(R u104 Z2007 104),Z3496,(R Z5751 u96 96)⟩,⟨(R u79 Z747 79),(R u113 Z2531 113),Z3761,(R Z6280 u110 110)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z2883 u24 24) u40 40),(R (R (R Z4306 u22 22) u86 86) u124 124),(R Z6708 u116 116)⟩,⟨Z1533,(R (R Z3224 u110 110) u118 118),(R (R Z5319 u22 22) u86 86),(R (R Z7358 u98 98) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7444 u98 98) u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1550 u86 86) u96 96),(R (R Z3229 u110 110) u118 118),(R (R (R Z5328 u22 22) u26 26) u86 86)⟩,⟨(R (R Z378 u24 24) u40 40),(R u104 (R u100 Z2063 100) 104),Z3524,(R Z5809 u124 124)⟩,⟨(R u79 Z753 79),(R u113 Z2536 113),Z3774,(R Z6310 u98 98)⟩,⟨Z1248,(R u49 Z2920 49),(R Z4704 u124 124),(R (R Z6729 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7665 u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3263 127),(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124)⟩,⟨(R (R Z482 u26 26) u42 42),Z2300,Z3616,(R Z5978 u68 68)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R u49 Z2607 49),Z3861,(R Z6496 u98 98)⟩,⟨(R (R Z1339 u74 74) u82 82),Z2965,(R (R Z4798 u22 22) u86 86),(R (R Z6847 u68 68) u98 98)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z7765 u98 98) u110 110),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1874,Z3324,(R (R (R Z5415 u22 22) u86 86) u124 124)⟩,⟨(R u15 Z621 15),(R Z2369 u42 42),Z3680,(R Z6088 u110 110)⟩,⟨(R u84 Z950 84),(R u113 Z2739 113),(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R Z6559 u98 98) u116 116)⟩,⟨Z1400,Z3086,(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z7000 u98 98)⟩⟩,⟨⟨Z262,Z1941,Z3434,(R Z5720 u96 96)⟩,⟨(R (R Z719 u74 74) u110 110),(R u49 Z2511 49),Z3737,(R (R Z6160 u74 74) u116 116)⟩,⟨Z1142,(R u127 Z2837 127),(R (R (R Z4271 u22 22) u86 86) u96 96),(R Z6624 u118 118)⟩,⟨Z1495,Z3182,(R (R Z5142 u96 96) u107 107),(R (R (R Z7128 u74 74) u98 98) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z7588 u98 98) u99 99),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,(R u63 (R u15 Z1569 15) 63),(R u63 Z3247 63),(R (R (R (R Z5338 u22 22) u26 26) u86 86) u124 124)⟩,⟨Z406,(R (R u104 Z2080 104) u112 112),Z3543,(R (R Z5824 u107 107) u112 112)⟩,⟨Z758,(R u49 Z2542 49),Z3813,(R Z6412 u98 98)⟩,⟨Z1268,(R u49 Z2929 49),(R (R Z4747 u76 76) u112 112),(R (R Z6808 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z7694 u98 98) u116 116),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,(R (R Z1733 u36 36) u42 42),(R u63 Z3268 63),(R (R (R Z5386 u22 22) u86 86) u112 112)⟩,⟨Z512,Z2339,Z3620,(R (R Z5996 u68 68) u99 99)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z2645 u99 99) u116 116),Z3868,(R (R Z6536 u98 98) u99 99)⟩,⟨Z1356,(R u106 Z2997 106),(R (R Z4890 u107 107) u112 112),Z6921⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z7792 u99 99) u110 110) u118 118),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1918,Z3352,(R Z5456 u96 96)⟩,⟨(R u79 Z648 79),Z2401,Z3688,(R Z6096 u118 118)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R Z2750 u118 118),(R (R Z4128 u22 22) u86 86),(R (R Z6564 u98 98) u118 118)⟩,⟨(R u84 Z1422 84),(R u63 Z3127 63),(R (R Z4985 u76 76) u107 107),(R (R Z7031 u110 110) u116 116)⟩⟩,⟨⟨(R Z297 u86 86),(R u104 Z1954 104),Z3465,(R (R Z5730 u96 96) u124 124)⟩,⟨(R (R Z723 u74 74) u110 110),(R u49 Z2518 49),Z3746,Z6244⟩,⟨(R u88 Z1158 88),(R u127 Z2847 127),(R (R (R Z4290 u22 22) u86 86) u107 107),(R (R Z6694 u110 110) u118 118)⟩,⟨Z1500,Z3195,Z5160,(R (R Z7136 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7633 u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z3251 127),(R (R (R Z5348 u22 22) u86 86) u112 112)⟩,⟨(R u1 Z423 1),(R Z2105 u42 42),Z3578,(R Z5870 u112 112)⟩,⟨(R u15 Z762 15),(R u49 Z2547 49),Z3830,(R Z6438 u116 116)⟩,⟨Z1286,(R u113 Z2943 113),(R (R Z4787 u22 22) u86 86),(R (R Z6829 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7737 u98 98) u99 99) u110 110),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1737 u42 42),(R u63 Z3272 63),(R (R Z5392 u22 22) u86 86)⟩,⟨(R u79 Z550 79),(R Z2345 u110 110),Z3637,(R (R Z6023 u68 68) u118 118)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z2671 u20 20) u36 36),Z3881,(R Z6546 u98 98)⟩,⟨Z1377,(R Z3013 u124 124),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z6972 u98 98)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z7849 u110 110) u116 116) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1923,Z3380,(R (R Z5521 u26 26) u96 96)⟩,⟨Z678,(R u63 (R u15 Z2421 15) 63),Z3703,(R (R Z6131 u74 74) u98 98)⟩,⟨Z1064,Z2774,(R (R (R Z4258 u22 22) u26 26) u86 86),(R Z6580 u99 99)⟩,⟨Z1454,(R u127 Z3152 127),(R Z5028 u76 76),(R (R Z7066 u74 74) u118 118)⟩⟩,⟨⟨(R u15 Z315 15),(R Z2001 u40 40),Z3491,(R Z5744 u96 96)⟩,⟨(R u79 Z744 79),(R u113 Z2528 113),Z3758,Z6264⟩,⟨(R u88 Z1165 88),Z2859,(R (R (R Z4299 u22 22) u86 86) u112 112),(R (R Z6702 u116 116) u118 118)⟩,⟨Z1516,Z3201,(R (R Z5315 u22 22) u86 86),(R Z7322 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7649 u98 98) u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1630 u24 24),(R u127 Z3257 127),(R (R (R Z5364 u22 22) u86 86) u96 96)⟩,⟨(R u65 Z449 65),(R (R u106 (R (R Z2187 u74 74) u98 98) 106) u110 110),Z3602,(R Z5942 u116 116)⟩,⟨(R u15 Z766 15),(R u49 (R u18 Z2551 18) 49),Z3848,(R Z6456 u98 98)⟩,⟨Z1321,(R u113 Z2953 113),(R (R (R Z4793 u22 22) u86 86) u107 107),(R (R Z6840 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7745 u98 98) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1789 u36 36),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R (R Z5404 u22 22) u86 86) u107 107) u112 112)⟩,⟨Z579,Z2358,Z3644,(R Z6063 u98 98)⟩,⟨(R (R Z939 u17 17) u20 20),(R u49 Z2706 49),(R (R Z3986 u22 22) u86 86),(R (R Z6555 u98 98) u110 110)⟩,⟨Z1390,(R u127 Z3057 127),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R Z6993 u98 98)⟩⟩,⟨⟨(R u65 Z233 65),Z1931,Z3397,(R (R (R Z5538 u26 26) u96 96) u112 112)⟩,⟨Z690,(R Z2477 u44 44),Z3721,(R Z6148 u74 74)⟩,⟨(R Z1074 u86 86),(R u63 Z2814 63),(R (R Z4263 u22 22) u86 86),(R (R Z6595 u99 99) u118 118)⟩,⟨Z1478,(R u127 Z3164 127),(R (R (R Z5084 u22 22) u86 86) u112 112),(R (R Z7116 u74 74) u118 118)⟩⟩,⟨⟨Z349,(R Z2029 u99 99),Z3498,(R (R Z5752 u96 96) u124 124)⟩,⟨(R u79 Z748 79),(R u113 Z2532 113),Z3762,(R Z6284 u116 116)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z2884 u24 24) u40 40),(R (R (R Z4307 u22 22) u86 86) u124 124),(R Z6711 u118 118)⟩,⟨Z1536,(R Z3225 u118 118),(R (R (R Z5323 u22 22) u86 86) u112 112),(R (R Z7359 u98 98) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7450 u98 98) u116 116),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1552 u86 86) u96 96),(R u63 Z3234 63),(R (R (R (R Z5329 u22 22) u26 26) u86 86) u96 96)⟩,⟨(R u104 (R u88 Z389 88) 104),(R u104 (R u100 Z2068 100) 104),Z3536,Z5810⟩,⟨(R u79 Z754 79),(R u113 Z2537 113),Z3794,(R Z6312 u98 98)⟩,⟨(R (R Z1259 u17 17) u26 26),(R u49 Z2921 49),(R Z4732 u124 124),(R (R (R Z6738 u68 68) u74 74) u98 98)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7683 u110 110) u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u49 (R u1 Z1679 1) 49),Z3264,(R (R (R Z5372 u22 22) u86 86) u96 96)⟩,⟨(R (R Z483 u26 26) u42 42),Z2304,Z3617,(R (R Z5990 u68 68) u98 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u49 Z2610 49),Z3863,Z6512⟩,⟨(R (R Z1340 u74 74) u82 82),Z2966,(R (R Z4853 u96 96) u107 107),(R (R (R Z6879 u68 68) u110 110) u118 118)⟩⟩,⟨⟨⟨Z194,(R (R (R Z7766 u98 98) u116 116) u118 118),Z194,Z194⟩,Z1892,Z3325,(R (R (R Z5417 u22 22) u86 86) u124 124)⟩,⟨(R u15 Z622 15),(R Z2370 u42 42),Z3682,(R Z6092 u116 116)⟩,⟨(R u84 Z952 84),(R u113 Z2743 113),(R Z4104 u76 76),(R (R Z6560 u98 98) u116 116)⟩,⟨Z1401,(R Z3094 u44 44),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R Z7012 u110 110)⟩⟩,⟨⟨(R Z272 u22 22),Z1942,Z3437,(R Z5724 u96 96)⟩,⟨(R (R Z720 u74 74) u110 110),(R u49 Z2512 49),Z3741,(R (R Z6163 u74 74) u118 118)⟩,⟨(R Z1153 u24 24),(R u127 Z2840 127),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z6664 u116 116)⟩,⟨Z1496,Z3185,(R (R Z5144 u96 96) u112 112),(R (R (R Z7133 u74 74) u98 98) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7593 u98 98) u110 110),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3248 127),(R (R (R Z5339 u22 22) u26 26) u86 86)⟩,⟨(R u1 Z411 1),Z2083,Z3553,(R Z5828 u112 112)⟩,⟨(R u15 Z759 15),(R u49 Z2544 49),Z3817,(R Z6414 u99 99)⟩,⟨Z1282,(R u49 Z2930 49),(R (R Z4784 u22 22) u86 86),(R (R Z6819 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7696 u98 98),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1734 u36 36) u42 42),(R u63 Z3269 63),(R (R (R Z5388 u22 22) u86 86) u124 124)⟩,⟨(R u15 Z518 15),(R Z2342 u110 110),Z3632,(R Z6007 u68 68)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),Z2658,Z3874,(R Z6538 u98 98)⟩,⟨Z1364,(R u106 Z3008 106),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z6922 u98 98)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7812 u110 110) u116 116),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1919,Z3357,(R Z5463 u96 96)⟩,⟨(R u79 Z660 79),(R u63 (R u15 Z2411 15) 63),Z3697,(R Z6106 u74 74)⟩,⟨Z1038,Z2755,(R Z4184 u124 124),(R Z6566 u98 98)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R u63 Z3128 63),(R (R (R Z5008 u76 76) u96 96) u112 112),(R (R Z7032 u110 110) u118 118)⟩⟩,⟨⟨(R Z299 u86 86),(R (R (R Z1975 u98 98) u110 110) u118 118),Z3467,(R (R (R Z5739 u96 96) u107 107) u112 112)⟩,⟨(R u15 Z741 15),(R u49 Z2519 49),Z3747,(R Z6254 u98 98)⟩,⟨(R u88 Z1159 88),(R u127 Z2849 127),(R (R Z4294 u22 22) u86 86),(R (R Z6695 u110 110) u118 118)⟩,⟨Z1503,Z3196,(R Z5161 u112 112),(R (R Z7149 u74 74) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7643 u98 98) u99 99),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z3253 127),(R (R (R Z5350 u22 22) u86 86) u124 124)⟩,⟨(R u1 Z426 1),(R Z2108 u42 42),Z3589,(R Z5882 u74 74)⟩,⟨(R u15 Z763 15),(R u49 (R u18 Z2548 18) 49),Z3831,(R Z6440 u116 116)⟩,⟨Z1287,(R u113 Z2946 113),(R (R (R Z4788 u22 22) u86 86) u96 96),(R (R Z6835 u68 68) u110 110)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z7738 u98 98) u99 99) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1783,(R u63 Z3273 63),(R (R (R Z5393 u22 22) u86 86) u112 112)⟩,⟨(R (R Z562 u76 76) u107 107),Z2350,Z3639,(R Z6032 u74 74)⟩,⟨Z917,(R (R Z2672 u20 20) u36 36),Z3884,(R Z6547 u98 98)⟩,⟨Z1382,(R u63 Z3024 63),(R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86),Z6974⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7852 u116 116) u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1924,Z3392,(R (R Z5533 u26 26) u96 96)⟩,⟨Z684,(R u127 (R u79 Z2443 79) 127),Z3706,(R (R Z6132 u74 74) u98 98)⟩,⟨(R Z1070 u86 86),(R Z2775 u22 22),(R (R (R Z4259 u22 22) u26 26) u86 86),(R (R Z6587 u99 99) u110 110)⟩,⟨Z1464,(R u127 Z3153 127),(R (R (R Z5074 u22 22) u26 26) u86 86),(R (R Z7072 u74 74) u98 98)⟩⟩,⟨⟨(R u15 Z318 15),(R Z2002 u40 40),Z3493,(R (R Z5747 u96 96) u112 112)⟩,⟨(R u79 Z745 79),(R u113 Z2529 113),Z3759,Z6272⟩,⟨Z1181,Z2860,(R (R (R Z4300 u22 22) u86 86) u112 112),(R (R Z6704 u116 116) u118 118)⟩,⟨(R (R Z1525 u22 22) u26 26),Z3210,(R (R (R Z5316 u22 22) u86 86) u96 96),(R Z7343 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7650 u98 98) u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1631 u24 24),(R u127 Z3258 127),(R (R (R Z5365 u22 22) u86 86) u96 96)⟩,⟨(R u65 Z450 65),Z2203,Z3613,(R Z5955 u68 68)⟩,⟨(R u15 Z767 15),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118),Z3854,(R Z6460 u99 99)⟩,⟨Z1327,(R u113 Z2955 113),(R (R Z4794 u22 22) u86 86),(R (R (R Z6844 u68 68) u98 98) u110 110)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7746 u98 98) u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1791,Z3317,(R (R (R Z5412 u22 22) u86 86) u112 112)⟩,⟨(R Z588 u44 44),Z2362,Z3649,(R Z6064 u98 98)⟩,⟨(R (R Z940 u17 17) u20 20),(R u49 Z2707 49),(R Z4052 u76 76),(R (R Z6556 u98 98) u110 110)⟩,⟨Z1392,(R u127 Z3062 127),(R (R (R Z4943 u22 22) u76 76) u86 86),(R (R Z6997 u98 98) u110 110)⟩⟩,⟨⟨(R u65 Z238 65),Z1932,Z3417,(R (R Z5555 u26 26) u112 112)⟩,⟨Z691,(R Z2478 u40 40),Z3722,(R (R Z6155 u74 74) u110 110)⟩,⟨Z1075,(R u63 Z2815 63),(R (R Z4266 u22 22) u86 86),(R Z6598 u99 99)⟩,⟨Z1480,(R u127 Z3165 127),(R (R (R Z5086 u22 22) u86 86) u124 124),(R (R Z7118 u74 74) u98 98)⟩⟩,⟨⟨Z353,(R u104 (R u100 Z2057 100) 104),Z3503,Z5791⟩,⟨(R u79 Z749 79),(R u113 Z2533 113),Z3763,(R Z6286 u118 118)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R u104 (R u88 Z2895 88) 104),(R (R (R Z4308 u22 22) u86 86) u124 124),(R (R Z6721 u68 68) u98 98)⟩,⟨Z1545,(R Z3226 u110 110),(R (R (R Z5325 u22 22) u86 86) u124 124),(R (R Z7360 u98 98) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7465 u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1553,(R u63 Z3238 63),(R (R (R Z5331 u22 22) u26 26) u86 86)⟩,⟨(R u104 (R u88 Z395 88) 104),(R u104 (R u100 Z2069 100) 104),Z3540,(R Z5813 u112 112)⟩,⟨(R u79 Z755 79),(R u113 Z2538 113),Z3799,(R Z6340 u116 116)⟩,⟨(R (R Z1260 u17 17) u26 26),(R u49 Z2926 49),(R (R (R Z4735 u22 22) u76 76) u86 86),(R (R (R Z6744 u68 68) u74 74) u110 110)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z7685 u116 116) u118 118),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3265 63),(R (R Z5382 u22 22) u86 86)⟩,⟨(R (R Z484 u26 26) u42 42),Z2318,Z3618,(R (R Z5991 u68 68) u98 98)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2633 113),Z3864,(R (R Z6534 u98 98) u99 99)⟩,⟨Z1341,(R (R Z2989 u26 26) u42 42),(R (R Z4855 u96 96) u112 112),(R Z6885 u74 74)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7767 u98 98) u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1894,Z3326,(R (R Z5420 u26 26) u96 96)⟩,⟨(R u15 Z634 15),(R Z2371 u42 42),Z3684,(R Z6094 u118 118)⟩,⟨Z969,(R u113 Z2744 113),(R Z4120 u76 76),(R (R Z6562 u98 98) u118 118)⟩,⟨Z1404,(R Z3096 u44 44),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z7013 u116 116)⟩⟩,⟨⟨(R Z294 u86 86),Z1943,Z3463,(R (R Z5726 u96 96) u107 107)⟩,⟨(R Z721 u110 110),(R u49 Z2514 49),Z3742,(R (R Z6164 u74 74) u118 118)⟩,⟨(R Z1154 u24 24),(R u127 Z2841 127),(R (R Z4278 u22 22) u86 86),(R (R Z6690 u110 110) u116 116)⟩,⟨Z1497,Z3191,(R (R Z5146 u96 96) u124 124),(R (R (R Z7134 u74 74) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7594 u98 98) u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3249 127),(R (R Z5340 u22 22) u86 86)⟩,⟨(R u1 Z414 1),Z2095,Z3559,(R (R Z5853 u107 107) u112 112)⟩,⟨(R u15 Z760 15),(R u49 (R u18 Z2545 18) 49),Z3823,(R Z6416 u99 99)⟩,⟨Z1283,(R u49 Z2932 49),(R (R (R Z4785 u22 22) u26 26) u86 86),(R (R Z6825 u68 68) u110 110)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z7727 u110 110) u116 116),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R Z1735 u36 36),(R u63 Z3270 63),(R (R Z5389 u22 22) u86 86)⟩,⟨(R u15 Z519 15),(R Z2343 u110 110),Z3633,(R (R Z6015 u68 68) u110 110)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z2669 u20 20),Z3875,(R Z6539 u98 98)⟩,⟨Z1366,(R u106 Z3010 106),(R (R Z4910 u76 76) u96 96),(R Z6928 u110 110)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7813 u110 110) u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1920,Z3376,(R (R Z5504 u112 112) u124 124)⟩,⟨Z671,(R u63 (R u15 Z2417 15) 63),Z3699,(R Z6112 u74 74)⟩,⟨(R (R Z1046 u17 17) u22 22),Z2756,(R (R Z4254 u22 22) u86 86),(R Z6567 u98 98)⟩,⟨Z1447,(R u63 Z3140 63),(R (R Z5011 u76 76) u96 96),(R (R Z7034 u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z1989,Z3488,(R (R Z5742 u96 96) u107 107)⟩,⟨(R u79 Z742 79),(R u49 (R Z2524 u17 17) 49),Z3749,(R Z6256 u98 98)⟩,⟨(R u88 Z1161 88),(R u127 Z2850 127),(R (R Z4296 u22 22) u86 86),(R (R Z6696 u110 110) u118 118)⟩,⟨Z1504,Z3197,Z5164,(R (R Z7169 u74 74) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7644 u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1628 u24 24),(R u127 Z3254 127),(R (R Z5351 u22 22) u86 86)⟩,⟨(R u65 Z446 65),(R Z2135 u107 107),Z3596,Z5890⟩,⟨(R u15 Z764 15),(R u49 Z2549 49),Z3832,(R Z6442 u118 118)⟩,⟨Z1315,(R u113 Z2947 113),(R (R Z4790 u22 22) u86 86),(R (R Z6837 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z7739 u98 98) u99 99) u118 118),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1787 u36 36),(R u63 Z3274 63),(R (R (R Z5395 u22 22) u86 86) u124 124)⟩,⟨Z567,Z2351,Z3641,Z6040⟩,⟨Z934,(R (R Z2673 u20 20) u36 36),Z3885,(R Z6548 u98 98)⟩,⟨Z1387,(R u63 Z3025 63),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z6979 u116 116)⟩⟩,⟨⟨(R u65 Z227 65),Z1929,Z3394,(R (R Z5534 u26 26) u96 96)⟩,⟨Z688,(R u127 (R u79 Z2447 79) 127),Z3716,(R (R Z6136 u74 74) u99 99)⟩,⟨(R Z1071 u86 86),(R Z2776 u22 22),(R (R (R Z4260 u22 22) u26 26) u86 86),(R (R Z6591 u99 99) u116 116)⟩,⟨Z1465,(R u127 Z3154 127),(R (R (R Z5077 u22 22) u86 86) u96 96),(R (R Z7108 u74 74) u98 98)⟩⟩,⟨⟨(R u15 Z320 15),(R u104 Z2006 104),Z3495,(R (R Z5749 u96 96) u112 112)⟩,⟨(R u79 Z746 79),(R u113 Z2530 113),Z3760,(R Z6278 u110 110)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z2870,(R (R Z4302 u22 22) u86 86),(R Z6706 u116 116)⟩,⟨Z1532,Z3216,(R (R Z5318 u22 22) u86 86),(R Z7351 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7651 u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3260 127),(R (R (R (R Z5369 u22 22) u86 86) u96 96) u112 112)⟩,⟨(R u65 Z452 65),Z2204,Z3614,(R (R Z5958 u68 68) u74 74)⟩,⟨(R u15 Z768 15),(R u49 Z2597 49),Z3858,(R Z6482 u116 116)⟩,⟨(R (R Z1335 u74 74) u82 82),(R u113 Z2956 113),(R (R (R Z4795 u22 22) u86 86) u112 112),(R (R (R Z6845 u68 68) u98 98) u116 116)⟩⟩,⟨⟨⟨Z152,(R (R (R Z7763 u98 98) u110 110) u116 116),Z152,Z152⟩,Z1871,Z3318,(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124)⟩,⟨(R Z590 u44 44),Z2363,Z3661,(R Z6086 u110 110)⟩,⟨(R (R Z941 u17 17) u20 20),(R u49 Z2719 49),(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z6557 u98 98) u116 116)⟩,⟨Z1393,(R (R Z3068 u107 107) u124 124),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z6998 u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z1933,Z3418,(R (R Z5602 u96 96) u107 107)⟩,⟨Z705,(R (R Z2479 u40 40) u44 44),Z3724,(R (R Z6156 u74 74) u110 110)⟩,⟨Z1129,(R u63 Z2826 63),(R (R Z4267 u22 22) u86 86),(R Z6616 u110 110)⟩,⟨Z1482,(R u127 Z3166 127),Z5101,(R (R Z7124 u74 74) u110 110)⟩⟩,⟨⟨Z354,(R u104 Z2060 104),Z3505,(R (R Z5803 u107 107) u112 112)⟩,⟨(R u79 Z750 79),(R u113 Z2534 113),Z3764,(R Z6288 u118 118)⟩,⟨Z1235,(R u104 (R u88 Z2905 88) 104),(R (R Z4310 u22 22) u86 86),(R (R Z6727 u68 68) u110 110)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z3227 u110 110) u118 118),(R (R Z5326 u22 22) u86 86),(R Z7361 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12866 ok12866)

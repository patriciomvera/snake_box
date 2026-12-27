import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s38372 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 127552476479496) (lf 90117)) (node (lf 1319067) (lf 864786796906020910) (lf 14764900444) (lf 1319067)) (node (lf 963883583311200390) (lf 927836091707932700) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 860264503768612872) (lf 16577781959) (lf 16577781959))) (node (node (lf 92368641532038) (lf 3490139) (lf 127552744914956) (lf 92368641532038)) (node (lf 57727112241189) (lf 1135012667535679552) (lf 972892976018292818) (lf 57727112241189)) (node (lf 16107815056) (lf 9297942731852075089960) (lf 16107815056) (lf 16107815056)) (node (lf 16040943823) (lf 105013293023252) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784712) (lf 878301992559493136) (lf 1044926379994693668) (lf 1224996691971784712)) (node (lf 12282388627) (lf 927836090902626320) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 981890283426496576) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 12819333180) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846089) (lf 981874339434151964) (lf 111062083518506) (lf 48932092846089)) (node (lf 106115557187757) (lf 131952938975256) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053766813) (lf 8855392018564662329398) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 1044946171204460618) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597579) (lf 3506491) (lf 7748515291257270468616) (lf 1597579)) (node (lf 2214830105) (lf 837769597188259894) (lf 945864778902454328) (lf 2214830105)) (node (lf 1477237858288320520) (lf 7084369465202851627036) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1925227) (lf 1004410478170505224) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3260771) (lf 7969885229540465754124) (lf 1155085)) (node (lf 15570641032) (lf 1080980471888609364) (lf 15570641032) (lf 15570641032)) (node (lf 133605361377491) (lf 9297996775047603634216) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952557) (lf 91265840758820) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013707411) (lf 107212048171024) (lf 950308) (lf 12013707411)) (node (lf 31339772796951) (lf 7600923328666862616592) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 119858310938714) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 1826932) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627475) (lf 864783498371137576) (lf 12616958008) (lf 12550627475)) (node (lf 16980091037) (lf 100062001020952) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450695200) (lf 9298113878533520130106) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 1062977062656868447) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 8707854069482969071624) (lf 10000343173)) (node (lf 319523) (lf 878307492936286266) (lf 882808888842813500) (lf 319523)) (node (lf 1663173) (lf 9298086840443081441308) (lf 1663173) (lf 1663173)) (node (lf 68727060930661) (lf 1004384090159480844) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940485) (lf 3228021) (lf 107762072190996) (lf 9731940485)) (node (lf 8633913991695816810658) (lf 138549404860512) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 46734814781461) (lf 981877084186689576) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 111063492804644) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981046451145187332) (lf 105557411520536) (lf 990899676335603748) (lf 10182981046451145187332)) (node (lf 35737953558569) (lf 94568469200920) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961290) (lf 8855274920576303972398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910140) (lf 12818743352) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85837127663781805736280084) (lf 95669054717987) (lf 12617416764) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 1080977167783411736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 8855401031261475225664) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 7231790284410349322248) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 945832893064970252) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 963875884313002048) (lf 990899677946413124) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 837764099965665320) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 972854491702034444) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 3506559) (lf 846758101591228436) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 7084252365015470014480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311307530389) (lf 864791195556511798) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023607) (lf 14966226980) (lf 2023607) (lf 2023607))) (node (node (lf 5838921751) (lf 756694358065217564) (lf 129750157590564) (lf 5838921751)) (node (lf 138001394393259) (lf 864783491727163416) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817045) (lf 9298140893534214635566) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 107764958265412) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939732) (lf 119858311487578) (lf 115462277578826) (lf 8117414157133615939732)) (node (lf 5704818693) (lf 1135039055815114776) (lf 5704818693) (lf 5704818693)) (node (lf 6778560549) (lf 8855401042256591503444) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 91268592222216) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 882780298319167496) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 954870335063883822) (lf 882808885621522488) (lf 1826977)) (node (lf 7047012421) (lf 94568469757980) (lf 7047012421) (lf 7047012421)) (node (lf 62129454227497) (lf 105012487553032) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2885787659) (lf 3293533) (lf 882782497342423052) (lf 2885787659)) (node (lf 31338833158153) (lf 963883583041880142) (lf 1062968267100749912) (lf 31338833158153)) (node (lf 63228026200147) (lf 7822239234749645635624) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040714415) (lf 1004410478975811604) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940489) (lf 864780748316999696) (lf 909820588183601188) (lf 9731940489)) (node (lf 16308920467) (lf 1080958478233501712) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748167) (lf 954876382243618894) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 13289119814) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252196339615170568) (lf 1080953531236483100) (lf 882798990016839722) (lf 84628054252196339615170568)) (node (lf 16980091067) (lf 864786790262095896) (lf 16980091067) (lf 16980091067)) (node (lf 1135028616763703452) (lf 1080963973644025910) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105597) (lf 990907373118521426) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1089541) (lf 3408193) (lf 8707745983091911983112) (lf 1089541)) (node (lf 2214797329) (lf 927841589735833654) (lf 990902974870536248) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 7084387479601361141788) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040960235) (lf 1004413776705437704) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206973497100812292) (lf 3178861) (lf 8117540246923703418892) (lf 1206973497100812292)) (node (lf 10994736881380117200906) (lf 117660831187030) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929188018558074372242) (lf 8043645199630836695080) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 778276) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013756563) (lf 1135014318145765392) (lf 111055640920100) (lf 12013756563)) (node (lf 65424633258007) (lf 864770299735310352) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510288983) (lf 138550008840288) (lf 6510288983) (lf 6510288983)) (node (lf 68727329235005) (lf 972882534818578482) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 954855485616750627) (lf 14093533240) (lf 14698373275)) (node (lf 516155) (lf 954865381221548056) (lf 516155) (lf 516155)) (node (lf 827459) (lf 1135009369001033786) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 6124949611188743929864) (lf 3178765) (lf 3178765)))) (node (node (node (lf 882786900221427845) (lf 3490121) (lf 6567707499954620760076) (lf 882786900221427845)) (node (lf 1400995) (lf 963877535123947578) (lf 1062952873937961020) (lf 1400995)) (node (lf 14832722117) (lf 9298113862040845713436) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441600868452) (lf 105012756152332) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 95118293049477) (lf 3252619) (lf 118757188632596) (lf 95118293049477)) (node (lf 103915460059277) (lf 702640708586242064) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076821) (lf 9298239969427482083368) (lf 51133264076821) (lf 51133264076821)) (node (lf 1675403390463279188) (lf 122609640030244) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10537312389) (lf 113260637044760) (lf 972886377069330468) (lf 10537312389)) (node (lf 1405158271937331240) (lf 864776894657298456) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 138003542139091) (lf 7896071250339426730030) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060608667254972) (lf 990895278490615868) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 121506572230805) (lf 107214598930486) (lf 118760409858116) (lf 121506572230805)) (node (lf 140750441922720) (lf 116554675683352) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990851) (lf 1080969471202164800) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 747672307484622856) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541129293831) (lf 3342675) (lf 1062926485121433612) (lf 22541129293831)) (node (lf 100616656707719) (lf 981890277923381312) (lf 8117513257211776352326) (lf 100616656707719)) (node (lf 12322920488879339945998) (lf 963864889532268584) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167084) (lf 1062954524816015372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892722831) (lf 105564055560256) (lf 8560172037099036901396) (lf 13892722831)) (node (lf 131403384971431) (lf 6420223621556246741008) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237829) (lf 100067101638710) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 1004411579695415334) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 94568469520412) (lf 111061815083046) (lf 14429642887)) (node (lf 138001260109979) (lf 92365419511832) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294557) (lf 7084387493895012302902) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 1004418178912763974) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 131952938975267) (lf 129755928952906) (lf 270363)) (node (lf 15369543813) (lf 6862945485923151052828) (lf 15369543813) (lf 15369543813)) (node (lf 129757943210180) (lf 9298140914424935563348) (lf 129757943210180) (lf 129757943210180)) (node (lf 3195173) (lf 8707610875103090622472) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 1044909887320424456) (lf 1335429)) (node (lf 1826971) (lf 95663954616366) (lf 891820483057057848) (lf 1826971)) (node (lf 7047012361) (lf 6862972507520915324956) (lf 7047012361) (lf 7047012361)) (node (lf 16175145191) (lf 12818907144) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403029131) (lf 3408225) (lf 1062926485121597452) (lf 10403029131)) (node (lf 10920940888539839889416) (lf 1080977171206242382) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 102158438020456222141603906) (lf 9297978760649094119464) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 1004413777510744084) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1204243) (lf 927848735286345744) (lf 13153894436) (lf 1204243)) (node (lf 12685041813) (lf 7822203192758487072784) (lf 12685041813) (lf 12685041813)) (node (lf 119311441649815) (lf 963886880033259604) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 14967079004) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 94569274605603) (lf 8117450191423830261802) (lf 1946378259)) (node (lf 12953559213) (lf 95663954444312) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 7822284280641524072506) (lf 778327) (lf 778327)) (node (lf 2105537) (lf 122609640308818) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 8707754990291166740488) (lf 4630585349)) (node (lf 6509830161) (lf 981891933365026870) (lf 990910671452045368) (lf 6509830161)) (node (lf 14698537163) (lf 7600923335263932383260) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 990896930509520904) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720907) (lf 3285391) (lf 882786895388770324) (lf 86321394720907)) (node (lf 102815948431499) (lf 119857706958938) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133264076883) (lf 7822347321140702724136) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986896947) (lf 14965735460) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944596496403) (lf 92363473354776) (lf 129749620293668) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 8043735258429244735504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332377) (lf 7600878309163263246382) (lf 53332287332377) (lf 53332287332377)) (node (lf 114852675792889672121417788) (lf 122608834625592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069845) (lf 981891932425502760) (lf 15838576696) (lf 51129237069845)) (node (lf 1564859) (lf 927847081589604376) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 8855365002464456196160) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 7453115184498247565320) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 7969660049559096819724) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 107214866743354) (lf 7969903274725300846660) (lf 10773348921001831055364)) (node (lf 1941701) (lf 981870487116922908) (lf 1941701) (lf 1941701)) (node (lf 16980484331) (lf 882782499154460684) (lf 16980484331) (lf 16980484331))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 9933062164) (lf 6346382602072256233604)) (node (lf 129754989961386) (lf 954842291477086224) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045637) (lf 927837192293302318) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896983) (lf 120959097602084) (lf 7986896983) (lf 7986896983))) (node (node (lf 954848892909928580) (lf 117658683621400) (lf 972892974139195428) (lf 954848892909928580)) (node (lf 94902964506261946789871642) (lf 981870486713761816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855771) (lf 927837187193028654) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 1004413780731969604) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638229) (lf 105564659540032) (lf 13154287684) (lf 103914654638229)) (node (lf 614467) (lf 117654187327512) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 8855392031758801862734) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 891787497707962376) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2751602697) (lf 3408215) (lf 9395699724) (lf 2751602697)) (node (lf 6715398561535624495238) (lf 105559559266368) (lf 8707854103567829532742) (lf 6715398561535624495238)) (node (lf 13893197967) (lf 1135001675372658728) (lf 13893197967) (lf 13893197967)) (node (lf 7584211023) (lf 122604942688268) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 107212047581200) (lf 8117513229723985657876) (lf 13892706439)) (node (lf 1071961176664260750) (lf 7822176171160722800656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990910679573217476) (lf 927843789363068986) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140753999036632) (lf 1062940778773078054) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 48929945346069) (lf 878301993364799516) (lf 129753513033766) (lf 48929945346069)) (node (lf 9224227824150619963546) (lf 100067101294616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 7896071254737473241142) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 1062958370959122502) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 138550009159804) (lf 129756465823826) (lf 221207)) (node (lf 5302181895) (lf 8043537106642709839900) (lf 5302181895) (lf 5302181895)) (node (lf 7986798631) (lf 981902372954128470) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 9127264264) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 8117414143935113560072) (lf 1335431)) (node (lf 1564815) (lf 1080959575597277230) (lf 990899676335603768) (lf 1564815)) (node (lf 7047159817) (lf 8043564128240474112028) (lf 7047159817) (lf 7047159817)) (node (lf 132506789388457) (lf 122604673761288) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624270987) (lf 3514795) (lf 8117450174931155845132) (lf 13624270987)) (node (lf 15570641062) (lf 963886881576763476) (lf 15570641062) (lf 15570641062)) (node (lf 133605092925651) (lf 7896044225443127574568) (lf 133605092925651) (lf 133605092925651)) (node (lf 1657395039200706664) (lf 1062930883168428052) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570207763) (lf 963877532305375248) (lf 14496235556) (lf 5570207763)) (node (lf 12617924756) (lf 9297942718657935556624) (lf 12617924756) (lf 12617924756)) (node (lf 8191327264458147414166) (lf 1135023665873649748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 15839518828) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 878297596123529256) (lf 107764085456946) (lf 10537361555)) (node (lf 139101174472877) (lf 864791188308672536) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827023) (lf 8855301948771138011194) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 118760074543192) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 8117540244724680163336) (lf 2483200005)) (node (lf 12953329809) (lf 1080963973643788342) (lf 7305793462074738245692) (lf 12953329809)) (node (lf 14698504331) (lf 864776896805077020) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 1062972116733624328) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246859) (lf 3482023) (lf 1062930883167944724) (lf 10537246859)) (node (lf 129205167055019) (lf 1135026963804553306) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 8855392010868080934952) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 122608700391460) (lf 16846315731) (lf 16846315731))) (node (node (lf 46730922074117) (lf 95668450738200) (lf 891820483057057828) (lf 46730922074117)) (node (lf 1107989974220161190) (lf 981863890047156240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564376788) (lf 9297978763947629002798) (lf 14564376788) (lf 14564376788)) (node (lf 141304224653533) (lf 122610042732600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569877) (lf 107213658783784) (lf 118759872987196) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 105559559241752) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876131) (lf 954868680561950784) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 630578722407284744) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 76969572335628) (lf 13355786375)) (node (lf 30239724216359) (lf 927847087293972544) (lf 8117540277710028996676) (lf 30239724216359)) (node (lf 1941645) (lf 1134992876326617116) (lf 1941645) (lf 1941645)) (node (lf 16175177957) (lf 909832137485139980) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154255887) (lf 3539325) (lf 990873288056438804) (lf 3154255887)) (node (lf 129754989961356) (lf 6198808649475800924176) (lf 129754989961356) (lf 129754989961356)) (node (lf 102762974726248130400632852) (lf 95669055127598) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 129755190755364) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 131952334995480) (lf 118755041148964) (lf 3691192343)) (node (lf 103916399648939) (lf 94569274605592) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 9298113871936450363438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 1004421477313478724) (lf 909407) (lf 909407))) (node (node (lf 121506572181645) (lf 116559775957027) (lf 120959567364166) (lf 121506572181645)) (node (lf 1663171) (lf 1080983764853276696) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1080977167783559246) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 990866690986508296) (lf 3490077) (lf 3490077)))) (node (node (node (lf 756683911430455428) (lf 3359067) (lf 111060070252556) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 1080969471201927232) (lf 8707836091368343273546) (lf 8486322024707295297670)) (node (lf 1974479) (lf 7600842277067709333544) (lf 1974479) (lf 1974479)) (node (lf 16175194347) (lf 1004393986301149204) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 94568939913232) (lf 990873289667346452) (lf 9346855575561)) (node (lf 63225878470707) (lf 783720902826508304) (lf 63225878470707) (lf 63225878470707)) (node (lf 990910679573102740) (lf 1135009372222488634) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140753999036632) (lf 1004410480452206634) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 48929945329673) (lf 878307490923020316) (lf 11408965674) (lf 48929945329673)) (node (lf 68723839311931) (lf 116559775957016) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853205) (lf 9298023804341949300790) (lf 14832853205) (lf 14832853205)) (node (lf 9445859000902036996286) (lf 972888576562495562) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516119) (lf 837765192095219747) (lf 129756868477016) (lf 516119)) (node (lf 98531217821735768159698950) (lf 783720903631814684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 1080983764853325914) (lf 15638257863) (lf 15638257863)) (node (lf 3260711) (lf 111059801817096) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 129751499767816) (lf 155653)) (node (lf 1319063) (lf 864786790463569966) (lf 129757942218856) (lf 1319063)) (node (lf 1035941177349128326) (lf 954857689472204828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 630578720997998600) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368641532036) (lf 3178845) (lf 129751768203276) (lf 92368641532036)) (node (lf 31338833174537) (lf 1135014321366990912) (lf 990907374527807570) (lf 31338833174537)) (node (lf 1728595) (lf 6863008542915004121128) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 122605479067668) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971768328) (lf 837759150552727568) (lf 1062940778772611108) (lf 1224996691971768328)) (node (lf 16308953267) (lf 954857688666898448) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 105564659777600) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255332443) (lf 13154902084) (lf 8255332443) (lf 8255332443))) (node (node (lf 84626873552489231146975240) (lf 981891931620196380) (lf 118758665027626) (lf 84626873552489231146975240)) (node (lf 139101174472891) (lf 138550008840216) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353237) (lf 9298113876334496874550) (lf 16980353237) (lf 16980353237)) (node (lf 8657969249) (lf 1062972121162809418) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3522875) (lf 7969876220142187741192) (lf 1335443)) (node (lf 2214830097) (lf 878304194132918326) (lf 990900775847247928) (lf 2214830097)) (node (lf 1477237858288304136) (lf 7822239228152575868956) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 7315742795) (lf 1004411577682149384) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 3309923) (lf 891789699818504204) (lf 15944059559947)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 7600923341861002149928) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248952553) (lf 122606686879780) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161191059) (lf 1080953530431176720) (lf 972875381952888868) (lf 14161191059)) (node (lf 65424767508531) (lf 7822284257551779889168) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287348821) (lf 1080983768879988826) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926889558109) (lf 122607492333618) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698111123) (lf 864783491928686632) (lf 13153894456) (lf 14698111123)) (node (lf 139100905906333) (lf 1080963973643681816) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976450662432) (lf 963872581281824826) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293443) (lf 129757338304620) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 990866692597579784) (lf 13221568645)) (node (lf 352291) (lf 927848738104918074) (lf 8560181066288524214332) (lf 352291)) (node (lf 1810635) (lf 8043735265026314502172) (lf 1810635) (lf 1810635)) (node (lf 1639371844329750628) (lf 76972189581324) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 95118293082253) (lf 3277173) (lf 108861583835156) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 138551552344160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158293) (lf 9298140890235679752232) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 111057050353700) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537312403) (lf 105564055535640) (lf 1044942872669356068) (lf 10537312403)) (node (lf 35737953558553) (lf 783712100156669976) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 9297996778346138517550) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 14966227000) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280076) (lf 95669055676462) (lf 108864805060676) (lf 85837127663781805736280076)) (node (lf 106115624304800) (lf 1135020364117164056) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990891) (lf 981890278326222912) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 7748299118475156291592) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 972854491231846412) (lf 13356032135)) (node (lf 100617059377319) (lf 963877535526600768) (lf 8707908145663846449220) (lf 100617059377319)) (node (lf 61028197556295) (lf 864785697729937448) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 990896930777956364) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956875) (lf 13086515224) (lf 7748515297854340235284) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 702640713149677584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510330785989) (lf 927841590339813430) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 12819152934) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 878294296783290396) (lf 11140530214) (lf 12282159251)) (node (lf 138001394393243) (lf 927833887449874456) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057755) (lf 1080959575597514798) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 122608700784708) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939724) (lf 119859855065178) (lf 118760812511306) (lf 8117414157133615939724)) (node (lf 11953940565910645915652) (lf 774711505353768988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 9298122900026426048596) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 747672308692598792) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 891787497708126216) (lf 1106053)) (node (lf 1269911) (lf 981891932828155950) (lf 972880879511109688) (lf 1269911)) (node (lf 4765294601) (lf 1080958479038808092) (lf 4765294601) (lf 4765294601)) (node (lf 7047258153) (lf 74773166325768) (lf 7047258153) (lf 7047258153))) (node (node (lf 5033271307) (lf 3342685) (lf 891789696731381772) (lf 5033271307)) (node (lf 57728185999397) (lf 981897981551394894) (lf 8707908158857985982556) (lf 57728185999397)) (node (lf 63228026216531) (lf 7896026211044618059816) (lf 63228026216531) (lf 63228026216531)) (node (lf 8855513644349823500462) (lf 891817739512496148) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 864770297789153296) (lf 11945787428) (lf 10805715085)) (node (lf 102816619585683) (lf 1135001673762045968) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415315) (lf 113261241172046) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 13557555274) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210760) (lf 1080971123422527516) (lf 891806189405798442) (lf 84628054252200188107210760)) (node (lf 103916399599773) (lf 927837185984806936) (lf 103916399599773) (lf 103916399599773)) (node (lf 1826911) (lf 1135007169977778230) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 1062964968028889170) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3440961) (lf 882780301540491272) (lf 872488965)) (node (lf 4362346521) (lf 927848737836482614) (lf 1062960569982206008) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 7822257242551085383708) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846266603) (lf 945860934235734024) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206980094371930122) (lf 3244397) (lf 8707836057283482812428) (lf 1206980094371930122)) (node (lf 102816082665643) (lf 1080981569252753494) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206032956583854226) (lf 864783493874843688) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255348851) (lf 1826852) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161240211) (lf 89620666875928) (lf 118753161838628) (lf 14161240211)) (node (lf 65424633159703) (lf 8855301925681393827856) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 1135039059036438640) (lf 53332287348761) (lf 53332287348761)) (node (lf 68726792364093) (lf 122607492825138) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618171440365453450) (lf 954855485616971816) (lf 14496235576) (lf 8043618171440365453450)) (node (lf 516151) (lf 102261024309272) (lf 516151) (lf 516151)) (node (lf 876647) (lf 9298239979323086733370) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 76974940848136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3539273) (lf 666609714423037964) (lf 1105927)) (node (lf 1466531) (lf 981886984287633466) (lf 7969885260326791331908) (lf 1466531)) (node (lf 15906463941) (lf 963856088607408156) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091627) (lf 76972189745164) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246853) (lf 3449251) (lf 120956211920916) (lf 10537246853)) (node (lf 130304812884139) (lf 756683904919994384) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327403610181) (lf 819750801236213806) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798484) (lf 118760074313764) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525670533) (lf 113262784528408) (lf 990900775847247908) (lf 117108525670533)) (node (lf 1405154423445192728) (lf 927827290380009496) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 121510733439131) (lf 864786792409727022) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 891820484734795844) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186381) (lf 102266125443130) (lf 120959433146436) (lf 103914386186381)) (node (lf 1597507) (lf 1080980466318344216) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1135012667535917120) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 9127100424) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2751537157) (lf 3391829) (lf 76973598867468) (lf 2751537157)) (node (lf 127005875314855) (lf 981891934036115520) (lf 8117540278809540624454) (lf 127005875314855)) (node (lf 12322920488879339913230) (lf 981879288041783336) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 1062926485121916940) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 113262784528419) (lf 882786898610257940) (lf 11745222795)) (node (lf 131403384971407) (lf 6715371526736136437776) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237781) (lf 1080963977670688822) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577650871) (lf 909818390569893926) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 107213927710748) (lf 118758396592166) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 1080956277062172696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605853) (lf 837769592691966006) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 1004421477447696454) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 131952939393136) (lf 13556940874) (lf 270359)) (node (lf 1026937276495052932) (lf 7084306414808068325404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 1080980466318442580) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 93467615510536) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 1062924286098341896) (lf 1597573)) (node (lf 1237135) (lf 107214061436974) (lf 909834881834975288) (lf 1237135)) (node (lf 7047159877) (lf 7084333436405832597532) (lf 7047159877) (lf 7047159877)) (node (lf 132506789404841) (lf 14966390792) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3440993) (lf 76973599031308) (lf 11476770955)) (node (lf 10920940896786378440712) (lf 1080977173353726030) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438002440724053245970) (lf 7084387486198430908456) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657386792662171752) (lf 1004418175557320724) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 954852740864573456) (lf 13288128548) (lf 1543675923)) (node (lf 1540274) (lf 8043564121643404345360) (lf 1540274) (lf 1540274)) (node (lf 135804116164807) (lf 981901278542774356) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 15570821224) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 94569275613224) (lf 882798993238163498) (lf 3959660571)) (node (lf 12953559197) (lf 1080959575597105176) (lf 12953559197) (lf 12953559197)) (node (lf 778319) (lf 7896071256936496496698) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 990910671653404760) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8117477194329896861704) (lf 1409392645)) (node (lf 6510092321) (lf 100066497658934) (lf 118755041148984) (lf 6510092321)) (node (lf 15772278987) (lf 7822284264148849655836) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 990866691188293640) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743115) (lf 3375473) (lf 909808493555646484) (lf 95117487743115)) (node (lf 129205167038635) (lf 119859854442586) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972369477) (lf 927833888658145320) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 105015977410596) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 107213658325016) (lf 7785087012) (lf 46730922074131)) (node (lf 100617327796375) (lf 954842292282884112) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 7822239238048180518958) (lf 5973385241) (lf 5973385241)) (node (lf 139105067180253) (lf 122609103093816) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888187405) (lf 92365419511843) (lf 950328) (lf 18143888187405)) (node (lf 1564855) (lf 954868679756480536) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 9298086860234290741312) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 7748263089678137262088) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 8117234002149041668108) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 1080971125435793466) (lf 7969939303522319876164) (lf 10773348921001831055364)) (node (lf 1613965) (lf 8855419025868775440412) (lf 1613965) (lf 1613965)) (node (lf 139104127639725) (lf 1004410478438940684) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 3391869) (lf 882786895388934164) (lf 1171471)) (node (lf 129753983303820) (lf 981863889643962384) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995510293) (lf 954858790057574446) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 120952655151140) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 117660831105048) (lf 115456506216484) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 85768349646872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407790235) (lf 9298086850338686091310) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 945863680263340100) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 107215270019136) (lf 111063962566726) (lf 121506840682645)) (node (lf 680003) (lf 1080981565829988376) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 963883576398102606) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 909801896485879816) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2751668233) (lf 3424599) (lf 103363488743436) (lf 2751668233)) (node (lf 8486322024707362447522) (lf 107215269396544) (lf 990900777458040902) (lf 8486322024707362447522)) (node (lf 16040714439) (lf 6715398561528040243240) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 105013292859412) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 734172510832263184) (lf 945837293393559572) (lf 13892968591)) (node (lf 1071961176664227982) (lf 756683908678221840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990910679573217428) (lf 954865387127341114) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17181884648) (lf 122606687518758) (lf 17181884648) (lf 17181884648))) (node (node (lf 31337759301641) (lf 837759151358033948) (lf 1044926379994841126) (lf 31337759301641)) (node (lf 9224227823600260169882) (lf 102266124582936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 8043645207327418089526) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 108864469893190) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 138551552737404) (lf 14093811794) (lf 221199)) (node (lf 6912925767) (lf 756690505747988508) (lf 6912925767) (lf 6912925767)) (node (lf 6912794663) (lf 9298140915524447191126) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 103363220307976) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 8560136001704948105224) (lf 1597575)) (node (lf 1826959) (lf 1080971124630487086) (lf 1044942872669356088) (lf 1826959)) (node (lf 1477237858288320580) (lf 783712103512260636) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 15638241449) (lf 860290892048072712) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476885643) (lf 3539297) (lf 8560172032700990390284) (lf 11476885643)) (node (lf 127554691580040) (lf 981901280086278228) (lf 127554691580040) (lf 127554691580040)) (node (lf 118211795902611) (lf 8043618178033072422952) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 1062972117538930708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570453523) (lf 981874338628845584) (lf 14764703780) (lf 5570453523)) (node (lf 1540244) (lf 9297978747454954586128) (lf 1540244) (lf 1540244)) (node (lf 9076798002144061571222) (lf 117659287683158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 950335) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 878301994170105896) (lf 115460666966066) (lf 10537361547)) (node (lf 139101174472861) (lf 927841584031383576) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450695256) (lf 9298023806540972556346) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3219847) (lf 122610042962008) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 8560262102494514708488) (lf 4630683653)) (node (lf 105563922071696) (lf 1080971125167358006) (lf 7969876248729490063420) (lf 105563922071696)) (node (lf 15772246155) (lf 8855301932278463594524) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 105012488208392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988683) (lf 3506545) (lf 765693304271880212) (lf 11610988683)) (node (lf 129204361715851) (lf 1135026965952036954) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045651) (lf 9298113868637915480104) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 108864469516324) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046451145187346) (lf 107214061027352) (lf 909834881834975268) (lf 10182981046451145187346)) (node (lf 1107989974220161174) (lf 9298140877041540218896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 7084387489496965791790) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 129755190755384) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569869) (lf 1080971124227833896) (lf 120958896275516) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 1080969471201902616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 8855392024062220468288) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 666607514057605128) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 882782497342259212) (lf 11208351879)) (node (lf 30239724199943) (lf 927848738507571264) (lf 8560262135479863541828) (lf 30239724199943)) (node (lf 15906611397) (lf 9298239962830412316700) (lf 15906611397) (lf 15906611397)) (node (lf 16980517101) (lf 909804096918732812) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 3359103) (lf 81371645542420) (lf 5301739535)) (node (lf 1433647) (lf 774704907478597648) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 1080959579624177710) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023667) (lf 129749620613156) (lf 2023667) (lf 2023667))) (node (node (lf 5838675991) (lf 131954482479128) (lf 1062970465587003428) (lf 5838675991)) (node (lf 103916399648923) (lf 783718697226534936) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 963865984212058158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 990899676537126980) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730837) (lf 116559775957059) (lf 127556637229126) (lf 121508719730837)) (node (lf 1728707) (lf 1135026961187029016) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1135020364117311566) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 1044909887320260616) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79174032212100) (lf 3391835) (lf 115458116829196) (lf 79174032212100)) (node (lf 1384489) (lf 1080971125838446656) (lf 8560280153176907939914) (lf 1384489)) (node (lf 1695889) (lf 7822203205952626606120) (lf 1695889) (lf 1695889)) (node (lf 16175194343) (lf 1004396185324437524) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 107213927612432) (lf 11140382756) (lf 10035172900632860393480)) (node (lf 11289920813158002606098) (lf 819749699845537808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106587207) (lf 927847087897952320) (lf 48934106587207) (lf 48934106587207)) (node (lf 17181769944) (lf 1004421475568648234) (lf 17181769944) (lf 17181769944))) (node (node (lf 48932092846101) (lf 927848736091652124) (lf 103365502009386) (lf 48932092846101)) (node (lf 68723570860061) (lf 117659287601176) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 927841585239539766) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 1004421477716131914) (lf 2105473) (lf 2105473))) (node (node (lf 778263) (lf 837765199141748782) (lf 14496464984) (lf 778263)) (node (lf 127008023109831) (lf 819749700650844188) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 1135026961187078234) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 115457848393736) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 9127755784) (lf 286725)) (node (lf 1319055) (lf 878307492130979886) (lf 15570206824) (lf 1319055)) (node (lf 1035945575395639430) (lf 963864888726962204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 860268901815189512) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3244381) (lf 9396191244) (lf 1138699)) (node (lf 57728185999399) (lf 954876383787122766) (lf 8560280160873489334360) (lf 57728185999399)) (node (lf 50033618231379) (lf 7084369471799921393704) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 882810540257738772) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956877) (lf 878304191582781456) (lf 11408850980) (lf 9731956877)) (node (lf 12550824083) (lf 981879286431170576) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1080969475228827712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 13154115652) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054144109948558278664) (lf 89620667432988) (lf 120957688315946) (lf 84628054144109948558278664)) (node (lf 12685107373) (lf 819750793317302296) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 963870382258569270) (lf 14832803997) (lf 14832803997)) (node (lf 8657969217) (lf 122609103437898) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8117450172732132589576) (lf 1597587)) (node (lf 4362346525) (lf 864791194952532022) (lf 1044943972181000248) (lf 4362346525)) (node (lf 1663051) (lf 819740900531290140) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 909832137216704520) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559941) (lf 3342691) (lf 8117477196528920117260) (lf 15944059559941)) (node (lf 58827831894059) (lf 981902379597906006) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056162730178) (lf 7822284270745919422504) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731837160) (lf 122606955348004) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 103358120001572) (lf 12013723795)) (node (lf 65424767508519) (lf 7896071233846752313360) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 1135026964408533082) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366109) (lf 1004410480989077554) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 878307491728326696) (lf 13288128568) (lf 12550627467)) (node (lf 9298023808194401632412) (lf 1135007169977434136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 876645) (lf 981886979791339578) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 5460866824533992112136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 666609713080860684) (lf 10000375941)) (node (lf 417827) (lf 954865386523361338) (lf 909830486607085628) (lf 417827)) (node (lf 1941707) (lf 954848889352650780) (lf 1941707) (lf 1941707)) (node (lf 1639378441600868458) (lf 122604942032908) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537279629) (lf 3309941) (lf 111060607123476) (lf 10537279629)) (node (lf 8633913990596238000266) (lf 1135039058432458864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133264076869) (lf 1080956277062631464) (lf 51133264076869) (lf 51133264076869)) (node (lf 1675407238955417700) (lf 122609103093796) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 117108525670547) (lf 105557613084696) (lf 1062957271447273508) (lf 117108525670547)) (node (lf 31339772715033) (lf 819740897712504856) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 7600923345159537033262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 1004410481660166204) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86322065875085) (lf 95669054890030) (lf 111063828348996) (lf 86322065875085)) (node (lf 140750441922748) (lf 963886874261880856) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 8855419045659984740416) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 7969660047360073564168) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 990868890009763852) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 981890277923356707) (lf 1044942873474957380) (lf 96218610196615)) (node (lf 43435743043599) (lf 927836092513239080) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676909) (lf 990868890211549196) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956871) (lf 11544059971) (lf 7969876226739257507860) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 9297861653864642740240) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330785941) (lf 954863188104085558) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 14966636582) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 94568469258268) (lf 103365233573926) (lf 14429642899)) (node (lf 102816351084699) (lf 954855485616750616) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555816989) (lf 1135002771931267118) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 909835982755938374) (lf 2105535) (lf 2105535))) (node (node (lf 8117414155484147122316) (lf 11544060000) (lf 120959835799626) (lf 8117414155484147122316)) (node (lf 15369674949) (lf 6420223628153316507676) (lf 15369674949) (lf 15369674949)) (node (lf 15638241477) (lf 981901273442500692) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 7748380183268449107976) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 909801896486043656) (lf 1138821)) (node (lf 1269903) (lf 95663954444323) (lf 990895278289027128) (lf 1269903)) (node (lf 7047159879) (lf 1135001674567352348) (lf 7047159879) (lf 7047159879)) (node (lf 7584161833) (lf 122604673597448) (lf 7584161833) (lf 7584161833))) (node (node (lf 5033517067) (lf 3318163) (lf 909804095509299212) (lf 5033517067)) (node (lf 57727112224777) (lf 113260637192270) (lf 1044956067614490716) (lf 57727112224777)) (node (lf 50033618214931) (lf 819747497601056808) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 1004411578487455764) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 878307490117713936) (lf 458788) (lf 10805715081)) (node (lf 133603213598867) (lf 6862972500923845558288) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748119) (lf 1080977171810222158) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 14765514844) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107194376) (lf 1134996726765027356) (lf 990885382684344362) (lf 84628054252200188107194376)) (node (lf 139100906021037) (lf 954858784151683096) (lf 139100906021037) (lf 139100906021037)) (node (lf 794719) (lf 9298239977124063477814) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 1062972121699680338) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 7969885227341442498568) (lf 1409359877)) (node (lf 6509830169) (lf 954870335600754742) (lf 990907372917112888) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 837755299040804892) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726091) (lf 1004418174752014344) (lf 15906726091) (lf 15906726091))) (node (node (lf 1206980094170578948) (lf 3260781) (lf 8707854071681992327180) (lf 1206980094170578948)) (node (lf 96218878664843) (lf 1080981571400237142) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 8855301938875533361192) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 122607492284452) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 107212852920344) (lf 120952453529636) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 9298023783451228373008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401625) (lf 6863008546213539004462) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419804) (lf 107758515421240) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 954870334661230632) (lf 14764703800) (lf 1286173)) (node (lf 516143) (lf 1080966172666970136) (lf 516143) (lf 516143)) (node (lf 942187) (lf 8043708263219759530048) (lf 942187) (lf 942187)) (node (lf 3260685) (lf 6936606350433440595976) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 7231790286609372577804) (lf 1543577607)) (node (lf 1315073083908046852) (lf 981891933633462330) (lf 8560181070686570725444) (lf 1315073083908046852)) (node (lf 13624713357) (lf 8855401011470265925660) (lf 13624713357) (lf 13624713357)) (node (lf 16175177963) (lf 122604942196748) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988677) (lf 3187075) (lf 127553281785876) (lf 11610988677)) (node (lf 130303739125901) (lf 94567663861776) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 837765199745728558) (lf 48933972254741) (lf 48933972254741)) (node (lf 1675407238955302996) (lf 118753631862820) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 14295474325) (lf 116559171977240) (lf 108859436351524) (lf 14295474325)) (node (lf 1405158271937216536) (lf 954848888546885656) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 138003542139035) (lf 8855301942174068244526) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056887) (lf 1004411581708681284) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730843) (lf 107214867365946) (lf 127556503011396) (lf 121508719730843)) (node (lf 565315) (lf 1135023662652096536) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 9298239982621621616704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 74770549080072) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 91268860657676) (lf 22541666230281)) (node (lf 100617059360903) (lf 105559559241763) (lf 8560262136579375169606) (lf 100617059360903)) (node (lf 13893198023) (lf 94569275064360) (lf 13893198023) (lf 13893198023)) (node (lf 7584211051) (lf 1062972117002059788) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 13087014947) (lf 8117459186528457113620) (lf 13892706443)) (node (lf 855780147877691534) (lf 6862945479326081286160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 1135007173199233078) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577798361) (lf 1004418176765280294) (lf 16577798361) (lf 16577798361))) (node (node (lf 963870385950048390) (lf 783715955829489692) (lf 120957419880486) (lf 963870385950048390)) (node (lf 9224227824150620029098) (lf 1134999473395925016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057749) (lf 8855274924974350483510) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 990900782491205702) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 131952938975299) (lf 118761349382226) (lf 270351)) (node (lf 1630279) (lf 7822176177757792567324) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1135023662652194900) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 8117333079141820743688) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 7231970428395444469768) (lf 1138823)) (node (lf 1564823) (lf 1080959575597105187) (lf 945863679390810168) (lf 1564823)) (node (lf 5973254153) (lf 7600842270470639566876) (lf 5973254153) (lf 5973254153)) (node (lf 15638257833) (lf 860285394489851912) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 3473761) (lf 7748479264659274694668) (lf 13624254603)) (node (lf 128104447402121) (lf 1135020366734786638) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 7600896320263237877800) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200723052) (lf 1004421474092253204) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1812111379) (lf 954870333050617872) (lf 13556596772) (lf 1812111379)) (node (lf 12617924756) (lf 783705506442493968) (lf 12617924756) (lf 12617924756)) (node (lf 118211661586583) (lf 116559776055380) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 15839256684) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 94569274826792) (lf 8117459198623085019178) (lf 6107144219)) (node (lf 16980123837) (lf 1135002771930857496) (lf 16980123837) (lf 16980123837)) (node (lf 1827035) (lf 8043645209526441345082) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 1062968266563772504) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 7969939270536971042824) (lf 2483134469)) (node (lf 10805813393) (lf 107214598307894) (lf 1062970465587003448) (lf 10805813393)) (node (lf 13893197963) (lf 7896071240443822080028) (lf 13893197963) (lf 13893197963)) (node (lf 16846250187) (lf 1062954524547579912) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940491) (lf 3441009) (lf 972858889278357524) (lf 9731940491)) (node (lf 129204227498123) (lf 1080983768276009050) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327403610195) (lf 7896161319033439420456) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 107764957872164) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496389) (lf 11544059928) (lf 972880879511109668) (lf 15944596496389)) (node (lf 135801968418983) (lf 8855391997673941401616) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 819750796135940142) (lf 6510288921) (lf 6510288921)) (node (lf 139105067180221) (lf 122609640030264) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537050976269) (lf 92369916264488) (lf 107764756545596) (lf 33537050976269)) (node (lf 1564847) (lf 963875879145439256) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 7896161332227578953792) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 7969624018563054534664) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 8707529812508821061644) (lf 10134560903)) (node (lf 1315106069256880132) (lf 1135009371618508858) (lf 8117513256112264724548) (lf 1315106069256880132)) (node (lf 1941725) (lf 9298140883638609985564) (lf 1941725) (lf 1941725)) (node (lf 15906726061) (lf 891817738975625228) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973579) (lf 3416479) (lf 945837291111645204) (lf 1140973579)) (node (lf 1062952877763674252) (lf 79171279847440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327672045589) (lf 963865989312331822) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798679) (lf 122610311200804) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910035) (lf 10939531288) (lf 990910671452045348) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 1080949679992307736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 954858784957300782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 1004418178778546244) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638221) (lf 113261241720910) (lf 115462009143366) (lf 103914654638221)) (node (lf 1614019) (lf 1135024762163740696) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 981897974907617358) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 945830694041714696) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 107761535320076) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 1080969471201902627) (lf 8117513259410799607882) (lf 8486285992611741450374)) (node (lf 13893165199) (lf 6862972514117985091624) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 81370236092436) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 878287698908119056) (lf 8117540251321749930004) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 8855193839290336739344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972894631594852500) (lf 102266124894266) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17181884632) (lf 12819185706) (lf 17181884632) (lf 17181884632))) (node (node (lf 31338296188949) (lf 878304192388087836) (lf 1062940778772758566) (lf 31338296188949)) (node (lf 1548349) (lf 105564659515416) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 864791190456238134) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958111) (lf 122608835002438) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 819750800632234030) (lf 120960775323736) (lf 778267)) (node (lf 5839052807) (lf 8855193845887406506012) (lf 5839052807) (lf 5839052807)) (node (lf 16040927463) (lf 1080981565830070358) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 107761266884616) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 7305793433487435923464) (lf 1204363)) (node (lf 8191210140627507527822) (lf 1135002774548742190) (lf 107759924707384) (lf 8191210140627507527822)) (node (lf 1477229060987322376) (lf 8855220867485170778140) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16175145129) (lf 882810539452432392) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624500363) (lf 3162467) (lf 8707745985290935238668) (lf 13624500363)) (node (lf 127554691580040) (lf 116561319559252) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361361107) (lf 837761896110571560) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194345) (lf 105013293514772) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 981891930814890000) (lf 15570108452) (lf 10134659219)) (node (lf 1499191) (lf 7084387473004291375120) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1080981569856733270) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 1564788) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 878304193193394216) (lf 120958225186866) (lf 12550643867)) (node (lf 12684992669) (lf 954863182198259736) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517664) (lf 954865382027067450) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227907) (lf 1044956066809110620) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 8707836055084459556872) (lf 4630814725)) (node (lf 1335331) (lf 1135014320695902262) (lf 8117450201319434911804) (lf 1335331)) (node (lf 129207314800843) (lf 9298023790048298139676) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 122604674252808) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 3539313) (lf 9932570644) (lf 86321394720901)) (node (lf 129205167022219) (lf 131952334995552) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995624981) (lf 963862685677174824) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 108858027065380) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981044251920580612) (lf 107214597963800) (lf 945863679390810148) (lf 10182981044251920580612)) (node (lf 1107989974220062870) (lf 1134986279256850448) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398278219) (lf 7822257252446690033710) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 129749620613176) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85835946946058649289785356) (lf 1134999476013858856) (lf 127555966140476) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 1135012667535654936) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 9298113881832055013440) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 81372987424776) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 891789696731217932) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 954868679756480547) (lf 8707836088069808390212) (lf 88859811084653856798556166)) (node (lf 15906414733) (lf 783720904437121064) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091565) (lf 945860934504169484) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301723147) (lf 3383707) (lf 7231970434992514236436) (lf 5301723147)) (node (lf 11142112669538808283150) (lf 6420169578360718196752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510599237843) (lf 1135002775152721966) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023655) (lf 129757338239012) (lf 2023655) (lf 2023655))) (node (node (lf 3691175955) (lf 138549404860440) (lf 1062977062656868388) (lf 3691175955)) (node (lf 138001394393267) (lf 819747494782369816) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 9298122879135705120814) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 1062957271447494724) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 116561320181844) (lf 129755660517446) (lf 6936696433977169445004)) (node (lf 1613893) (lf 131948912312344) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8043744303011894837332) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 1062924286098178056) (lf 3359007) (lf 3359007)))) (node (node (node (lf 756683911430455428) (lf 3440987) (lf 118756651761676) (lf 756683911430455428)) (node (lf 31338833174565) (lf 1135012667535654947) (lf 8707854105766852788298) (lf 31338833174565)) (node (lf 16174932113) (lf 783718700582027304) (lf 16174932113) (lf 16174932113)) (node (lf 16175194319) (lf 12819005460) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224988445433233416) (lf 783715955024183312) (lf 91263223513124) (lf 1224988445433233416)) (node (lf 11289920815357025861650) (lf 837764098355052560) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 65426915254343) (lf 954868685662224448) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 122606955954218) (lf 2056315) (lf 2056315))) (node (node (lf 31338296188937) (lf 954870333855924252) (lf 107763548586026) (lf 31338296188937)) (node (lf 68723839311901) (lf 119858310889496) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353243) (lf 8855364996966898057270) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 990902981514461258) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 837765192699297838) (lf 127558113624156) (lf 778255)) (node (lf 118211393151111) (lf 837764099160358940) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 9298239996915272777818) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 118756383326216) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155659) (lf 3309867) (lf 846751500763332616) (lf 155659)) (node (lf 1564833) (lf 927848737299611694) (lf 15838642284) (lf 1564833)) (node (lf 5973270597) (lf 981879287236476956) (lf 5973270597) (lf 5973270597)) (node (lf 1908841) (lf 1004384089891045384) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3277149) (lf 846753699786588172) (lf 1006739467)) (node (lf 57727112241161) (lf 963883580894396494) (lf 990910673062690904) (lf 57727112241161)) (node (lf 47834460741651) (lf 7600878305864728363048) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911023) (lf 882786897200971796) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 864770297587589136) (lf 882798990016725028) (lf 9731956873)) (node (lf 16308986035) (lf 94567664451600) (lf 16308986035) (lf 16308986035)) (node (lf 103367511432038939215052822) (lf 1135012670757371968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 14966882372) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210772) (lf 107212853477404) (lf 11409457194) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 837765192095219736) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 8855401025763917086774) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 1004421478253002834) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 8560172030501967134728) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 878307492667850806) (lf 108859436351544) (lf 6509830173)) (node (lf 58829979607051) (lf 8855256896282189807644) (lf 58829979607051) (lf 58829979607051)) (node (lf 7181262891) (lf 909801897895477256) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 7969939272735994298380) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 117658683703382) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043744303020015894674) (lf 7896071247040891846696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 1564708) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 1134996725959720976) (lf 107756703383588) (lf 14161207443)) (node (lf 65424633258023) (lf 8043645186436697161744) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603545) (lf 131952938975328) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727329366077) (lf 945860937054306354) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 927848736896958504) (lf 13556596792) (lf 14698111115)) (node (lf 532543) (lf 864793387331960856) (lf 532543) (lf 532543)) (node (lf 942181) (lf 1080966172667281466) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 630578717038575624) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 81373255860236) (lf 13221666949)) (node (lf 1368227) (lf 954870335869190202) (lf 972880881390387260) (lf 1368227)) (node (lf 1663117) (lf 8855392004271011168284) (lf 1663117) (lf 1663117)) (node (lf 1639378441399517284) (lf 12818939916) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11611021453) (lf 3342709) (lf 115458653700116) (lf 11611021453)) (node (lf 8633913991695749628042) (lf 1135039060579942512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672078421) (lf 1134999473396383784) (lf 64327672078421) (lf 64327672078421)) (node (lf 1675407238955417684) (lf 115461539381284) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 14295408787) (lf 107215269134360) (lf 107759924707364) (lf 14295408787)) (node (lf 35737953443865) (lf 837755296490422296) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439179) (lf 7822284274044454305838) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548160517701820) (lf 1004418178241675324) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 103914386186389) (lf 107214062059566) (lf 115461874925636) (lf 103914386186389)) (node (lf 1153027620231151776) (lf 981901273039798296) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 9298140903429819285568) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 8117233999950018412552) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3293523) (lf 1044912086343516172) (lf 1122313)) (node (lf 127005338443943) (lf 981890282822516800) (lf 1062957271984472132) (lf 127005338443943)) (node (lf 12322920488879339946054) (lf 954857690277511208) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980484269) (lf 1044912086343999500) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745239183) (lf 107215269134371) (lf 8117450179329202356244) (lf 11745239183)) (node (lf 96218744414351) (lf 774711504548462608) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 963870387358842934) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 1004410480183771174) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 94568940011548) (lf 107763280150566) (lf 12282159239)) (node (lf 138001260109995) (lf 963862685005709336) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 9298239972726016966702) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 945864786217418822) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 13087637600) (lf 127556905664586) (lf 8117414157133615890572)) (node (lf 14295801989) (lf 6715371533333206204444) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 8855419056655101018196) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 8560036922513145774088) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 990866690986672136) (lf 1204357)) (node (lf 1564827) (lf 95668451147822) (lf 103361878130744) (lf 1564827)) (node (lf 5973270537) (lf 6715398554930970476572) (lf 5973270537) (lf 5973270537)) (node (lf 13282160193960349040680) (lf 1004396184519131144) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9597722763) (lf 3375457) (lf 990868890009927692) (lf 9597722763)) (node (lf 57728185999369) (lf 113262784675918) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026183699) (lf 8855256902879259574312) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242088) (lf 909808494965243924) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 720655664502898824) (lf 927831143100301328) (lf 12616957988) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 7084333429808762830864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 1135020367338766414) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 14764728412) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 93466273447978) (lf 1269787)) (node (lf 139100906021021) (lf 963865983540641816) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 7600923351756606799930) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 115461539659858) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 8560181037701221892104) (lf 2483101701)) (node (lf 4362346513) (lf 963877534855512118) (lf 115456506216504) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 8855274910680699322396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726059) (lf 1004421473286946824) (lf 15906726059) (lf 15906726059))) (node (node (lf 1206980094371930116) (lf 3342701) (lf 9932406804) (lf 1206980094371930116)) (node (lf 129204361732267) (lf 1135024766928781398) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 9298023796645367906344) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 12818251812) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 92361661374488) (lf 127550328602660) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 927820694518611984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 7084369475098456277038) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792889672658288700) (lf 122608700391480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 963877533915988008) (lf 15570108472) (lf 15944730714125)) (node (lf 1581247) (lf 1135009369000722456) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 927847082797678656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 7231754255613330292744) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 7453151215494289850380) (lf 2617319431)) (node (lf 1315106069458231330) (lf 102265520914490) (lf 8707755023276515573828) (lf 1315106069458231330)) (node (lf 1810629) (lf 9298122869240100470812) (lf 1810629) (lf 1810629)) (node (lf 132507057873069) (lf 846753702135431180) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11611119757) (lf 3219847) (lf 129752305074196) (lf 11611119757)) (node (lf 103365704237196) (lf 864770297587499024) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327403610133) (lf 864786797510000686) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 122610042732580) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 116561319460888) (lf 972888576092618788) (lf 14295408773)) (node (lf 1531963) (lf 963856087935844376) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 9298023799943902789678) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 909834883244310596) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 105564660326464) (lf 129755526299716) (lf 88521223348365)) (node (lf 581699) (lf 981902372551442456) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 954876377143345230) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 882780298319003656) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1677860873) (lf 3359063) (lf 765688906225369100) (lf 1677860873)) (node (lf 127005875364007) (lf 105564055797824) (lf 8707836089169320017990) (lf 127005875364007)) (node (lf 16040714443) (lf 1080958479844114472) (lf 16040714443) (lf 16040714443)) (node (lf 7584211047) (lf 105012756643852) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 131954482479139) (lf 7969939277134040809492) (lf 11745222791)) (node (lf 1071961176664260774) (lf 7084306408210998558736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 864793394579767354) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248887001) (lf 1004421475300212774) (lf 17248887001) (lf 17248887001))) (node (node (lf 31337759301653) (lf 878297595318222876) (lf 127554489745446) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 95669054717976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 7822284278442500816950) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 990900776048754758) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 131954482970736) (lf 120960372670546) (lf 778273)) (node (lf 5839118407) (lf 7895963154052764991516) (lf 5839118407) (lf 5839118407)) (node (lf 7986798663) (lf 9298239993616737894484) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 97865662087176) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 7305757404690416893960) (lf 1204359)) (node (lf 1826967) (lf 1080959579020197934) (lf 972885277557686328) (lf 1826967)) (node (lf 7046995977) (lf 7895990175650529263644) (lf 7046995977) (lf 7046995977)) (node (lf 16175145189) (lf 1004400582565707784) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476787339) (lf 3490145) (lf 7969876222341210996748) (lf 11476787339)) (node (lf 11342758024) (lf 1135020368882270286) (lf 11342758024) (lf 11342758024)) (node (lf 120410953392339) (lf 7822257249148155150376) (lf 120410953392339) (lf 120410953392339)) (node (lf 1657395039200723048) (lf 990873288258060308) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422724115) (lf 963859940119330832) (lf 14093533220) (lf 3422724115)) (node (lf 1458324) (lf 8855220860888101011472) (lf 1458324) (lf 1458324)) (node (lf 9076798002144061571270) (lf 1080980470345105492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 15838576735) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 107213927809064) (lf 11945836594) (lf 6107389979)) (node (lf 106115557073053) (lf 837769590141796376) (lf 106115557073053) (lf 106115557073053)) (node (lf 1827031) (lf 864793389479493690) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 1062972122102333528) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 8117513223126915891208) (lf 4630618117)) (node (lf 12953329821) (lf 1080963977066709046) (lf 120954064437304) (lf 12953329821)) (node (lf 15772377291) (lf 8043645193033766928412) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 1062924286098661384) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293049483) (lf 3457393) (lf 990873288056274964) (lf 95118293049483)) (node (lf 102816082649227) (lf 1080983770423492698) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369429) (lf 954855486422417448) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 107758515421220) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 13087637528) (lf 990895278289027108) (lf 46731190542357)) (node (lf 855784546461073558) (lf 9298113855443775946768) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 8855256906177794457646) (lf 14564384981) (lf 14564384981)) (node (lf 139105067049149) (lf 118760074313784) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237020685) (lf 92365419733032) (lf 108864268189756) (lf 51129237020685)) (node (lf 1581121) (lf 981890277923356696) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 8043735284817523802176) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 8117197971152999383048) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 9395535884) (lf 11208302727)) (node (lf 1368103) (lf 1135014320964337722) (lf 945863681672626244) (lf 1368103)) (node (lf 1810573) (lf 1080949679992864796) (lf 1810573) (lf 1810573)) (node (lf 139104396091621) (lf 891789698409218060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973575) (lf 3506557) (lf 972858889278521364) (lf 1140973575)) (node (lf 1062952877763674252) (lf 1134986279256260624) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 981880387821846574) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 127550328922148) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910023) (lf 13087014936) (lf 1062968266563715108) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 1134992876326060056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 8855392014166615818286) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 972885278027612228) (lf 974959) (lf 974959))) (node (node (lf 103914386137229) (lf 113262785298510) (lf 118760544075846) (lf 103914386137229)) (node (lf 1630403) (lf 119853210615832) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 9298140911126400680014) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 972852292208590856) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92918464454789) (lf 3539287) (lf 108861046964236) (lf 92918464454789)) (node (lf 8486322021408760414342) (lf 1080969474624847936) (lf 8117540281008563880010) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 7084333443002902364200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 122605478903828) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 878294295977984016) (lf 972858891157831700) (lf 1187857)) (node (lf 1466419) (lf 9297915697060171284496) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 1080966176693944378) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16510681304) (lf 105014769418282) (lf 16510681304) (lf 16510681304))) (node (node (lf 31337759285257) (lf 864780749122306076) (lf 97867943788586) (lf 31337759285257)) (node (lf 35738222026781) (lf 113261241024536) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441861148) (lf 8855301946572114755638) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958079) (lf 945866978798223434) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 878301994572759086) (lf 127557845188696) (lf 188431)) (node (lf 56630687883271) (lf 9297915703657241051164) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577798375) (lf 1135024762163822678) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 108860778528776) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 7453367386077380771848) (lf 1335435)) (node (lf 1318945) (lf 1135014320159031342) (lf 909835981346619448) (lf 1318945)) (node (lf 1477237857080344584) (lf 9297942725255005323292) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1080992019110461608) (lf 882780300131205128) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 882782500563746828) (lf 7453250302387237781643)) (node (lf 127554691580040) (lf 1080980469741125716) (lf 127554691580040) (lf 127554691580040)) (node (lf 133604958691475) (lf 8855274917277769089064) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175177961) (lf 122605479559188) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 89619862126608) (lf 15838576676) (lf 10403094675)) (node (lf 31339772796967) (lf 9297996761853464100880) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1135024765385277526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 950367) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698127515) (lf 864783491727163427) (lf 129754318340146) (lf 14698127515)) (node (lf 16980091053) (lf 963870381587218456) (lf 16980091053) (lf 16980091053)) (node (lf 106390194929471084095537184) (lf 8855392020763685584954) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260675) (lf 1062970465587028060) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 972852294088065032) (lf 9463472261)) (node (lf 303139) (lf 864793393975787578) (lf 8560172059089269456956) (lf 303139)) (node (lf 8634058124478159274122) (lf 927827291588378652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 666609717040283660) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95117487743109) (lf 3178869) (lf 103364025614356) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 131954482479200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158341) (lf 9298122875837170237480) (lf 64327135158341) (lf 64327135158341)) (node (lf 1126035163082014898) (lf 122608834625572) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10182981046450943836164) (lf 107214866432024) (lf 972885277557686308) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 756690501989793816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 837765194645454894) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910172) (lf 129757338239032) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127537679366701088780) (lf 1135014319756378152) (lf 129754989428796) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 113256140750872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 963875879816708160) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 6936642379230459625480) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 909804095509135372) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 954870336271843392) (lf 972885279436898372) (lf 88859811120682653817520134)) (node (lf 1062970471896088716) (lf 819749701456150568) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177901) (lf 945832893937762316) (lf 16175177901) (lf 16175177901))) (node (node (lf 5301723143) (lf 3473791) (lf 7969840197942238478356) (lf 5301723143)) (node (lf 11142328850567594852390) (lf 6862891436130552741904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311307530437) (lf 837769597792239670) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023639) (lf 12818743332) (lf 2023639) (lf 2023639))) (node (node (lf 5838659603) (lf 138551552344088) (lf 127551134302244) (lf 5838659603)) (node (lf 103916399583387) (lf 837761893560287256) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 981880382721572910) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 1062972120760156228) (lf 2105591) (lf 2105591))) (node (node (lf 8117288054694580748428) (lf 117659288232022) (lf 13288505414) (lf 8117288054694580748428)) (node (lf 6778691653) (lf 138546787385368) (lf 6778691653) (lf 6778691653)) (node (lf 7852564517) (lf 963886874932985940) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 74774575611912) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92368171745412) (lf 3473755) (lf 120955675049996) (lf 92368171745412)) (node (lf 22542605918217) (lf 1135012670153392192) (lf 8117540285406610391122) (lf 22542605918217)) (node (lf 1974417) (lf 8855220874082240544808) (lf 1974417) (lf 1974417)) (node (lf 16175194287) (lf 1004400583371014164) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971784716) (lf 878297594512916496) (lf 972868784883023908) (lf 1224996691971784716)) (node (lf 12550856883) (lf 864785696119324688) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 963875884916981824) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615707) (lf 1564728) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092911641) (lf 963877533110681628) (lf 108863060230186) (lf 48932092911641)) (node (lf 12953559227) (lf 11543511064) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 954863183003811894) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 990902975072010314) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 864786790262095907) (lf 129757136912476) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 864785696924631068) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1135039055815114848) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 120955406614536) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p38372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100e1eb840287ff0f5c1ff440187ae1002255c3db0955145e2cb85168a33165c28c43c5875e0f121e1c3af078515762ca855c8ab316542ac45578b2a155a2adc5950ab512961ed84a4a6a309249a85335846e4cd2969c59725a54b8e1d992e2a76722fc36453b1830e4ebe44987c991961f22178c27104ee17fc17853ada2421c9488d53ab85da03bc07380788fbf1f7c0ff47ff91961ffa9d4c81910eb226443a48179196205a9d3c67f0d494e96155836aa74701b47f853a18f8223129cfc05b272e09d29cec6030bf61bca9cdc64b0cae17329ccc24b0e1a1c1c187539781de03ac01353958b7e006c13a53938b1a1e1c2cf5391a19646ec0da907ea71f1e1c298856f026e3eb498c9388a71b4e3425a84cf0996438a9c6d38d098612fc872538da1de135c9294b45868e0d045a245818e1616043a144a987b612a29c5c3b501ce4b129c4c22506ee4e1e0c981c0a70b069c071821ca707089c9c0c89b03821f6e41987daa6f308cc9bc5019832e1c1424285429f7f1c341b645a38b1a168a1f5c04307d519ee33d86790b993eb62c682270ade167a7d2cfad1f7e06e40dd8fa49f7f3f1c0da8fb69f5b3efc7d681b720314dfe875925f096e495a9bec75f0ece1cfa254c6bd09514dee8e890d1098247ca254c12d09514de62c687870b3e4c1c1df537787b218e42e6436f87620dba9bac625011216bc15388a5101320944045373824612aa9b8c013003601e29b7d36726d14db69b684b9096244fa9b6d151098a44f29b5c30f004e0adc0d28370a6d3015c13b44a58b2a165c25253678c0617fc3bc536585560db217dc24505f54d8e1ed812309514d86386836ea5fb1e2c97e535f87b612a29aec9a712960d1c52d535b808201fa9acc33d02ce01fa95ec3d70bf2100a405c2470bf609ca358d2bd101517c606c82e2864f17c435883270b5e097c3d388a4a6af08d41c7858726a50dc61d88370a6ab0ec43868370a6a706740f153518c72027416242f3876a0bca9a7c3af046e0f0a9a6d349055149b6177925b8d0e1a0c2e642a984860224154524ba4da496c208924aa4db105c205926ca69711bc21f534990021ea29a3d0bd1fe205e48d553458ece1d7437c53438efa1cba95cc3d10c4e4ae499f5341806e4cf299fc243011a0aa299ec5d907c520ee446883aa677046401c84c325aa4ce6966813c8f8322343e052fb879a06dc96c92fb107a1f0e41287c2a54340dc82184bf204920162dd85bd0e311fde30292a08f6f178c2fd931482bb08c43c1858d0ce60eb406c834f111e225446e88b90fba202c46d87b7116e4cdc17180ff02021a5434b82a30bda013c044802b0c4a173c1548807100a223446487a3113e1fdc00485af04be057436981ff0eb6063c37e8370a66f19cc1d680d905c14cd61cd93338f1a0f1a998c78107794cbe2c687830b414cb611c83c6a657175c0178254914f175c45353298bb61894121808925c20a9c40087e6a64f204c3de5325a62a1e243bc5323811a0a9a409c8cd1025499e99185df0bb6499a991d1450bae451a990d11104fe459a98fc12d09590cbe1d5832ea60b0e9c982531d8b2e4a9c013819904394c6e46e880aa63322443e9c8d50fa54c5e95e8856a62b1c2438385cca62718c43454275848e09d2950c24725410f261d7879107914c461d783c8a61f06542a2530d8ce61a5a985c67304b20b8a984c58d04664c142d09307905e225e44c8896a60b08cc1e05303808a4b0401353018e0a065c1aa52ff87621c5497ec6790ef1079e11c810e83cb079410081e6a5e316bc9788646a5f7135c08b813e84a7175412952f9813617042df85bb058e068401346fb821201f237bc6fb0ebe1bda97bc78b0e7d4bd645587eaa5e71c9432352f19152233444e52ef8e4a1354365424f847e093a970c23f25c14bb63118642a5d7189432152e981a207140e7821ca5cf191c972c8371157232445547a18f42230c36552e38dd605ac19d4255847e0952426c84d119a20d2970c03504a94b7e00a800d00f54b7642688cd0fcd4b6e00a800d021201ea96cc5dd0076135c1f152d78986046409f52d58bbe0952969c6eb02d6146a968c22703fe167c3ee88dd111d4b3e1e986ad02321252966c7ed0f7f22c43df52cb909a23343d452c9836e02ba963c20504060bcc3b7833ca58b19fc179408381260342040c08300160202324c6ed0dde1de2322c6490b4a1912961c6230c8d4b0608f811d04394afe40988cd117d1ff61da82f08e93166434484768e8f1d1c3ae87488f4f1e9c3fe4841911a210295ec8dd116520fe466884c8f2f1e5c41f4801919a2002453c7270c8d21963d088648f371e6c45348158f42205295dc84f1192218a95cc42d256f1e9440352b58c8e233e42688cd1151214e3be86968feb233c3fa42ed876a0bb23d2c7a510a5200e3fa88cf10054ace27692b08fe723343f952b187aa0faa957c8c910094ab608192ab912a4aa645c87b6a54f05940b48026a54b059c0b18026878f0ebc1e352a381b20402950c06304ed0efe1d383bea53f01d403b8026a53b080c10581e2a537091c00d85bf04f14a66102820d03c54a5e26884b9245d40b62048417082640b2128c23f04a14a563b2875d033a0dba949c05b00be0872948d291252600ac0179044a5274a447dd80351f494a46016803300723e9a947c2330779) (ReplayFast.packedGroup 6 0x19d61bd8674a90f1a24a2054858ae2520e3bf85a0a9030aac3ae876106e20834a20547f912a22dc954888f26360364339930d0be20a1c080547d855651eea2094798ed20dc2a3bc19328eb1c041ab54738c5e0b02a38c78128df0efca36c731116220a2a35c8490a85211e4238894a8d3098c19e82132589519e4398506a8cb01bc080469981a607cc34c5421833e5082a31d3f10d295186118806f0a6a517e2d193af03155176065814b03bd4f2e3c193cb2771516e17682f30d060b123dac7c90f69516603785350206515e95585a2a8ab4fbc0c55453a54a0cf2a28c0e108d5513e38b855ca89b02fc0598026a89714a41f786d92893058428346758e02064c1d485710efe089c2c6888f112220743e988b106ae0d540e081c30e621cbc99d80890c4a1abc08b864311522004409889d054e0bec36b867511414ffe33893fea88f036c23584110d2d511606c83bf281e03fa46cc67311b1510e073944185561ff246cd41327ee1a523edc7db11b150fe0cb870506ad50f613f80faa8770b1c169543985460b4aa1bc05704e950d62188556a8670b0c1b95431a7961682a17c5fb04e950b60cf855aa857125c2aa54298ce211a2a13c071020150960ca856b28471bfc2a254218862156aa0fc5db283b4edca0dd2f50c8d5026a048468a83310c4a0bc1a90e2e156a3a7c13703811a661ab82a30ff91a4e34c874f0d25505611385a0a8270894a08c785077d503e3dc882ea81b039c3fe540b8f0e0efaa04c42508bd501e98c81c2a80b039c9ee54038f0e0efca00d3070b414ffe06d8468a7fb19c49f88696a7f722dc34b53f98ce20fbc23553f7906222f29fac79510694fce1a383b8a7e34f842d153ef8f9a20ba9f6c3ef08414fae9de807ca7d3065437f93e7890a150a9f2c6710d2d4f8e2d093e1912e22ea9efc8570f654f7633f87fca7b71a243fe53d98cee0b8a9ebc63d05a54f567fe8ff5099640129e9c101270a1a5a9e8c86510714f3e37f8542a79b167c9e5c731279322c444853c7a7724f169558100a78703140ef480990121f929e0c7a3111d4efe11b9310a77b014c02a821ca74b00243f152ada55a4ee29cfc1ff11454e163dd88bca6ff1bfc464537581b604029b7d1110bba44829b5c77f0ae2167a9b2c4bf21814d660ad92d0a69719fc17748239046226a99ed0030bb23fd299dc72f0bae1cc20aec3b102b94cc6125936aa5d30114974532384864dd2987c3d926954b462c692d085e3091c178530987664d62193c241064d49b61da926ca5fb091c9b752fb848e4e7a979d38d26fd4b2601992c8a5df175c97752d58bae4bca963c3a726114ae61d893a4a51f16549c250198b1e4062470c70925f9237e04692b88be30eb42f848dd876a4d923dbc2470f6d236e1d3933091ab08fc99d48d3879a4cf2466c03b25f5232e31393229193163c98748c3840e4b1a45cc03925a922662ef825484a708fc12946fb807e1bea446c7890e85093611f824c87830e9c1e042e1875a0b82153c243054d220611792a28b4316342d0433187560cc212fc24104bd0976120825c84c3090413042e3875a0b8a16ec3ad05b910b61e8842c865b0eac196435387520d4a172c3ad05c90b7e1d682de85fb091417e4833874e4a3a1dec3a707790eee1d383ba87730e9c1dc43e3879a0f8a249c3d309250fe61e783f889230f4c24845458b1e1512234c59308d115062c785408fbb20cc3ee4831906620c2411c83310451f3e41987ce8f7720cc3dd41ff913207fa3ecc8990fb1217644c885c9093226444047b991321ee2412c89910911f3644c87cc8fe320943f847b1904a1ec2004c88d0011222644688888f5f22343d74867911a219a45bc8b9116d216e45c885a908f22e4423480f9172203a436c8cb10d921ce4658872908b232c42248b191aa234a43dc8d510f521ae46a886a903f235440f48a191ba22823d1c8dd0f4521e646e887890df2374437485791ba215a40ec8dd1039229645888c2910f22c4443481b9162206a442c8c91109213e464884e8f5723243d5489d919a22723cac8cd0f29218646688608eb7237c3ad48a391c21d6a450c8db0eb516be45085ae913f227c2d7489d913a16ba3f2c8a50b5d1f8e45185ae83ff1f8c0ff47e18fc207fa3eec7e503fd1e8e3ee81fe80131e8c004479f8f3e00223cec79d00111e663cc80088f2b1e5400453bb88da10fa1a8c3a906a10d561d4835486af0ea41ab45438b1e150a282c5910a09141e2c8850688cf164c233446b8b2611aa215c3d1085510be1e8842e88530f44214449587a612522cfc58d0b3d166e2c6859a8b3b16342ce539384664e4a7dfc3b11f7d0fae1ea83eaa6d3091c9b4537784924dda9b0c3b126c14d5e0629356a6e70f6c9b953b984624cba982c78726094cfe313933ea63f1af498f52d9879a4b629dbc5db25c14c061d49300a58b0ed496253b58bca4aca177c3b505dd0bd61da82f488ef166423b42bf84920afa161c24905850b0612482c08aab16542aa443f87b210fa19cc3b306710cf61d9833c867f0ecc19f437387620dca1b6c3b106d90dae1d8836a84ef091c13b4273848e09ca13cc24704f10b1612482c4895b0f6c25644a787b6129a138c24704e110161eb84048a3f165c28f451d8b2e147228dc5970a350cde1d9833686770ecc19d430f84960c3a163c249058d)) (q (ReplayFast.packedGroup 6 0x81c7b98e090bbe3b2c7b38e1d2c0e09443f787eb107622ac1f184d11c62115422b84431c6a043c23b8e250902188cafa4f679ee638242ef83b31dc60ed4405827b005e0944704802f1d963dcc2ef8ee307660ed42fd8279002e002caee87ef10763c0c20583e3095e134425f8f6d2be23d9a9dac7650ee61bd2765c7650ee60ecc77183b50bf609e400593b50de93ad639295d69c133b8c1d983b50bf609e4005880b052a577475d8e092bfe3ad49da840f1d953dce1d98ee3076a202c14a85fb04f2002cb0293b52bba38ec7b9840f1f312bee1a18afaac130ec41da95faac0b3d841d98ee3076a202c14a95dd2c0a38eab03c03d00623822b02c40b1ee5580e2e182c6ac0356ec7c755ff88163822afec6ad0d9157ee16c82cf0c5e0b1a7b3c3132b76102c7b355f988163c22afbc62710124cfaafac68d0c8557661d883b3076a0b04aec82beabe70c4caf8c1db02a157be090830eabdb0424a8155b584f2015c150479b90721abcada460f849e1e6c30755eb811202a2af4c5bb04f1094e41e87f104a5579e31c809d058d579601782529e5356449774f278d5e1ab479484df1e4d578e313842c9ce700bc0168e72abc3177c12855df8b2603840ff55dd87660ed4aedc60500c609e2aecc5bb002a09e2aebc5db04aa4bd496155d58116549c05655d3807a17841f1883d0fe20952ae8d4810381573e04595c2ab9b1424ae5c059080957260468627085d571e04580acab8b20ec1f155c38fde1ebc05655c18eca1dcc37955bf88ba077aadec39f07422ffaaddc3b1076656e609686bd061d56de0509438ab6b229436455b3808e4ed2ad8c7ed114a1b12ad7c24d2b5b5694054559f87620ed4acf55ab87620ed4a3953b38d5e045cad582fb10264ecaad5c345027a4e8436455a9a94e02b2ad3c08901590aa631282a8ab4b1eac3f555a3ab260942ad0c5e52561567e04982beab3b00e409e92cd04a1566e2849362ab331424acbc5f90809565612a95938d92564645287ecab1f011c958558d8d5e1b22ac5c5e507d556261d983b52b0f015c138558587521c0445055838492091c17755818f1e187435254a18d765282abfc7010e6155f61848316a9c3009c9cb94e0aaf700e412655798ffa0bcc15782670b99528e07094a2aaef1d7c3b786a4aaeb031411a81e2aae706a438b8558aae31e2437a53c98efe4f22a57c22d00de52baab7c0e301ca009aab6d40f078155ae0c995698e020d52ab3c77f0ac61682ab2c7872ac551ee118947aaac708c42d143318db2058419855618ae2070aaafd1db08164732aaec2f70631556e2b88cbaaab30a2488e5557aaaa447c1459202aaab3fc48d7828d2219554e952802706020ceaaa8c8b70fad4c0e04982492605553e2b585691bd9553611381950aca501ea03859eaa971e44a975549aa8e34942b28c0caa8f158c2b88c06aa8b14a45b355438a6a14a45bd554182d6147aa2fc22d28bd54fe2b18b56aa7b1bfca18553b845a062a673c15902b6339aa9cc19903b904ae0958127043954de3068420aa6b010c03f5533892e145aa98c1e326a6066c162552f84724c42a96c00d002a01faa95c395266554a6801840b23b9549e2b5842eaa4b0ec40ce821caa47067c21b855aaa4301bca59551f8ada14c49bc54ff8b0a5174a7f8026aa3b098c17a432f82c20cbaa8dc1d1258154661ab9517903e20a2a8ac0932a2718bc161540b8466502a07fd2ab01fd544686581d720fd543e077826d05e505c6118858d02021ecc95487a3112a05c42d1550d892e146aa85c58d0a56056c9e085a2a9e31a24a78550980de062aa83c6370589541637f8730a9cf539c0e05503808201eaa80c85b112953fe0cc814503bd53f60f98354a9f705ac28e53c98b3e4f2439754f9895a13daa7bc26528b550c63bf9430a9eb4e5c17954efa9de125c3b38558a9e70f6c1ec8556a9e303cc179432f8db20cbaa77c4970aae146c21c92a6a9db10e40d3855aa8cf519c42c54eb80ce04029efd3df020153a6988875f0ec253723edc7db038550662bc9418a9cf1f6441054e5808a0342a71c06d2789538615687fca9bf0ea440e87a306aa054c17b833aa9b7098c17782ed0ede536aa6ec26305e6536e109833ca9b3125c96954d78c0a018c202544187025102a6ac2ab27b703cc9ed54d3815253463d8883c8013002440354cf84ae181c14f54cd8e2a0acc1b8524780824ef401350dfa48e437c26b923aa9974f242cf54c98f9220ac1e054ad844e14c409b94ad1f59531e98d82dea98b08cca0154c383520dbaa60c873112506fe09b81bea97f21ec44854bd80da0402a5dc3bf038652063ec882ea8f7036c07f5441a9020aac1e38201040a51ea996c76928810c2e136830b004d20563c9932c82af06640cd929e82ab055c0aa82fb0f3f20543cf54b5832652d2a5cc1990336009aa5bc63d05b152d61bd9474a96705640c5533384724ccaa58c60d00e24f4aa57c5a3295b4ebc0c654ab8ebe1d9c3a254a98c8e529e3d888aea94b1b8c3bc54a38cee11a2a50c6b70ef1527e3c983c685c319dc170479b8f361fa29ddd3bb08bd527641788970b4551f60ce947ca93700dc056549980b201eaa4bc637058d525638a8370a927125c2ac87670a35524631e82d4a6ab0aaca20820d26a9523e1be8781077d5236449948b908a1082a44c223290a) (q (ReplayFast.packedGroup 6 0x5afe3c99310ad47059cb5155ff807a57faab5c37b2ad5566e270959aaa4715fca91548f844a523aa42c227290950862bf9420a6830f349a048cb8486232a45cc23f117120ce3c38832aa2b0b34a8a564d89865932153c0890c4a0a9ab5ed45b057d53ee37594faad7717d42fb8778a79715c49e556b985565862b5bc093011e1ff2b5ac5a12a0211aab59c04300f55ac603983452a755aae38796aaad5f018420056ad8416080c0ef56ab833e12842bf8558ad5318a42f185ccad4f17f420156a580ba0872b51c269067955661479558ad435a846f6853317bd5a86297853517995a7e11a80e504395a76225827f1c214ea62cc80e90439254e28293a9065d25464a889530b995a6e112822f04562b22b4cc88510c5511e33880db105e20b43dc885d116e511c08056978d02173207fc0d901fe4ee2963c787258d5a5606d867108d5190eb05862308c25964321569381260b12b48c7610ed21cfab47c7890de15a36633806d16055a2e3389628ad130654b415687844e0702b42c2312acd5a0e11381c281bf036c06f87a90151593601c964c9dfb3e142818efcad031abc17d4f6182323d82b3fc05700f559f622c8f5eac37586c6224ed59c8a06dc76a56178a7a585c718484190821fbab3dc1d729c959e63fe8278acef130c3645675ab220942af2c28d2bc959ce04982c2ace3015ca9a566f9d264c7c73f52ad84624ab2b36cf830a7a3e326fecdfd18b559ae39286c2acd31ab49784dfd9bfa15946ff566789d658eab32c3e32cc753440565661907e582ab2fc1ad0e361622b2ec62f05893b9e18f8ee6acb708cc3c383c1260e4e4ab2cc68d0901590e2cb859509be590ab2bc00f2561515e06d823128ae0402b2ac5e72561594e3178668aca34f8434a52e18baa4b82b27c58703c15936356963525ad1e763ce884f2c15592e0ad822d0a561dfc9d8859eac93213446956478b660b12b22c6230a7a10a2b21c4a7094a003c2da92b0ac831e8441c563f89ce587ab02c4df07d54e7e2ca8c491bd215946f645038b2a1664280c09d0c7210fa232c03b2c0a4b62231c5030a021194231939eac7b0054068563b8b2e14e206fc0dd01be1e52b1cc563176d58de2cb8595263d58d69d086caac671d8c3b886f297b70cec19e830304d617325a8cb512c662f5c2b88bdaac6715942b58bdeac0b581441e42e181c20b82b18d31f09ed58beb1385a0ac5b196c352562ba7f60f02b14c7832772589e9f08696ac4b1eac3ce56238f0a0eea9fdd3fb1059588602b807eac3f165c2ca8123094d4c7e1ed931eac3b0164200561b9892310e2b18c42ac331c5c0d48370aa7f0df41bd8ba6a8df1e0437f946e9e4f188c2ec8f26a6c3091c14c532787124d825a8cb512a7e2d4a17ec78f0df104f608b86af027a4c9c17e425d80a20972b0bc5ad09291efe09f87bf0f5958563f893b6ac271c2c2aa561185a60b641c282c6ac1f022c054560d8dbe14e2b05c08b2c0f188c21647f58e1a1d023f4c7e904a11e663fa8798a8ef51dc3c09517077921a643496058f8604f299cd339276d58063b3875f0e8155063759540a56b022c31192b5085957fe01a802f1f5d57e69e883e28fd31fd43f455f5807a17841f155f18bbe1abc12882fb10261f9aaefd48f0f46209aaeed41b04a152ee11294baabab178401e8254ab8b577c4514f99914a22b267cc37d19f13e3e31e82d09ee757144624f6d824605427b3c6250c8d3d8629e84949dc73b8c3644f418f2a1ef2771cee311893a0601e8e809e4f0f8c97286429e1301ec14b4ee390764b62765c27d1dfd3a0674082509d3b0164af64e8b82120202742c4c107c53a06ae287ee9ce7189496a4e31811614f42174e2b8b7a09e2712c7f1049d38761278e15a5ea190a225ce1d08a638542258ea71dc609ec1468e249c2b112c70a8ea70baa09443f387ef0fd620fc3d788ab1c56387470a8ea7089617547238441089e3c2c78692c30c465752715cf1508a2387670e8f029c4b56247084e1d88963b8caee84091e1138567538035007a391c2298f029c1356b41284e05811610b2225c44b1e25380602b95028b53201c3d795a688973a9c7048ee307660ed42fd82790016202c13d82952bba39cc71585e10bbe09343f7844b1d0a38147188e8088973b8c70483b3076a202c71585df1e82176c2f085a9052a39cc11f85fb04f2012c00595dd0fce1fbc7458e151c3a38d43ca845d089638040458e249c570ecc77183b510160a547048e7304f638ac1284e73807239cc7024e2b9c563b8c1d983b510160a5474e8e3a9c2b045c08c96011c293a7677195dd2bf23b8c7048e2b0fde3d041d983b51ce617ec13c800b2bba3a2e7b08e318f8217949588e31081e3c22718cf99095e137c74e8f8f02ee046409e4e2b9c120ecc77183b5101609ec7158e7304a2382471587ef107638c477195dd25b2102c7454e318fda22947818ee307660ed42fd82790016179495884af089e17941d98ee3076a38242fd8279001638c418b95bb09e64ac2718c5e507663b8c1da85fb04f2005c00583b10a424ac436486a7061e3c9a715ce091dc60ecc1da85fb04f2002c405827b052a381401c82510fce1fbc3f688610f8220ec45292d91c3a17949da92b1095e137c2748e2b1c621ab408c92d70d9615ac24a4e0987663b8c1da880b04f60a54aee87770432) (ReplayFast.packedGroup 6 0x5bf2c02c0e502ce0192bfac5b12fe9600e09b8dbab003373461d837b1b315ffe6149301186d5ff603196a6aff730f42b28dc6af0b5e5cbc257f99772088461c57f784920b4abfac5b30d155fce3b4876f0b921afc24f8026af8316fcbe057ed8eee1da43ba87612fd94a36930928d081249ca987d30f08bd5c26048808f04390bae3bb877505d20bacb8457f180ba100abf7c63305855fb69b38278afd717d42ff829ea64f0bfc99397e984160ceab8cc01d02a1299e124824b14ce5c6451f57e78a6215bc9d857e58aca065496857e38af255cabb2c5712eca5582bf0c63305811e9e3d388c6afbf0054077945a86a3089c0c9975310460d42a7bc5cb0b920c2418394f7004d06661d08198afbb1874b7257db8ec21dbc34e86f2afb3160c29c57118bfa5c42beac3ef2faa168abebc5f50c3d5dd62b781370a6208a4037859d2f5622440f89774afab5404a2857c38ed21d84be157d3848e0a5abe8c4a10d7d5f0e2af97c2af9f16f42e1868aae6308841de882b105e1f243ec9730833303142c395750336066494f96deaf9b161cbe654c3860e530abe6c65b2d215f2e19d833902ce09d2be4c7690ec2196cb7a57c78932146abe2c201078d5f0e32d873eaf83171434557bf8c5219a2bdec19d070e5eee17f836eaf7316140f257b7848e092c19c5731ae62061abdac7690ec20e843a057b3aad60dec0c994e6ad2f14dc37a46858d0a5a5abd8c76f2f355ebe183836eaf5b302c1be8d2aaf5715bc09b859d275f4ebc0c24ced868633b2bd4c7770eea4b040a857a7833a4c9abd2c12f06355e6e29b979aaf3b098cbce57a384c65cfabd0c04502a15e7e131829eaf3b0c0c19c579b89325e6628d851702d2100abcbc3db07ae145aa74c24b07b61af42e648c3a9d2098c4615795872a0f12bc9c935126e17324f3c9e513ce1732bc8c30306755e3e3b0876f0de95e362ed8250af1714d468a57898d7a13d2bc3c249048e5ba2bc2d2a70a395e0e1bf8c60af03160cb48577f86fe0f12bbec0f504395dee2be855aabef57dc1725763aec616729c0c52f044e15bc9c057798416147ab58c1592d615dde116815927615dd63e99686a8cf03840b09466903f207c3ef43538e020d4aa65d4cb2afd519e1f786d928cd5dce29a945f8efe517abb8c37d18115dbe0cf857f0ab55896b1280acaedb0d641605381a70216729d8d3b10b395dae17f92e2aed305ac19f576782c214129c1d3830b415d9698c859eaec74c64b41576186fe5d7e1878316a8cf519c235575d890a1412badc15922915d660ad9148a75308d49d456fb8ae20df4b7d5757845a5d1abaac2630531500617f932690671e1ca008832aea71e0c2d1575182b2061aaaec7830b35492e097955ca05b492c816574f8bc60a82b84d70904395d3601e83e2ae970c5c18283a4ae934b040b657478f065b9c2d151498f0e4522ba2c12904395d0e2f983f8ae8306a40d084aa8fd31fa412e509d807a00d484e573f82d60cf2b9ec03d04a15cee00b807aae7314d4ab1573782c2210a12ec5f304b9502644b885d0b36168c2af81ed28115cd6112973386fa236aad2c87b10514b76020831aa4df0d0cb7c525d806a40c4af5524f806a02ac818d5a504a11f6e0ca87db2a0907ae0f5903d2062101c81441eb83d6493c207925c83d7102c20a926e831b4b742174189831a07ac0c4573183e20702b97c4d72ba55cb620180ef05d95b66b8180632db15cae0d0929eae530d6418b572780be09dab92cb6b195a0d0c647572397a60fbc5e0572180aa147ab8fcb6b197214c4662571d8afa1cfab8dc41120b95c660d48372ae07018c13a503b81d65c0a816d03b205a408ab84c20d2e120bb2b8bc0610a221012b8ac579092e13c2b7cc22b0a6a5be2b1ec00b2c79452629a945ea27353449a04fd1a29244e47e784071fa144e6207841522715c4e11996f8ae2311cc0318402a9172b9c0398acc90b3522c42c40af815e3f7a8a4cfd7227e102c8a4484387de4fb4283886f10854d260199348ae1f1d843b7861b0de55c16b828c64a6930a9c9a495eaae1b4fb4423c8470b455c2e0168fceae130d7c04d945aae0f0d7c162570587de31a2b81c09305d95c069d885a2adff0fbc28356fd8426043ab7dd393260e20cab7cc787293a20cab7bc4570e7d5bd62c1873eade704ac256514d84c60cf2057c40b229902ae057800101555bc602c92bcaddf14d45ac56ed81ce5bae11a80c5021d4b9646992e52b795ba607382ecadcf225445b868eadcb1d843b786f2adc70ba434556e198c631c41bc8c60adbf0804106810eadbb08d40ee56db80b2100ab6cc6892d4d5b5e23d868aadab11ccb5356d3827e001c05656d1846a043ab67c1172d015b366388be306fa318ab65c2e905815b263b487610e8138762ed8e1ca67300d499c55f787a257daa70d58329c155e692d9578aa1708b4a85430b84960c2aa2cc22928b14c3e318930ead8f174436456b18a6a5ac2b35c5d72cd53a1601d8e84aa7b158ca9e54af8a6a52baab0c2272ac15486114952091b31e1446c5445845e511297ed58925f95aa62fa96a881ff08c407f56898aca5a22b62c03504a15b0e01c82509ec312f47b056c1806e0f8aadec5d92585553e1ca95bca8fb1594aa7438b871651f2a2ec58528b9500e1189402a7d315a49f453f384524fca985c3ad2615)))) (q (q (ReplayFast.packedGroup 6 0xa2c13e8fe69fc73f8c8084287850e0a3c141828922010a1e8b990fd050e44ba8b9c28d04fe45ca8aec5d90ba64572931c5d50bb6178493158a18bfe09d2c4fd20709ae433a7f1c2811fc562762708f6ca6df4dbc2ef85e123a15b2633196c8a45f627426b84c1245d627690e84c3242962668fd84d72191625e8e891c9099e4302c4ad00105163f2ac25d37b0986135c8e358458d5a1b2abfed8450a715fae7f08fcb04fa3fc2bd4cffd22d609fc88c56f788b25bdaba2d1d71ffa10448fb56ef8bea557e2f1861ea9ef4734ae9911ca2ff17f4b6c917ea95352a48008ff708123fd2a54d55f0822105c8e1517fadd21a2a8b4ccab17e60ddc64e4febadde31b212ec7832c5d06660cc86c504ba5e3a3fdcffd2392102c8eb47f99076234a3d3c2e92fdd1e66125984a8d8b031cc2f425d83325e0413d871b0ed21d843b798971fd601dc29c970f2dca5f74bda87410e7e0fac2fa829507125cfc8bf82db0d125e1c073945b2dd25b6c042801d00424d440a8925b312a1a9c3cc988b0f4e53dcba2916904ba1fec3fc883b114a4d04362937aa2d343eca549168ae8b0f3482b904720f241ec836823f007a188c08c80510be64e92a7bd11320ee474ca54c62328391e668ee911f210645c48f890cf079e08fc01a805104ba04643cc517f80ee0664bc0847b020e0434be797a92e8a0c5a7f5d8970ec20664bc080f70ed25b7cb7e847b2e1e1cfc2be8443089e6274bc380e71fd614e23d3d1c323a2459c12e85d70f4e1b127f5d7eb04f61c6c14b97fd3132099417485c9013e53dc01495293116627c8bf8fab29523faac4fd11120ea56bc8be589db12e1d843b481992f021cfc2be97eb08f611fcb7e97cf313214e28bfc5d9081600c483b94a922fd626e8bc94a920e162663b797fd308b147c9b99845062d625e0cc96f78ed21d84b7b58958afa0c5c35e84aaa0bb416c205905cb1271af4c2255af811256bac46c0391f8152a63128089295202a2c45c5d924cd62269fd8d26b10b468c8d2840b1fe154a6a9491ceb0df0ddc5285819b03261bc8ed8407239961be2068413238561ae800841523995f06c3597c0afff1e0cb1350b5844e42d29fdc78527f6504abfcd50129455f06c0897f8a8d704ac2534687b0de302a175c233045625520ccc7690ec2199cbe080e708aa51ac0cc80212dca1d0c14a838928b50666be086890d0e51acb6d810d00ea019c07384552f0e1984333865b0ec254bc31e87690cd61dbc92d979d0e8606641ba83892dca1bd430382952dd2516c175801d29da054c0b685370a1a621417b97feb00743c425f90e6afff1484c4498030d2622d445987c9103a5ffcc45981104422ee2c45d7471b722ee409b8184b11361acc46546baf82039c22c844508a21154bc386610cce196c3b0952f0c7a1da4335876f2dd65b7cb7e810f0ab6087cb7286070dea1d0c2908375071251acc44988aa8d71d843b786f50a421da42ad86290c7a51ac04f989185d20a5ac01d8033121623e6b683431759600e5dd9803187562362908691311e14dcc39988ca8d71dbc5ed925b06ea181c3b4866b28b60994a7b8049025e053c18886bf090651aac05c1950aca5a1aa35d88f31225d1c3498c391b86365c45d980b032a1c14a355891987636ec6e28dc9032a4e02c47c69130e637acc3c8c571bf215a48d6588db0f237d46ec83ef2349622e4a38a7b2eae29cac44c691157e262c55b856526f153de3b4876f24b6009ca7b86bf024655f2c0cd1f723ae10248e457c18cb611ecbe797c130325aa4b7258878baa4972c42c7690ede1afac41c785078162063c28694a6cb4d94863587faaba61f69f08692b0f708ac0c258799b120d0c5ee549da93a4c12c3bc12102a1518e3c19462837f08840df5875846661ce3c385a3260e502a348c7850d2261c69fb9410b0df0ddc67b586d9eda1afa5edd7b717b502ce15680b305a561aec08822b044a2d4a616d86b06f20df4616586b9b520ddc62c5869873e0aac1838fbeb0cf1bfc0ca856b0a855d16ba2830eb0cb0aac1c282d09047521441194b4b07b60f418d581d95be2cb284bc40b212d1dde3bb87750c660b1cc0e80970439618e2bd873eb0c3147c531585f873e0b6212fc05104bd617632f82d2b0b7537c447418980de0622c2cc14d03c92c760a697b88e9f15cc3a74adf95be2b841bd8b1c95bf0de41be8adeb0af08ac1108ae0b0ab0e141b858538ac630dac28c2330b450b9615182e4b09f198c2e6584d91621cb2c25d745004d612614c803f2cfd5ff6bfe96db052d611e0ea823ab08b04b42555843afe2147ac20c391078960fe0978316b07b0e14baf583b8ed21dbc1c297e985fe5fa41b756c9873e5b22c1cc39d06255d0e0289742b06f00fc03d58358efe5ad2c19c579095a13d2c18c12309e160be9888203067960b618186beb0570e740a181dcb0531ebc054582781c20b9285ac1932ec5414685a803520a1609601a978ca99715c4a6557458eee1dd40929744b0470e7416c58218562027ab95c1a52e55607e3c283bcb03b026cc064847908e1082c0dc24b02524a7ac0cc5c10b8e1a2ac0bcc391b2e0dec6e5432d82b20cb2c0ac0e500c9604e24d851ab02308cc113822d1691603eb519552a073496481c840b24d5603631982c6b01736e42b48dc2b01308d4061810eb00f17f41ff56fd8406) (q (ReplayFast.packedGroup 6 0x164435684bb0aea5a6424845758b1e163439284bb0ae94f462c78591097e1ab49e888d2b2971c942ba53d1a7a21242214c5930b1e188c214594985165b0aca3c08b0855651641f8882b287048c01346b38d660beac72c58731c965063c683c4a983188c2174507aea65304283593f8ae20df4a0146278486189a419c233106564f61d986e10ef164ee3c291f6b267018cc99593987421d1ac9bc6170c221732c9ac6df0de54a4e9498278b267181420159318dce1472c97c3612a0d6496c9282eeb25b101c7fb55958bbe5652a73c19329ce52d2c95c01501d609dc962592987de375a620c3ef18811ad635c86b50ef1649e37187790d72147ac92c0eb0589648e95e85f92fe2018c96259218bf609da9ecc0e127b13ce61be980a9e6f3ce479b821cb23f19dc12c85f0b23b1e14a4ec2332939646e36e86db0b994e163c28881270a4c32c8cc3c103ee20ac3e49508a99308bc1a194c92a41613e329984eb22f1e449df539b8f1e4e6c36d86f2aadb08bcab653d3845e036c3c2867127a5645636f85370de1644eb0792cb2c1555b6ab68100a7e34fc49865509845254229f7d3ef310564463c686f2b21f1e0cab148158f121cfa1cdc39b1029643628a80610809642e36f851cb1af128c2ae51f78ce60364a58516fa2de3ff48fb8417239161ae8fd9201098a47428b7d86b0832104c7fa4285b1ae45bc145828521f564261ff9807320f18043bc58f581c263d2c82c40b23a1640e8d691b10e4a46cac80d4d705e61a24c0358ffa22610447e558fdab06009c9cb805705e563ee12382f4b1f30f641ea845eb1ef08bc1df5447845e1e14a2383beb1eb19cc34a86b105c563ce334845eb1a317242e5957d004d625ec689899312d63c633898a4b1df16f4bf858b7b16e472c90084d7219563b62d885bb0cd1635e8d798d7221963ae02c807cb1d3472c20b8ffeb1cf472c8f784c1219563961d186670e8d60ae102820d01865b74c1581492add638e3158668b1c31da43ae86a4b1bf160c3a34619873e1d1a309c6170c224c520a0c6130c324c5209dc141000604eab17c5f90c3d42fe3c182272c5d2fa61bc8be8837706dc0dd90beb1b70d1c1a08ba0b02f2fac657837b1925316e1bc8c5a985b30b4c0b58bd85d262f2c6cc7830efe3732c5acdcb0ad6370ac59cdf91bfe15ac62b589b998e15ac5f9588ba36a46f420491b6b0af1834349564d8bbe5932c25c2b130954e9631993a4a2bb17848ae57c78c7a622abd1c22930ad5e7637197c6af2b1e34bca57918dca5e42b9fc6e52f395c0e37097a2a9871c5ca6154518cee5142b65c6332d95548e375973ea9df1814b8144638e26548a06fc59308c5021e04380dea2ff53cca77415582b205520ccc199073e45fcc6d98ccb1131da43b096ef0e815ed68d79721b1b2468aa0ec0592e410666bc798db22fe1da43b096e50e7e0664274958a833303dc38d98db22fe5b940cc952d0ed21d843a08389316a507439f855f2a565ed4be083750c0e1484335869d3112340c68297ffaffe5d4ac44d4c5311262cab6cc4eb062d50769b791b1221a468c838803d283a626c31082c4a2df45bc13e911c8bff17fcb6c58dd84fa5c12c6dc1992dca5bbe34d96eeb1b310248d258d78502458a9d7c22d275d6356007801700fd5e2ebc58b78b1a717d42f2861eb1a3625cc67c4cb099a43424efc5cd2f26279c29589deb19b042416c429385261ffc41558cb955a2adc2428aa0b193026c1b28129035561a6c34925ab18f004400c807eb18b0164a9a58c380b25a9ac60c5f50d1562fe979938d099a12cc87943b983164fbc1dc58bd80ae6282c5dc20b0ab162e64428836b0970694c2a537b836e04fc00380a6a6cb612c9b2937ab16f62dc86884d1218162de26a84d323a162d6084917eafb747f48ec8409239545febed917eb1674de45f9834716a559460ca8193193555763c196512ab962c6073810eb15f08b44a3530b81c24c2ac56c5ff04e55ff61559854adef35d41a28bb89ad735dc1a28bba901330941bb8d6a8c4f189c40488caa7c71e0c9f18694a2ff45fc1cf96f705b2199c8bf513ba276620abc0c14f00915b9e2938cbcadc71e0cb7385a0a2071e1488153a58bfe5b8a8bfd3a52dca17d40cc861f0b6a16ccbc796f72dfa5ff423d917f0ec21da439f876f2f015ff63b487610e820e2439f876f2fc20b1434480152d4e5e06bc0857d2ff962ae22794a8a2eb2de42968d10a20704dcb984fe99fd244c48818fdc9fd345d4881827d1fd145d6809827f22e9440e144828322055f9e0ac8227026e5f9a9d2d3a50ed21d84c5358a98bfa11cc34553b1845a4ec2c53c4550e85629689d9410b10308ccc4058a3995608945f95881844e2faac14d1af2bc7468c20b8ff0a8b701cc0c553a5a74a06641c496ef0c52114423d945b0d1617f4a54545b81ce516c00a96a729514e9622881990bfe5b64b7794a8a2774fdcc4050f1811a578a25bc4b709924a0a86dc4cf098e12d487846878d0e3412403d13b20b6436c045802b3052201a8b9ccfd22bf300c1bb8cf2a2a7415c85781b7223544be26895d2a20f01449d251018966454a87ec5dd22bd436e88388cb22752aae4ac8aab0a562af286ac0311e4d3f9e86990db097e43527f1c2891fc13f3618d987706253f262ef9206850f0a1c7f18fdb1f920a147e64fe39fc6) (ReplayFast.packedGroup 6 0x29aa7e3ca6b13ba25e254cc3d707b203cc23b4a478036004c03d4a0987aa0f6c90c922d097e48da48ac9151412291c7e38a9900360f5400983d70a7249ac92c9039081201fc30e92849f8f291c1eb83db0dbe147c1058203253a3f1c0f0503787ae0f6433e84769f8f006c1ea83d707b640dc7e39273251a102c30e935b254140de1ea91caa04318743794fc780360f5c1ed84bf24d2102caf690369f8749fc92c84bf250d2a66297853312ad291e4ee85c90b6e17141ea85bf07b2291c55985671586196c22f80cf13cd291e4ee83d507b215b42b08abb0cb6117c06789e294132454012801302a211fc496801b07aa004c47a807b00de2824523902509823f1a523c4bd09723f02504c3d507b63f0c81b84d3204127760cf94f2922b25f448a8a9c929f1da423b49159532067c54d858f033a291c1d4820d0402063cd118915046228244ee8a5f266a2a8c2b1949f129e2a84d0d93c12771277654c964b31f2067c54d819d148e687c4ee86671545687e1198379343d688e4ee964b1532067c54d819d148e0f541ec845f0c7a199c5519a1d2a96297ad0ec23306f254f2504c3d707b2036406d8a08b4370f5c1ed815902b6686a3a4c0f30e912a6654c964b819e277254cd4f315364a740f281e3025e08dc4a78a5f153a68745239a231546158c54c8343340a28b254cc3d707b6592c54c85190a42596ad11c70d1119687e1ea83d9344568760f18a9d043e53cc54d83d507b26874d0f8aa33447117cd10c63d2a79687ec7289dcb43b078c11b8a5f06f22774c728aa2b43728b4aa08a9894132a143a48a08b433545c9805a178dc20cec10183c8b33716c42de8611333568563708339273a5f2ad09c39133696846b94831ab41f65ec3fe5a0d88f264cad05d4d729e25872d04c00f001a07340d556a7a9e25a9c1795a078ef2153cd0047338e721ccc3bc5a0585fe667ad01c47b3265680635a84aa90b32164a2859ff85fe57eac10c1a5304167f623d96f0b3f715c41139430b3f31e2437959f7b1da11ecb6d59f58c021b7cae559f38c6e0d8416359f198ee5144651517f8af245facf7c6290c561de2b7dd6fb15b15df6b84977cb3db199432a85ccb0270e740f25801988e36ec6f596fb1bdd36ae3ae86be98b71b84ab84c2fb002316c617837d1b55316e1bb8c5aa4c70aec341940ca4830594cf44099812e026431d515d8dbe604a8a2c76f0ec21be2870d26322ba45142e79142872f0e5c9a750df886618ea86ed0df2482437426590e0a483133426792408feb1e343fa59eba1d6131c87354d3a68200dca6959e98dbe146acf1c5c333c560cec1984f8b3770b6404982d0976766ec5d959e7a1e24adc46559e581ce0bcace6c6ff032a6732a80c0db0a524fe4a80990e81bf0eb406f9450aed318bc1669692a91b5234ba95537aea6224c4229536a7e318343c1853527e1522ea45807100de2d62375c6eb2ed1151e2a398928b5316a415459e3855e49b2cf0c46d3265677e30b991ab3bb09dc405805b0ff9676e0209620b3b3015c14a807eb3af11b420159d584c60bcaa07d40f01f9674e1bb9412b3a30d0c89d59cf83260dec0e147db8ad61f6ace6c2270aca4cbca5f8542a877003401f943ab3970d0ca5959c99c4a231ace3c2f70625671626896c0b38712fcae954a58b2e5292ca1c74708ae0b62c34c0cf30455f8e24b97e2ad93528418756b9ad9261a2ab0c81d0ae21c040c994b506f65614abf933b2ac21b4c36b932286b70d6c18741ed870a5ae2081c041328503f607e81ed020567061d581590fb966fe26484c721a121ae105836e89b7167c26d886b112152ee3c081950ad652ea3a2c4590e894f7e11780db27be5a52cdec5a1297e1512a8cc3772826064ca8c59bb96f266e61c899b78f220f12cdac79307895ebe38897aeb2830e64ca0587db0fa4ee2cd9c5873271458e13e827f1fe13f8e7f19162b36314d42d159af8ce6589e3c19627321d3f9e9178fe6b35b624caa059ab873a65ba359c11b0d6566a62ea824eb34f185430d85ccae935d2410e59a5b1260c4acd1c5e10baa486a87ec5d321f963ee12498fab34353eca779522b33f1b8419d599d86020cdaccdc67b0d49666605082d2b32f0dd416c59958bb63854c1259938f6222bc453599199d60d0c5c0598f859656aacc6c46d2de1662e115822f15a9662633b9466b30f613c3a05985868209648b141bb8376411c0dc90728487090c0448794b30713dc29c51078482441acc0c5970b3265b2b38c2952ce159d62ef9675308965fe08c84c332fb1ab424a597ba9de03ccc9953c98ae2089c9e45979b21e4c1cc4159778ace4062cbac06f030965ce1019310b2e31b7c28b487190f621c2cb7c2350186078aa03c227280d65b62fc83feb2d715f46ea546d834e51b21e1c239078565a6cae85cd087a156acb3c5f92b956596c3c8dc8a8db068c01343bda8da0ef2cb1c20d0ab96586385855ca89f06a4a27595f8afa1552caec70f0e261732cadc01100460542b8cc00d2e3165662fb86e30b99655e02384e72561654e2688f92b29b0104a4c486790ce231272bce5f329a395c70185bd32a5655616d95dab2a75734730594588526514b4c59518fe25792ca7c01702a1651e2c9858f328d653672f8e3f1cae566c730594b89ca4dcab4cc58f0b1a652a248c58f0b221ab424845758b1e))) (q (ReplayFast.packedGroup 6 0xf5c1ed932f2862223c1ba885710f222844e986cf018665bc94e818f0a3e66f42a1847b14c6037c52d5381890e2814339890d04624f8a9acd8f921db033c4e9503987b20f6c3809038950b121c50286730cee29ec23c8a5a8f27439c539877f0f262a14535995f1576298c2438a05075a5f940ad8946a1cf121c50280d901c22434557c47b14b52a163c98abb14c629cc2b8877f090e28141d683d507ae0f641ed944f0af229042aa94f303261da4106847714b6038427889470a424d623c9ca7307b20f6c52f8793289e29041bd83db07b2513c5208193128e04dc9c0479394be29cc2b88227035a1c6c01283d500260f5c1ed8a6b0b121e4c53195410dbe289cbcb894702a20564290813721da439c20597aa8f2715c4113877f0a464fa4a5f859e890f2abc2438a852a962a0ca718a410e0225e4a138793018e29cc41199fb05464f5aa71c4872a96274c2438a85155e552ca138a8312f20f6c1ec944f14d60aac1c280c714e60b541139a20a84f121c5428aaf2a962a0c4bc837506f629044e98ab785562a7606382ce931f2a7455b898e955f121ca958aaf2783199c4e94aaf955e274a934c5392c1a147a557c6c5090d2a162438a8513c62a143338792950b121caa58a9914b62a0c5428a7b0ce249a45358aaf0c7a29cc2b1995f2ab92abe24387930186608a542c47f090d295e0cc940c93c70f541ec80c50b0e117a3c9c4872a96274a243c4870f26645c3c8984112d5275e11494bc927f036c33894b091d700842e2867f336a684cb5f837f040a63ca3c9c4870f264f042af968513ae24fc47589e2949b1b7c28f49e3a8822a641eb83db13c62a5c52b8a3d1586036c1d481932a82684c5578ac70f06542a4f1c3911532278c1bd8a4d1456230c9b889a700da3fca526c9e303260ea41c882230b26036c5268a35293e230c3d189b90f6652f2526c37b0e02088ccfd9485104618f444882a30fa60b54521c0a1339d278ea2082231532290c5118a5101b6230c4ce94e3290923ae49f89d728824f04111855f15320f641ed83ab02b20e444f188eb148629442c980db290a223c3d1818f032a29342ae875d308123ae111855f15320f2ca1388eb151e1dfc542859f2cb219d2542c5310a562a1455d8a88a84f064c0ac83ab0446164c06d87a303fe1f4441099cf296a028415182ce93c70e441118a9714ae2b0c2c980db0326670444d93b9336a2b1a49fd3c1153224fc06d894a927f2a64a1389d728824f04111855f13c6257c49e893f0e020dec0c9839134260f144ab895b0ebe616c9dc49e39532509ca2089e3032624faa13c5931295278e4f1889b12be52144ab49e38756088c3ee815302c217242db85c50b7e0f5c1ed89510a3e1d7cc2049d7a782088c54c85c90b6e17142df89d713e6164c06d9427118627244f394851136278cce0893693c70f641ed81950326278ca2789cca84f4f044f985c90b6e17142df89e7132e2a644eb80db0446521444a92a9284d5a16bca8486a93f0f5c1ed815902b628d4aa08aa8a78366e447d49198c7a1a52477c9012a8224623c9c48711de527c3c989210cfe006c01085c50b7e5afccda8205046e0dd49ee92c511ea09dcac093c10c7a0b2ccfd82c5070624a23c9c7930cfe0ed42e485c50dc20f241e282010406081410494f3333e4f743bc839506b21c629e0c3d907b61bf42aa891d0dfe5e54494528d91ea277448e48ef890e645c4774abb8a6e4a32477c4870042004c47799b901a12ade55d8ac292ff2afc2b28ab692eb26c42b289b891df63e4d1588ef131e25ac54c897b0b2618f41eb94410cbe25d44c586710efa1a5445d88b3112e2174ac296950d9e261c118968528c616844c1852109fa25f4a99897e91df63e49e0801b002623bc34f807d345b0f541eb94a891df68acc7c863d153216dc2e2866928820e441119a3111de68b45618a51153a0dec8dd5a2db45a290c54b8a8b06f654f2477c3cb158e23bc5299489157d68c61ec83db29e615541009a2f8eba0f1ad16c67127c615c455dc565157568aec7c865b293d63ce16287fcac270f641ed9612a8f719c4a3153c187aa0f6422f93c100421714a3d87932efe0b14b5f820527b951ee2db85c528f54f069e098f307aa0f6422f94410796197c55f88ef1316294c5639a298cea5212c79c66731f14f064618a9907aa0f649e098f32882117cc798667152e263c52b8a3d0b26036c11181930752257c56199c10f06542c44d8aaf321e689e290928cb1e71a342db85c531f251eebca8668a7831a342db85c507aa0f6438d99b931e52a7654e856b0ae22aca54ec9870ac6260a4bec97d0ae615c454e497d92fa15b44c352a185560b52946c6df2f2d3f1ec9e86df144e298c291816127821672243d49f121a2a6452d83d507b229cc1188487344e117c05089d3019e25e49508a831f8e15c444887d325194a86caf83d907b651ec2b292a0a8f708c42ce8895255251ead13c65f13a568960a684f69f8f5214ab38fc6b4472774535448788aa121ad0fc2ff0625121e24384573437608c4e9448793a625e4539845730be2a0ca1c8823090d657e29a8946ac97157ca42859d150614bc2c18a5ea93f2a6424052a1ac2629aa946d9cf090f6194520415f82be121c282528586f655fa935c3d907b61c2ccaf52698afe277254cc689153140e652086ff289e) (q (ReplayFast.packedGroup 6 0x4c3253dc5910b1e2a92539c2ff062929ae1bd938694c70f5c1ed8a2b2a822a22477c3d707b623ba52fc3d707b626bcaa0899a94b719dcae24a4d819e604a524d84d1121291e4bc842694831e1c3c08ac292fb61bc4c3497992f214a44bc9a2712f9289e074847692f3689c4bc8aa8940b1e04ab649e387de51424eec7850d2d274e3388673151e2a64509497d8b9216dc2e285bf12f92696ae898f692fb14d44a849798a5a255a4a3c67315252456524944f1549243611281950381239e37f87810e5d2326a8b956a90db08443bc486b8bc25cf23f2d73d097e564a3c9c6e1067117be32f861e8b4b2134b054469833a0daa213c469084e0f648f144698982006c009807b021241f2213c4c10026006c03f827b00f603dc21385a507b600dc04580a90f621ebc41e87ef08d245442f796c10e5b12fc8ac442787aa47221fac6ad0bbe08fc01c88b902321f9c3f88861092612541f983f50fca109c3ca45a58026006c26085a500f51c0e2f08e808b4b1c0c26083d507b20f6c07b872d227e453c8a8936d0212418c01b808b01521ea43d8883f107a1694b60472d8e060f541ec83db0e5a4944929853d0f2613c454d961313ba25f4551479387b60f5492984bb24bd1cb62608013003601fc13d80f7004a0f6c2f0803d04a21fbc41d83e3095e12e426990ef02a206b4084924f214d1c0e26083d507b2455492c9277007a1c0c07b81092152022c05487af0fde5752381ca4709811b063bf97e482bb51fc0ae45a58b4a38c48aa85ef8bb211548ab45ed8efe5d922d4c9af07de269a29fc2970c3d136617f8339066e1d9c43544c187aa0f5c3fd44698bc209421c7c7670eba1bd212fc5f304bd0c9e87b84c1250103fe2af85710ac64a32027c48707ae0f6c50283ad009e2a0c07f8a7332be0e3c4bc822721ce2a1423d926b064e11fc52d8a6b14f615943c197d525a2298c0a98a4c871f013c54180ff2782278a193c04f150649ac53580ff031e06540cb89791482161c1c7957481ff29cc0278a8309b2584c53584690142121c1938a7b140a243407f856521da25e226cc46901420c9c53d890d090e28142af80ff14e511a6539832714f624342438a0509b2157c07f804f150611a42be8a6a88d32434243832714f608c450286730abe4f8c23493b9009e58a42e792b5111e4c6c2f885ed266e189443c8a8311ce0f2c2c392f112f21c0c46444d9921a08c42438a05064e29ec33998f90c7a657ca314469921a08c41938a7b0f06121c502867301b2157c9dc96292d6a2254954841102010c9e2438a05121a03640278a83075a0f5c1ed878b150a0c9c52f84690abe161c2be897914d629cc11181950b1e11e452d964b111e215c3d1846b02a60fbc53185970a3e1d9c3b78fc688d30c9c52f804f1506196c5428487140a243406c83ad07ae0f6cb0998f914d6028453984790b1e08c42b08a5b21da657c4bc859d032a5d8c447837510ae1e8ca55846b02a60fbcc304327809e2a0c32d890d0b06584cc7c8a6b014229cc118995f21da25e40ca85652ec60dd43a342d787b20f6ccb040df8a4262fa027c79312f224542bf804f155e013c39680f714d6245406f84d905ae175c393863d14e61dfc2c6879312f240e42438a05075a239c1e583d507ae0f6c33b80e1064e29ec31f89d30b0a297c360995f073a166ca04888f1146215c367846b08d24fe42f78a63113e147c3d5894702a602ac11687a30a7e4252193c47f009f29ac48a84d914e61dfc3c98979121a08c42d08893111e226c3e4804f0b0a21b452f404f89b229cc3bf890d0462168444a92a9111e207498d8487140a036406f82d70bae1c9c2c6879320720eb41e58a7b0ce618fc07f947f266e040445085f10056013c19393010b511366539879312f2157c2b19a2285af037c31e879312f24d643c9897921da29cc3bf84d9121a08c42d088930f92226c44789a514be0b5c436c85714e624341188487140a03643bf858d0f2625e481c83ad003616fc00983d707b62a142bf88a114d611e43678a5b270211a4bea8a632a8209e4513894700f65484ce0806f064a14fc7f242d794e61dfc81c84d9121a08c42d0889111621cbc1ba888f2636121c50280df0c7a29ec99b89d305460b5a26cc9a514be037c31e8a730efe16343c989792072121c50283ad07aa0f5c1ed872d08fe29ec33990e70afe29ac23d8a5b32be166ca048893111e235c451886d10ae4d0c36793f928520dd4531851f128e054c105822d0f465b7429f812f09b126963c989790b0a245606f863d0f264d644bc472d8f2603144bc40df81be297c4d2879312f20f541ed9a2481bf29cc3c98979134a27745358563150a1dfc2c69039090e28141d680df1146228444b884911a216842cd872d03d212d42a140df895e29cc3c98979134a2774535856301be29ec3bf90390d9e4e042cd889111621cc41ba8914934b2a1406f8a7b14e61dfc2c6879312f240e42438a05075a0f5c1ed857f0b0a29ac52f878f27d2224c44787c910f22284a138a632a82289c4a396b1134a1874c9a54278d9e1e3c24386d932ee289c52082ff0de61874d0a53e98abe29cc3bf80df14f61684118847f12194e0629085232f2e298a06fca7301be157c9c0879312f2031422a9a1a81bf29ccc578a730f2625e44ee8a6b0ac64e042438a050ce61dfc2c69039075a) (ReplayFast.packedGroup 6 0x171416288ed11de181c14a96e911eb25e42e485b70b8a16fc4f389ef138e1e1c33985a327c22772477c5c52a96013c4bc85c90b6e16fc47789cd13ce1e9c4f948efb3f21b844e448ed88fe05f2407c0ff12f20d0c1158a23146a28f43d3c37930e51b5633987a6869f458c7f1417d803616dc2df801300f605f41a793950daa265c1a38345009e203c30f8286901f1e3c9888203251a272236ac17d0daa203c027834711a301bc47b480f92f2006c009807b0982203c377984090f766e4027480f8036004c03d9a2c8dab05f400d801300f616dc1ea85bf07ae1b54401c61f29511b563c786d53082013a36ac17d069e4e5400d801300f60f5c1ed8343068e266c7fb9541251a16a41099036869f05f400d801300f60f5c54c8487076e0d0c1a3935d14be23dc1f7806f1fed05f600d801300f605f42438343069e1f94854434f890e2a6400d801300f60f5c1ed86d511de200c531954101b60d3a401c487153228bc54486e128d22ab49e986072f3d1b562438a99100628ac48083ef27be1b52401c01b002601ec3f2c263052d05f60be801b002601ec13d83d507b63fec7fa90051f964dbc35687e48fc317cc08c910682fb05f403788fe82fb006c009807b00de0b7c492817d11f619cc4bc84c107aa0f5ca5486070dde610402789dd1176225cba9892085cb1da43a142df8c3a0a8207fc98306860d1c07f82df13360b94480834f13ee28d43c390a92e721f7e9558880869f0d3c36aca3b0f1e18749d3865f13910d3e480822b12f21e1451a9563112a4aa4854810085cb260c1a182df146a260c1a182df068e0d3c4a789f705ca1b0623f8a3a85cb11ec515822b12f228d4ba9888f2636215c9ec82e128a2528c12f8803267d0b7e16f86e101fe260c1a383a707b60f64a2783d7340a0bfc99381530416084c3c9896f04c60b9452086d508ee24444d886c08dab681410582ff004217149ac46c192f22a2c54797e512f50b9616f8983068e03fc4b782ff0f26098c370932707ae0f6caa0822b07b2513c1a7897914820b945058ab3150a2452172c2ff0f26098c12b9a050416054c3709327074e0d3c4bc86d5125223fc49085630cee1b049c988f5111e0e1c98d82e506d51b56370932714820bfc3c9826304ae6814105815307b60f64a2783d72a8229ec11583a7069e25ac5548a1311da2b0c33b86ff1362261c4c7819506fa1e8c3ef87e114b6234443d880f0da21b5499d95f726fd26c601085c5070e0dac16180c333561154c11496b8dc24c9c5209a0502a60e9c4bc97e505fe1e4c1319a05041625ac1c2831292d700842e282c306d60e1c4b5496f85fe681410581530dc24c9c1ed83a707b2513c1a7897924d626c44df878112de26e216fc6e101fe260c1a382df340a0bfc993815304161e4c13189bf13721e041ed83d9289e26c41d3897912df5f944b18997070e4ae216fc2df01fe260c17f879304ae68140a986e1264e08ac1d383db07b2513c4bc8a41140e558c447931b27b2282cbf2896f070e0c4a503c6e1264e68140a983db07b2513c1eb954114f62acc5618a2d130e0e1cd0f47a784ae0b8a16fc0ff13060d1c16f802107ae0f64d0282ff0416084c3c98a070f4e11da503c2ff0f26095cd02820b02a61b8499383db07b2513c1eb954114f608ac4bc80210b8a281c5458a97145a25ec1c3836b05460b0c16e880d14e61f240979974945b0e9c0ca95de85bf2a6451640ff93060d1c1a180ff15320b7c06d8a2b145b269c131925085bf0b7c4c18343146a0b7c4c18343068e03fc4a78900943f0e1455b494f93060d0c23f8a3b0f0a08accd888910fa6287c4a783db07b2513c4c18343146228b42b0802507aa004c9b6815131cd4db61c38235018a4d4a50fc3db07b2513c51883d5120a28f44a784f7025e053479c8970929f1154c3289c8920b1c341c4858311190b7e4c18343068e03fc17f879304c623dc23f82ff0f26098c3709a0504160b7c379875d2ffa265a16fc5b70b7e187a07fc9050dc20b7c99380fe85bf034c01085c507ae0f6406c80db140e681417f936c81ff241437080d305be03fc3c79037129e038481089a6929f1e3c810899881ff241406980210b8a0f5c1ec80ff143e23fcd0282ff129e4db6105847726b31da4c1d9432943f11ec509894f81c22a3a16fc021143e24a40709a0505fe2a5c105894f0f2503fe482802101fe0b7c50d9a0505fe038410587931526253e81c87a78ed260ec3d3837281ff1b84069897907ae0f6447f80ff26f203841ba8911129e5fa216fc90507b60f64a2782df1416158c17f897926f20dd418942df81c219cc1ed83d9289e25e4d0282ff04161e4c12b847b1516158c9c99379111e0dd498d836b05460b7a482c9f701b20384480847b14551b064bc89290d822412946c6e1067949de3bf859e9307013c1bf99b6923b24742b0856f130524764c38569156524161ec83db123a513c482491587b20f6c48a526ba72a2674928c2ff0f25455641a92d894b70eb452d50ed8ece1d0a4a3d0ed128e281a8a7c76f0a3d43de2429766a1db19c433b8a1aa1cf0664cf250a980de2402853c3950e8542561169700a0730f5c1ec8a268af715ecb094fe5846a030cc584fc78ce619c449d8a9912952abe20490c0954b08c49e24aa381ce675254dc57126f129ce1c28a72950b19dcbea4a838c1a))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc90f92272442512435685dd10ee21bc36487cf111e22fc0c3859d10c23d82197c0ff04b2187451d8abb155a05844ad8abf004225e4205945f22922b1cbca804e85af096430e80ff147600844bc82f707362a8455d8aad157e256c36c832f045a206443a87cd2892102c16b439b84b2187452386ed004225e41ea83d707b612bc91792970736147c55f895b02a64ec21cdc3db07b203fc01285c9061e513c17b8a3b004225e455698cb0db205844a942d7804225e4a5942598d320b5c45e801b01fe004c260839b003616fc13b847d271609644688a3484b3238c12c880c91c72344509480d91a2284c010897907ae0f6c54793d9101a1f2440b833115521b7c28f895702a608ac0c544c1809e006c009839b0f1e54ba1cdc07d00423fc216bc8bd003603fc2df82771376266c16b88f7004225e449981592a1208a43e48893137200844bc9773229216744df804f0abe4cd4b09897512c50b5e9c5899912f2004c00d807f098224cc0ac847d134e038433b8593075600844dc953b045a519cbb987c50f9245244d789bf0f46224c02785370736063c2ce89ad05ae2472468c02112f21f9245ec8bd08fe256c03989ba917b234445e893291a301cc46847e58f0e527207fc0ff0fca26ec4ad8021003616dc1ea85bf00260f5c03f861f00e6203c80447e581fe11fc3f248bd80e223c23f2d37100420f541eb988485bf102c70c417d859264ba07fc17d07ae0f6caa080ff12b627bc16f88bd11c61f9454948e3957e05f4370802112f203a481c98090ed2262cb89837706ea5fa452947e581fe256c0be83d707b6550455688bd157e1e1c1158979150a1f9450d48bd955a056c0338abf0042452216fc0ff124a03fc4ad83d707b65504556815b02fa008455f878728c103fe00d801301fe0b7a407d00b08124042401c02107ae1b062058417244905f602786c12a9666e40be89ee8d83013c3c88487272a16a6cb9928c884f0a5430f406b8db243da010c01b07aa004c1eb806b00421874a5480ff88fe01ea010c0ff0b5200844bc801b0026256c7e3842700f604244ab823330e6518c1ba94b6884f25e4d1686070042256c7e385a90f0a1a5c45d889730a2255a035c01b0b6e0f542df801307ae01fc40180210b5224cc1a0893d0dc225e421383d707b6550429c878f0de6181c34684af12ae17142df85b70b922544009801b00fe238c1ea83d90d3e54a4360807100d623c423e894b07de474c79391c28d830f541eb95290d8225e42d4823330e61e1c1e583d9108e3fe499e900507e6188c39396688f4f11dc24046c187aa0f5c1ed8ffb23aa102c8e345a9809e552c2d484870042172400d85b70b8a0f542df801307ae24ec4ad807b0ce65e4cca083972952257c49689570c0e15c485f4699803616dc1ea85bf00260f5c30f807f295116a60278791004254bc4788487009e16a49ca80130f2254bc00d807d004224ec49980710f2200849888fe104060964946893c8b531e44a97817d80360f5400983d70c3a01eca5440ff926e00864bc817d01fe172401285a900420c3c47f822d2ea622443e9954b009e0d0c51189c906260c5c1ba839f073a04bc51e8971032615c4b4340218b521a344bc817d01fe16dc2df86e12a96013c1158347004226e430f899d33f21e9c4df4021901e0a840be85a901fe203caa5804f04561a644bc80210b8a181c360829704c60b1cba98895116e61cc34983751f1d1b0634680210b8a0b14a6d88f48d3317242db85c50b7e279caa5804f345a181c4e9829704ae098c50989dd116622f498d883105c65044069980912f916a60be86c10dc2552c02785a9068e2afc48889b88b5308b41eb83db0d82550418e880f02fa03fc4bc80210b8a013c1a3878711de26ec52f899d08fa056c2d4935d150a61444cc8893111e039ca02867f10e6207442b82c52dfe60243a9875712c611ac1bb869891df08b4370891107ae0f6caa08aad0f0e25e414b826311dd24463c790208d8305f4488804f06861b02488d54b02f923fe0be8a35068623b6aa5804e901f05f4aa5804f068603fc2e480250036004c03f88ed11fe0a6440789112eaa0c3c51d878f280a4e9c1658312922308ac4bc801b0b7e0f5c1ed82792a821b84cfc8a410de61d843c79039155a2a4c50d8a85157d203e47f88ed0026006c03f817d2a96013c115834301fe00842e2880f14a228d44e986e12eaa67e41638ac306f204249eb98a4901f03fc0be954b009e25e43c2868d045600842e2880f0dc25d5437982c70ec240e44a385a3112a22dc488837512320b42488c97930e5203e07f85c9004a0c3c189839f101d240601e959491ff25e44768013003601fc0be954b009e08ac1a1806701fe172401286070c3a0a5447f878512020c4c18d830f025e4a340a981850f961f2445b88933362274c34b4901aa96013c4bc842704560dd41cf839d120261cc528490186ea552c0278785045617240128901061e28d451e8971062e15c40c9812f270524061ba954b009e25e41ea83d707b655043c9853905ee0c4427b855f12024de456149018f0a08ac480881d104e0efa480c9792ad64de44c348ffaa96013c1eb83db147655045568abf00ce25e401085c50f0e23fc1638a992e1a2a4a47fc9792dd223be50d8a8508f62a4a476c013003601fc0be954b009e08ac1a180ff0042) (q (ReplayFast.packedGroup 6 0x2a8255fc5e30cd1018603096a495771e0ca0a4ab783521c5c1c297ba95671e348534ab1846a03142c28aad945e077a554c09d0c720b0a550c23527852a760788026953302f4b6e4a7b871229ecb0043d780b20f5a54bc195044e66f2549c231278d2a3e2ef828b33925b1a545c15921292a2633b9826950b36bc6a58d75331236fa437d6e50d49109e2fd84268bfb17f4c83406b90de01aa009c01333d929ee009984e94cf004cccd4a63802653d252fc01333bd294e00999e28207004c0814a518026669a523c013330d29060099968947b004ccae4a3b8026656251ac01328d928c600998fc945f004ca5c4a2b802660aa0a0c0130281184e00986129447004c9cd4a1d8026646a50dc01328a5285e00999368f33004c3cc49df8026277a509c01317b5283e009972a82af004c0ab4a0b8026603a504c01330351a160098684940f004cb544a01802653824fdc0132add27de009957893eb004caa949f3802653fa4f7c0132605279e009925a8617004c18549dd8026491a4e9c0132899273600992fa8cf7004c33d49c980264cc24e3c01324d91ede00987b69387004c99249bf80264c724ddc013262926e600992a49363004c95349af80264a7a013c013004d173600985cc8f5b4b2439287ad0f62229445786cb135b16b496a4983848e260c14349a7901a1cc41d18972933b39cc7cc966a933700e44ccc6af2b291e7e3cf9680932f20341c88908931f0e544f8495d901a262c1cf895c9317172c2dc85c70b825e4a4c3c3ef10b10ee611583b8930709ecc634981806e4192436c20f10d924de11389368bdb089c2f6492d8a6224b243ac78110e920661be88188797131c1e5497f8ce627721c6c38d26a925f611699b092f70df4a5d4979845a4fc24bac70b30c525c6119997892df08bcc9d496d8a52662248ec6db123925ae29b915c92c71e1cc28495fad3a3a9a1adc12906b5256e385977a913300d444c49578bba67124a9c5d532912546119998a929f08bcc41494b82c666720d1c1a331ad251e3c398d882fb024c0be493d80260b6c1009396927700cc9bd4939844e4e0a49bc77f299524ce2e597f2925b0884bd54155848a0552494c0352b5d1d3e110874e924b14a454249218b7a5ec248ec5bd2f35246629a9756922b19c4bab44b78cce1b121a7c4cf096d0a0e1a790fb221a0a0c7e548ff829a077a47ec563284523ee2c3874691ef19cc01248f592ee15c453748f191ea15c447848f59302158c4c248f18ad62ac2477c6fd0dfe1c04533432b904e4c6c41783ad01b208bc2f8832b03fd23b63c098f7291e23ca175c2eb14de08b44a148eb806e569a1e3c203078d239e038899291c72174a28487184fe3fca100c201048e0924b74887091a3092c123879289fb13f448b4871840221c4468848086431c0411983ab0b1a064ca428571111e20cc40e87a306420d52468c24704924d2a45ec571298921ee306887784560d1c012487586f263da438c0f30d1263ea29fc5b9048e170429f486f90e24062100c9c30fbe0802398c24b04920e347df4201943a21d44b6886f04022804112973310621cc45074875849660e2437c2011402092c123893906861e4c4fa48198ad6239a3efc39f0fbd200e05097f68403270c1008a1d07321f7e124866705a108063ef89c3072208044fd870113862064124880305a223f431e8a0f2796197c50b481986ea203612583129007092454e47dfb22e25b2100c24b04920dfc1b58201345e0db2398c2270ae2226ca4142598352096234cc24b04920e247df46838d060bd2307c52f32391726110956b0ae22084bd9889702f649da2e2c7670ebe0dfcbe2836e8b7f004cb5c45b787de215c437846b0eae5bfa2bdc7df2ac913061ce831a896317ec14a9368890f1424a6b447d8c6e59ca1fac53732150f6eaf6810925b6015402992e887b3178487e4327a19266fc86540dfa71a4bcc06f832687af010c03e43d580261c4438a99368797132c25a92548737131c26284b124ad0cbe2b485730ade37ea0ddc1bb27210b5e113822504462ca212cc24b04921c5c1b94187844a088c48441618ae21cc2027c17702f63ff2012c7852c5500860109015082248fa010c40b0812406a009c013009e1e14012802112f20f541eb89d312ae08aca4f9883105620b43e488b703161a5c2088417242103fe037956c809f21ec01285c90b6e17142df89e6804b013c07f802511a2121a07fc8d110f5013e46888ec804b004c010897907aa0f5c4e388fb01b266bcc8782310c0e225495481011006006e20892108027096401280ff00360a6494d80130f1e4e9a009c0130cbe006e00999b9009e234455f401393de00840128161100603fc2e485b70b8a16fc23f8013009e24dc4e4975b13cd004e012825901fe006c2df801311d609e403d829e82c300841eb83d504b24844012921b0bd609ec89399a30c1d009601083d5004a48740b0818721a60f5401083db242a0f6490983d724220f2c1fa9126830f096430e8a4702c22a8455f802500420f54275814d2432262c4bf85710af62b1a0b0c3d504b200841ed8025242a487430e922f0976256c0c38abe804b008401283d500260f6c16b8161095e3f9c94b95f31411061e07f8a3b004225e4bbb416184b2187407f8a3b004225e41eb83d907b62a8455d8aad157e256c36c8161045a) (ReplayFast.packedGroup 6 0x140c752465dac6e3ab20f3c0c703cd17c6005994e83c31d8c3b5855f03c217c439f46199daa39da0f0c1e10cba18649cf465d8b2a0cbc32e85610ace316232ec595065e31542b68c508be319743a286eb2c3e1cc426a85f08e633a7c26987308e8b12ec25c873188a23d8a375cf9109a211447aa465d83c218649cf86671806078430c939f0cce165432e85651a2519760f08619273e199c68a461983c2165430c8c43188918662ca85710ad637922f8c5f11d3e12ec2688e932c863a222f8c4c71d2907860f085f10c3219742b3839d074234a232ec61903c216541ce8d208c3317c40f08595073a0e8424245f183c216542f8839d1a2517c60f085f10c320e7468c4619874207822f8c1e10ac613fe1ce8d1483c3157c10482110b2a078c06784ff03c212142f7cd190ac6344a242c56d0ac234920f0c2110abe08240f180cf03c2165c2ca8d1b1a42121468a41e189fe157c104821103c2587c0f180cf1e8e17bc22384592cda1cac69445ef8b2a34822e2cb310ada2cea27fc55f041208440f1876b0ec61d1227ecf7b0a7a3e1a1e3c6ad0d5e3d54b1b8f248747160c9be42a58efe518213fd53f168e0de45a4423d93ce298a0c3c6d92ecd05862e297e906761d741e3413d8cce186207dc6510cc22872046c5dd09a21c94b2088d280f313f4100880d048e01e40468391070a28fc46899851441023603c820102c203640c3808d08c220341ba824b049223944f889cb07460e1c1bf858f12ce1cc44e7897b0ad606543c088ed145a028c05289a5105e20a442488b1284a4f3c40c88df09861ab48bb8155027901e627e816104f603ec47384fd002209ec00c824700f25faa07dc4fd0402058406c8187101a0dd41c8839d0e6208f44c6897711da20bc3dc827f01f60284bfb863d0cbe262433986910c0e260a13fc06d125508f60b0880d07220e7439884fd0402036411e86eb04fe028447a99cf0fae4aa407d806d128509fe11e97f70c7a20341c886eb11de05841ba865f14ee4f2c537423d89fa09ec2dc85c1047a5fdc2f78982847b05844068391073a1cc40c3808d04fe08f423c8ac484ff028427e820102c20364406837511da20bc3dc807101f505860c3880d06ea249c47c8997070a0e743c088ed120623cc4178829044a1f6445881610c7a5fdc050865d339d061e3ef8187101a0e844b34187901a0e540c3880d073e23e438d880d073e1a6440187b9003e06b400880d109fa09ec1008019048e03644e5888104fe262c03680791f9509fe406839f0e3613fc413931b04020364123827f05ba17c41528673283e27ac32d917084ff080406c87b904fe0402440d057287a41b2401c4fd105e23e427fc80d06ea13fc9f9895c8e6308bc1118976847b20341ba9413101a0dd4560823d30e91bae4068391073e29fa27fc80d131e273a27ec4ff09f919762b8891e82c31c04406837502c2247a27fc019048e004478444fd932620341ce8961073e26f41c889a1291e20bc44b948513690e66385971c86571b7c37a423d847a080212cc7830d2d0236b2c808c847b20bc41687b9116e220420c897e811b20341cc808d047a0cac12c8385149d096640684fd04b20e444068385147d09664068375298a15c42b2856f04b229545258a450f1619744ba425984b21cc455c44fd901a0dd44b989a704b20e044c6897711e25312195c23d011a0cac4f28967074620341ba8565298a273a195c23d06550e8e4e5825913c10cae406837f139508f6046880d06ea08041d683a3047a23cc487891f044e064c27e859301c22424c3a940b298a20bc2af85710aca15bc42e81ff124e246c48994a328a213fc38584252856245a11ec3a3101a0e4419583a3011a0e64401823d0cbe1baa11ec23d12ee23a4a448a7e90071f7c1d146eb840220341ba878710065112195c3a3101a0cac1cf8ac086570e8c546808d130a1bac5378193040219dc2c9880d06ea23b45198781104e0cacac246eb8722203227ec3b7132d0e8e04688f90746279411e896711ca52221d1c9e507462754406837504022f6c4e743a3931e2032046c80d07260e64406837504020234487891f1212164c33b878730ea502ca62882f104e157c42e94a328a210941d189270ada158c489891b033e09642ab8903092e13f4ac243a3901a0e8c47c408d901a0234375892315820e8c4f24923901a248c54a83a313a9248e100880d06ea2f6a375c80d14fe0e8c4e7408d8402092c1238923146608c43bf808d14b22894375892514c102363bf81ad101a0dd4100824b048e61d4a0594c5288a20bc41385630f72217498d8881011a28a437589490a562a1a046c02b0402528c170808d2b9221543d880ac946720341ba82010496091c5378a8d14661e0437598f7154e20bc42e89e2924720341ba8201124629bc546878131ee20bc41387b926362204c8f8067136a091c30e829a924708044068375124661d4a05882f0f7221744408ac70a6a2522491c80d073a273a1ccc39913122034491839314ed248e55e8a9112462b144068375040261d4a0594c5105e157c2b6856310ba2a7c55a94a3033e10942ab84971555248e40683a313d50e661008923157a2a44406837515862b141cc8a7717b761d4a05882f0f7221744408ac7881e51421ccc80d073227aa561c80d06ea15c4a628a77072227aa550c57f033e))) (q (ReplayFast.packedGroup 6 0x2a407b848108aa1a347938edc836323d40d884e90b1616642cb961d04120f8410b8f7509ae3a3210bcf21095e08241e681b1042e165c3b885950b32135c25f8e831c823a4c10d9637094a129c122833b0b86044400e84b1087e39e47488051063e022c3cf450589161b44282450380ae0a54a17446586fa20ca104c465041113a60ba96671e21082675c858b1ca63d8c0ba8f110b32177c1048481088611543468f511ebe4edc97a92ec8413162c72980351ec6177c10480f72b5a0952226d5ad25c10f1e9db80352b5908462de85b50c3d082604580890fbd06c67098211041205d478887630ee200bc144844d0a0612bc27484dd0de666040d885df078e568a281d63b08990f1e1e386ad08163da2108c5031c1a084476745039c1a05d4788850309d258ea281ceb911ca58ca226c5032c65086e2cb85952cdd08460ba8f11081e113c22642098436085c3b1820904221dc470c86191e6e103c37c99811e6118662cb853902ea3c443b1877111ea13a43798f2f3302102c79845d38d5e0c7cb6792bf2d8d162e0ba84571e21140e232998111e611347b544fd82ea1154788446582ea113c788444dac66660471184151e990bee2e98e8483c3007416241b19c7a3d8c2058f7482eb58cc0ba8451036223d40f0817509da113417d84651c710bee17d88f503c205d427681b1089a162c27e86190a0619742208e908a070bec35681e1036212bc7148503133a383a32ec17708823cca2c5cf43122e3a7a27ec44d036223d40f0817509da23c423287251e8605dc74f44659d3605dc79f444d91ea07840ba87630ed6157c39f820909da08442ca88ed16a10bee47a81e102ea13b40d884df3302157c3b587630b2e16647b48e931e6a38b40bb82fb08ca1cfc5e183ef17a90bee47a81e102ea13b426f8e931e6a06c471681771f2208242af82110b2a1c6c3928b512b7e3e320d8c8f503c205d426f844d1d9211340d882fb0c32162a226c1e111ea05d41f399d909be13b4cc084af089a3cc47ba8e8d1ed23ba401c81b104fa59d2226c1e102ea0f9ccec84fd08ca19740d8844d05f5197601c88f503c205d426f84af1e6a3e447768f8d0bbe09f439282510fda229436644fd83c205d41f399d908ca13f2226c61902ea1d8c3b5855f0c7a1cfc32e8f851dfa1134312941f1ce1197608c81e1095e1664356964d25de22fc430997d09261594398461991ea07840ba87630ed6157c31e873f09da66042cb85950b3214f46eb8df307de3dd474686ad1ec2219c977458b8ec61dac2af82fb0c7a1cfc0d888f503c205d427699810abe08241088ebf1d8a11340ef861911d10bee0ba845105f51196228817485f706c447a81e102ea13b42578fa31d361ab476e85df2c9a61140db88bf1cda21842268f611f050b7e41f88612c2d06c60ba84511e421c9478c417591ea05d416f81e103623d8c2708f550d5a12bc75c85df0d9222fc46388c110261fc445582fb06223d1444c88df2cfa394a17dcf2f042e1dc419d8f2509623b9c35942df91ea07840ba81b11ec613847aa86ad1e5e12bc7108eb9005e177c14495a284bf00bc1449674836305d412f804133b206c4770865d0bba24240f084af1d461b242f982410cba17741e788bf118a227441d86eb12ae3b7422c8e4484bf06c4484840b1c1906c60f084af0bc23a040d8827b0512384c0ba80412c4220620d8c17511ea07847a184e11e6a1ab425789011d6105d648481e10abe13dcb1b8f0705be243c01d81751e863c8c35788cd011a393422c8f3e82eb243c01d82170ee258dc19d84b103c212bc0ba8f2b1de60c7c0d883e30bc23b820d8c1170b2e165441a87f31026097c17d827b0d4e63542564175842e1dc4b1b833b096223d40f084af0b2e16542ee92d9107222940ba8111095a1a9c364417583c212bc96c8839114a20f43e185dd007614843ba821b0b1616542cc8465027e05bc0ba81b7036206e436486cd05e61aac35487230e4a17b43ed8d5f14b63752487d63703c212bc74f8e7f0bba1e6cba68e7685bf3c1c0f0855f09ee242416f840b1c0d0b7e16f9637121e045c2058e16921f243c489491782ee38f2489c1e1095e385c795817708c9243e0f084af12261abc4874913881638f2487c5dd1dc52426cc08ebf33023d340f084af0bc23a04cc08f3103c2157c10b85970ee2165413d827d05123ba471184b100ae0cec9ad963090333aac772827d1031240e30e88f988fe020247ac7630ee21bd2479c8f31c5e102c7ac48f3881e101c71048f19c7a1c9471c48ef8bf6187a476c45303bd23a62cb85991882313a473c5bb286d2396cc0840b1d7d237e39592c31ece1f7a440c56317e120660f084af26de3aac7408f0690075304003997c8fbf3d442818ef889fb078427e8e9b2c7e13b47c68f9709f61f7c220966c89fb07841e7823f0ec61dac2af873f0b2e16542cc85db09fa13b426f8e9f1cf23a4c39285f30d5a200cc948df290073a4c29e8e910a06200c73d44fd8ec61dac2af873f09fa3a7c7cd963f1f2213ec3ef853d08823e123efc5970b2a1d166f88535179d13f61e785950b321c943a28eef1d2a17ccb1f8f870d5a1f7cc9484fd0a063bec401c62525e11f7e2cb85951be6110427e47458b2e1d143ebcdf70a6a2f523a2c5990a521cc61f78dda8cbb1ab4357865d1d911bae31186251d8a) (q (ReplayFast.packedGroup 6 0x19740e7805f0d652ac60b6821c9557490c20b9016954f19a454ac3b505d217ec548430d861a1732548ca1d0b2d2a1e183831294ff010ca4c4a6188f20ffa52dd7cf140d29662698e8093c30164c1b495d8242009a2fbc7250e5647020c6d34d2bd5044622985f713c2552c03a861508a204440c6812f2b16010c18b831b04962ac44ae83a506b20c141838a0f13f6009c528843b013d25762f2895d0f1229564dd873e949f19c49fd4a0980ea0c5c1258a090f3226bc092957d043a29443b6863a887f28f421f4a4ba22a446c88b87bd20ad29168ff91e921061ef48f84a3f9362147a51dca350ab128ce51e85549007200cadc411188a60442514c0330f821ebcb694111822218742fb41118882114416c83852fee0b4cb38818d025e010c08889df062e4a3418189b90bee090615a8a508223120422897f705a659c40c6812f2b1612bcb78844f0bee041c086831709e61efc514928d043a04441208e58945301d409289af056a27c4512c30314a127c629b8a208f7f026c5044241889639bc7348e5d1cc6090472a4111ab1627c4019807504f603dc09784af062e13cc29b8a21144a26bc5048111043a1efc0db8f7c944b021404d80a9043a1ebc76087ef049927c6019807504f603dc097958b095e022c05487af0fde09344f883170a6e288451289af013608742258edf1d763b1c76c82411da1289608881290f7e08740db8ed0944304940b649f1825e13ca4efd5b9062d265e946805500f525deae1824c92eb0e441e1484f8eda156a3a2c5df2d8505d639281752b226112120c2410be616ba2e3c6230e4a4b542eb899689f700d481880352c1d06362fb89e100ea03dc14a96f12b16010c229844f08a21104083810d031a42bc82390cf130643120c6c27b095e179427684e7109e18541c7855513de25d49da85230b8e009c042818d23e247748f491ff09f614f43a2418d92ee48048f591f3210a14f4311818d3049171e2e385cb2fee277a4bad11321f617cc4ba4977878e41e483b906d20fe17cc4bb49ef8dbe5e624f0c5f713bb187424049d58c4666521e7c3cf07a64752427d1d722d617cc42749cb83320e923ebc7d70a5a14a45a98bdf06fa2ee23ebc9cb13aa0df43eb49d5976a329c6a48dc112f236fa4e5cbef169e312c60b89791899270e96298d305e526f6af582430f511efe01987bf015523fe47f83a4936b0de45fe49a79a9636bc9858d7490db14b46fb443f8c6a10fa2a8c55110d9268614983c08bef17dc040499d947a156a4cbcf990d99263e8fc907d23c647d488c91fb006a3ad23f0c3b107aa13f22fbc44108a2113c229953500ae012cb78958b095e03dc2fb95b309be263c8ec91ef23fe41fc8f2916d2402432c1e787e0931f263c86891f323d642143dec119036e00cc16f87bd027d263e4c791dd210645c48f490cf23e20f3c120808b023200cc7a08908931f175c39286cd117e231441f88610f821ebc4c79079208e41ec3568f60931f24ec86290c70c4638c24c6cbb917422da4cc28b90909f47e48f691e322d647d442791fa931314b429a8d5b1b0a32f4cc28dbe8bef54d400c804300ae005c23f98d314c6179430f85bb2b161104228844f08a617dc0868015319a0b4c16383b106be1aa22fbc0f70032015c00b8a630b76005416196f100aa0fd42fb87891312448488f911b22321c944c5cd290a6a2e0a4c4c9891316260c1e380892301262e8ee917131ba46c24c4d06d20ee637483845f78bee1bd24c2d07f1307022c1e34977847e1c942d78623283e41ea4bad121222a447c87d911b222e213e12085ae9007505c98f45af8bae188c1e8853d0d5a227c2d7884f10ca200a3f0c6ad0bae022c01986230fc125ce51a8439013d25860d281a1004d01f62f289610086110423d847701e201f24b0c67d2fad25762c1958a92935fe4a42492b8a6a1f92493c0ed01c61202491c22d00e654da48fc06d04520d1ca2a894e923728ecbc2443d887a1c4ccb1847682c30bfc1bf8160922f0adc0d294790ff9244e2f1962e80c313f403096d4921f017c02d821c921300cc0db92d68bff17fcd0794ee9203071410e48f591ea240487984d121c5240625c84bb21d523d6c0190f891e74b8caed48f181360872476c6e10de523a6380837b279123968909205051a4012470c2e930191ede2f187b731c505d62ed824e80c305d403045fd82ea17f21edc17507b5237e0ba977c913305d4cf7486782ea681a40cc17534011cce0ba87328fbf05d4ba447db82ea5b223e1c17528d51e7e0ba99268ef305d4b8446b582ea1ad23bac17532111dc60ba92928ed705d49f5476382ea64f2398c1752d3d1c8e0ba96ba8df305d4a5046eb82ea546a368c1752a491ace0ba89ee825705d409546ab82ea2772354c175277919760ba92e88c9305d4470461982ea4d9a2ccc17525f9165e0ba89c28b2b05d497f458b82ea1922291c175258113f60ba8778843b05d410e44e9aab26252252c1750d6a5bca1f0cbb90a462ed2122c24507c232dc2958cb487c314c4b73424596ca2d9c2918b68842f287437a4209a2460c7c87f41b186b20bfcb3c4175ac6608240d888f509d213f410b95d302ea3c442218ec4842f162c12282170412574c7224217841244e410b42458b1608247368e9b1f46085c10dd4d125b1085e10495d3011600dc0ba8f110b32) (ReplayFast.packedGroup 6 0xa8c212863aa2470b4c1ac82d89c1300d47044a1baf6e286a547c6ad151d441e2ae84e3133943fe2079210a0874984939840b208543f61a18d7ea1f30e7c561430d901a0c341b841298252087284bc34704fe425a7a3cf4716c92e7e2948b8f16ce66145cf50f7ac1e529c9764cb58f1e297c37a4cb1823626f2644c44b04fa3a9a4b6ccb5196232244b68c7a973b0d1c1a08b9ca1e720344fd4a2b873a28acc044be9a1e62fa27b0cf611779425e1a39097175d39c67388b6ca1e7605c1be837719412fa65fb8be917d50db6183836c877b08943c083bca1d7283c84f50e39bda36741bc8db89897306c61f9989189543665dc852d1b7d434e5a9852d18954316c0680152fd90c36159830d06dd42a64d8851a9db319ec76c50a780ee26bc4d8812b0a3d428e29a852f176542863c591450d49427e04d82c680cb26c42848064a12f0ddc5ab4b4797862f545ca896d174929263bf8a490b41288e30e936114462d1a84ad9330bf2548c1ff506d85ee55aa81cc3030cf540de0868107043940c618187929b6b36d427e4a678f1e299a7d1cfa316e924de1bd893690e3443c43891649f373e6c68150218cfe62b280dc90f04e902f605880bd004d406689a95d32475405e88795d3236940568e495d32231403e8de9073221e45ec0448f90a00f1484a7d8fc68b3354b42cc870d2cb93f1eaa18fc716fd2dc61a3834116e13feebc5852f0a662dfa7fbc37b19dd3f8e1f6945099f30ddc67c4f198c263c627f0c70b09f93f261a387e49f8f550c2968d1a9f7f1f945bf4fb594462f6a7d1cb8306f22dca7cdd7711a513e5e0a18149004d3e4601a844c92c328bc4b04f8f808263540a84f8d98c62d641a18c5e9447288c36e99f89f0f095c1398619889618627c2ccd919d2346ccc48d0a9f07159c6904f7d901a078c0f28041145d3dee51a8556909f083c42747bd897a1ef27bad55b17d93daec4098a29ed3082c04f89b886d30da4094830e867f0ecc4dc8027043a04a419f4f639c2e08727b0ccaf068a35e27afc77f27993d667528bb89bfb1cc46fe4f55978e2f242b18bcc877305641dc4f5188323fda7a6cb6919560d0c6464f47994a0d0c6444f45997e2db42958cc69c0f0d6c7034f438a460542558c6a915613d062b7856d17ed3cfe2749554834b027c51781a507493cde9908ff486e70c441b94c558ac2315279ac523025613d2799c3a505fe0dca4b0c96107493cc695e83ff001614dc9584f2f8c6e13f2795d1b5082a3fca793ccc730ea32ba792c6b3326a1dd2791c41720053c868de8ff3082e46d25abc27f16ad3c4e7818e11082e3c4a78cc78b0e813c468409075081241da784cfcb2226102c8884f07a23a444c20491109dfb292c8574efb8d760c4a77cc305135d2abe8668aaf21853bce01d90ae9ddf176c7e44eed82ee3eaa774c22915c53b9eb8c967a9dcb390419d4ee381365c1a770d54516d13b7e1da82f305de162c075992e9d830ed476082ee9dbb53c424041b1862e06c41d245138a2613f276cc63b0b993a7e2f18e9e9dab32743808cc69d9f17742f097c722c13b2626490f89d8f17ec3b84ec59f6a425c8504ec182fa162a75fc2ff07493aee36f95709bfb038c4f94c539bfa15c42b18c529d731c4438a8a509cdf17e4c984595876213f42ca8e6e9d6b051c0134179a46205e48074eb18e220dca74ac7671d291bc63b983b1042a147c27089de8a9b2874378436386c61534d044ead8f1658b2755c57130a53a965cc8bb5171225b45d84ea386660c5a74fc8990cd13a6e9ce86f30dc209e274ac63b1c813a4e0d0821d024a0dca70bc0151c2d3a46aed8e8da5c6535a437c6b526bd08663c7886e840f081c10c810e9d131e444764e85846a077a39ec7370e793a0e02d82769573005455c4e818b7a4d7a73fc35f26a20e940e6845e9cf71b84cfc4e798f121d8a73bd5410a712bae02392b295972bac5654e738cfe0b6c10083b50f1e287427e4aeb86862baa738c343192129662f08a5889a7134c47a462b8c5639be38885cc9573002c55c4db5a94a1b9c2e643e187c22ecc6da852b1b710f861f085310a4e36fa736c06f17712cde2b0856d1b8d17162e285610ac62cda734c22d159d398e35a84f69cbb4d4422f4e59a146427c2058fb89cab28f4be84e5382564d7a39ec73d09f939362c1845e899b36ec5e583431b01132626684cf09924982722d0d9246e130c9164e418dd21b942e64e3d947a38e651a855a9c63170c1874e2f8c6a13f2716d3af12f938a622796ac9c475ca49a84e2188ae13da70cc62f0b99385e00e816c9c27148c18b41038206277a707c2db04020ed416289b106be087239dc7350e7613f2706c6bb0e31381e510821c9bef20344dd8ac29be70664bdf4dd7a00e482420a920a9677226433481991675349620096db0a224be410e4c4f935e27ec04f413fac6a04fa626c80d141e0dc2621c78f15572874379402180422aac91c4c41adbe5b725edcac30ece67e25e7c70d1585024604880d0968f5b94ac04b3b952219a2598c25708961be419a88990b992b1e1a18d8c958b095c225821d13721dc2561c7890e812b0613b8a2f1372087255cc01714611b4629b94d68d671d9c3ae86f28617039c1da80bd033a5e9c368830b121e26c4510409381261acca724ab580b264ccb534aa78bc618bc55346b38126)))) (q (q (ReplayFast.packedGroup 6 0x617c169982322726354040831d230200a402083170a960d8c0b583333416154c8e191111dca1fa22a9d5d307c643ec889883504c301442f987f304c10d8e9469037317a06ac2c5855306c6117a226c04b04360b4c15182d9070a0dd4c2f982322720914290844d1cfe239c1424e7f9e9a61d47b08beb1543208c64948e7b1aa015c9b4935b0b7a60f2226c081021a012c2f4821b05b20e14c2f82d3304603dcc63824507661b848c08041089a082c752943b2bce16ecb8b854b29ee48948e790752222260c8e2444da51a5e4413788e7287509be157917a843744e45b88081048a113437688f907c244e407b952d00964604020831b062e0bfc162847b212a09bc0b583330a7212bc10d91c31dca5c12137c3b3206e09bc4e581cd15424c3a226d13916e20204086952d318e09140258e7b0dc246040058041089a082c0b5853913e63afa226ce7b076640dc2268e7f0635113673d80f706363afc22681cd316d46969ed93510e9144e602591a320e200dc8d885d9010203dc89c910d095e09543f787af015606b47c790bd09ae46ca8bec39f17b53e3637089f49d4b2e7c1098ea32dca0bca5cfc21d05ce4a325b8cb711f1928c64c69075006a44424c6c03d23ad2626220900e848b0914c62807d0ded09161228503aa960202122d78f04890f862dd85b30c3d0916025824523f247242ec907d006e020407b911904aa574c3f784af0f5e02ac0d68f8f312d091602580810dee45f48d280f72a5a631c28193b501020434c6a952d318e11ec12280410d565884518820b251a26244c68b9f1d490916c4b922707c209141a38bc50a522f22913c3172f1260ca281c6df29f6642cbc2851700aa0104081989706365ca410d8502a34b67f4040517d810203dc83891ab234600dc8be8407234945f683891b12de266342309913234d41361c882d88a07473c83a911121820f1c0bd8007267109be9469a050a0609bca0696470c3d2dc65b88ce1068a2dd275fc31b1d7e0c5a7dfc4fd33ca67ca7acc035007241322a5c4af316e4d9429c854b0b111e6e4cd95d307c644843cd910a9e8f3efc5ba454b8a1a152a6b7c76f0ed21afc3424cb1841a1ff264cc4b9250131ce639834316b5325624e8a32990f2d8c64383431945322664c8c95124a31d25cec57116992d1e5af837916d90db61b6974106d50f3eac680a90f5623021b2cf47173a35bc1a28bb285e346cc85e84d72345012e1788c890082012c189962100fe015494698d52a5a020447c82cf2c120f3c2f1861f0b7a0c3c1b29036879f0b3cb0496e5146240dc1b295fa80973224020962100fe015494680590096020417899b905960e741cf93ab1f1e0fd41e7807d09da1bda1e7c4af06220dd407b847b168e405427083cf227232c4888907522fa3b944944cb1aba6415c882910b222e00dc6584b4793123d644c68529298a2d1c2b88b4e99131144178831b070a0b2c18b808101ee23e49b78c890bc6187c2fd8455316e086c8d1911120ea45f4772925c9913020407b8c89089a12bc9b298b7095256e4c49816b0a97152c81b444da9ee086c83a917d01121132910cca519760df45f6519bab1a1b24356919a8437574c82b9121220a42bc01b821b2bd5484ec3b986ca2ef0b2c7e6500fa0e246bc8868c49234d30aec358c2b239213448fa4c4981163e42615c4cb098e472a48dcc2b18920de46194599b37e0c9c267920085e3114447c82f10bc60204213962f1be603dcc63952d31aa187ccf285bb0dba63b4a8984550b32246c644858b0e764e641894c899c8e3bfc7538ef5191224a248dc3b326121cec96e4599a2ee3fec7e384f90082246a178c451010204341e485991cf61e24cfc82f133ea0a149094599810204341e480f72a5a114447c98ed33ee11542cc82852442403c909cf8d2f69403e14286e126120cf419c88ed0082082cb5682ff0eba3ccc5f4900e8b3354b4040962126d2484c0208ea285e302042cc82f0a44b1024ae99112a443544c90fd6e533c9484e02b936904ea23b4d0287612cba5032334c5b50cd148465f18c6d18e224dc630520b93ce0bca8f6d075006643023f4c7e922cd475e01b9056a3ab543c5004619900a1862226d07521824444019844ca37b15c45f042f1ab12015cac380e705e14606b109308a2f709bc2e647bda35241c48d391ad0f7a42f28bbd1fb23ea47242689014a2d741440199062a2cb232c95b95c8a2c7569c056808b2301458610181dc8127576404947e18f1e1f8254bc565152d28b61128a2ca29314a49f650e584564522491c535124537ce23f8df294b71a6c52d45bf8d3216fa531d58314c5294e2d98a5293ef1e1487249c78cae27da388c657138d0db6388836c92d7322477f4917844e4daa21ec681087901f603e811081d703ac48b43698d760da20b2c16512d5068e38781a2a2bb11fc03c4657af0e01e2325c6570c9611fc03c85cc8c33095c30c49a584462692516c58f1459452633999d08c4f0f4431350e58c1a4f92764c37b29cd27d6bdb89f4861b4b8c13794e88343068418644c5898a3b22264d0e5099267aa872d25924be13548724ed988fe01e476c4ee5a2ce09f48884ec989963b224cdd1d1233244444cd90c086b70c5c1ad831a866f3b941238336a28b0b4c89182c689a712f42699256a273468cae9910c95134c6c42b8a892946) (q (ReplayFast.packedGroup 6 0x465c01886af011a46b42c4844309ba06222f6c78f08fe01e437c8989142d06268d191b3235212fc86a41258c2e11fc03c86110d3a187434f81eb0b1628f437685970fc238ec32780a124ae049403f818906ea0e741418f4d0bda61d45f541899c761874092869f03d61bb430b847f00f2184434e92570142165c3f080cf08ae01fc0c48369a38246fc39291ba831330b413f8adf0efe5162092ce3b24ae028430b847f00f2184434e861d0d3e07ac2c58a3d0dda165c3f0878f0c9e49641ba839d308e3b04be08283247e049418b812f03120da459f8beb17e61e1ca574369aca206f20c4c7d50fa61f24448818921b1049623f87db06d2005c092847911bd496630e869f03d61bb423f80790d3a162c3f08efaa4af11fc30e9094a4ab5c6429b87de9ed301bc5b04e3bb36a66e4c8b979506fe1874327868d050612c271ac2132f023da270dce1b1c761c9c71a4efb9df63b12731c5371cc653e2928cfff23b2102c8e549f5819a27d2923d081082e3eaa7e2cfc509ae40fa921caef2e262bca91fcaef15e65bec57b50d5a3463fc48d890d5234d486e5778ad906fa2bda797d59f1e5e5a4a804caff0fca2c1a00dd21b003640228b0c2131ed10c5637c8314a1ff318cc3a8c6ca1b32db459f891716d13f461118ad49c2b08c41138ac88bdb59442f64cb589d60c6a440c5711101193e2908e150dee148423f80790c3a05a43278cb49c2b148414b81ea85fb436429a8529176907ae0f5957705f931ce64399f128a231ca644c5db1c2a09525abc67f23a9294e159985483d711fc03c816914ce43fc8b08169247e5ea40f5847f00f21e3c3038cb5337219e4529838f0dea1d8c87c86df00fe3d343bf845307ba0b4cc1182a305665f042d18893111e211440e841b08f21dfc6438c8907de52d45f741eb82d211fc03c878f247e1bd430b8a6716ae05a423f8079196a19e43c7838f0ec61bd436f85c3056607ac762c3132bde0c6a5abcf59088e0b4a0f5c2c908f265b40f58fd116ae3b128b0c47f00f2299c0b4924321ff1a743c7847f00f20e3c37a876314be45841394ef39de643fc8045243a35648fe3c7828306563b8291cc0450635025604a82b50c7548be0318a1aa42303340245161855e4602864c67f14c52ebe2f2958e96af176c23f80790d1a32d43108e15276d09fe13f8b57177a0ddc5d75095a9162dc47f8503d802e45827b0cff106c7468c20a91aa80ff3d841b1807e809f4d1c89f804ea03b18dc38c4feb829a0c6a300d9330c013f5e20c901c9eb31d9c36d8ed889632644636899517c631c46308675122d05a637b8f590bc605a47eb8feb23562dc446884b09fd73f5c0b48f592f1e0e3c917863d322e5e543c899b70ec60dfc8c097a924213f5e34f8f5982d23efc3038fd71fd62d6423d8f589fd705a4a458ffc9faf05a423f948b207a01e43468fbf1fae32d43108e1c809f46ac02790c89f7f3efc8d54f5998da31bc632822d0f064ff25cfd409117505a67f582831ff63f1c36f86f50f1e0f843c893b50bf605a47ac861f200e4254bb5816b0bca4f6c162809b173e11ec8eb823aa46303c4a17522f8bc6092425852279c820cf2300d52307fe5abc300833ca44b1a2407982f4a3af16140a684f8a30317eccee517ba2360a247ff4ee19dc214d42968cbca2c300540d5890ea27f06040bd8fbca27b17944775139af96202a4cdc52b068e266a258c3e109622afa889cac30ece55c27f4c129061d1b3629197a08d8f17944778fe88b4f1b342d386c6a1f715c459f500f8456620a75ac14f1d693f862b195671526223c0f98879279d3efe7fe828922313e3e487942e9eb31fdcb93990a8c0701cc7f84517a5a61fdc28b85190c065c9a779c415080e402a0b4d9a104e253bc139816932613b9633989189d4b19cca314e958bca58ba6f1cc451b720ddc6ce4c55865e15b462a4da18ce63512264cda11ea9131626284c89b4314ac6f146698b8619a248dcda1123636f41bd8d909d1737342b18dc4877b0df41de4e7f8efe515a6d0c91b06fa0ddc6d04ba5873e2e92738c6730ce2305225ad147227e12d489e4e2f9a3233f41be8c028aa7154c12a4de39bc6158c6ee4d7184164582025ce8b0095266e1a28d708e67266c39995d31de52e9633398de957320340eb995a867f1b8419f41d5ab8204a418a41cb83aa072c10e4aa18ede3a5247ac0270253049409444d3b1ce23d426a84d2931b14b4cc449898c6e0b4a47cc22b00491e363c68fe08c6318c471747ad89aa1eb2473d1ed0fe700ec01b9046861b0c34aa047e98b2e1cec40645a98f2216a23cdc3b30dc22262399d36f0f3518e652290ce8be7198c5554553807a3d622a5c75528e1140e3c48aaa89632874ab8444db2163f1a1b1c34706822e92122c1990e65012e281804a84372a84657407f9ce23d82025c21b0086588403f8055251a631403e82452dca2ae404080f72a5a1484025828506c6608c16c82d330be58441ba8385054618e473f900e86c7631403e808101ee2dc44c4431fac060c3a10dd13931aa54b404082450a42012c47c821b30460b64169985f06ea0e14151844d0dde0f84376936f2c220b6c1da836309623efca7897d7318616d4c1e830f1f1e12bc73f8ee5131a574c2a990fb063e442a1b1d52d0096086c47c844d07c258441da82db048a4dbc37682d9070a) (ReplayFast.packedGroup 6 0x33f4b898d149f6b5a6c5a44f418b1a16442c98dd29c373d0470d8cc69ec73f0cc85414ba532052a715c6e1254d068600e81a1058d09aeadc826b29d12a0e7158ec4812f0b1c84f80971ec5299e8f784bf2401194e3298a9094a7636cb7b4865a2c24a322f9c6530e7217ca262c52109891fd632b920a8f1b1e0c54145c18e2a294a2d7c3af0f190e0e1c187f48b5717045334005805e00ac018905b00ce4a448338baf20d6139c83086ad095e000c220905f09de419429e849510ca0004002845120d216bc2d58851085d2576125895c9c33092470c4abd80f211fc55e4a7780f211fc53b4a3780f211fc51b495980f211fc4ac4a9f80f211fc54f49eb80f211fc4f54f318efe55820d2c01503492cee23f8b3a9a4b0164692415d8f060572560c2471581019600580649c1f383c1614a95848e2a52185c0b10615313e03b8c4e9e4b28f48834e2d8bf23cc2598d5c11e491bc629a8e2c87670ecc3784ac5848e2b122d7c4bb0b5d29ee1258b308d331a6453d432186ee0c82523c80d148d0ee61a183b898ab20347da4c51ac36315462852d78cda19bc44e527f9a5234842b58c089c8322942d349ed9c8249fa4f4c6711aa119d64f48d2b13da19d467b510989c244227e1c20b04263f0a4bbc03512ed4b267ec8fdf09a23f3a960cccf0fca336295fca2f03c54ade8a682132a39052e0cd81458296051401352b38c5a2afa955d29724394a9e8b0833aa54b2ffc6048c0b12e22b6a880c4cb22014a7e0f084fc9c2b08b470a52878b7a1b94be5493d927a279c3fe527fa2c2284a8fdd50f04da1dbc50d47738ebe1dca58fc0372cc52b967208a128a2713942894adfb03a2b7c58f837715c943d65f08b5506fa2eea0cdc19b013d16660379384864f166419391fb09aa47d2138c7f70e9209c2261d1ef2196130c9004a01a1ea4a1c261927e8b8b099450045678b8a159a91eca0104f1450e0e881c70d511dde3bb84769933003cb9d43d999320f648a385d1228544de91e8703226d4a6e88d870323953db6b8c8f6d21514a4e35792829dff00dc1f1883d0f621fc405495eb10d63bfa941d5b1049d49ce8ef99052009491e9239074a4db1004aed47fb8ff6470e8e184153259470e7fa840f238549ae26887028e2342bcae990c0895b13c492d84ac88034f6c38840efb20203bc0798400a4cb63a48fe526188b20b3a388c711326616c4b96525bb06213e27a0cf411731159e5998b3d0ace2ce292cc71129dd144e35a8512a4af078c9a9909e8b7f471c8e884bb23950e362df838c9f7700c401d8fbaa4ab680cc8552538492099c1748a90a47f11143a451b7a12a17c247ac257089609241738265055a23d28a8d4d725a6576a884c50909511c469ed99330e2263bc17650ed84ae112a86cc93d0ff90a3688d91fd051a3ffa5a7d0d30a6a14a45a74271a9de09c4c56805b08ed228e33988a2953b03b454e42e58ec20b9286ac1290fb543263af90ec98f319cc3388c788e5b1cb48a8509583a6072410e4513b296152428983ca9f87027c4d84f758bbe56c412a4e3b901a198c3a1c9bb0e8532661ec85df0baa49925dad7790aad186630c827487971ad49b1439b87960e6c5da84d11c752ed61cd8c9924bd2e667ba8cb6896736e4622837d1bd90db6b0c989306d90f2e7e183cb24c212cc941406b97322e9c5db806b176931665d08bd7175601ac5e84c5198b2159c6284f59888a1e9a780c23128fd3bfe04591088ee71d9c3b787731b693b0691287f70e9138ee25d925299e3343c67d837919e126ae202802083c318dc1b381e10fb526a623f868d17da26ac57889a9196e32eca448c968abb28f42ae4e35999e514467d4e1b8ae62fca708d4251b8533b61be94c4972f118cb5585cc968f0054b0848f19fe646d420591b68e8326ec3a048678ade596a407c09711e11b063bc94e48037006c360880e8283050497b464f8a16219a258d5230a710236046864f09612bee0bb8ffe8c9f1e3c47644b1811a086432f84b1011a0a7c5b898288963023414f864f336a0dfc1ca99170d1a0a1c2584acb970633b468349f580de08c49e2897c93132d041a18bfa83d707ac566495f9a0e1f9469445ed8bda2dfa46fc8df068e0d146b448df974e0d045cb479f95ee2bbc1bc8aec8dbb0d9c80e464996fe61d45ba45ed9a060d0c67441eb95f62bfa0c4c6dd1eb1049663687e518c50236046928d07661844a91878f0dc21bd429c8163305e1e4c30b847f00f20bfc1818a170cf619243188763147a18dc0c4812506220e942c28e628313059c71a80bb13e9049604683b32a461e3c37086f50a7211fc03c87930606285c32482ff0c3a193c141868d06360534258408d8c3a193c23f808d075e257c09283751dfe3d3446f83af1c2261d47b4412592be0ebc30e847f1dfe237c34f876d07620ebc561807f1c3601bc5b08b471e01023630e8e3b0d3a1a7c0f5858b024a023492c8b71073a17b430b847f00f2184434e858b147a1bb42cb87e10d3e1e3c1698317031218dca788a170a021e7c22f814f0b11062616983170c6e062246fcacb15dd062611d81888f3f53c496299232192084c3cf81470a71062684f82c7002a025c92a408d824a11fc34e861d0d3e07ac2c58e3b24b242541ce85ed0d1a1a7c30e81eb0c2e11fc03c869d0c221bb42cb858b147a46c48d18ff12366))) (q (ReplayFast.packedGroup 6 0x401ccd58499059632fa315c04b2a960d7c1f8820f08f65bc422284550c7a042430d861500ee181c033847f0f0a4da43158bbf0ce21a3c45a884527da2f4436f89ef32163d8cab8820b1c3218bc55f99ab093245da315c04b2a960d7c1f88785041e4ed423d96f1088a115431e810d020e042430d861500ee09ec303806708fe0d0c6bd86710d1e22d43e4884527da361436f89ef32163d8c853957102a6082c70c862f157e61eccd586b930960b2c097880921b90fc623f9964841f181c025954b0212041c1af847b08aa1114b7886ed041e1bbc30d8615052a0fc432b99e52dd224cc59d43f18dda1bbc303804b2a960424083835f08f6115422296f1041e226431e810d0c36185403a807708fe1a2c987858b157e08541d98375070a435418b852302a214dc54283f10a3f1a4446c8b90876720343158efa842b0e747be420f8c7a012c03b83b5041e3c0c4278a35013e4dc410a839d19b22dfc8ed8d02842b0dd410a83b51c12147c7c28539073e0eca704d5bb26d90ece1da84af0766574c5428ed10d222d4251ac3b1041e56accc784b733563f3461684af2ba63aca3dfc5df25050d7e23d804b021209ec07b835f0f7e02148868e31146a382483747bf81ee012c13d81090f7e0434083910d1c6228d477b906f231e148c927912b135e06b4257995a946b497483847bfa21a28d4718925d0f7d38c62ef85e1243928d68c790bb2e5e46223dfd08921265cbc825435f9e7609240868107009601d403b8e31041e28bc04d87bf06be28d470981aa9c633cec9bf82492de2012c14a810d020e01d403b83591c620e74724833f004e040c51f9059062e3f9c0948f032ba63aba82cc5231d6a14e49da4e49849211fcb78810d020e0424025829501ee021400e82b5055a392452897cf200e1e4c18b8ab1123a5c62803c10d020e012c30d86150d7653a4181858b32e22ac2718cf3b06b24dfcb78804b052a041c084954b04f603dc9a896bd010a00747248e4d062e38c435e8fe7242d38c6124861b14a21fd431986370b16435c8038e309c9b117c0ed83a51c9a5c621acc249021a041c025829500ee0ec41c3835934221e4c2918ab1135e054415e891d14a13cee9bf824900960a540838109319a3cec50793712f5e0af45284f3b9d9e012c13d80f726a25af40428f3b2262416489991272252449401b8623332602a279dc24f0fde1fac3d788ab1e76424484e80a89e770f1c849908d210e188c4534e499c923abc1e38f3aa6ff012c13d84550ed924ce025861b0c2a386436d82492de20434083829500ea01dcbc78a5b055a429c3cc89330a711a461a1822b1af619c43484915922a19cc6984da18a6a246448a8da0958f2eb4167839d158d2eb623f9990958f11fc1c2839f175a2b1c5f04bad88fe0c845d18d6d184e14d449b432188fe0d0c5c98bad17822d540708320a6f7135c3814a3f8dbe28fa9b8c80d06360c4c09089aea6db627418b536b85a63fea772c20114de250c7728a76a46748cc9b48abd0a6a25629b4c80d06ea08043398690a46729bc29a8942a42f468c381910ca2571c0c2ef918924ba422286bd233242e44acb9790d6a6cf0b24762476da34644348d6926b2365025e3b4876d06c21aeccf28793012d263667d8ccf19c2263467f535d8a5a4fb29acc47f26ba0d0c5c08b6f26b22dda9aecceb19c6332c9acc97f262e528a70dd1d10e0644823efc23b0fbd32feb8c83189733386c5cc4bef97de2fcc6638cbd092e4b825f7cbef0ae2159465f849719852fbe5f78bf7092e2202625c08102d10fc66258c248227064c11383a90efe208c2b8837b306a24e4968940707e200cc08989bca6ab178c548534d8bf2675a049c2e7012548ee2af93baa26b161c0f250dda47644d486e870287f70fec28e502f882a101c817421b84362faa9a5d89f239d261688d91ff130a47929a3d1d1200a105c902493381ce679449987f49b571d7c6d54dfdadfa5b7c11a8dfd2da13c8e79191cea67f13ac276845e8e5b08d40f1814302921cb299ec80d2d1e4d1407d8ac2a6733024c3a8bfea3b743946744f51a3b610347a85335af5a3412998cd210ad634a2880d56b1759394e2868e528bef1ca42fb9206a1e747fc39392008dbb1be436e84fc9fef3fdc683472d83b643cc84a44b5a2021cb425a53258bb6506cc125101a20212d22fec5fd08094c8604594c0a63b66b497152cfb26652a2933d76106353b3e767926690d321a49675315848e018c0134c238ae2308a987c68b0fd14c2ebfa97d6a61319c467d496d92da32da981c80d1376223297fcd1530ea33f297ec7730a3d46e63fd959722dd3cae79591b8a5f754a4928872524e50e8e1d1957085eb535c17a9225300d38c61ac8e312ed91b0e2e886c28b9f3bbc88f85cf2239476e800840f23b54be6ab99351058a1c4c2aa52f793a65bf23d6c5d70f594bd616496fca5e71144169527faa9249fa977c9d3021d39a64a88e68a5b7254496d822916514ba6638857118d94b862b5857119813f461108fd0a5b725447348bb8a54f2c9c59485631659482e6358c6d0ac631c2755ceab2ff52c069ba81011602334267acc091a520dec67a4095812a0ad416a449b803a126c85451ef84c653c2883c21f03be5f02734c2311cd112e626884b923e50bbe9ee8e8305dd2c0606c80e1160103d604780f49f87) (q (ReplayFast.packedGroup 6 0x147cba98893108a11ec67f8b7526ba33ea089c60700960a540d0820f012e552c0898107021a29bcb7484a31a05044eaa5847b1b5e2ee40338d4b075a038408995231aea0564681847b1b5e164c08482d3319a0a8cc1184b7070a30e46e58d970326207ca5a411385fa261c6df4097841e068408681070212012c14a860708fe025c089895517ba2dfc16998cd09460dd410a8b908227025c089835f020e012c30d82950c0e019c23f8343034636246fa847b0f2614b46ec830307de1fd442c8d6283470d7c1a180970226083c0d0804b0c36552c30a82950c0e019c0d1824104023364cf289e72e7e33a2120c97f042a22d41ba884519d2346c6fb847b09b24d7467841a386be0d0c04b820f03420434083810900960a5403a80770c0e0b4cbfb98cd06ea08542518d350346090419f44a380ea01dc1da99e5055a1e6470989ae842b61c44bf41a3a06234d204bc113041e068408681070212012c14a807500ee181c3c3809711a21e4c19f81a312fa224c44a8845116e128c10a849f04b219ac33899e508f63342251c60700ce128c23f8d1d08f64d7468644a380960a54468810700ea01dc086833f0f260684084849f85a60ad451241a38f0e019c0d18215093e14a442383ef08f6128a24fcb8f093e2dea251cb8b16ee127e15696e8834711fc3a640978226083c1af860700ce11fc23d809703462e8c5e08bd30db214a4b9b41a38f0e0d0c6be8d870a6a5c3204bc60700960a541af820f022611ec0d0810d020e042430d807500ee019c10a8201012e5d4c4498895108a22dc0d182d3319a0a8c24f83b533ca279c156876f0ed21e644d7812b0d7d127e24f84a322922e3a251c3430991127e5c583431a61068e12c866b0ce26794668409782263f1c29086070096068408982150402043408381090c360b4c04b89c714a20ad44d781a3276a3cd20d1c52f0345025e025810903420b4c0898521040211ec30d85c3012e385c04d90370eca085a0d1c5351719025e0258295021206841698113021a63342e180970c2a186c1908443020e26bc0d184a333ca0b1c1f883b1093e1f0a251c5212f1d0fc636d85c3034204248a286be864301d403b845f013a4ddc28089af087e128c51d421592fe18ac45d8375112e63347e38962822711ec36f804b052a548c10781a106be042430d954b0c0e5bc41f881130cee0b4cbfb98cd054608541ba83210c56608c25b838516862e544118b86864311fc5d19823096e0e141908be08cef11fc5c087870d222ddc49a867726b2096421288bb08be225c2af932e8cef67944f3892104b23fec5cf4113aa961b7c1f8878702120d0c0898bad0cee080466599e513ce19ac49082591ff62e7c671467786861e1c4bf86731176338c29a940882270d0c084804b08fe03dc16997f7319a0a8c1ba8215099218ac51c8d7d304612dc1c2853501c219dc6138d8d022635b2315c97f27ee502a264c4b7070a608c2644215821a041c10a44c99a5a303c4118d3887e304241f884c9068635ec3388ce9319a608c1ba93fb18491326084869116fe6334c11837505d74fec5a94215876a0ab4853420f83420424aa597c1041e0854115982316fd0856aa5820f2f82068408498231a05083eaa581a1021208b411997c130462dd20d0c10d0212012c30d954b00ea068417597c102ae115422291071efa055c23f83a10286202462741a18c7a012c30d954b0c2a0a54303820f0342085434897472dc648cc2af8521021a041c084804b0c36185403a807708fe11ec22296f11c7a18ac5a88f7d02ae20247b1819b0a5e27cc26448098596594a315c78901f61bd210ac63d0096552c03a807708fe256422a84451c7a2f6410a866717010856086810908fe2f84a9e83751efa43d20d0c809041e18f41af810d0212012c30d954b0c2a0a5403a80770c0e019c23f81a10a6a210c6bb8a770756056423d8455088a18acb788db11c7a1b7c6e282151a9a038442789470de25f940978aad1875213e3338d04908711fc29a863d0212019c3c3834312c6211c51b8893111e0fb423d8845263635f48a48d870dbe085469b82e105462b1a10ac10d020e012c1da99e52dd2429c1568df28343083c31e804b052a181c23d96f1042a195ccf296e90cd65d5c29081a0842b181c02582952a9618f4107847b2de211140848077109e0854290923310860bf2427c60706be18f4107880908f60d0c42789152e8d213e29a820e908706847b148098212012c30d8615052a01dc3c988d1088a21941818e188e9b2f4c23d85292e46211a348c66b0ce619c4cf2847b171518ae17e851f2e8e0854335867333ca2e2228fc47f1b8211ec6d8884307de1d344234215aeae19accf2847b1b41083e0258295041e23443c982150dde1e6c512421580960a54a91996711a2042403b844503422192107c63d06be0434084804b0c36552c30a829500ea01dc303847b08aa1114b7883f1041e1484919862b03425ba47b18fc7042a0b3c86983750a3d0686025861b0c2a0a5423f8e190c5e1b6cab8978f276a0e3c55f99e5059643ac0d09007062518ae29082fd177227bc7b185331c3212646dc420faa960d7c1f8844508aa11ec107862b0c0e012caa5863d1dca4ed4b78810d020e042430d8615052a01dc23f978f33ca2a1436f89ef32163d8c85395710256082c70c862f157e) (ReplayFast.packedGroup 6 0x390441c433da2c22a8419e496582d649b24acc4e126c525562ef802f051209424a8c1232b361424253870f32da11cc2c5493380826272490d8250bb6188c04586770fce4c9441f9526922b0a5402543d7810e020203ec3d700f923b6966813a91b306dc33b47ab81124abc3d588ab055202b41bd8f6691931c041bd99fa90cb503c4a74859901a28aa427d2dd00f51d0640687890c2a186c3a0430f804e09a4187484392a20f0240fc79707f11f0e30998e085eb0bd43a4476b807e04243b547658e7e1a44384870714a11d7e729821c8b7f62e41f144b98b7e12e4533474d8532012a348c6b30e7d19f630095408cef00d4ae796c48b6f00d40178faa8a3b09ec0258f3e837706ec16e43059d8a0c4c18283671391146628e85190ebe1d9c2ad88188b5f12bc9af839a8ac3055c025451f8bc61bda264c1490091128e020804b2cfe0a6224fc0b913710fce29a8962875f06549f3433fa35a42f483891a3232e23348d942dd83462d020fcc25705b9068e60483af181a1dfc116897d113620c40fc81a317c60d7c19f43f18dc253720d1cc09075e30343bf81a3181625f444d883107e62ffc1f8900e87e7552c0fc43f198120ebc606853512ce2ffc99c898906ea0de43708bfd078b5fa43ae82a59d7223b20fcc1f9181208b456d83af181a1dfc4be8895255201bc251888f103a14d40b89457020230040f991ef27b626241518bff0f225dfc1e28bfd06ea51d20fccadb00de30241d78c0d0efe068c605897d112a22dc9548893108a14d45f1860d093e275c349945908464d0406a8b1e834730241d78c0d08fe2b6c0d183f117c601b40b8c77f054a52bc0fb81f103f205c21f8c3f1180a1b7c48841a387e2301436f891118120ebc606877f12fa223c40e853517c63f240d143f188fe2b6c60483af181a1dfc116815b0a56168c447881d07e22f8c0368fc928be068e5ff834517f605845fe81a30f1e1d8c5f18967009666dc2d49a1706ea3cfc2fd82f70c2e28f49808c0687e318743c783f10d9e1bca1f8c15b181214ac1d78c0d0efe08b42d1889310e611e4b7f8c00875f302428f84c917c60fcc7e48bff075e1e2c1f881a312ce158460286df322a184c27e456192ce0fcc604851f09922f8c7e48bff0ac208b412c87c9112616742af954f1566184c62a456187e613245f181a312ce0d145fd8e7b0c2639e21f9c4c917c601cc604851f07e21c6c11681a312d22594605878312461834ba98893112a226c3e4884510e622dc41896b108460d7c5fd8bff0dc2316c2d78537180e3014c2b97ff02b60fcc2ec866d0a0a4bc228fc53518111326604853509925e545ff413f8d5e045c09f44c989920fc43c4851f322a30142b088ed17f5158660489632eb2224c03388170662095c14f451f8992302430e991d181513260d1896709910fc660481a312ce300c29883f12f2a2ffc7e48be314464a94264c98906c30d8473c44a3a5462fe224fcadb00da3024298822d18161e0cc87953728fe24fc306888f112a0fb45fc8c012ffe21e495487490eaa275c212843103e6301c2b0854487e3300ca958c0908fe302c3c1897d113620c4298822d0346259c5ff835f17c61e24c8e89890ec60d86383870914a239ea1afc34707810d6641587c902b614b4a84433faa962ffa190c04b1ff90b06025816884b3056c296945a84836464ab6420981b64dd42db87b283472d0460481a31816090456d85350411068e60481a3180611fc33e8adb180214d403794570f061dfc60597c91819068e298824115b608240378c0b0cfa068c6008e7f1819090623f8c0b0a6a08b43c187690cd61dbcba99463112a18f445b86970c0e552c5ff93390fca0dd44c48bdb2fd226d460642098f0619acc87888f112a215c95488b70d2e08245fc86891802515c107c4112d29082611680d928c9068e6048531045a11fc33e8adb1802036cbee8be300da040495488952f8616720d0c2750119063ea88911b23ca260c8ff4113845a06143e488930b3e49dc3c18cc8812f331c64e8bf31192523a043c08708f60442043c0870346044c2c68097041e068408681070212012caa5829500ee019c23f847b04125ba46678d0516ea338467d83ad01c21e0c0ac897d0de2223c09788570f46528c0c78425013e2822104c0870346044c04b954b00ce11fc1048d0516ea33843c181592f4a1bc2104c04b0c2a186c08481a108f6092419084430abe021c0d18113012e083c08681072a960a54303847f04125af4726801d013609042e182c1076a6794558866b139624842c389470b42225418b88b72b7209649b28dba84835af400e975e8413012c1248a0f08f60d62043c1a30226025c10781a106be043408381090096186c30a82950c0e019c16997f7319a11ec1908443010e0ec4155836130420acc4d78a5102560fc2043c55f05a60a8caa5827b08fe021c6cc8ba71b1e35a4997853502b2224ca46884507de608c2118d93185224b46c887030a6e24740b2830f0411021e2af83750752163423f9823096e251c2d0888f103a021c61e8c31187630841a987010ce20c8c450408788fe251c2d088910fa6226c2c6882303265a0c6bc8bbd1b6629f454099c1127200cc09880868347012c0d082950f262344083807500ee043419f8109093e025c025954b052a548c17e8113041e019c303928d02a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115416696df32de1114228847b2dfa199433381130c5e092413d82a1052e17ecc998013133a53a4c8597af09e20e6c48d913720322d44628947d0a5a3772122c113047f021c37b42079b9a15c461d4153b25e0c4a089c1530226021c31782490cc2140a089c1530cce1144103811304922a9c23d92ce840f054c873811282a711541858153059611441e197c102260aac07385210c7a081c11f804b048a2fa44b4955f0a3909168da910f225e470211fc113055a0b2c1da824906360c4c09089af05420a5cc4885e304ce098c1d9858a840f4dbc8dd91ad2396446c6168c2f2baa0f3411f93e330fe1f9c33592d705160bcc3538be904c63b120a9c1130c5e2afcb2985e702a6115423d926501ce2ad4bed41538abe63b43178abf0226039c23d815301de2ad4c9984030a120a8414397df2ae6482a0a9c55f2ca6179c3178abf0226039c1da8249040e0adca54804b021a283c4d78153043a049c29184f72c19081eb2985e70cd218bc55f81130616597400680152952012cbaa954b074a0c120a9c10d01ce0ed412482b7141e26bc8539037024e148ccc14113861618bc08982c3048a51ccd089719002a63b455496530bce115423d8403282e026c55f863d29521474257812f0a42019c4fd874d02a609e40b09a1f06ea3a6c3bd97c1253618645a881850f961f2445b882b0d2a0efc33886c08227115416595150d56012c10387390226557c377872306ce0c4a089c7392a2a1aac02596fd340a0c2ca8a824505961aac22887390c7a0dbc28e83c30a4226acb92831b0efa04bc4048c7716c22fac6428673044205647a685a30ae25d1c089888f10ae11ec20899f090135c947a698110efa168c44d88311d4a523c5f2436f80965b7c359836f0a3a0f0c290863d10120c6c17f812f135626ec1be87e517e526ee6568b61190a32ac3be8a8a935732445b68caf199243946404809a41a4824907926b22491ce6122862f2a2a1aac228804b2dfa0b2c1e1830b058e003400a87390a3a2fa40258809251a53bc01048099f9a3b1429b85bd13551ce62f188ef04224a3476246ab859618bc12483130e720c1c3558a5105411ce616595150c5e0924163909f002a1ce4b7e82a1052e178c5728a828e730c4c043874d13f60ccc54146ab84920ac477c42458cce51cc386824507122232122c6672fb256ac12287390c5e09243b786e713750c2e355866706164d5ca39430b8d5620241d080e70d56199c11a862f049254c4172976906160bca404c5870d5718bc31e8c0918160b2c4048ee3157e19a4c7685e708aa039c06296d101ce0ed40628e850dd608d410e82490d521aacb8b935b056e02740a68067076a04bc0a98e532c1a14e45da99172eaa1bcc3bd8b9f16e61bc45ba4b738de22dcc5be9a1d17052e7e68a8ce916fe340c1a18b9e9817302411a862f1816031422a95309817039c1da823504920b34c0482ad009626bc291953898133024165838728e53026a8a82350c5e115492b4c07849255ccaf38f7a937719844dd8db4980b18a43454c0381ce271a600c37503ca38ba5ffc34f14012ff618b9a112b712fee4dd858a97f309ec0254be38b1605a25ecc4430e912f0623c81108fbf07940dd46e38dc639523bcc6ff0ac63d7a360cdb31b5a15ac6184675a5c629eca91465d84260cec741461998a662ca2cac36918e10ce6bb594d7067105168ca8fed08164642041c4470a6e2c7c1ed84ed09d61384257852101061bbc37684590b2a12040a28619029a58f230cc079008a3decacb84770e921da4b4886810cba04740b68027017260b452886188cbb5a443b4866b0c0e01e458f865d01721de410f861904f6294435f8311060e0b7433a9549266119d616e913719ea5ffc33a859c8c33628414182dd25d24a6a0a2c079163e0814109808f01e205122cacb1f08b201e430e86110d3a185c046859514aa28cc7978619040a084c047805b028b05143604619963e1ff430c801500be1972048cd6f08ed020e29b8b1f07b613b42758045029a024404194e52c7a116404785e90d662f0440a94d70bfa1f7c143829d0f220c44790837117d12f0603c96e50d6611dc31d8c4309011f7ea6b85fd0f261e443ef47438c3a1bbc30a8743061d17deb8c94e486d30da42fb90f2973f2e7c9559236973f2e7c91684bf24312e7e94b84bb24292dde6c183431b792d0648d802096771e3c37a4b1f88ae114c781896b1d4e3c749358f0c800f001caf84adb80960232563d5e9058d27ee043903721da1d320c7cac709da0fac2dc818f137f113c2b09574831f01045638235038e56cc276965507d616e429c95c10d52050c4fd81db0d6626fca7683a1072666ac22080f706ea063c97f8485890a3e0c6944ac7808201ec02b95b30e992ace01b9664954360dc542c0570e992a06b67919694fb3104b6f96fd0e5929de18d8087101a202c762981505623ad2533c08b2b510c3e37786ed1d3d069e0d481a7061d289623f8a2516c128e61d583a719c128de01a95ad304928d6510831694570c4419c4a25995a32ac651822d28f52826181928693930d145a443378c6e5c5c2cb8a3d0dba0cda46ed32d11b926d635696769313203478c47418e822f6a149c07304561e14306829306bd261e9db87ef0f5e1f9c41f80350c46022c217941f015a14ecb2f49698a3a17ec1414967a5b2) (ReplayFast.packedGroup 6 0x34b4737c2f7307d39766698e5d06ea147a72ec6c5171a08ac23f8d57282220bc44b83f31aa939561ba839a9b2318f46714c33905e225c1f946c5aa96351c67e8c3314ae044c3624c33aa9633f428d8c331b7236f42b88bb32a96351c67e8dbd08fe36ec72a8db9045a5d4c44887d301ee06b40638e5d0c7a398c6c8891b216a208c9a48a6a9cc70e149504e5d9192287c6c84e55976614d46dc4e5381ce098cbaa99e505da021cc484e4d8546295a724c5db2bb9280688c91f920fa47d449091e289870a5c0b444a58986129486384bb21a10d3e500834f21b64342723d0630832419a3fac2670fe939060c983549c7b0b74112822315fd28061a78a0121a212ec8774d099606342467e94471a2d129626184bd09aa47ca1d8c3b1094938ee1d88fe8866f0ec419b4e3187624ea2716c3b11e850c3e1d8830e97f70ec45fd4a7d876229f23a1c3b10e8525461d889509c330ec48a1480f8762203a3b5c3b10ed514661d885189c2f0ec49aa472d87621cb22fec3b10bf91b361d886cc9bfb0ec46fe4e138762394a36ec3b10db938261d8901a8ca70ec43294e0787624a7a1e5c3b1079537ce1d891b68a270ec42894de987624252327c3b10c9d25ce1d8897283c30ec40f0431587620c526eec3b11f1d21be1d8886e9bb30ec481e4129876204a20e5c3b1039518c61d886308fd30ec43f4473b87621cea6e0c3b1214d36d61d88e0695630ec4558473d87621cf26d6c3b11d8d2a461d88a90921f0ec4487406187620182560c3b1158134961d88d2491330ec444c4819876220622c5c3b10b151f6e1d887da8d6b0ec435a477587621dd23b8c3b10ee11cc61d887308df30ec437c46eb87621baa095c3b1025536861d8928e8d530ec435445978762165a291c3b10a4513f61d884fc843b0ec410e45258a4a14cc2968dde8a4b2f442928bc88ebf0ec43af4c51aa1a125cc5d432f98a251f41978de90ae237926c9d8e72535361e2b88227290a4c64ce74d85ad2639726c1c213308535f611494648feb64943fa4d7b88621d226bac22b339533e616e8cf91fed35b638690f89a63400c0bb90ce97c70ec45f14d2d84425d4200ec00d003a1712686c47f0d124e94c4880870531338e44887d3111e207467199ce8b8b171453144658ae2119267ac537263933c629b86df2a19338eadb94b499a30e141e24777abce1dda665c43108ed32fe26e9892992b535c0b29314990b59843f343c5901a1b841e24c5b903a41b418b4c5584524fbca844b1f940e5b924b5c53732e1228e1d688a291bb0aac1b5820d11b9255e15582b33181254e4a987ed114a135439285a68f3b563c2da959a8bc30f44045879c8897110423b43b585ae5e8c7da43b188963a9c7658ea7076211042288453089e3c2c78a8e4712423c321d8c3b10896181c12b874d0762181c78943b1876239f47818ea72e5e3c721d8c3b11e2a2c7c7238f031d4e17844b5803704a21fbc41d8b1f1c8e3c0c78e895708aa3c321d8cf031d4e17844b58b1f1c8e00dc12887eb11561fbc41d87e7107e04bc1d883b5268212bc4758ef52bce3c2c33b89212b7a022c311842f035a3c34620c71b0a761622475c5e1006e09443f7883b26821fac45587af0fce200492e8c4111d5314e02084eb188732640a84c4184464bac15382a911d63d9c2b9877d14d655449864c25b34256e2252c20d033e1292606c5fb2271302e123867b0cfe4a1c8104c09810e01ea5ffc77321512ed623f8b6a90d304644344b4180662d025cfd271081e4102322c6451f32169a5b9c45f08f214025a0c02d00763eba0eec23703b90d3e5ff834f09aa12f49404ae58bb22aca553cc7928c52a2e36f8fc685c719cc1714a8384f62a0c857828921792a0e0258fbc94ef42bc5fc90d10bbe581486386ad07d612bc2299047006a568a3e5c01f0f95006600a801894871a7c37b436791a20d9a2b4c5d925d90d7e115835e875f15a41d742f581e60bd23aec3b11d25126e007849a8dc716f437146b78b961ada0f0c75d03c11b9e2f28e2c87b72c7c1ed428b8ada0a2a1fdc6e707f526ee17490c4935739a496d4997844e3f4203ec08700f9044e23f811281a301140688901839e2c7c48049739cc613e24b6c58d1e61069600681a482bb08c40ae493d810e265a404d95b1ed9193e327886e8f9700544b94065876e425a00cc01900c91ce632b893c8e47203495f47178bbe4a4a371c5b519291b0671d87468d6f16f437141e18ed20782186c30d2a4509be124826e8a831bfc2b185408d5706a438b98548d2b612415045af8b9a10dc76c451f818e0e6e23f839b05b1146e23f80c330460e741cd43b38c0253ea1cdc113059d0dbe1cf874086cf1b84505430b84ae112c3b8890f1f190c162b882cda90a232441188910c7a0a8c3e98a4305a50a2e116853124ed09167a89744822709140894287810e1d32089c28b050e0b34b29811328e61c3422a888c822718bc143811302d2594cad5925321cd0b3631782872b56092414596531be6287439d428b8226147a143c1130c5e09241668665048a5bf4143922715ca23bc37b4287859609141e18455059a5b7ccb7845108f65bf4333811304920c6c1898121050e0a2c1558307002625a437b891314ee39bc2d7896c85170c4c76295b90b7a084435b851b09e20e6c1ff8b40850f091416583130786)) (q (ReplayFast.packedGroup 6 0x68c0288a911e3e07d47bb849110c62214b4c844f1efd07d622081d383463d3c0288a911e3e3adc2218f5b171a5a620d1c0511e3e2a442c9960b10aa1fc40d193b71d6d068e22785932c16214444396991da6164c0f7405195223c7c2c980510346074c53085491eb5074e0d18a911e3e074c22781f508863d3a0fac5931d6e07beb05961510a9074e3ac859303de07f43a880370996110c7bc960b32260a0442a94b10fe221ac76641a39e3e2a442eb8ba3034607d40e9859308864ad47a741d3834607d478f8a910bae164c01b93d109ae10dc22181d312b110de2c98443175107ee2c985912e85074e0d181f503f612bc29c85090a1a10dc499804103a6072471886a900f510de54884431e3e175c2c992b518f507ee2c9858f0b1a65ac6ed41f580a23c3a0d1cba300a212bc78f8a91014217ac0d18f5b0ad200dc9e88f8902463d6c22f88cf1ede07d4218846f103210243778f9c83eb233c7b785930b1e16347a08a8d1baa12842058409086e38cc7ce8a510095068e78f8a910e4e148402885930b1e07d40f781fb0ea216340d18bbf1baa15fc61f813703821f543e987c9105206140378b2f2a960efc6d741a39e3e2a440288ba3178a110c290858f03de07ec0fe858d08f6068c2bf8bd716723484260812f0f69068e39385210b1a2fb461181a3026e1f1c0378b068f8f07d40f781fb030a1f1c3e981c10345308e2c68b7e97db66e43938521095e2fb401b93d109ae308c7478f77192f24cc2848c7b9c4e102c7b24c23806e164c0fa81ef03f61634045960b322621543d8949b03821f543e987c91052523c5dc8e6d03092fb67a789871d6d2f16257853897470144548844f0b26152676993b70fce20fcb05854880a312bc78f8a910bae164c39284d1097613545d180511ea611045d4d2b51eed2e8e26384d10e4a175c2c98f5708824ad47bc405195223c7c392855f0bae02842c9805117462ea422089589753164c220958f0b6a566c95a8f64974717ac7a588cf08bd014639285d700a23c125c6c88b276d0146220859300a2256695a8e8e80a3164c0238baf2b1e16d42dc89590a1a014495a8ec280a3164c01a92b51f0201447758b8d0822389a5c6c93300ae380451789fa952317ac78b48cf8a1211b47a045cbabf212422a4c4411efd0f2e27586b50796652c285854909f911ceacd8509119e16f42e185b50b960ffc2398a9096ef09ec4354b11abea390a530c4cb32a5233eacd85090b7a2984334484db28e2134b6045eb8bd63c7a445c7f1111517ae754845508a23c3c8978f048ad3134426b8e968503582c467856880a317ac2c9859105020144128884107f1296e0f2929d26e64bf23dac06f1afa1ed40c2472d8c6e162a1c9c0fb33f107761c9872d03b924a62c2857f263a14e2465c5350a522f1242cc0c504f6012cb7e96df2da21cc407384e9285e0a0a403c39d10b117ce23f8d6b08fe0d1c1a08ba2828b17cc86499f8815f044c93682470c2a021cb6f827b140e1a9c089808701ee178c22a84450cce11ec4ce8a5b05b63f940a280af100e3f3a057c0af0bba232c7d392c91dfd232e2ee905d08163bfc268914a815f02bc8a34145828a3964821832f095e574c4949192828b57fc2ef824f2b2a1f9c2578801065e051492e88cb2149288e8168a23082640ba511ca23081e10348134a239fae4932488c0b116222e34114820114462ddc6a38343068e34cc63d86e11222355c5d486070c2a186c5f68d592ae2165c290866b2ffe35525f6c9111aae02c45888b771a8e2e34511834718f61e141a18d3319a6334469e8875105e225cb9c8d549753334c5c68a2316ee351c1a18d331cf635641a38c7b19a234f41bc8b771a8e1bdc29098751aa924465118b8d16ee351c1a18d330dc20d1c4888c7a96ef66e46694a23816235545888b8d00de05c46ac85351532643c6ab8a2301023fc254cc06f0452224c44a87c92552062c50fc1f71af91b1624198668967084436d8b3a871b29449a243519f0e0a1205fc57119c502c672e80bf096e02fc07380b1009660241a886c5071a295c5e68b4d173a33b21c6ca1f076e11fc6f58bc90966504441688b7068e0a4c4fb825729e2373a1a8c0bf01621b1463d8cb701ce012cc04838d17da2d9423f8cb9076e031cb7e85352e260d94ccf82f705fe325c2e483511c9a32ea1c6cbed076e48841bb838d192d295e1a3892a943f08cc1158bc88a0711ec6e740eb916e27da05fc6c50162319c23f8d170f0a2de41af882f112e0fcc68a40b1817e3974362820101620edc0758ffb1f8503ae7298ce506862de2058cb7706ea039c1318265143e03ac52b926301625b440438ec50b6a140c67983791a31295e7cb831a81d7287c132837501ce03ac0ce82351f2e2a6418c8129004d287e1ba83b71c5e457c3868a5702262b0a05fca1f06ea146c1cd80bf1f992dde07399e51a1a0bb250fc4b70a36397472986c5076e11fc50f8bcb099a37ac29a9800943f1b1472e851b143e394c6968e7916ee39f429096a12f1e50341518535169a208c5d44b77876e2e741a18c2316ed2e765ce8bcc9cfb4de43624e79a1fa2f22696c51b076e5f04c0f882b105e209c3e48897103a146c50f80e71a5a5a8473c948507e62d3273cc521188a3674a5a82a32f1e1ff2696c51b143e394c4b18bc9188a37b46ce8d7f2ad6) (q (ReplayFast.packedGroup 6 0x574c39291c704be3fd22c6c0830bed161e89695d3243116061cf82dc8aef3a543c7838f065611e43ba4575a6362074a7e82e28ad354a470e8f088a930e6c3ef4335866a0a5a281cff50e063f2a272c02f1c91131e23f80790cf5080616d820113cd006600c88a2898b0064ce044c18032561225ec01929bd07fe00c81fe889b00643d142e580321f720f1c0190eb5050600c88a0811f161cc9c83a105ca05040f1808f00f2116494c844508ee113414c82a100c6213a0a0c1e30902023c0f180790f160504be6962c82831a7c0a044a18f121d9224fce192a05124602a9502889b19442fc8e16886f299c961442985ce2b02203c7c30ec5076657f8b0715fa2c14d0c940a811f639404781e300f20e4ccd9408f811e0e8402581d9226a1e2c0b483a12b660c4c04685fb13121a6c37c864a83b30e8447d85e3011e0e840f18079009605a410883e11226161c89a83a1029a14e43c4858114b5023e04783a1080e07640a1831327322232203c3a10635023e1d081e300f2101c10682050196593c04783a103b23e5c864805b1435101e1d0923903c601e42038a2f093e0e8410e81cf0635101e1d081e3002a059c068c31b019e03420f1c0c5074208d440685872532078c2b096d084fb148422641fd926a279449589ce83f7148437b41d396b231b4bf38c5e834717e44f7996c81ff05dc08c84bd2b3902f6746926c80a30d0c07f402db3ca354200cc051003200b405e844f1cc902f6028802d017a38fc2f58e6b00323c7c26a99450882396a05ec02d00a202f472f85eb1cd6006478f844f0aea399205ec0bd003201442f5802d1cd63c7c22784411cca651472d40bd803201442f5802d1cd63c7c2c7858d1c8602f4701844f0882399472d84c70e4a10a473088511266221c0d68576817b0144016801909ce2ebc73385eb1cd6110472d842932a22152016c453003301442f58f1f003200b47288f5d1d6e02f43f3932a817b20fc22384291e9d00b60168019034617ac78f84d1097e29847cf8f891da64cac3f3883f081610a47b788cf1efd00b60d180bd003200c421b802d1e3e17742f5844707c620f43f8895503f63e7c0e98f7e83f73c7c2f584071e7900b62f58f1f1da6101c76d4019834601442f58f1f005a39447ae8f5b003265142238f4e803300b470f81a31eb6014472880191e3e131c26a84bb1eae3a1c0fe8f52805b00640d18f1f005a07ec26884bf0ad229847198f8903fb540c499805500a624020fdc02d034617ac0fd8f9f1da600f40e984a083f700b42f58f1f03fa00ec2038e370bd63c7c01d8407003209f47d089151de200fc2488f7103f61e5c8aa44918032526213ec03f1e3e00ec20385eb081252647b841fd805a00640fe8491098200f413e44c18bd63c7c20384091d3238dc74e8f70892317ac78f8fa11dae00f420341fd803200b40fe827d8bd63c7c76d8e751c165a64a818e0111060164750879703f63af20fec5eb1e3e00f42038e991c6e57b448a80591de23dc4aea884103f507d613e8702805b3c7c0d180511cca134421b803d1c8500660d1802d003207d40fe84c100a217ac7358e03010e399c78f85750922102472b44c18b26163423d80c71a1512460288e03010e104c73341fd80a239940848e32803300b40d181fd003202f62f58f5d1e3e068c7ad87250b4e231444496988033068c01681fd00a2394474381050216148c2f58f5d1e3e3d6c39280670b2212bc26384bb15721b347ab8f53038a602405e9939121e006468f41fd80ce01442f58f1f0b2207f424884c1095e134425f85691cca3e24022810b020a2ae4c4e812b03ae0714c0480bd32723d2448780190e4e347a260c0311e3e10dc0e984070943111c7bf44078bba101a248c0311e3e298421b81d3082a111c7bc41fd8bd63a640fe84151f2907f62f580511cd63c7c7cf84d1008a041408580670b1e16440fe8f8b313a13840e298090ebe344c2508d1083fb3c7c2f58f9f09a200c42ee85ca805b068c2f58f1f0b1e04bc0fe8491005a13140bb8f050ad2102c43484c11e2d131624881fd03463cb40168f1f025e15a42ee85eb0b1e0f8c41a8861081665fc79e84c19e3e17741f18839110e074cb4c8f891efe3dbc4678f92892304bc0d185eb1e3e07d42b4803b086e042471b81d3088e389a21bcf1f0bba01442f58e6b1cca101e2df969883fb04bc0d185930b1a148426284f90a0507d60288e510212387a0e9d6490851068e02885eb1e3e115c2218e6b1ca2396c311842910aa20fc3f8883511524b6471f8b1100a23c7c25f84cb1cbe398472180510bd639ac78f88a71c9e076c725893312aa380a028cf1f1522175c02881a3006e4f441f1884d1072221cb4c81d31eee110c7c441d380a2068c78f8a910bae21342c785910b1a074c0fa84431d1e13940fe8f791bca377c2bf8c9683fb00dc2eb83e3107a1fc442684131f0210542038e271eca010404398eb16ee3b0a0fac0370bae0f8c41c88872d3220f43f893b71da5074e78f8a9100a2068c01b85d707c620f43f888b91072221cb4c81d308863b4a0e9c0370bae0f8c41e87f11172213476141a380a22a4478f81a303a6110422781f5025e07f20facf1f152201440d181d3089e11047bf96991112231444388ad0e4a07d474784e7175e3e044d686c283fb3b0c7bf8e8f2d32222c45c41f583a6) (ReplayFast.packedGroup 6 0x1e3c2fd847f00f21d8c53d8a3d0dba097e02d839d05a9078630b878f0286187402580d1011a17ec23f807904e640848c082af073a0c542e641538c3a012c068808d0bf611fc03c8c4b0dda054c0ecc27320424604c958be30fc2541a0a9c61d08fe312c10186170f1e050c02580d1011a17ec03c999f02a614e418097910cf61d8c51e858512e5054e18186170f1e17ec30e847f00f219ec50b8763147a18dc92c8cf48287187402580d1011a17ec3c78143029227340ec827320424604c95815307160e743ed831282a72f8c0f0815283b3052430e804b01a202342fd8143029a1e3c30b847f00f21b840ec8c4b04be19fc2c390d909fa0aec19b830d0a71097e30e847f0096034404686e103b2312c0a485fb028627340a6878f0c2e01e413a94ef181a28240b38df30cf6142c25c8a7b04bd07660a481430bf618740678b57073a09d4606801533fd03462f280d1029a563a068c0d10c3a114c22796ad251a604cc8b8b7081a318443c785e507ba1874025860708fe01e4047869d08a6134c37087630fc228f426085490a42113cb5681e5333e0dd417b86f90dba285c92c80d119ea604ca459917060226ac29c842307ce212c86c87bb160207622a4c4c108a605a4227981289a7114c34e86110bca18741399921230264ac00592b1089e053402597b9302664bc5f144c1ab661bd221cca531e990ffe0ad975c8413056c114806f04110dce309858a86b7044ca064353897657f2191d0332082260c7db42ed8096400210dc05300aa37ca082d8cf313103065ec8480816b1cb452840af88f664cc3a64061816a042c22381990376021c1e4832301820184062845719f2505c361406181820dd419180b5021611fc04380af052e0f8408287690ec21dbcb6a806131525bacbef81a905da632418940c1864602d4085847f010e02bc14b83c907c211640828199037617d41a9868905da40ec22b80c104360ffc707910f10e246d48e0926b2375086e3fd85210506086a1a9c47f010e02bc14b85488647031c05a421ba5f63c9a05ac47b0169074e20590c2816b02bc043847f052e4c2cb76954b010e5bf4057847f052e4a3498580e705da0a8c0cc80b512ae0e6c1ba97c1052e1d84335876f08fe0a0c37a852103a6251c2d1888f103a086cb89807f0616208c260835306462f9a185cb5f0686320a0e9d7c117e63d346638cab28ee327205ac0872dfa02bc14b928d03760b745b8828303a6485a057c19903761da43b08087048e5c4431a952f06160d6c07382e904ca10e405a96df015e19441b98370815f091c1ad80e70c6a09943448439016a098c23f81bb015e134a05ac10b018202d4291802688730d6c31a826501ce0c5c21c810b018202d43cc443986b61a2431a826505d2039c18587612a5e021c13d847f033206ecb6f80490ad2027c21c84450886134cc5b927f253515a618d8247004e6344ba58a0709a50d6e23d835a899311fc6138b55068630ea1adc30b0ec218d4a9780872e2211fc1238199037617d43b793a5180a5fd498997cf0dea13242b4810b08ae030405a80c7158a282c1ad86c3313a28ca2b4c76f0ec2021c31a847f0dea14842fa868b0c4230149d2952f06165f0413d9711033206ec3b4866b0c0e5b7c169865106e215a41ba847089930664043820d040a084c0828dad05a66814328430b810e11fc0dd85f5046a5bb4b7580c5041a249c264830a8c6b11fc2fa808707c218d4b7696d68c6b11fc2fa955f2e2206640dd80870c6a552c33c844708ae031c36194170ca11b0e93f92508cf3552c17481992dfa0b4c3289a0516e26212328c3a519f223c231ac47f0a930f842fa96d689a74e94169447d818a37f20ddc4510bca1dbc3b0847f010e634c37a844f08a65f4caa595b308f606ec4f396df1d0a6244169854913960c1c75841bb8ede1d8423f80870dea113c229954b2dbe56cc8838e850a4217d4303868b0c660b4c33581bb06ea072c238d7ff07ab340c10a8cd88567085468141cb9a4e61d468241a18a1a14e20c4c015245d05f639e84a081eb5ab4b8b892881a30344318863508e24ddc37087fd1f0d034623b87492461032e12f988480b703d40be845708a6194430e869d00b6032c962820d040a1dac04640cb88b211fc03c86170c2218740258be30ece28f433c8e8302d2197467a931f0a72020c27b405b88fe11e40be861d0d3a1844229805b2c7a1bec0d0405b8c3a11fc03c80cb017206242c5847d15b6460402d89b9039603420c4c47f189505f607a84470f1e05f437a861708b211fc03c86db14be1b840c482b326cd05f622b80f50d3a02ec06680cf08a61944481847f00f2162c1ea861d08b2023426985871df605f48c0458784da3e32269c08d08fe01e42d586170b1628f41ea86ed0f1e295430e949704e609d460682d119ea005c188931f12e6134c197858722f626a207ac4590431016e02d80f48d371bcc35986e11f0d19e63c7847f00f219fc9d387fd0fc23cba328c4793266114c23f89e10119193e02984768c971c0c8e740ffa3e247fc80190cf01fe46c2285c47f00f204b4a7486790a1517de3f685ad0f4117ae017988c8b97471c38191168b7f0324024455189be595c285c64f10de20644ce850b0aa1164e3a287ed114a177c4da4591a34644348d9937b2179163e25c929a84bf3c24a94925124e6)))) (q (q (ReplayFast.packedGroup 6 0x31cc1f68c79154e5ffc31e8409082262ac812844106463f62312c30d19160d0c6534437886e4a32309c39d063117d629a8a992e7117be2b499f92c1a1bda2b4c583094115464d88027153a0ff48a784768a1b24dc2b88d91122d13be229844f0ad1047e08f84ef09da0c6a277c4ef02221bda277c4ef0086110423d84a900f513be08f845309de13b4bc744ef889e05462288568823f0c6c02184ef023b310c0a8811f023a27ea277c04b101a26fc248804300f6014c6f4804302ae01ec02b958b0e99055e40681572ae912a602c864e88e3120421a847688972a74225442789de563a02ec4dd2b3616f4b8b959900ba37ca10dc4eb04350f1e2fc971686c712bcc5b937309710d4e1388284858719cc667416f83e205bcb434277a83e07a62d68f7482db09dc0b681e900be084c101820b0bf6091c18b831b066604a41ce8385073e6484c1e95b90c361a9c35d8353058639142ac832e858742f41a9855905860cbc01c912c86a71624221855c85871564197912d2b2a48da13bc1e900be17ec1618ea304ed0d361f39210858707a42fd834d0586186c0b681e900be084c13189c7062e27c4bc442c382da080c30d81e900be084c2fd834d04c6271c18b86bd144225ac16183e711e90d36101820b069905b62fd805f02da187413b833303d20c5a0b6c1e900be05b47518a3482db0d4c0b681e904265e3c101832b0f120f2402f85fb0636114c71481b086a70d4c0b682951ec10d4e160816d82da1edc0f490bd0bf6091caaf830f04f6162c38d8b1f221a46cc35385df2b621d120b6c9150bf65c5c0b6913d310905b613d81e9217a017c88691b300723bbc12887e70fda204c45289b523521434093816d063a0ccc540434d9d461dc20f4c05f023a07a41a685fb04ee05ac1a999db2356535c779435383d2676c02f811d069a17ecb8b9884869b676cad98047078e05a2161c96529ad07a614a827b0bf63fc4886802f03d20d8c2f28baf32ae46cc27791a90bbe46b4128959106a507a6b8b95b3310907466bd8480838f071c0e8821c83b300f47dd403b807600e4b8541bb8f0e5162026c5ab2b66179418d8317049601341ae83070b1606ec0f4413b8952548cadc40ff97022b345b799af16fd0136ad9831704961bbc2d5844108a2113c22985e50276162c0dd98d301fe0fac08884272c0a29dc25786810d0a53c45228a4b25be1a9c16180392b2a013207fc27b062e092c94882972d96076425784df09023bf43428eef01fe1a9caca90d1009b3c6c8429187009a47ca0ecd6cb06360dd418b92b100160d34bf695b927b612940ec8d08869b0c5c125830303d31a14240413bab660c5c18d876902761bbc2d585e50086109c043893d19321f6a09dc7690dfa0bdc12583750dde16ac29085e50c0e04ec51e85fb0c2a0a0c76f8c6f18c231c462e877d0ce61a5c459881d1c820d5416e81e9277e11c209dd5b308a64a4435d876904961bbc2d5844108a2113c2f288050e32187c2a8862104f612943de8efd1dde095407f87ef0fda392440d813b21a21c94865413b827606b41d283b7069a49fc57d413b8f8204ec5148eec8b5756cc2208451089e114c2f2868d22ba2f0434e86a30b1616ac2a89291094a3bf418b86bb142e188464486388b7f0b4c36e83168b2b2f542948bde8b0f5bf41fa456985b21f7a2a4cfcb200a26647f7450b9e521d12272cf9703bd134e00b935e898308d45564485b1ea352a21bd80502c7058c97b4429890a17bc68a43d38c4613921e3d921285e5e3c8ea43b18e8e1652154d78f09be35ba121ceb90b1506ce89e8282835f535c14b404d82320f4c31285db011200d412a9329283e32241e387e70fde1fac06c877d1002090c3d787ab0552569c38081b7036606bc39788d70f7207fc0268100875700fc16c438ba242574c8e8437187560e9c1d48d68866f376413b4315a9163fca177c2ef0dc22cea177c3150c2e184430e867f08fe0bbc1c78e73055e312a18ac78f14864e9a186cb6316b62d9c770998916b90af61be88bc84eb176c33b42738882114c22891b3217a09cc848922b0066113c91a81b72b8e1ebc3f788b9226109ce22791b30bae114c85e9071235a469c01981b70e4a10da0eed6df2dfa077212fc25f04f6012c141425f84f6012c12f880b1e7d097e13d804b02d20f2410299b704be1ff479f99210b160054c97425fb36e0dfc13d87f7234a1e4481081d883c300dc018803d1f4d0766a978480839b170c1058213136238ec15e837082a70e74c1199bb0192282a0a1c4d7239903d6700829881a30a6470082a08197187402580d1011a17ec23f807903c2312c37681d90c2e187402580d1011a11fc03c80cb0cf60c0c60540cb8c3a11fc0f08c4b0dda054c30b878f0286012c068808d0bf601e43b18a3d01ea53bc6068e0919ea29ec1d8831b26ca073406540f588fe01e430e804b01a202342fd86170f1e1d8c51e81e118961bb40a1808f01ea1be436e83010e72016c02440f58c3a11fc0f08c4b0dda01e43f0878f0ec6050c02580d1011a17ecccf865d0ffa18dcb4980f483c3054c0a1861d0096034404685fb011e078434e827304da097c15685bf0851097e3c786e10c2e17ec30e87fd0cba29ec12f42738dc218741398c0c82a7185c30e804b01a2023423f8079011e080c0a981e1333e40e4139c6e10c2e) (q (ReplayFast.packedGroup 6 0x6ac0208c42835704ec18884e1028e05341b68391070a540c02b874d00964b7c03c86ed0c2a08ec00986a90d7e1c3c0d5436d89c204ec18880790096540c02b874d0c3a178c18786ed0c2a1cd43f486bf163d04eea81805700961d3496f813b0c5e01e41898a51060e0b1ca7889dc82774984700813b00f2012c3a685e318a61d0a09dd50300ae016400a814d00f2010429c8a3f06da04ec189468badde0c3c376873a8a2b1454740990c8cf7497cae991588a97152cc524679a64e1ba437286988cef1e1c7d6889b1062210a33ac06f140a07dc62a46518efe5ce2327c31b000e3f32319d48f06fa52043a745a5873a61622c7c19d05fe4ae2251c6730456403c012882f081a238a14ec0d9335e643c303829d111d0ed606c822f0f0a63dc10a88270c0e0a7698d86d50539004633987b30f724c6c45d82e3299e1a5a003c011000d06468e291e1097e47aa008c045059e0c4416c40078082001c02282cf05a60034008863331225842008c041000e0a5c02282cf05a6064415782a104f6004430d8a51152a00442fd8041008e0114006800b1d6a3e5c1da858b0d7228f42c4832f0b1d0ed68dc87fb0d6e48ec2c48c2b25350646020800705420a5c2fd8045059e0b641698047001a002c13c99f325c6162c8dc4007808a0b3c16c8311029e01040038f3f0506002cc9092e30016010402385392371001e02282cf05a60a8c16c83750082011c0148011001a002c0978eb51f2e4134c2f83850622001c7f891a3310a60a48d99217082a12fcacb91ab0a1246a2003c0072dfa667c2d24007876a001c251819115e22d94037854889472db457b806f1f963fbc38b9004800f2cfc5f58ad900de0d0c7d58fcb1fde401400389768323128c2b98aed19262d7c1a1878100de26947e58fef200a0644af844959d1a1e4a167c64f00820b3c13d89690cbe557a167c00b0022003432785e30082011c02280290ca20a5c2fd86550026287435384950ed25e3c33a82cf06221afcacc8f0924e61154222824d2b2a3dd492887ef09a215cc3d7916320e919d61658a8711c1125632780410bc6004414b85fb008a002c0068495002666e47cb8eb5008e19d416583130d760c1c2c58f2b08aa30ac48d46758022193c02082970bf6011400580130d4e011c01482cf062219dc37786b50cea3c2493984550972565233ac5fb0bc6565c33a926c8cef46e43fd840111e51946327800b002200347cb8eb50082011c32f8667122611545cc92508c9f01040238011001a002c1508f3f1d6a3e5c33384551732499231cd1111f96105c88e45a5861610e403f8365104615b4a628c2113922faa277c52f0a49128e2b98ec8892b0e7c16c845526050c2e46f830b192510a69a6845e812314dc195400587161c44002911f2ba6473a002c0032ba622e48e28c8520e9000e82b9115222216949a04001812210a4000906b005e3ee2000c42908c202440f08495005e000c83086ad0882113c82f906509760002001c495000a00bc214828708c2024400181e11c8e139c3ce971a892b10a404885b71f4d10a60158091006a3f7c143846100063f6c2e881e108a2113c7ee8fd90e4a110495a8fd2800707843038baf0882001422784af09ce10a401a8fdf1fa63f640018fd488533ee47d88fb71f66000e35680018006000429e8495257610aa0f0c1e12bfe3f3c015905a81230244143847b0945024631c847b050e4b7ca81821b1c02012c03c80910c2a186ca7884ef085228f42c5846f0d0a50b437185f089df584416985c30d0202d2214c2872a06086cad984ef00f2012c250927f029a10a231cc63908f65e3c14384a92a0518e62208a308ad310cc23b409188f601e4143802900f64b7c025805900a615a410d844508ee1d243b4970f0d0a5b9431c84e101220c4418395fb0e8518e603d821b00b24b7c03c8c430a723864a1699a5147d15a6bc78445095113be2779099006a4502277c03d130110b63c480fb09f90a1e3f991ed089e00a494887f323da10b433b86390ad20a1cac583eb950a5aca143c44107d616e4ac586b30b622054b72828708f60434083804b2a9601d42018aad2c1a14e471c8cf51b8209e400e81b109dd15a631c87f323da4a442168677005214dc26f85690d66205433c8555009609ec33d8287021a041caa58075048e2ab434582d30d46194432746a3820e04341438129319227ec1998ab08d173afc18b831b1b6a0c1c1d2467badca19ec0259581090119ee23d84a92d6519e63f9844123d915a63f991ed085a19dc26f85370c724a44014808707ae0444cec8c0932ce01e496f856929e21104029808700f2179408884a9012201343409144885b148421686f68c731fcc22891ec885b19e43f991ed25220004088846108a2110422786390cf642cc85b8623085a20fc45492d521a119ee3f991ed00525684257803320be41942e3906a8cf31fcc8f69291000200e401a81fb0222118403e827b08a2110482a904f0bb6188c2168e2510a919de828803922d5194601c803320ad193e86890af006a41548298725208a1c5c824444b80f2112c2404639a0d200cc85c46358fee4754a7746258dc20e14c1d82ff09b25fa4a218c0d26890c8e37b8521190e11fcb9284392f825d4c447885718e60fbc31286df0a6e67e423f9725018e012c07b8b9908725f04ba9888f10ae) (ReplayFast.packedGroup 6 0x32b41bc8c9f0eb2149c17f8c7f08d20a8c1e18af501b218cc33b8b6b0e7232e4662828b111e4c6c0fc84d88eb31ce4b8f8b6b191e1d4c33b8cad0f020f0ca648af48ea719e45fa8633269d19e633b867906fa66e465646798e7232e45b583c315ea5dd466246338cee2dac39c8cb901220e441ce8385195a2fd464f81930c6519de3a98cad1992023c5fa8b6b0e7232e41e18cc52e3e4e3c33b8c9f18de19e4b924753af2a332239cc739195a66e4048473981221ce45fa872d8b0a1cb239cc73919920af4662472d819e16921e1c72d195a02441c8872d078632b23a8c917112222c43e9888f10f215c41be878104563ce437f87792a9a50943a1c1350e6b4cec87b472d8e5a2fd466287430e6a33241be8a9a8e6b1cd465c8739974a31ba396c08f199208d439a8cb9018a1614396837506f24d4c64f472d8e5a148439c47438a421cb239cd87519891b566d086d48e6b1cb42578cb90a42331429c8735076e2ed42af873917ea4e3c09b8c9f2ed6323cb9297768e6b1cd45fa87398a3631ba39accc5076e2ed49c78c6f193e04f4bb58cc92e4a1192396cbb5198a1cb4398c53523551cb61db8bb52e4a1b84ab88cc905820edc29a91ab2e4a189464f871986f261d238bc0d90446523c1be83b5905e0ed43dc94ea8e270e1454347058b6a16f43c4839f1bee1b0622a86c08d7f1b6c35f426d801600541368a1a8437086ca8146fb9a06523c69446f38de61b6c93346c5b3525754abd90e889a714242699598862b012c18a4687ae5e3fd21c6c70f0e260e3232dc791326915f603d84a9090114c655497ef095112365fe926c875f19ccc5242a5a1921154b00423d8ee62ffc01184990479072e1c382ff2f7a4a541524091812234acbca81ca81230ebc16e81cb012234745c08d270a561dfc48b8571111e224440e87d3116212340c9837b0e0255ac4748937296a1d3c99d86af0d923e64975448d8f225dfc67b43afb22e072e0488d1d1702349c2958d05075e072c3f28375011e0d1c1a18d2b18de33ac1bc83c519ed0ebe69380911a3a2e0429582dd075e15bc2b88d171a56241434381ca875f34140488d1d170214ac9bc83af0af902465c08d270a6a0244c8b8d050f0e14c4637848d161201bca64857b19d65c0c66d448d8122349cc8b8d050a6a1f940e58bad2ed61232298ca571a4d024616e80911a5614c4682865b19d60d0c69385710af9196e0488d2b05ba14c4682948f105e21240b5865b0a6e33c4362465b812234ac16e85311a0a523c413881d105e1f6468b976b0cb51b1696986c51a4514c669385311a2e1b7c3c896968a630b740488d2b0ae208841458531026e224c44887c90fa629ac67b82dd026e08840b0837f19d605640c283c300de2c22048c2dd01225e5468246e983ee4f12048c7891a4e1ba40488d168dd314c4433938f068633dcbb58cea8cb70b7469585731a0a089467b83a514d6492cab5457dacb614d45c0448d876e1a1c67b808f06f234aa1d7c687266a0dd468283af04162e041a19a0519d50ebe3868d0513d65004bd78ceb068231bc3a08b1f08590e0ea4795a52849056e0ad8c6d0abe0e0c63194c50afa5b321c1c15b0afa056c1c1857918cd0e0e636838316b20b74638948511221f4c113855f026e29ac630816118be0564a45892c8707056c16e8c6d044e157c23f8b5918de2aec44887d32a5631c42bc8c67026e29ac630820986fe0f0a0adc2dd18d6056c1048ae716b20e0c2c18c66870731b423f8c6f0f0604dc2988fad1126223c448889b10e621e43e98831075e602c6348375266611fc6378c63024a674c5b8976b18c108262af8c6d05ba08241c18c6f27722254954848c898b24b40fb8a92891b319c07b8b59291635f41ffc1f712590ebe1d7875307fd0e0e0ad8c6d0abe196c1c18c63298a318c16e837506ee2f3c630438385ba056c1048c67091a196c635819518da089c2af838316b214c42ce888f112221e43e983af2d0e31a41ba86df131264421c1c70507063182246c13716b108262c1815b98d60b7463885890dd213146348c6d1322157c5ac82270efe1684447887930ce123444a92a9112222c444987c9032a1bfccde852928b2056c1048d7d00de029406b81850bc206d4a8246e9898a31a463682270abe2b9c5ac852b24ee226c418948f2a96318a262cc6d0efe089c2af85a1112a4aa437484c508f61bec57344c5844e1dfc2d0889b111e21e4c338483032a131237dd48b020113165ac84c50cfa317a374c2270efe168444d8831291e318c3748c6501b6552c57346e988f614dc62546e5834227ea371d047210a135c83a4143a40a050c86646d58e623e5a366c357287e1c046fd46c380f22a7424046bb88da117a35cc53b26411adec4983188d53333466e8379199d1a8e013826514c5163e8e690c123a2459c2e99198807b00c401e8fca8a4f0e142c743ff8a4e0ffa104c52d04111a6600591fa8a2b33d4a7d4293868e0a4a006c00d0f95049e09385148bd7137c3ce4189801606222d7c03d0bd5126e34e98d28087010c604435f8f0a0d7a0d5c2130355008e011849a8497178c3a141d5a2ba16ba0a5c80d0295069629181d4803f007c0d241a78496069a348cbef1731198e1188fe086730bfc19c465389ae259a24fc7890d210db63318652847b195c11e41ab8406384a09dc13b093e))) (q (ReplayFast.packedGroup 6 0x4d940c88e2d1bd2022c2888a371e0d029e25781c9006e021c08681070212012c03b8075013a044c870824904f603dcc4b8e2d1bd23e5c0d68085014e1ebc3f782513032049c25a41c9810e04340838109009601dc03a809d0a0241d4257804b00ee0424083810d0dc6421471681c9099612fc83e86e520f51406025827b0212415c3819074813b11ec089824908be197c04e85010e1e153c97c8c070bd2300a32fc47b08be02742808027025628ea309d1cf222228dc83a45e7a4ea48a4547927a8af70c6c18b837f2b710dbe3c4836e85875ffcc3a82c289ff1e041df882d116e085442986711715133663c97fe897b44943819208807700ec858445d91de0a0a203c0c709010f161cf85e3328507c637a81db8dc2202a0ded3650009032e065816c832f1a7c34e847f00f21e2c30e87c3080e0dcc17783d70e7e202c227808c80a3014404781bc80a306f40288d9d028a0be46dc8b3300f237b443a882f10ba2f240ed81f1032e379423183c52ede508421293ff1b9d0f1638786b3071e2944290891f196d076e0de81db019e34520edc0511b3a37b417c90e31b722ccc43a8827103a55a417b882b0f9206f40a283c5025e076c27f8bc9253a667c73c845d210d076e6ce870110ea209c40e8357054620a445887850abe076cabf94911a290f166dc8b3310ea209c40e956905ee184c68a41bd837a31140288d9d05f236e40a299d3104e20741e28ded338e55aa0dec2f91b722ccc0288de31b3a31140a299d3104e20741e28ded296a0a8c1d284bd105e1f6411784cd032604bcccc81bc899b674c62d8826897b2ccc11781450c7a12049ed83af1221117611783a71afe39e40ac844d01f2060a1e2c2f91b7205140288d9d188a674c413881d105e1f646f18d1503260e7c333813d1586157c37e938924960d52028c14505f236e43c28b33078a117448880d91a2a33446bf80511791117668a94d509010f160a282f91b721e14599822f196e25bc49f89111b9e53c412b829317910be617c99b91a290be60a283c5076e2eccc8b82f9337218b463385e71ff6643c44988950f92211495488b7020203f40fb80d501ae061416e89d913b6029409887950c1a615c41a934108450be61e28145322e1e44c20845b08ba12f448899b711860dd41ca837f05f112f63c898410f060edc5d983ad01b23fec68889db13b2643ca85819319e60dfc0ae445d828a0edc5d983c508ba244429a80d9321e22549548d7c88bb1b7cc8b8791308266dcb81845d09010be667982f91a31117634493db09fa381cc979719062d116e3c8984105b90f16cdc8b0286df5e3c37a838f085a4df217cc70103265214cfd8d871046223c44889d913b6339431f8641054e20743e988b112da4abcab4866f05f2227a0a2c1451b7666e468b4145828a032432f8bca86b31c341c498a7158505160488145337236ea0a2c359076e0f14623845d166a2a7c5e584cd097a1b8422d8cd1028a367c30a837703261c1c6f78789073e1c143148a4686b32a7c1ac8789073e1ce21acc3c517960dbc6f08c4708ba2cd46f783592e690dbe36f857b1bde1e24cfc839f06de1854360457b8e3637ac6f783c508ca311a1e2cbcb011e37bcc8b8dbb0f02117459a806f0cbe03246f5897d0a6a15ec44989110f9235d46c08d172e060f1429c91aa8a1b08c44be86e90de1117604881c392ea02440e184b71bdd070e3a581c2877b1bfc3c0822b032a0df42b5838312f611743a181c083871d442868de70122031c6dd86ff0f022f2c11580f70736146c1ba8c4711b606542b5882f10520ef4b9887d9109222c409a81c30e6a50923a8c50d1bce02446dd8bcb01ee0f1462387511bd514360488bcb1b7608ac3aa8c470e961d646f78753099a2adc6cf850d1bd51d4e3aa87530eb312dc04847558122067c2bf99aa8ea760043a5cdeb0a6a2f2a32fc3470cbd1ce63a08629314d12f606c80db122247bc6e84145b37236ec0a2865f1795051659a891101b20edc1178a9f078a311c0a28def06fa523c26688270dc233446cf8701032612f20a2d17d073e0512383c22f0e0221d4375c4bd104d1a5eb87820088b72a7c1a380c92eaa536cb9f82af14a10f161cb8dbb153e023c6f7839d099a2f2c1a380c9078a1b846cf815306f2116c80b43c5876e0f142664679845a14d4bff46778e961d5434b465f925637aa2f3d68d16f111761c198670a7a51ba22dc45d0bce116cac781e48b2b514468545618b2a14d44364157818a01d403b8561020e055c26086eb189d17f602c85fc878711441e14633809652a2316c9971c2a3ba2314c7090e0e294435945278c1a23da263c4c700e601c456844c795e201bc5b2446990161e3c50484c70ec50f0e025916f12261fea0f3d79507860b0429381e708f601e432a86650cbe557c234454d8d0a3d62293c54d31da11e41e182c10cbe0b044ba848083cf0f0c22882c10cbe1204aaf804b03ce5fc451143c38786186c37b43c387920814aa580790f22149c1e1862d0c52193444c99f50f4d153632a86652a9601e41e141d783ae3b9a293c79126220814a97974f2fa60f0c314864d0c5e1e6c7ac926d052d11a63c8854c87871e4410b428bb2ce06ba0fcc44708ed03260488739197219dc66281f90cf22fd45b599172a3e32b205bd823019202dc7c641f98cf22fd431986770ea6) (q (ReplayFast.packedGroup 6 0x5fc2998ffb1b9e02c425181c282ff04f40ab817f02f211ec229807508fe5bf48d5804f047e139ccf4423f8a5a374c6ad84a31be905e60ab824908a204f48d585331b720e8c17e844f08a601d4b6f96fd08fa524ccf48c3909ce62d40bc90bc82ff055c09e91ab08a611ec03a96fd047e05fc17e990b32665e3ccf2423f85b6092423f80910a6614b415782ad016237d41f383e5047b642cc99823c82ff01d422980e7021e087cb7e96df2dd60b6c0ab813d2356113c22084510a6614b405883e7034a180c0bf881d104e665cc0f41a5a3563f1c8d69493074649fa0bfc2ad05560a8c124823f02fe2d3c0d28bf282ff0ddc0c9943f06ae05fc37e855a847f32746d181a5af1e0594351417f9b4a064c1d186cc82af0a8c09e91ab089e114c220847b00ea11fc5dc8b7f177e2f740ab98b105563f94b6f821f17562d4c1bb8193303e209c40e8357287e1bf42ad8bd682af11fc5ee8bb917220b84408931b10ba22cca28840d12fd04f609e8075054201d423d8453027a05fc0ab82452b42021c0d28615089e5f4c22096df0bca267422884a1039203dc11f424580160a84043861504f1055e09e80752fa6114cb7e96df089e110423d82db02ae002c00783e707d2011c05882a100c2185495e8519133a129c1a7415780ea04f423d815700ea039cb7597d308a65b7c227844108a211ec07b80610bca568430a99e509420694792823f931e08fc4c2413d88fe04f407386f7227a270a09ec07502d225d403a817f08a65bf41228169089e11ec23f8439027a146c37b807f2f82181c74a990b04b65ea44cd85f305fa1f5c27f425baf8210e423d847f1dc20642122c47f227a1bda0c8c4cd019105fe23d807508fe180437097b70dee05fc89e843702d105fe23d83b30dee181c0308aa32a9605fc22784530882114413d8a0082ff114c23f82fd032205fc29a852d1bea356c10a8e551f8d064617e845308f611fc0c88b91177e2f745e8897f262e278a0c8c47f0a5208cc5bd8bd3171e0e6c1ba821482af0a7cc9982448257055c09586f682af04ac0ab844f08a61104228847b00ea09bc0c883e50d6614e432d96df0542156c12d80f706ca10e403f856d215a4a2c93e8c4922b509be095844f08a2127a12dc6010a29077e1d789e93149066e23f80c9144a61d45b48cb3045663c20c8caeb025606440ab844f08a6114403a96df1d0a0a8469891ff16d243ec5b6412b889e114c220845100ea01842f2819b2dbe5f4c30a899d094204acad986ed009a1bbc2df412b88a2113c0cd80752fa6128423d812b00ea114cb7e990b089e066cbe984412dbe179430a899d039211440ef8b9f047f2d3c2b08b510ae215ac2968df083bf1104229819108a203dc93c90ab22ae13ec2ef928883935b7c23e8baf1d090696c9985868337181c0c8815708fe0324aa5913d0d26066c45d9523112e10e43c1897d16c2258c297836508fe3a5422980750b0d066e0c8847f01921a4c45d8897116a211423d83dd1dc228944b18cb3197a0fbc20d419188a201d423f827b0d8e055c228807524060a3c801415788a246c2095d933010d047e2428dae818708d4c0480c3041a077a08ad4f12c21043613799e4821301bc28641078bb60952004c08900120a9a057c00712b9026e7b48aee810f021c14b407781b22a4a03ac0750a4208fa03ac1070136021c02596e50ffa1acc9b0807500ee042408680f7022a146c1cd838505a60a6422880af088a115433286551c7227b413c85bd1c760d8c18b94f71c5a3ad40428f111f223c1a08ac08700961accb7293612a96026c23f847b022a1144216844508aa63b409581572db633e41d2988a822b11ec043804b0d664d8437b954b013601d403b8109020e03dc2f781151f1a1804042800d0a2a14e42578191189a2c7467c91bf20e6047ca6991b48323258400f8f3308860534260411588fe0244aa581910bda1e0c51c847b020e026c04396e50ffa1bdc084806701ee2b2c0e4819b30ea33ec4e88b75199e19c4070897d045a26340ac9463111e14dc37881a12636113467e9085230e4f6408a813904b626f20cdc08700961acc9b0954b01360424083810d06ea06946268369135e33e4221819a8393021c02586b32a96026c670987506ea0de46268cde83431e0c38e87250e4e166cc3a888f112e33ec6708ccf2636006419293d88323026c043804b04f6042407b91af20e245e4c43910c8257026c0258109020e0434507875d189d049e23f8090814f58e45de409b813609240258107021a021c053812b135e203c37b84df0341029e043874d0136113c23d8113009601d403b827b0212041c08680f7047e148405392b10a7216c433e827905b602c4252812f031e38b2053c5cf0882113c25783e5267e09cc53b8efd148a5b0c3f787c10f5e029c4c1893b0bce47aa053d07f210a254c840409da19645b490085d32339026e089804b00ea01dc13d8109020e043404380f7013a110c0e4809b238a022c309409b810e012c13d809b014e1c0c88e40a78136029c025827b0e06104c88c40a7821a041c025807708f6029c55a8d24814f021c025809b04f61c0c783409b8392021c08681070212012c03b8075013a044c25780a70136049c90384bf23e1026e124804b020e043409586e5013626ba093c04b095e14e4221807704f6041c086808701ee) (ReplayFast.packedGroup 6 0x11ec729808700ea523c1be882f112e52142f68d0b2bc6293a062c47f03420242061c6710ce611ec6a2401b818a01d4b6880e501c65b7c11a851b0282006c0a884e51f2e29f41ba80e901ce11fc048991708fa3fec324804f021a181c95e80c3125208b42f64151afa6264a00dc0c500ea5b4407280e301ce5b7c28d9917046a07f44f98ffb235611fc04885211e8e4b043398151010e01d400d83ed02fe08b43f29753111e215c23d8e3482ff11fc04885211e8e340c807882f10ba11ec2ca41518c0e19e447c8d02828303140a0827b00ea146c0b4852110b205447f8414180ea0772092c07f06f20c2a086c141021a049403a817f11a210da0bfc10d243e552c03a81250542021c08682850282201c0c8801a828301d409282a1021a0a14403954b028205fc0c6819188f60c8a0c6c8d10dc2252c946818925ed05fe04380753051050608699e501de1d84c9a410d80ea0494150808702825c44a6b94ef0bfe1fdc288835b2f2217a4086414180ea050204fc927013d055e7c680af00910496092807508f664cc0a0c2a1010e18ca092d54b0a4201d4142829b010e01d423d8125295218045b8413d8a4201d43c4952b02ae050409e829b33f21acc152837502fe5bd4b06417f8c7a11ec0cd417998fa32ac8b48214827b023c09e839f0c9e2e9409ec1990b1601d423f853f0c5254ac04797c10282439c386870b0dda181c0ab87890a4205fc09e81790c7a11ec0cd819122d105fe0cc858b00ea11fc29f86292a56055c290837521fd0506a9587890332091c0c6858b0dda17ec314870b0e1a2fec1e2808f02fe04f4be08140831b021c03a818d0a6e535ca54418dac1a67e20abc27b00ea055c141817f8f120664043847f273a05fc2c586ed07c223bcaaf870b0e1a0f140bc8737031a202c6068301062225ca0c6c0871b0a50320bfc7890d360d6c2c1849e82f332d43a341578f1206640ab82a509fa1c34385827b33f254ac047864f027b5f04303852108fe05e4058814522e604f20bcc53908fe084427e808706c611ec0bc83cb0d6d05e633e8efa82af09eca95819907425f0428e814186ea1484043847f0c0e162c108870b0e6e0d8c0588145027b19cc10a8140810f04f40438aeb0b7216d4228845308824cfc02380752dbe5bf40ab989d26e608d436a415780ea114cb7e813d08a21104043933f0a72583457585b108f649a46c184032da217c2095c3431a71030e1ea987526125ffa043c0c302560dd4043844f08a601d4b6f8e8505ba04f4227845100ea055c0c697d3094201320abc13d0a42113c229844108a203dc87f89852a564ba2061c07508fe030a0a8c0731e8d04ae227845302a1021e229839b02ae01d423f8087018709ec0d9812b089e114c220807501ee0a344728a8309aa1eb42e39078810f01d422780c308a65b7c151813d0882114407b8179073e021c1c2817f0aae137c5cc898482ff330464d8cc310462fc2043c45300ea5b7c124844f088206340bf85e5010e17ec4ce4179873e113c229844108a203dc0bc8984831b01d415041798a7601d422780c302f205fe03a813d05420c5c03086ed0dde1b720bcc53b313622042b28bf682af114c9794141affe36e209ed54b027a46ac228847b00ea05041d988d105fa05fc1d185610386055c09e91ab08f605041d982fd08fe14b46e98df5094605e41228d5a82af04f48d5847b02820ecc17e84510c0205fc1d185610f020f941f388d10256113c229844100ea11fc07b81a5177e2f745e8863f07de055c84592232316402c715833d048a00ac0c6872b0e3e0bdc12b8b91077615d441341c388ca11f45a7417f827a46ac23d814107660bf4292852f0a6a07248ba4141827a46ac229845102fe4dac09e91ab0386050411e8fc6838704f48d5823d05f905060a081a508fe2f743c2847b177e19c45d083a702fe04f40958451074608f45ef8bd107de1b641228b9128a2217c42d883103c61c84b114141834a04f48d5847f0a5a050411e8df4828304f48d5852d047e08ac0d2817f0256113c229844108a201d40e1882f104e2174251825b0ce205041d1823d0ac1096e69a8245af1e503211fc1a508f608f46e941418c821e141d391ab094608fc0a086d30dae0914392918f0c4e40342078466848b423c914918d07a24c8a11fc71f0dfe48a48b2918c8387607c1ba82d4834b04f48d58535034a04f48d5823f047a04f48d581a5047e113c22984511f8e16940e1423f9ff60726297894d039108f60bf813d08a61104228847b08fe0f9c48e823d05a607f211ecf630dee0e3cbc78e950c7629420d2c13d2356114417e8731128606920bfc13d235605e40bf8535027a46ac17e8179049211440d2c52f17660e8c5de83e708fe2eec22980752dbe5bf423e917f33d22d245db8483339905fe0bc8249027a46ac03a817f034a08f423e8787046604f48d5812b08a61104228807501ee08fc5a183a308ca2e5211fc3c120e2469c7f8882f0056103c42e9451322508f67fd81c9889e114c220845100ea5b7c16c8375106608f411f81c903f508fe2978b4c847b11942b785652d42256c5e341a5827a46ac16d81a50a5e02c20d2c0e700ea5bac22996fd2dbe092409e844f08a211ec1f383e5034a0abc156823d038746ac5a783a308ca15820bfc179027a1cc20bcc13d235611ec23f815702f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a469d837b1192361c38081930b9229ac9a1864101421d3c5a093b281d31b841c2862505fe1364606810c81bb006caa597c100be008406e80e901ee183c29380b081ef038c2b8856f1b7903a6010805f0f06006caa597c10b42225445b80dd258e038c3c1878d171202c403994ac81bb006caa597c100be008406e80e901ee2ef42938b9481ef25e429a991d1a9d03a600d954b2f8215c423d8e7101c600943f2860703f5038e5a4897918250376010805f0f06006caa597c10b42226c4188895116e620c06e878d17110376010805f0f06006caa597c10b42226c418988311261f244bc82590a6a352429b91aa81670d1c8de8b5480bf017c0858203004211fcaa5894700365f0413d80190166148408685a311261f2406e928d0be600b4b588d8d1aee119461340dd87c223bca1785e3168d02ce04380750ff601d400d80212a96017c101827b29de4a342f997a90a6a00b202fc27b010e01d402f810d050a53bc511405f84f6006403a805f1bba031cb6f405f80ea0a0a016c47f16aa2f842328bba804300644ba847b004200b46e5877d1772006c61c805f195601d46d78671016618f430680730d1e22d44598845263620749ae8dbf01ba10e44d390112dde0d6a06ed76b25c641b46cb40b3805a36bc02f8cab0166352c07080dd177201d430140dd804200b46e5877d00be32ac03a84e90506181c12b930d0d620b8a059c02d14de017c00c808700ea037421c86e104da058c19d830113a602cc0ab40dd805a2ee402f8cab01ba01d4039901281bb00840168daf0ce22ee46e5801b1872017c65597c1003201d407b80c71cc65bf43068c2d1b2e037412b99e500c20a1206ec19300e636bc07487d9104a2174071874f07da64cc235841f1f520374a6940e9904250e4a5a40e38fb21f343a782591b720fd46df402d80be00840718cc717be03a40168bdf29e203ae12b829281d3017c0718cc700422f7c00d97c1068e149c6b240e380be008400d97c1010e01d40718bf306fa03a4b9a882f10ba03ac63e82150c0e11ec0868cb31fc6288a075c05f0036038c5f980e906fa00640758385234103ae00c80e900be038c00d8bf300425f0476a8c9d2a320a8ca06866b2276031c9eb40e980be10e400d80e317e60df4010808700ea11ec3008cb3149e181c0868a2281c711ec010801b01c600b6010835f105a22dc1a3801b2f8203a443d82930a4e19ac12b802c81d327dc01040e396a6523c23d882d01d62efa02fc02100be03a46b286731b962f7c00d97c1003201d4150809f0c0e038c6c540e980be372c5ef80751ca6362c1508297068609940b680c481c70d0c012405f803201d4be9829701c6080c109805f25de148c094831681c70064063801907360e141ba8075052e03140318265002a095c150806100421df400d97c101d20b4c31e8445144e038c08f40e980c2021c03a82c70c6e03962c587fa818b006404f80750542018414b97d30c2a186c00d808704f2039c4e3835b281a1b6c062800f06120c4c18b82c9028e048c9098a3d071e16242149268818b021c03a85c513a6001c024409f80ea0a5cbe982a10c36021c23f86e104d2027a010c019010e01d423f8abd1bfe372401082a1052e0314c3c86e104d2186c04fc163333e284c18089d32dbe055c15a843b013d031603a847f1b92006c62b837d052e095c150806117ba2af40439735105620bc41388170fb220740b680c51b120cc46fa80e51b4e0e141218dd681cb064ca5a874f0546051493683f4818b3344062999e804311fc6e4801b2f8211fc00d8c571bfe2f7406483472e6a20a44588827103a20bc42487d910561f2400c808701ee0ef46fc807304b237d40108d89156e4b8c062d06d1b4d006623f80190121008611081591aea060c2908533025e051427a8483092e619c6fc40198032008400d954b1f3611ec685867118da1834681887705d502a623d8db28033008400c8c710152552c68340a994ae2e0a00cc01900360b74a42889b1062523c104847b01c9006600d82dd290a226c418948f11221f4c447881d0ae2089c23f80910f0602a41bd8a6b2ad604bc17b8319074a08e400c40a9aa9633ba010d54b00410066a42889111621f4c447881d112e15c4113807501ee0ea446488231b0e1c040c98a6b2ad6028404493430066045c08780a901a61ea4226880110260a9cb40832900310086093847b0036031401040e3810e01d43c281df077e6294416866b116e0d6c7918692818b031400d97c1024e03a423d80e302820b72071cb8301c6343a0a0c57106fa152a074cb752f8211ec67d80e38a6a51ea062c12701d2038c00d97c1010e01d40628cdd1a0e262c339895f30ea5ffc5658cf90c0e1b8419c94a8818b006c16e847f01d2251c07197c1010e01d4a428571111e226c98d88571062523c5ba8ccf0a6a19cc23d97ff19f638d4303892527b20fb42048a2319fe095cb9085372a46031467e813709b503a6093847b0036008607197c1010e01d407486011f360b7466c86fb1a160f54417860710ba00844f183a52ed6346a074c12708f6006c7cd80e32f8217b416e8cd90df6340c5bf8ce91a160f5441784a310ba0ee4208945081c7394c0718acb1316257a071c47b01c6039600d82dd08fe024404380751a0633ec2b88671217e181c086916e81c7006c16e847f0122) (q (ReplayFast.packedGroup 6 0x64bd1426f80f25e12136c0791415096e03c868484b3006496f424980f2165a123c019090108ee00c823a848b0064568423f80322c3211ec019121508e600c890680f7006403d402780f2009a11ac01915cd089e00c8ae8844b0064577422180322c2a10cc019160d085600c8acc8413006457f420780322bf20ffc0790b9907f600c8b1283f7006456e41ed80322be20f1c0191631077e00c8b0e83bb006458a41db80322c820e4c01915ad070e00c8b22834b006459541a180322bca0cdc01915a9066600c8af683230064570418d80322b220c3c019162d05fe00c8ace82db0064592416580322ca20b1c0191679055e00c8b2c82a30064569414180322c9a03cc01900f104f62188cc08257468c88882891fe904a68908289200901861d48060817f442c82b90af2222233489040a9815202fa093c5bb080a15a2091c01900f22874cfa8568813b02748fe411f8032540a08bc08b2b8e06b43118835106e20fc455842f188256f2089c1db1819043e1a393a2821b1114138410ba98e209a07bc7090e2a0e9207ac5d910aa22bc01640eba7c25d4a02fcc3915c6315c117805e81a3006406840e98096006407a40e780326532072c52509de232a040c47f0102038e30e80e18166086206ec0b32abd031e0cf8cf122fe080ca2e40c5844a0ddc1df40c3845e03641da83be817f2abc78897db238a0f6446c911081671934350869f08fe01e432c8aaa81532abc52c8f06813f06dc26a88ed0e8900d6435824d335200d484d408789fa143c2fe407f96362cb41a18ad680eb005c0b2840480cb1794beb858a80c3064c0ff402d8032190a010c02120563f0426790228043633c7e2401b81ca52a200cc02d003600641cf8020805b147c00c801b004301d409e81688037006425b806502260a8c124801b2a965f0400c819908fe04f401680212ae2186c75d807f0e821b3c50e8375010e018404885ed0c92339cc3a9753111e2074449887319de338467f943f0a0e512c0c38d0107da33ec241843c80c3018400c4087803204f403091aa80cb0064030806480ff1e241ac406580320664a06801b2a965f0423f813d005a0084ab891ab0c0e0a941ba8091058617b2030c521151655c202fd8710d2500b646883608043006409e86f680330064063839b00ca006c00c83912f820e14016802100be32bc649830517d5017e032801b00320e44be0802100ea0a8404f82970c0e17ec0308257010e09e400a80b300be304c1828d4e80bf02cc00c8391070a0dc400d97c10042017c3c1807f177a30f46bc819312fa0564447844d01c202a203fc05f0ce602cc00d801907225f040108783060a2d244be891908f6031c447863d00fe30c2059c01b00320e441c2805f004230a46cd8ba71a765214061888f123218f423d80c71b1e01feb0882d30c6e2a22032c3750042019445e801b06ea0084016807f167e14d4c3a407f86ea017c0108019003601d4150809f052e181c043862b181e49bc5a1406586ea017c0168021003601d40328bf705420a5c30380870c56307a032c37500be008400c807500ca01fc150809f052e181c3158087016304ac5ca408780ea0064150806104ca503497a80c480ff0dd40328019070a0e44010805f0f0600b400d807f1942064c7938b6d0a4205ec7a2852b25a61a4449c4065805a008400d80872e2620cc290856500ca3d145cc971519850196290807505420a5c2b0816d24a9017e01680210032006c23f80c912ea5f0402f806506ea0e1404f80b301622f849378d8c816711fc5aa84c92df102c623f84650ae20b34c4740658a3e006202fc02108fe00644ba801b2f82373461d8207059a366400c83850a3d00b60108019003601d423f805f2a9601940168dcd177630eca428893111e205c40e80b1016636641c282ab11ba5ba417b82ff04ae0cb46bb40b39192208c6c3863d2b6d02c6aa5865708fe17cc370826d02c6667cd0282f72ad63662016c0b300ca008423f805f2a96251c00d97c1003201d401685a11066223c40e80b08167019400c805f2a96006c03a847f185e510c3b486892ffa101cb6f40b1aa96195c23f85f3068e1b841368b5517c2058cccf9a0505ee4402016c0650042006c23f80b300ca017caa5847f0036006430c81ed185e0084b7c802c80cb006402f8021003601d406396df017e02c4a6292c700ca510c3b497fc816302fc00c805f00ea031cb7e847b0042552c00d860d2f82039c16d808700ea03742b8856d0162038c335867105e603ac5a540e3af825ffc43b8b4f19e22d4206ec27b01ba0094bff807f0c02470a06ec66b0ce20bcc0758bc2817f01d400c805f018e5bf423d954b05b6008400d80bf01ba2ef46d9860d0ce219e205fc01908f6008423f805f2a96251c00d97c10b42225445b860d04ba1a4c33586710c7a510c6d98c311b1e006caa597c1003202fc01040dd9d5615c42b68b49186202c4678892307de30d202fc02100360374071834700be2e5415e8b4280bf0374071805f0ce6006caa597c10042006423d80f7068e0d0413d855f16a203a40329417156e10945a2807f12922e6a074c60d0c55038e00d954b2f82017c01080e9021a038c2b8810a821b25e45de410b8ce603de306825c81d3037400d954b2f82017c13d80210032021c03a8c131a9e2e242b88345290a34bc44887d31162) (ReplayFast.packedGroup 6 0x2f6a0bcc1790f121bb4cdb988909fa1c34385801331be3bec18998930dda023c73b83c703124a34a17997b035e10020bcc789267a05e41f091130bc6085a0b9c17325a1071ea5e80c882d7091c2c286ba823b05ac08e40fb816603ea0c7c521031d069e2c1836e80f314dc03c41a3802a14c20bec6e7034505e6059898882e3004c826414f802a1a620a5c0b30d4904ee3fa81fe823b080c0e6410d8e7605f207dc29b03a903c60598b7281db13844a840eb80de05c205fc041023902a62ed93b70bee507a04ec0ef2349021e0a7834c806b0be467e401f9f7a074c8604019954a643a009c087006a004c0598019157e18bc12393db08a20c3c0f398ed08aa30ac04e84f1321a007a04ec33b016618f40a2805112223fec752401f810e02cc1238475002600d422c845508a2006455f862f0cd24acc18784f9003e071c231814b07fa12b200fc0b308aa004c01a8019061e1144c7684f9010e091c23a8459157e18bc0f385e30c3e4acc11d821d013a007c14583fd06150276009803508a202cc33498ed00320c3c22a84f9010e01d42f1861f01ce053c615827b09860c4c94d81a724fd021e01a80130166006455f862f048e4f6c228830f03ce19a4c7685e30c0e18f41dc8455042630ac075990b095a051402889110ce60cec07297468033021c00c8013006a111422a86f70d66114404e84730972155479f929b05423cfc905409d810e004c01a8459088a02cc22a98ed00321bdcb8b85210d661144c5b80a9090e1424142928d10060cfc04e858f0e0602fa054d8b709ee155417c8c0100a261d46db8dbd0ac64992043c013006a116422280b308aa1bdcb7286b308a20064c76804b0276572c04395cd04f64d9429b8d930ef6155402885cb1dfa0ca47aa87030212164c8e8401988a218cc22c80b308aa091c0548299003209a407696e506e103b6106820501da0dda075c0b30772083414f40a988b2004c16e845508a26064bed94a91e2206dc09d8aae803348fc0098035016663b400c403586c200d400980b3076a181c047863d08aa0dbc1d1824b0a4219ac1ba82470d1202a41b280912e8e0f52054c035002611541b78395049500d604780130166198422a80fb33f20dbc34596ef0096162c29099b70e1a02cc1238913247e23bc30380b30c7a0a0c0648f6b0d2603ac0bc4019ab6a0432009c03501e202cc00c824708b20004009804b0cca02a422884552dca0c6c189800702420ebc1b891090972172c70d86ad048900d607880b30032091c22c80010026012c33280a908a2111422a99b90cce14841ba82cb070a0e74793863924ca491c01a8b990fde12bc3d785031c3626648b1809b0ae2025a078c0b30032004c02586650152032422c84553372091c290863d0c0e5bbc4898693247e0dc445d820d040a03c4076889706ee04447b583852ea605e2054c0b308ba3cfa00cc01300320a8409d84510532199413d866708aa111422c8a4d316e4a6c0548605090e1b44163832e803366e405986650caa091c13d80130c0e185415286a708aa11642288001048a12bcc5b84b902762544a74831306ea0e74784925100321efc9394019816618f42b9856d003109169b78e1b2b2a1b247b99110835f08ecc64821c802702cc37b86070bc60f0c30a978f071e0cb4123845508a219540f38013052630ac1e582cf048a0f6492d84f1064612640d7837087b30cec059863d00a2051434988bb112e5d4c99780e52d4220242b194211b6e0fcc5e3424598560e3c059863d009e13e45e58bb300a209145e682bd30fa2d34a108f54859f0b3c90843cb8c2a02cc00986a70caa114422c844508aa091c13d85e3074e000470d80410e221cccaca94e914950f169ea8502878702cc1e14393848e03b41c943ad81a20c6a154c4410e92091a088c313015e0c6a03ec0b3032e4282021c4412b160d3c02180530bca044403e861505ca170c12c8453052a53c42548451089e5e3c1549691228a0132172c1ff04b615a20ecc3ad01b20b92063c7c50f9221e4449859f1b96384461c405f85ce271a01dc1d90b5e00ea00cc01900bd01e603c80c6878300641f5407f803201fa1dec0191db9026e00c809a83af00640eb421b8032086a17cc01905f10eee00c862c80a3006402843b9803201e42a6436f80f20dba1dac0790c51072e03c81ca871b01e41c643b38032163218ac01906290ebe00c86c28277006409d43a7803215f21d1c07908590e8603c8550873700642254393803211c207fc01901fd085e03c8216855301e4154437780f21392121c0790485030600c80c083a300640e841cd80f207321b9c07906e505f603c817c82a701e40a940b580f202d21b8c0191eb10db600c849086cb006471e436180f20e4a1afc07909410d6e00c84c686b3006434a40838032020a1abc0191541092e03c824a869f006453f433d8032210a049c019012503ee03c80fa867700644d5433980324a9a198c0191cd10cb603c836c865300642b3432580323262191c07915390c2e03c8eb4861301e45cb42f38032490a175c0790ab90b8e00c921a85c300643cf41eb803207aa16bc01920110b5600c8ade859b01e421f410380f2040a163c07914650ad603c87e0855f006416b401380f2004a153c01929150a9603c8a50853f01e4520429b80f228f2149c07914390a3e03c8a1684e7))) (q (ReplayFast.packedGroup 6 0x7a432340818bae16dc12a87eb11561f9c41f8fff051a47f48f2907f04ea13ec4ea86232642582c4538223032a07043e88857041d0176018805d1fea00bc04091cb0e4a022caeb91c4811700c402e808123961c947fa802f088e09dc83a408180ba0204018845720ea261c22191c480bb022c22b808b010200c4ae984bf011a261c04f844300ba478204fc4431ff1017620b840b130e474c02e91e6811b41ec7d5840b248e017483b408baba6134425c926501da4942040c4af09da13ac27080812ba600c42eb8ff52396471c01787250d5a1b2c46387f1020d020627084eb09da12bc01885d7009609ec38191cb02ea471a018c05b0056400c88f8031009609ec04084af09da192a040d2070056400c02d8031009609ec88f80812406010c10d91cf0e0613448ff40818056400c02d803101ce47740408409239d0206097818f017d00c6015900323f200c48e78081069e4772040c02b200647e401891cf008610349014031a40e46c40189171099607d488f40318056400c209804b052a480a015c031239e114c841805b0062473c9038067223e00ac8fc95b32406555c20891dd089e11042f591ff23d247c4040919f0622034416c83b0810312ecaf2811b05be1f9a015c015223e00ac02d8031239e481c20c840f240647745d78441089e3a5427391e923fe09ec0be91f1011614f4230842b10aa1fc4af0403180ce016c1ee8415082e54a48fc920301da481c8f884bf223e00c490385dd07c620f43f889552361016e02d90cf003e400c8d88177223e0a24229844f210647fc04f920680b746c400f9003239e4d2c88f82890e05007e00f804300b5007e025827b219e480c88f803904a60f0400f405b803e20f43f890cf223e481c5fc8744803f473c86792d9240d005e14d855908920baa00ac08101c2023400a80e3003e05a200ac0e301c20054040808d00b666dc089880b02d2185c308801708d20c4414d85150a7212bc2d582a70e220e2c3438fca80b7038c0b486ed0c2e1844bca878f00b619fcb5f8be3277e08142d5829b0ffa03c436e96d90b110236cdc8014802f02043c7801708f22cc200bda0d011a038c2bb84790dcd00563c7801502965b9400ac69d002a005c48180fb0119005e00a8611089e110423c801713de240c07d805b01c602cc1418ee1140100564818015003f16ac04640158b56038c30886ed06e60ad430b858b053603dc706865d0226005c00a805b27ba03c400f8589019649a200fc05b0c22185c2c5829b01c61bb41b982b501ee383432e811327ba03c400b8015120602cc25784eb0b0a08ec4738337063a54a4939801f0bae466c45f88c5102620ecb6788d3233103de30886170b160a6c37682b506e600543c7805b01c602cc318863708be460428a85390b0a06ac07b8cf9062906ae02d985c802f016c48186170c221e3c07180b30d6a0a3c00b81cd0dda162c318808d053618dc22f84dd197e46040d5999e839b005c00a89030ff503ee3c780e30399005e3c780e301f6005c0e6c2ef03e103ee3c786b5051e185c308858b09be18dcad0800f01f5005e3c7832b08f21e3c07189030dea1b84177861732ae013c141830c802b016c48186170c2211e4071878f01664af4cb699332fe2005400b86df049213f415a82cd0536073435a850909560a3c80e84af0d0630940e99957050e0b4c153854883a71e3c02d80b308be144c39941cdb266240c0be808c83670894039817e835f035c08041a78442081c1bc820881f703ec25540a98e4a02a20cbc043078102a626a80a8802300446be41898a6665d20aad421033e15fc21881d10aae121c1c640098ae24ee444888b10fa6223c40e889b0efe0ea4942956b0326673c380882301461cbc357815503b20024226410d8f125c7203ec09d0ded01ae04e81a7013a004c0bc839f00fa023c1ba878907320434160832b01ca0274009817907120dd43c483b506be5e3c3b1855f18b261d4035410d969a2f245e38bb30aca500a004c0d7001101f60bc839f0712065c04e807d021a0dd43c4838f2f1e0cac1b781a70ec6157c02880e50311065e047858102f101f604e807c82df0e7c0bc410d8a6a0274037832102de14d404e808f04e646ac0bc83752eea004c29a806f0e3604341af86f70abe181c2ce8893108a108c1ee86530cf505be0bc83750a6a61d4aa7410d802605e41ba835f0abe167444988910f921f4c0b78184813b14840bc809d095e065c0d7960d021906be2908197011e05e41ca97c1073e0e2400983750f12074c048824721fe0e6430681b303aa39ec0d781cc83ab05e437682110e7a0d8a0d9c44103aa0f5c0d941d59cf60d4a0e9c521032e0dcc7564197811e05e41ca97c1073e0e2400983750f121da4b4881e702b6074c33f81971cf60d420e9c09103aa091c9ed81d283cf05e41cf866b0ede023c16e83952f820dd4bee99f90122181cbff93fb1a050756b6583bd2fc106be12383bd0fee469204ec09d0d1a06bc0bc839f0e36004c02582a7200a1914801409d835e023c0bc83952f820e7c1c4852106ea091c97f8537013a024487f81d38c1a073616183d4835f14840bc839f00260d7c1ca83750b064bfa0c4c091067606242ce87831122226c3e98831077e2dd46778137270d06266818b7f0bda440a0bcc1790f121d041da98a682f305e435996e50746) (q (ReplayFast.packedGroup 6 0x582c320863f004f19bc2f087a5091e1f8a011c77d127e01c4306887d10fe211443992a9116e10842118069020203f4c2b885303ee19049a0866f106a1e5c96b850507f1003629080c7013608941578165031e01ac6e5877d127e36bc8fb8d4b0d12340c02582fd010e1b7c00681f104dd00360b2818f044a01ac6e5809b00e20abc3be893f1b5e47dc6a580f3018e148417e8d030096021c36f802317720ff42368027055a02ec760800d30424b8cc5a8d971fe20bdc0bd97b2818f014406385331771031e112809b031e18340b28071055e01ac6e5877d127e36bc8fb8d4b00a20c840b2806b1b9615cc0c7877d055e06b4290824107da1d240e884251b86031ca12887f255208a2120c52102ca108442587bb0f9e08a65dc8137826e0622112c18f1a0630e4c728dcb0efa05945dc82290136004c8fb8d4b044a02dc21c422580964e8a0d9c09b00e206ca10ac0d52c4906261148a1f031104660c9877d0ae2094a04dccab0192026c651822501b62d843c189f4813732ac064821501360fb4064822516c214d43c197391126211420e83dd28b202844fa80d501ae08c4a46810900d632bc4cf89a30026063408c8ca90afe15e45f5813719490466019866302324fd417d4215844a1e0c0358caf16c219444fa888f03e6036443c8c770e92074421288fd195107262c185851d7d066e1da8637053638320c6c6bb011505fe3c896e50481054641f9606821b066c0a8817f021a09dc0c682bd298a091c0e44151b3720852086c10d02a209dc0c685650335043610a819b021a0724cdc828c851f521444887d3111e20742b8956b14d60bdc097839106310a3613b818d057a05fa086c0130e16043213bc21504eb004cc34427380260b4212ac49508ed094e0048131127100269dc88910fa608c4004813514d5028e31f86412772224445887d3111e21e442b980b2d121bfcc339425006604c40519343136a1ab445f883f10c222743ca960709260fdcb4a406980d206ba125c49719e2082c2ab424786ea05e2120ce890fb5072e4ef84f280731c9401c850b0b5a39220ccc72b0e52481a065c0cb0005060e0408f0882d7582c8e24163aad639bc53541538dd650420a7d3db0115038e218808a816f053c05b407f811e05ac0b1853501c6645c04781630026055c03f9875068e1b840cc81530396069a0b5c08f01161184009803102d614d4120991703ae039c08489f528b204bc01980d5030509060b59917002600c4045846100de14d43c1945900320354084812f0066060c009808f30d2341a0c1c0a1035a61d47e4837503ca02b44bb84430f5220fcb05911482d7023c00998691a51038e04780e302c614d43f2991702ad038e047816b01c6645c0eb85f482d7023c0b587830f0a645c6e5416b80de08a40458013011e17d4c8b8dcb067a55b443282231056209c0fb80d901421484b5085610f9220740c18d650b0a01e409793db1bf60794b5682a306ea642c1fd979d287e05ac6d483e5057207fa111c22b0481071e8028fbd25b23fd2022c1c704463ffc00984532536472c20a91f5008a62da0e3d11b01161184009803120fe60943f3883f038d038688d80310bb63ffc01782510fce20fc2308247088e4794878918505920382123d11b0bb63ffc01782510fce20fc230907f038f582c0e391e481c3446c01885db1ffe00bc12887eb115646ec900836901c2229a111d11b002600c42ed8fff005e09443f3883f011611840e391e50c46582c8788e4920fe46141648368838f110c236844124a1005600a81c6806b005401a4155802a05520b5c01502d5087600a82a880cb00540324217802a0ef20a2c0150289014600a8050819300540644211802a0e9a048c015012107d600a839a83e300541c940ff802a03fa060c0150181074600a81d083d3005474a41e7802a23ba0ecc0151d15075e00a894683ab00549d241d3802a35320e7c0151725073600a8db0838b00545ee41a5802a06920e0c015187506ae00a8d76831f00546e44187802a36620bec0151b8905d600a8186829700546a0413f802a358a08dc0151839044e00a8d36820f005453a40fb802a29e207bc015143103d600a8a1481e300545dd40e7802a3732071c0151bfd034600a8d66811b0f0406586f7011a0344902863d08a6113c840808123fa02a4866408d88a200c406586f7011a113c229863d0102038c838907f12a6411a071c0cb0baa3cfc22985b704a21fac45587e7107e023422780e3088200b48f240e38e4a4b54070c5ad0f7d02360658f3f08a6113c842920108a2110404680308197032c37b40d188a200c2065d11d22421744229844f20ae446c065911709be114401887250882445406890af22a600cc26a813f0b4e442c45f9893107e1ae2068c5eb01d263fa065d11d089e446c22990572242174425d80cb01a213b4074835b1f95032e89090af136a4e8448440b988c2022a059d0050e4a3ffa04fd1df0e4a4762046c92123d5022e00a82468107176497388d2808b0ecc0e281cf0172023c04181d7008a0f6c045895d121e0da414b828318e1022e04181d7062502060408031210a022c9a39005011a0a248d9408d81164744c128e1b0fe249cc07684b9088603d48f5408bab662394220844f23d6248490040818062175c2db82550fd622ac02e95b3025e110422780810e4a) (ReplayFast.packedGroup 6 0xcac1d0811d0ef602140ff86a7060e01cc887824d2b2a1f9c92481512489017604882d71e8e257c33a80eb1a0500f601e80e9010200f4046934700260172040c03d011a18e201bc83d0f6200dc08b403dab6600f410d80130116115c221803108c202040019111224212fc0439116807b004cad9808f013600f400a8182813756cc04d84b9010f03b4043403d811e111cad98031007a028c8d9900502520f4c8f540a3ab6600c4047844700ba00f688d911122424454268803d25c9023ead983d7052a0db408f827b251a014c3b680a31c3224049a7836905b2023c56540a387ae0a5410b827b04b2047c04584612b6600c49b780bf126612bc2e5929b07161ab439286cb117e231c460883f0fe222acb22824f1ece191c88a91050c42111c08a81a2813700c4c8180b3275a0a2470d87252535021ead9927300ba3c22039c27f185a042416a406d920237a400a406999964c72013c07100e60432011c0230a421cb41604023802661a47fd401580260632006c023002a428c0064023801a01b4118802303ae005404d80a30abe009c2d08895255208c403893750a6a2ec2013c0a30b0a157c043800d00da08c401181d70136118403885a1111e225443c92a9116e01a408080fd03e6029c5de8bb701e225044a28b490cc6508c063860d30ae0294b14863f004e582a053c00d0a6a0052051c08700da008c00a800d0136012c0388fff0a6a029a043c0150a420bf42bc86df2a665c5462881e9268901b600a800d0a6a0432011c06b00d9005600a802300db05bc104402380d60056006809b03ae008c06097c11d56167c44987c9028200540be8c371b8e34045328a69010e07dc5db806d030a062c956812f036a04c41a280091ae629cc6ca408782fa01c400c4015801a075c06097c100463aac2cf88952552050404380a3039a036c00a80f08147021c073800d03ae0304be080231d56167c4478879038250942128141112a4aa444987c9020e003407d9a29030e024404d80f1002a5ac406981ab05fe60ec12a40878172021c05184af028200340eb80c12f82008c755859f112a22dc954888f10f2224c422809b02ca615c306807108464d0405588352cc25092043c141001a0304be0809b01de026c0068087018230f40eb97c100463aac2cf8895028222dc49f83ed03ae36cc3a48425028a2a5a051c141001a075c06097c100463aac2cf88952552026c0518c3d1b7a055c5de41458c1a19da051c0c1004600340eb97c11d56167c44a92a9013605040518c371b6e055c5db40ef80e254da051c141001a075c06080231d56026c05197c10b3e070444a92a901de0592051c00d03ae0304be080231d56167c4478879284a0f440a088952552224c3e4809b02be05145d98a5d00da275c95681f7030a06d4051877882bf00340eb80c12f82008c755859f111e21e4a1284250282225495488570136055c078947f02da2ec40af8b8882db515c107968a82af01b426283ff002905060608191001a075cbe080231d56167c44788790282055ca128425034a225445b809b01161e340ef815f8e920fb40d99536818306b4011800d013603040ec8339166e643c30680711126225400c8845255222dc06a842302ca2b94c2b40c1835a008c00681d70136166c4498895108a21cc95488b7018205f46e3814114ca29a430680c7046201c449f806902ca5ffc00c953708461d5c33780d5006e2acca4d96250f52057c40f40c1801a0cc400681d70b36225445b92a9035a026c0558165034a08243c680cf03be06cc04d81a5001a54dc1f680c100963eda0b2c07101f902ae00681d70b362254954888f10f2224c422809b0156069407380710dfe4dd408081cd01a607cc06c80d5337a150c0e984250d1211dc1f68421083a182c1408ab3097e2922055c00d03ae166c44a88b7111e21e404d860d0f1a615cbff867101de08f411c81570156077c0ed80c70f5220fc96b960b0a82120c245848902da070ca7885370a2d03be30697ff0cda19c42cd8895116e19dc449884500e2006421181f301aa66f4a4d92cb1c09031e30486410d25008e0d98022810f075c07381571a9e3c04c874023818e00340eb80ef28ae08c4043809b0b462254954810101a605940e08c312a6e1a240114165818e067c10b808b0afe0744a1a84870641031e00680ef0462021c0eb809b02ca022c2d19421112a1da4954810101a6036466580c703a505960e08c1301b20062077c00d03ae026c0d280ef03be25e408640ef801a026c0d2860d067603bc4234087801a075c04d82af010e06940ab8917112a22dc30688470f1a0fb40e881de810f00340eb9457055e026c2d188952552040406c808701ce36cc6a784310e92031e1f6860d108d021e157800d03ae168c44a92a902020364069809b11262114a2b8087018e183420e81d301df0fb40e840c781360f34306800d020e0244d1481cd03a6521c0c34087801a15c40eb82af0b462254954810101b2034ca2b8087108e008e1f68022810f19acb1481cd0d12074a011cccb0115003604d8165031e0894157806b1b961df449f91f71b5e352c06384af001a008c218857903a2092c077402382ca063c1578dcb0efa47dc6a5893f1b5e01c43068a7114da370cc5a81950dfe008c2a29867084a1d241f68421109621143dd88b500d203f4c2b8853014a)))) (q (q (ReplayFast.packedGroup 6 0x5f8c03c9501182d020e026801300ca01fc6b68075010201ccc9f856f1ac22444a0c97e300f254046ae408183c615c40fd40758026019403f8025002e01d404081fd03520e142e082d929860a941ac408180fe01341198073265e226c4188065004a005c4a78cd10102303c1a18b428103019403f8025002e334402680131ada64fc058407f809a0edc0f682dd00d664fc66e4075809a08cc039932f00ca004c6b6838511221f4c02680730f0a0c6c097807502122e54c9f8b4280eb078c79c81fa80cb01341db804300d605bc0f6404d80ca01cc0ee807f0f0a009400b8a11141a33645c88075009a1cb4488808119a234d203ac1ad00e621d403a805b905e1ee441587c9045e14cc0c4805b0ce901960ee822f00fe01cc01280170026306c1be948f288e20bc4138d510fb22074032978f0106244437b838f0002021402694b502c60a8c2af856b21be13c46af849d05490216012801719b20e1466884bd1a6a0d0c5c8408383ba01fca47882f0f7220ac3e48137172101962908b9103ba01cc03f948f104e207441787b90fb220ac3e48025002e3364117878500de35f4a6480fd1a6a019466881b702c60132040c533299101fe1db8d6500d6077203ccc15327e354a039c09100e605bc0684073827e1c6c0218091004a005c0398cd1022501ce0e7878102ea05641a19460808701c40eb804d0086353c0398c1f00fe2e52039c0c5105e225c1f98b948087010c026807300f205d407a80f72912046a03cc071009a01e404089ff1406304c1bd811917110206c9f87190a6a2d0a03cc0713022013418281fa80eb1cb4488407384ea010e03886a919ba07b46679875298a010c2b6856305ba244466b807919aa14ac5b74071809a01c40398b6f172a0f241cb8b91043e0a3c5a14073b2822dba038c0712f2a66e466e4071b22e0eec22d804d00e21e44039984119b101ce147837b138a270408c81ec80e303d407b813f01220e5cd14811a809b01346a18071170d01360269941199901c611f8d3f00e23044c9f8d3b33723332038c14b1a7e08fc4fe89f9322e00cc69d406583ee03e40c2405b82ee04cc09c810101fa06bc10a4033835a1e0c0848535037627d4c3a80a10066035406b8375163a58940998910809b01ac11f4047b21e22443e9856f037e131407c8172808764fc667402584f600940214045846208b40864025b3720092021c9c1138a07b40488025002e097c66c8b6f079266dc11b837505820b7404e816119ba04646664025808600940ee40438086005c038860d05da009400b83d7001a043c5c84043827e00960068017004a05d403580d1057a046c0118fc9039d00960098031001a005c0128911008a010c086860f068215bc119993f2772224c44a88450ffe4aa4038860d0a5e03bc21181652c4e0f7c336941f0c8e0a4413088a8808b0d1c3074043801a00944888b430c1e0094488800d0466005c1a0804b16de04345c280710a5e03bc7fe80cf073a0fb401e892903c900960068787008600940228971004617d45a14045804a003400b8347008a1cb45a14045802e00341a38b6e804b003400b82bd004a0d1c5ca8ba516dd00960068043095e005c982882f0f720af4009803104661e1c03881650c1a2684052802504ae19b4142808300020f5c79b4043801a07b439681fb057a2e940f1401798fa010c006801717ca09d462e4017802e244415e856f1902091ca624017802e010e113823101921e0c62e99411902010c5f2828f18ea0e045ad804b28b201bc08481b51fe5010e1cb8c5c802f089c0068c5d00d6320415e872d17c9003e16d95e68003005c0218001008a130a000c44f00020114021831b070a005c2f2804703964ac4007983d052e12ca023c0452f1e005c94695230426059cacb844108ee022a022c0450086000400b829708a611441698317063601941ae849b03d208740f89496808b02740264017808e0114a6b85e50bf601cccf4820b002e016c000831b008a535c03992d30bca0e7403192410bf65e3c91e80130dbe0924021993303ce09ec1f3832f0b120382039c05b00020c5c09686bd307a17942fd8001062e0114a6b86df2f1e092402d80433266079c039989309c6004c18d827b009e03841ce8b5080e717940f3804529ae004c36f85fb2f1e0924000805b008664cc13d94d90612013c227832701c22e74028405b808a535c36f85e503ce17ec00080432f1e0924a6b832b0f221dec18d83752f1e02440319933009e04345c18b7f16ea11d4a6280c30362158c5b7815516f901162f281e704f600040218441089e114c228835f008e011402d804f14022e0c04080b2808b0004021804708a217940f3844f08a611042fd82d906be09ec18b978f009e0e7410e808b03e2011423b914516a208342e1829e808f11442f281e7089e0d7c22985fb0002013418b82d32246066c2c581d513760c0c12d40018bca011c00081e6808f56cc039978f175e011c0a381f480e707a40218296800309ec5d784af0bca655c21380472b6604bc2fd978f06de0214c998075051632548a8806333d20cac21a85c527b60adc15d96b708a2082c1018791027623fc000872300e636aa042d5b32f1e0214023812103e902162f295b3071e655c35f82a5011617ec21982e50e9208341028213333e36b2040c40f013d01ce1c7846133d2) (q (ReplayFast.packedGroup 6 0xa82015c30703fe080415c8cb1292900a634b86e1016a4ada00cc0290042001400c802b02d200b601e831a805700140048f3f12d20374c344019803200f400282970056576c3fd402b805200640a48005052e0a8418183352d4609b41998013029a00f41c7978f054a022c04c806d00d2049a014c021000a00a4004831b050600f4a7787fa80530084cdb8029000a0a5caed8021063600f43fd402980420c6c0028297343e0c0c134803d000a0a840108179071e5e3c1528013005233e47954029812a02ba012c005207e670c81a40218622006600c84590032001401d8021003600c4aea84570fde62dc3fc40218032008422b800500763b3c12887ef107600c4c5b88d28043006422b80312182474401c91ca803700140954019802600640028049004a008413d828302d20e3cbc7801b0c6a0c043fb4021820a008420a9014804b00140958ecf000a006401d82510fda206c0028009052e013c8d190c123a2472446a834b2386471c18e848c8033004c00c401f800a0a8400440199d9e00142a987ef1076006409595d3038e0a2417840198032574c00f840b082e12bc01893650dc662dc0a186bd09a6261c2a391d2803f3b3c2a987ef107600140e340199d9e154c00c802b0fd622ac3f3883f23a2430483a80392396110c01691c480333b3c00f800520521fac45587e7107e110c00c4021800a0084381401f800a3ebc8148fc1205602a481240199f5e00b480f4005832e0064002803d025e047c1b683db00b209f402c805700262fe4018808b042e60648e4907d0346181c47591828033001408f805900a6015c1b6803d17f2002404594f10e9a004cc3486150c3666e4bc782e5047607e4389877705a5001601283c1004a01f40148bf9004a1b143f787af003e0024baa83570116053c00299b701e61a2412c992f06fe0b142d98791024613f2002c14f00ce0c6c045846111ce004c1ba8019095e388c00240298052009403e4029804a0d5c5fc80250d8a1fbc3d7801f00ce0c9412c874d0012022c18d88e7002e004c2c88029070e0afc18b85e90d665b9486f826b26ca00cc2e586ad071500a604583170636239c014837501223afc1d280190bda07ac56594192a8e01da00fc02506ae009400983c10bd20b4c12c874d11ce2fe4004801f04c6017c5fe86a700674d94122401f97f2009436287ed1036015c12b88e702e2004cc1197c105b20e141ba82d30546005cb088e9b158e18843bd831d003e164464483490ce6042c1df40199ff6024402e92ff147217b456581eb03ae61d42b68019255a2dd40f980d5008e02b2014c37f02fd00965fc802380120c5c12c83250c361854000808b001601ec191805500b20b942e186db0d7a5074011978901be039480a40238116004c00086ef24d23884012400b852a022c18b80130002002c014803f00461bbc01285c30d0210cc05a824308be0b4c3ed85a9039212c2012c4610c36185400082a529d21be423781bc804753c418b861b0c2a000401182a529d21a9c06f824480470e3cbc783170026437cd08831f251a548c1098126801b0a14004c0230096003401980250192010c63682dd02b608d44c8899518e20a9c974878328b20424050812f026206d47d280092f05010ecdc800c8047645c006c033004a008c0268cc7001a2fcca478827263620bc3ec837d18da26cc0d0822b01920144646815900b6010c35592e1198225ec1c1890d145a51bc052813101ae036c2f0405b998e523c41781a101923b5464e951900c20a8c06c80db002e679c6598383244a09c40718cc080a30134663800d17e6523c413931b06fa31b40d0822b01921b8402880971daa327417b81932a324b8c0a982a301b2036c00b99e719660bd41c1813c80a30e140218064809b003411580c900a20d0c02d82e3009a4c1ca08405b801a08ac064878500b61684a01888f06ea2fa4b66931b00860194648993f17cd019617f9a0504160daa02dc0c9002600343c28535021261d40dc819917ed0146006822b019230ccc41404d87e60032011c02304ea31b2011c023004a00cc026805b019e0dd40098051033a533413982ab0562584202dc375019200343c296e1046a14d4a6481090376317c09780a11ae26812028c033009a0b84006802506ea004c11580c90f0a1f942d18125111e4c6c16882a3266e02dc00b404d819200340128785009a0144179806f04450146028872d00b5014601285350a66014202dc0c9001a00941159411105e225c1f98c6c809b009402690ff0582012c01e913e809b0094019839d009a06040258ff2809b003439680c9045650440d698751e4e06844db89b300b60142021c2a305564cdc00b403382de02741604025804a03240868b69008a24c44978b5932822db40198b3f290a0a3c5af94410702057400b403396b20e5c012cb59001a2da4009810d00d62db4c9f9869167d005e0268033004a333c00b8065070a010a032c033004a05bc667402580e20dfc00bd9b700660134032871b0086333c012801719a234bc0ef877f1712056418d812f00de1bc2032c033336e333c0b78d4e809b33640198d4b00e20e04cdb403380ca01340398075138a27040f6803316dd01d613a8065809a004c032807f1ada01d403c85630aca307a03cc04d0026019403f8d6d00ea02040398083183e30642b689112832) (ReplayFast.packedGroup 5 0xcec0488673001a3fec5458fc72ae2475cb8a927f04ba3e6c159400b8006001437786ed007a1484303808b001a002c032801b1c0e0c5a006c00306760244339805b2ffe340c2cc8218800b1bdc046808b08c2004c018803d05320a84013802f00760d5c26b805d33c20012005c04d002d001e01d8039082a00aa001c003003e012c0154003b372001c001802d2f1e00740058297008e0442003c00d000600b4000800700160a5ccaa87fa8017004c16c802d0756111cbc78210800f004c00a82d880070034001839d0476002c0328297008e0e741648043007e003c003830b1c59003e14b80010092014418b400b852a0182001c39d070a0034000800b052e000c164801524da0162001c01305a60784007808b08c200c401d8025004200ac001841507be644c140806f053a006495a4015817603341b3400b870a003413d832504b2002c00a800f00aa013c1088041062d005600982d3088e0334108978f007a008a005c29504f61b841b38a2b001500361d6800d04f60e1415083c104b2015c1ab811f050e004c2f482d32dca005402f80630d4e040c0194015870a00a400982d3001e004c018802f007601740128021004e4b6401b801480531bdc368805c801b0a6400640178052005a002c005019501960a7801680c70fc400b405f80be005a030c217002d01760028f0680070014001405b85b603fa02cc0051e11007600e801680ab0b6c18f4053a29a005a028c8f5002d013e16d980c809b5cfc00b404784ca005a021c2e7002d00fe1568016807700148884039800a4462017c005215d00ae0028fca804f00148904025800a415a010c0052229006e3448016803304345a98bb90e2e0712002c005004200f400c8f3f1f7e000400d80052ba610549ea40198032002200fc0270011006601c8001004a006413d8005078900660098031004a00ac00f80210032001401d80390bf20a5c1458063017a64cc971827901264d34230802f04f65e343f3883f007e10548f181ef20f900fe230816b20e900ee00f8005004a1fea015c02b00320c4a015c01f00320014012802b05920a5c05e87fa80570e741c88021000a0a5c00382d300560ba417385c50476148a015c01f004a001414b80191d221fea012c03d00430c5c00cc021003200040028f3f0011008600c801f800200e200cc021003209ec0028f3f005a0a0c0b485fb01ba66ec002811100c61fea00cc009003e008400c8005052e099c012861b0055009601099b70032001414b82632b72008418d803b005a00140bc803f1f4633e40d38feb00de3fec0129022807f0014795403b824200840168019000e5e3c2e24039800a))) (q (ReplayFast.packedGroup 3 0x1f4c1aa94b514d61d3c0448135079d000600299b7003600141ca8003001a1e0c000400380361df4000c001000a1e4419580150071000600283c9040600f42908007003215ec0048011003e00f4150829700024d9400186d100b1004619280230041001e00285a90dc23a2448a801d00a6036400d80110036043414e8006804300143c88e890de5007e1db8004803b007c0154005803a00ac002801e803b00140254003800600d200dc00301210066001825e802f000c16e401580063f1a009c0030441003e0018218801b000c694400b8006081a003c00316fd0016002800b0002181c006800100c20a54003400d8006) (q (ReplayFast.packedGroup 1 0x3cbbf97950016004c3808007279224dc2eb8002800f00040868535001d000e00d8001001e01143808571032604343c18917280e4f244478891103a) (ReplayFast.packedGroup 0 0x299b706ea645c00b87910002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38372 : (runProg 6 (evenMask 217) (s38372,get4 s38372 0) p38372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h88 h90 h92 h100 h102 h104 h112 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38372 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R (R Z6803 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z4326,(R (R (R Z7563 u24 24) u88 88) u122 122),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R Z5080 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z5954,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3739,(R (R Z6956 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z974,Z4551,(R Z7836 u122 122),Z974⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5221,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z2846 127),(R Z6122 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4000,(R Z7185 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1264 90),(R Z4791 u22 22),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2203,(R Z5368 u22 22),Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R (R Z6358 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z585,Z4170,(R (R Z7403 u24 24) u88 88),Z585⟩,⟨Z1528,(R (R Z4949 u22 22) u76 76),Z1528,Z1528⟩,⟨Z2384,Z5635,Z2384,Z2384⟩,⟨(R u63 Z3268 63),Z6619,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z6842,(R u65 Z30 65)⟩,⟨(R u15 Z759 15),Z4422,(R Z7654 u92 92),(R u15 Z759 15)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5116,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2700,Z5992,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3771,Z7004,Z247⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4664,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2121,Z5257,Z2121,Z2121⟩,⟨(R u104 Z2899 104),(R Z6171 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4036 u112 112),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u65 Z440 65)⟩,⟨Z1344,Z4851,Z1344,Z1344⟩,⟨Z2242,(R (R Z5408 u22 22) u112 112),Z2242,Z2242⟩,⟨Z3186,(R (R (R Z6400 u24 24) u88 88) u122 122),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z656 79),Z4210,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u79 Z656 79)⟩,⟨(R u90 Z1545 90),(R (R Z4987 u76 76) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2478 u40 40),Z5692,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,Z6703,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z6879,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4472,(R Z7696 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5171,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2764,Z6032,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z286 102),Z3845,(R (R Z7085 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1071,(R Z4718 u112 112),Z1071,Z1071⟩,⟨Z2145,(R Z5303 u112 112),Z2145,Z2145⟩,⟨Z2971,(R Z6202 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R Z485 u26 26),(R Z4077 u76 76),(R Z7253 u82 82),(R Z485 u26 26)⟩,⟨Z1399,(R (R Z4905 u22 22) u76 76),Z1399,Z1399⟩,⟨Z2316,Z5451,Z2316,Z2316⟩,⟨(R Z3225 u122 122),(R (R Z6490 u92 92) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z694,(R Z4253 u22 22),(R (R (R Z7521 u24 24) u88 88) u122 122),Z694⟩,⟨(R Z1631 u24 24),(R Z5033 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2533 113),Z5740,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z6738,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,(R Z6911 u82 82),(R u65 Z129 65)⟩,⟨Z943,Z4530,(R Z7765 u122 122),Z943⟩,⟨Z1977,(R Z5196 u22 22),Z1977,Z1977⟩,⟨(R u102 Z2796 102),Z6083,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R Z7127 u122 122),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),Z4757,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2166,(R Z5341 u22 22),Z2166,Z2166⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6232 u82 82) u122 122),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4122,(R (R Z7292 u82 82) u122 122),(R u15 Z531 15)⟩,⟨Z1482,(R Z4926 u76 76),Z1482,Z1482⟩,⟨Z2349,Z5502,Z2349,Z2349⟩,⟨(R u127 Z3250 127),(R Z6566 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z720,(R Z4294 u22 22),(R (R Z7540 u24 24) u88 88),Z720⟩,⟨(R u36 Z1727 36),(R Z5055 u76 76),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2551 49),Z5840,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3464,(R (R Z6765 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R Z6819 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z746 79),Z4344,(R Z7633 u92 92),(R u79 Z746 79)⟩,⟨(R u36 Z1821 36),(R (R Z5084 u22 22) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2660,(R Z5962 u82 82),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z200 1),Z3747,(R Z6972 u92 92),(R u1 Z200 1)⟩,⟨Z984,Z4628,(R Z7848 u122 122),Z984⟩,⟨Z2089,Z5240,Z2089,Z2089⟩,⟨(R u127 Z2852 127),Z6132,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4006,(R Z7194 u82 82),(R u104 Z392 104)⟩,⟨(R u90 Z1271 90),(R Z4796 u22 22),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2217,(R Z5390 u22 22),Z2217,Z2217⟩,⟨(R u127 Z3152 127),(R (R Z6366 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z589,Z4178,(R Z7424 u92 92),Z589⟩,⟨(R u90 Z1533 90),(R Z4955 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2397 u112 112),(R Z5647 u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6659,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z6846,Z35⟩,⟨(R u15 Z763 15),Z4438,(R Z7663 u92 92),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),Z5127,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2727 113),Z6000,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3810,Z7027,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1048 u22 22),(R Z4680 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2133,Z5263,Z2133,Z2133⟩,⟨(R u49 Z2914 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4048,(R (R Z7230 u82 82) u92 92),(R u65 Z449 65)⟩,⟨Z1357,(R Z4855 u112 112),Z1357,Z1357⟩,⟨(R u36 Z2247 36),(R (R Z5414 u22 22) u112 112),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3196,Z6430,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),Z4225,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4995 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2512 49),(R Z5704 u112 112),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3372,Z6715,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3658,Z6888,(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4492,(R Z7732 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1955 102),Z5177,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6054 u92 92),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z290,Z3854,(R (R Z7090 u24 24) u88 88),Z290⟩,⟨Z1110,(R Z4733 u76 76),Z1110,Z1110⟩,⟨Z2149,Z5311,Z2149,Z2149⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z6212 u82 82),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4090 u76 76),(R Z7260 u82 82),(R u90 Z502 90)⟩,⟨(R (R Z1416 u26 26) u60 60),(R Z4910 u76 76),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨Z2327,Z5458,Z2327,Z2327⟩,⟨(R Z3229 u122 122),Z6519,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z704,(R Z4264 u22 22),(R (R Z7526 u24 24) u88 88),Z704⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5038 u76 76) u112 112),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2537 113),(R Z5747 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,(R Z6748 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z147,Z3706,(R Z6915 u82 82),Z147⟩,⟨Z951,Z4535,Z7783,Z951⟩,⟨(R Z2001 u40 40),(R Z5202 u22 22),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2801,Z6094,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z335 79),Z3931,Z7134,(R u79 Z335 79)⟩,⟨Z1168,Z4769,Z1168,Z1168⟩,⟨Z2173,(R (R Z5348 u22 22) u112 112),Z2173,Z2173⟩,⟨(R u127 Z3062 127),Z6260,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4127 u22 22),(R (R Z7312 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1492,(R (R Z4933 u76 76) u112 112),Z1492,Z1492⟩,⟨Z2355,Z5587,Z2355,Z2355⟩,⟨(R u127 Z3254 127),Z6580,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4301 u22 22),(R (R Z7544 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R u102 Z1757 102),Z5061,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2593 u82 82) u122 122),Z5846,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3489,Z6777,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,(R Z6826 u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),(R Z4355 u112 112),(R Z7643 u92 92),(R u79 Z750 79)⟩,⟨(R u36 Z1828 36),Z5090,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u124 Z2678 124),(R (R Z5974 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R Z6980 u92 92),(R u65 Z225 65)⟩,⟨(R Z993 u24 24),Z4638,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2104,Z5246,Z2104,Z2104⟩,⟨(R Z2881 u24 24),Z6140,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z406,Z4020,(R (R (R Z7205 u24 24) u82 82) u88 88),Z406⟩,⟨(R u90 Z1320 90),Z4806,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2224,(R Z5397 u22 22),Z2224,Z2224⟩,⟨(R u127 Z3163 127),(R (R Z6388 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4189 u22 22),Z7449,(R u15 Z619 15)⟩,⟨(R u90 Z1537 90),(R (R Z4962 u76 76) u112 112),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5656,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6672 u122 122),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z6854,(R u1 Z39 1)⟩,⟨(R u15 Z767 15),Z4452,(R Z7678 u92 92),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z5140,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2738 113),Z6014,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z275,Z3823,(R Z7043 u82 82),Z275⟩,⟨Z1057,(R Z4694 u112 112),Z1057,Z1057⟩,⟨Z2137,Z5285,Z2137,Z2137⟩,⟨(R u49 Z2927 49),(R (R Z6188 u82 82) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z460,(R Z4055 u76 76),(R (R Z7236 u82 82) u92 92),Z460⟩,⟨Z1366,Z4884,Z1366,Z1366⟩,⟨Z2255,Z5435,Z2255,Z2255⟩,⟨Z3201,(R Z6460 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z678,Z4236,(R (R (R Z7510 u24 24) u88 88) u92 92),Z678⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5004 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z5729,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z6723,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,Z6896,(R u1 Z104 1)⟩,⟨(R Z887 u22 22),(R Z4500 u112 112),Z7743,(R Z887 u22 22)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5183 u112 112),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2787 102),Z6063,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z294,Z3873,(R (R (R Z7094 u24 24) u88 88) u122 122),Z294⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4744 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2153,(R Z5319 u22 22),Z2153,Z2153⟩,⟨(R u63 Z3030 63),(R Z6218 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4098 u76 76),(R Z7278 u82 82),(R Z507 u76 76)⟩,⟨Z1468,(R Z4916 u76 76),Z1468,Z1468⟩,⟨Z2340,(R Z5484 u112 112),Z2340,Z2340⟩,⟨(R u63 Z3235 63),Z6540,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z709,(R Z4271 u22 22),(R (R (R Z7530 u24 24) u88 88) u122 122),Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5043 u76 76) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z5820,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z6755 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3718,(R (R (R Z6947 u24 24) u88 88) u92 92),(R u36 Z160 36)⟩,⟨Z964,(R Z4539 u112 112),Z7792,Z964⟩,⟨(R u104 Z2007 104),(R Z5207 u22 22),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2814 63),(R Z6100 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3976 u76 76),Z7159,(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),Z4777,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2183 u122 122),(R Z5355 u22 22),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u124 (R Z3118 u122 122) 124),Z6287,(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨Z569,Z4140,(R (R Z7318 u24 24) u88 88),Z569⟩,⟨Z1497,(R (R Z4939 u22 22) u76 76),Z1497,Z1497⟩,⟨Z2364,Z5602,Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z6595,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4310 u22 22),(R (R Z7555 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R u36 Z1772 36),Z5068,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2609 49),(R Z5853 u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3496,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z6835,(R u65 Z26 65)⟩,⟨(R u79 Z754 79),Z4359,(R Z7648 u92 92),(R u79 Z754 79)⟩,⟨(R u36 Z1838 36),Z5097,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2686,(R Z5984 u92 92),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z6997,(R u65 Z233 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4652,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2112,Z5252,Z2112,Z2112⟩,⟨(R (R Z2885 u24 24) u40 40),Z6163,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z4028,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z4812,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2237,(R Z5402 u22 22),Z2237,Z2237⟩,⟨Z3175,(R (R Z6396 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),Z4196,(R (R Z7491 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1541,(R Z4980 u76 76),Z1541,Z1541⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5660,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,(R Z6686 u122 122),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z6874,(R u1 Z43 1)⟩,⟨(R u79 Z792 79),Z4459,Z7688,(R u79 Z792 79)⟩,⟨(R u102 Z1906 102),(R Z5144 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),Z6024,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3830,(R Z7051 u82 82),(R u102 Z282 102)⟩,⟨Z1064,Z4706,Z1064,Z1064⟩,⟨Z2141,Z5295,Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R Z6196 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z474,(R Z4062 u76 76),(R Z7248 u82 82),Z474⟩,⟨(R Z1389 u92 92),(R Z4894 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5442,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3217,(R Z6476 u92 92),Z3217,Z3217⟩⟩,⟨⟨Z690,(R Z4240 u112 112),(R (R Z7517 u24 24) u88 88),Z690⟩,⟨(R Z1627 u24 24),(R (R Z5008 u76 76) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2529 113),(R Z5734 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z6730 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R (R Z6905 u82 82) u92 92),(R u65 Z118 65)⟩,⟨Z922,Z4522,Z7759,Z922⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5189 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2791 102),Z6070,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R Z7114 u92 92),(R u15 Z308 15)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4751,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2159,(R (R Z5323 u22 22) u112 112),Z2159,Z2159⟩,⟨(R u63 Z3037 63),(R Z6226 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4110 u76 76),(R (R Z7286 u82 82) u122 122),(R u15 Z518 15)⟩,⟨Z1478,(R (R Z4921 u22 22) u76 76),Z1478,Z1478⟩,⟨Z2344,Z5493,Z2344,Z2344⟩,⟨(R u63 Z3244 63),Z6552,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z715,(R Z4285 u22 22),(R (R Z7535 u24 24) u88 88),Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5048 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),(R Z5832 u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z6760 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3733,(R (R Z6951 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z969,Z4543,Z7810,Z969⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5214,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2834 127),Z6108,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,(R Z3986 u22 22),(R Z7169 u122 122),Z354⟩,⟨Z1248,(R Z4784 u22 22),Z1248,Z1248⟩,⟨(R Z2188 u122 122),(R Z5362 u22 22),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u124 (R Z3122 u92 92) 124),Z6312,(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨Z580,Z4148,(R (R (R Z7399 u24 24) u88 88) u92 92),Z580⟩,⟨Z1504,(R (R Z4945 u22 22) u76 76),Z1504,Z1504⟩,⟨(R u102 Z2379 102),Z5607,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3263 127),Z6611,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4321,(R (R Z7559 u24 24) u88 88),(R u15 Z736 15)⟩,⟨Z1791,(R Z5073 u22 22),Z1791,Z1791⟩,⟨(R u113 Z2623 113),(R Z5863 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3503,(R (R Z6798 u24 24) u88 88),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R (R Z6804 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4327,(R (R Z7564 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R Z5081 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),Z5955,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3742,(R (R Z6957 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z978,Z4552,(R Z7839 u122 122),Z978⟩,⟨Z2083,Z5235,Z2083,Z2083⟩,⟨(R u127 Z2847 127),(R Z6124 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4002,(R Z7186 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1265 90),(R Z4792 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2204,(R (R Z5369 u22 22) u112 112),Z2204,Z2204⟩,⟨(R u63 Z3136 63),(R (R Z6362 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z586,Z4172,(R (R Z7406 u24 24) u88 88),Z586⟩,⟨Z1530,(R (R Z4951 u22 22) u76 76),Z1530,Z1530⟩,⟨(R u102 Z2391 102),Z5637,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3272 63),Z6624,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z6843,(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z4424,(R Z7656 u92 92),(R u15 Z760 15)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5120,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u49 Z2706 49),Z5996,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z249,Z3773,(R Z7008 u122 122),Z249⟩,⟨Z1023,Z4672,Z1023,Z1023⟩,⟨Z2128,Z5260,Z2128,Z2128⟩,⟨(R u104 Z2902 104),(R Z6172 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4038,(R Z7222 u82 82),(R u65 Z441 65)⟩,⟨Z1345,Z4852,Z1345,Z1345⟩,⟨Z2243,(R Z5409 u22 22),Z2243,Z2243⟩,⟨Z3189,(R Z6404 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z657 79),Z4211,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u79 Z657 79)⟩,⟨Z1546,(R Z4988 u76 76),Z1546,Z1546⟩,⟨(R Z2479 u40 40),(R Z5694 u112 112),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3325,(R Z6712 u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R Z6880 u122 122),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4484,Z7702,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5173,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6035 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z287,Z3847,(R (R Z7086 u24 24) u88 88),Z287⟩,⟨Z1072,(R Z4720 u112 112),Z1072,Z1072⟩,⟨Z2146,Z5306,Z2146,Z2146⟩,⟨(R Z2986 u60 60),(R Z6203 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4078 u76 76),(R Z7254 u82 82),(R u90 Z491 90)⟩,⟨Z1400,(R Z4906 u76 76),Z1400,Z1400⟩,⟨Z2318,Z5453,Z2318,Z2318⟩,⟨(R Z3226 u122 122),(R (R Z6492 u92 92) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z695,(R Z4254 u22 22),(R (R Z7522 u24 24) u88 88),Z695⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5035 u76 76),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2534 113),(R Z5743 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z6742,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R Z6912 u82 82),(R u65 Z130 65)⟩,⟨Z948,Z4532,Z7766,Z948⟩,⟨Z1989,(R Z5197 u22 22),Z1989,Z1989⟩,⟨Z2797,Z6086,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z328 79),(R Z3898 u76 76),Z7131,(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),(R Z4764 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2167,(R Z5344 u22 22),Z2167,Z2167⟩,⟨(R u127 Z3056 127),(R (R Z6238 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4124,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u79 Z550 79)⟩,⟨Z1483,(R Z4929 u76 76),Z1483,Z1483⟩,⟨Z2351,(R Z5503 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z6568 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z721,(R Z4296 u22 22),(R (R Z7541 u24 24) u88 88),Z721⟩,⟨(R Z1737 u38 38),(R Z5057 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2568 113),Z5842,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,(R Z6767 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R Z6820 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4352,(R Z7638 u92 92),(R u79 Z747 79)⟩,⟨(R u36 Z1822 36),(R Z5085 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2663 36),(R Z5963 u82 82),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3749,(R Z6973 u92 92),(R u1 Z201 1)⟩,⟨Z985,Z4632,Z7849,Z985⟩,⟨Z2095,Z5241,Z2095,Z2095⟩,⟨Z2855,Z6134,Z2855,Z2855⟩⟩,⟨⟨(R u104 Z394 104),Z4007,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u104 Z394 104)⟩,⟨Z1273,(R Z4798 u22 22),Z1273,Z1273⟩,⟨Z2218,(R (R Z5393 u22 22) u112 112),Z2218,Z2218⟩,⟨(R u127 Z3153 127),(R (R Z6370 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z590,Z4180,(R Z7425 u92 92),Z590⟩,⟨Z1534,(R Z4958 u76 76),Z1534,Z1534⟩,⟨Z2401,(R Z5649 u112 112),Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z6667,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z6847 u122 122),(R u1 Z36 1)⟩,⟨(R u15 Z764 15),Z4440,(R Z7665 u92 92),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),Z5131,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2731 113),Z6006,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3813,Z7029,(R (R Z271 u22 22) u38 38)⟩,⟨Z1051,Z4682,Z1051,Z1051⟩,⟨Z2134,(R Z5264 u112 112),Z2134,Z2134⟩,⟨(R u49 Z2917 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4050 u76 76),(R (R Z7233 u82 82) u92 92),(R u65 Z450 65)⟩,⟨Z1361,Z4856,Z1361,Z1361⟩,⟨Z2249,(R Z5416 u22 22),Z2249,Z2249⟩,⟨Z3197,(R Z6448 u122 122),Z3197,Z3197⟩⟩,⟨⟨Z669,Z4227,(R (R (R Z7507 u24 24) u88 88) u92 92),Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4998 u76 76) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z5706,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R (R Z6717 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3660,(R Z6889 u92 92),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),Z4494,Z7736,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1956 102),(R Z5179 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2781,(R Z6055 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z291 102),Z3861,(R (R Z7091 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1111,(R Z4734 u76 76),Z1111,Z1111⟩,⟨Z2150,(R Z5314 u22 22),Z2150,Z2150⟩,⟨(R Z2990 u26 26),(R Z6214 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z503,(R Z4092 u76 76),(R Z7261 u82 82),Z503⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z4913 u76 76),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2328,(R Z5460 u112 112),Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z6535,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z705,(R Z4266 u22 22),(R (R Z7527 u24 24) u88 88),Z705⟩,⟨Z1659,(R Z5039 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R Z5749 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3436,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3708,(R (R Z6916 u82 82) u122 122),(R u36 Z157 36)⟩,⟨Z952,Z4536,Z7787,Z952⟩,⟨(R Z2002 u40 40),(R Z5203 u22 22),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,Z6095,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3942,(R Z7136 u122 122),(R u79 Z340 79)⟩,⟨Z1171,Z4771,Z1171,Z1171⟩,⟨Z2175,(R Z5349 u22 22),Z2175,Z2175⟩,⟨(R u127 Z3063 127),Z6263,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4128 u22 22),(R (R Z7315 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1494,(R Z4934 u76 76),Z1494,Z1494⟩,⟨Z2358,(R Z5594 u112 112),Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z6584,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4302 u22 22),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u15 Z727 15)⟩,⟨(R Z1762 u100 100),Z5062,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2597 49),(R Z5847 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R (R Z6779 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R Z6827 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R Z4356 u112 112),(R Z7644 u92 92),(R u79 Z751 79)⟩,⟨(R u36 Z1832 36),Z5091,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2680,(R (R Z5976 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R (R Z6981 u92 92) u122 122),(R u65 Z226 65)⟩,⟨(R Z995 u24 24),Z4640,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2107,Z5247,Z2107,Z2107⟩,⟨(R (R Z2882 u24 24) u40 40),Z6148,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z408 1),Z4022,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z408 1)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),Z4808,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩,⟨Z2229,(R Z5398 u22 22),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R (R Z6390 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4190 u22 22),(R Z7452 u122 122),(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),(R Z4963 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5657,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),Z6675,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z6859,(R u1 Z40 1)⟩,⟨(R u15 Z768 15),(R Z4454 u112 112),(R (R Z7681 u92 92) u122 122),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),Z5141,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2739 113),Z6015,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z276,Z3826,(R Z7045 u82 82),Z276⟩,⟨Z1058,(R Z4696 u112 112),Z1058,Z1058⟩,⟨Z2138,(R Z5288 u112 112),Z2138,Z2138⟩,⟨(R u49 Z2932 49),(R Z6190 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,(R Z4056 u76 76),(R (R (R Z7237 u82 82) u92 92) u122 122),Z463⟩,⟨Z1381,(R Z4885 u112 112),Z1381,Z1381⟩,⟨(R u36 Z2257 36),Z5436,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3211,(R Z6464 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z682,(R Z4237 u112 112),(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5005 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z5731,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,Z6725,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,Z6897,(R u65 Z115 65)⟩,⟨(R Z888 u26 26),Z4504,Z7754,(R Z888 u26 26)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5184,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2788,Z6064,Z2788,Z2788⟩⟩,⟨⟨Z300,Z3874,(R Z7108 u92 92),Z300⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4746 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2154,(R Z5320 u22 22),Z2154,Z2154⟩,⟨(R u63 Z3031 63),(R Z6219 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,(R Z4100 u76 76),(R (R Z7282 u82 82) u122 122),Z512⟩,⟨Z1469,(R (R Z4917 u76 76) u112 112),Z1469,Z1469⟩,⟨Z2341,Z5487,Z2341,Z2341⟩,⟨(R u63 Z3237 63),Z6547,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,(R Z4272 u22 22),(R (R Z7531 u24 24) u88 88),Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z5824 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z6756 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3719,(R (R Z6948 u24 24) u88 88),(R u36 Z161 36)⟩,⟨Z965,(R Z4540 u112 112),(R Z7793 u122 122),Z965⟩,⟨(R u104 Z2009 104),Z5209,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2815 63),(R Z6102 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3978,(R Z7162 u122 122),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),(R Z4780 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2185 u122 122),(R Z5356 u22 22),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u124 (R (R Z3119 u92 92) u122 122) 124),(R Z6292 u122 122),(R u124 (R (R Z3119 u92 92) u122 122) 124),(R u124 (R (R Z3119 u92 92) u122 122) 124)⟩⟩,⟨⟨Z573,Z4142,(R Z7340 u92 92),Z573⟩,⟨Z1499,(R (R Z4940 u22 22) u76 76),Z1499,Z1499⟩,⟨Z2367,Z5603,Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R Z6598 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4312 u22 22),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u15 Z732 15)⟩,⟨(R u36 Z1773 36),(R Z5069 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2610 49),Z5856,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R (R Z6795 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,Z6836,(R u65 Z27 65)⟩,⟨(R u79 Z755 79),Z4360,(R Z7649 u92 92),(R u79 Z755 79)⟩,⟨(R (R u36 Z1839 36) u40 40),(R Z5098 u112 112),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u124 Z2688 124),Z5986,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,Z6998,(R u65 Z237 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4656,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2113,Z5253,Z2113,Z2113⟩,⟨Z2886,Z6164,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z426 1),Z4030,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u1 Z426 1)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),Z4837,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩,⟨Z2238,(R (R Z5404 u22 22) u112 112),Z2238,Z2238⟩,⟨Z3177,(R (R (R Z6397 u24 24) u88 88) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),Z4204,(R (R Z7495 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1542,(R Z4983 u76 76),Z1542,Z1542⟩,⟨(R Z2475 u40 40),Z5662,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3320,(R Z6688 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z6875,(R u1 Z44 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4460,Z7692,(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1907 102),Z5145,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2750,(R Z6026 u122 122),Z2750,Z2750⟩⟩,⟨⟨(R u102 Z283 102),Z3831,(R Z7070 u92 92),(R u102 Z283 102)⟩,⟨Z1065,Z4708,Z1065,Z1065⟩,⟨Z2142,Z5297,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R Z6198 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4064 u76 76),(R Z7249 u82 82),(R Z482 u26 26)⟩,⟨(R Z1390 u92 92),Z4897,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,Z5443,Z2295,Z2295⟩,⟨Z3218,(R Z6486 u92 92),Z3218,Z3218⟩⟩,⟨⟨Z691,Z4244,(R (R Z7518 u24 24) u88 88),Z691⟩,⟨(R Z1628 u24 24),(R Z5009 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2530 113),Z5735,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R Z6731 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R Z6907 u82 82),(R u65 Z126 65)⟩,⟨Z934,Z4524,Z7760,Z934⟩,⟨(R u102 Z1967 102),Z5191,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2793 102),Z6071,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R (R Z7117 u92 92) u122 122),(R u15 Z309 15)⟩,⟨Z1129,(R Z4752 u22 22),Z1129,Z1129⟩,⟨Z2162,(R Z5324 u22 22),Z2162,Z2162⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6227 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4112 u76 76),(R Z7288 u82 82),(R u15 Z519 15)⟩,⟨Z1479,(R Z4922 u76 76),Z1479,Z1479⟩,⟨Z2345,(R Z5495 u112 112),Z2345,Z2345⟩,⟨(R u63 Z3247 63),Z6555,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z716,(R Z4287 u22 22),(R (R Z7536 u24 24) u88 88),Z716⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5050 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2548 49),(R Z5834 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R Z6761 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3735,(R (R Z6953 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z970,Z4544,Z7812,Z970⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5215,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2837 127),Z6112,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3988 u22 22),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z374 u24 24)⟩,⟨(R Z1259 u26 26),(R Z4786 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2191,(R Z5365 u22 22),Z2191,Z2191⟩,⟨(R u124 (R (R Z3123 u92 92) u122 122) 124),Z6332,(R u124 (R (R Z3123 u92 92) u122 122) 124),(R u124 (R (R Z3123 u92 92) u122 122) 124)⟩⟩,⟨⟨Z581,Z4160,(R (R Z7400 u24 24) u88 88),Z581⟩,⟨Z1510,(R (R Z4946 u22 22) u76 76),Z1510,Z1510⟩,⟨Z2380,(R Z5628 u112 112),Z2380,Z2380⟩,⟨Z3264,Z6612,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z737 15),Z4322,(R (R (R Z7560 u24 24) u88 88) u122 122),(R u15 Z737 15)⟩,⟨Z1808,(R Z5075 u22 22),Z1808,Z1808⟩,⟨(R u113 Z2624 113),(R Z5865 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R (R Z6800 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R (R (R Z6805 u24 24) u88 88) u122 122),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),Z4328,(R (R (R Z7565 u24 24) u88 88) u122 122),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R Z5082 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),Z5958,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3745,(R (R (R Z6958 u24 24) u88 88) u122 122),Z194⟩,⟨Z979,Z4624,Z7843,Z979⟩,⟨Z2084,Z5236,Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z6130,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4004,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u104 Z383 104)⟩,⟨(R u90 Z1267 90),(R Z4794 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2212,(R Z5370 u22 22),Z2212,Z2212⟩,⟨(R u63 Z3140 63),(R (R Z6363 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z587,(R Z4174 u112 112),(R (R Z7407 u24 24) u88 88),Z587⟩,⟨(R u90 Z1531 90),(R Z4953 u76 76),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u102 Z2392 102),(R Z5639 u112 112),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3273 63),(R Z6628 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z6844,(R u65 Z32 65)⟩,⟨(R u15 Z761 15),Z4426,(R Z7657 u92 92),(R u15 Z761 15)⟩,⟨Z1871,(R Z5123 u112 112),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z5998,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z258,Z3774,Z7012,Z258⟩,⟨Z1038,Z4676,Z1038,Z1038⟩,⟨Z2130,Z5261,Z2130,Z2130⟩,⟨(R Z2907 u88 88),(R Z6176 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4040,(R (R Z7227 u82 82) u92 92),(R u65 Z446 65)⟩,⟨Z1350,Z4853,Z1350,Z1350⟩,⟨(R u36 Z2244 36),(R Z5411 u22 22),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3194,Z6412,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4212,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u79 Z658 79)⟩,⟨Z1550,(R Z4990 u76 76),Z1550,Z1550⟩,⟨(R u49 Z2510 49),(R Z5698 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,Z6713,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R Z6884 u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4486,(R Z7711 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5174 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6036 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3848,(R (R Z7087 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1074,Z4726,Z1074,Z1074⟩,⟨Z2147,(R Z5307 u112 112),Z2147,Z2147⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6204 u82 82),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z492,(R Z4079 u76 76),(R Z7255 u82 82),Z492⟩,⟨Z1402,(R Z4908 u76 76),Z1402,Z1402⟩,⟨Z2319,Z5456,Z2319,Z2319⟩,⟨Z3227,Z6496,Z3227,Z3227⟩⟩,⟨⟨Z702,(R Z4255 u22 22),(R (R Z7523 u24 24) u88 88),Z702⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5036 u76 76),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2535 113),Z5744,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,Z6743,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3703,(R Z6913 u82 82),Z139⟩,⟨Z949,Z4533,(R Z7767 u122 122),Z949⟩,⟨Z1990,(R Z5200 u22 22),Z1990,Z1990⟩,⟨(R u102 Z2798 102),Z6087,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3911 u22 22),Z7132,(R u79 Z331 79)⟩,⟨Z1155,Z4767,Z1155,Z1155⟩,⟨Z2169,(R Z5345 u22 22),Z2169,Z2169⟩,⟨(R u127 Z3057 127),(R (R Z6240 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4125 u22 22),(R (R Z7309 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1490,(R Z4930 u76 76),Z1490,Z1490⟩,⟨Z2352,(R Z5505 u112 112),Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z6571,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z722,(R (R Z4298 u22 22) u112 112),(R (R Z7542 u24 24) u88 88),Z722⟩,⟨(R u102 Z1755 102),Z5058,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2570 113),(R Z5843 u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,Z6773,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,(R Z6821 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z4353 u112 112),(R Z7639 u92 92),(R u79 Z748 79)⟩,⟨(R u36 Z1826 36),(R Z5087 u22 22),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2666 36),(R Z5964 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R Z6974 u92 92),(R u1 Z213 1)⟩,⟨Z986,(R Z4634 u112 112),(R Z7850 u122 122),Z986⟩,⟨Z2096,(R Z5243 u112 112),Z2096,Z2096⟩,⟨Z2859,Z6136,Z2859,Z2859⟩⟩,⟨⟨(R u104 Z397 104),Z4008,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u104 Z397 104)⟩,⟨Z1280,Z4801,Z1280,Z1280⟩,⟨Z2219,(R Z5394 u22 22),Z2219,Z2219⟩,⟨(R u127 Z3154 127),(R (R Z6386 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z591,Z4186,(R Z7430 u92 92),Z591⟩,⟨Z1535,(R Z4959 u76 76),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5651,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),Z6668,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,Z6851,(R u1 Z37 1)⟩,⟨(R u15 Z765 15),Z4444,(R Z7674 u92 92),(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),(R Z5134 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2732 113),Z6008,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3814,Z7032,(R (R Z272 u22 22) u38 38)⟩,⟨Z1052,Z4684,Z1052,Z1052⟩,⟨Z2135,Z5265,Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z6184 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4052 u76 76),(R (R Z7234 u82 82) u92 92),(R u65 Z452 65)⟩,⟨Z1362,Z4858,Z1362,Z1362⟩,⟨(R u36 Z2251 36),Z5431,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3198,(R Z6455 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z671,Z4228,(R (R (R Z7508 u24 24) u88 88) u92 92),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4999 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z5727,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3376,Z6720,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,Z6891,(R u1 Z90 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4496,Z7738,(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1957 102),Z5180,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2782 102),(R Z6056 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3866,(R (R Z7092 u24 24) u88 88),(R u102 Z292 102)⟩,⟨Z1112,(R (R Z4735 u22 22) u76 76),Z1112,Z1112⟩,⟨Z2151,(R Z5315 u22 22),Z2151,Z2151⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z6215 u82 82),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4094 u76 76),(R (R Z7264 u82 82) u122 122),(R u90 Z504 90)⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z4914 u76 76),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2331,Z5461,Z2331,Z2331⟩,⟨(R u63 Z3233 63),Z6536,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z707,(R Z4268 u22 22),(R (R Z7528 u24 24) u88 88),Z707⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5041 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z5751,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R (R Z6752 u82 82) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z158,Z3710,(R (R Z6918 u24 24) u88 88),Z158⟩,⟨Z960,(R Z4537 u112 112),Z7788,Z960⟩,⟨(R u104 Z2004 104),(R (R Z5204 u22 22) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2808 63),Z6096,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3958 u112 112),Z7141,(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),Z4772,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2177,(R Z5351 u22 22),Z2177,Z2177⟩,⟨(R u124 Z3105 124),Z6272,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4130,(R (R Z7316 u24 24) u88 88),(R Z562 u76 76)⟩,⟨Z1495,(R Z4936 u76 76),Z1495,Z1495⟩,⟨Z2360,Z5595,Z2360,Z2360⟩,⟨(R u127 Z3256 127),Z6586,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4303 u22 22),(R (R Z7552 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1765,Z5066,Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z5849 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,Z6789,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,Z6829,(R u65 Z24 65)⟩,⟨(R u79 Z752 79),Z4357,(R Z7646 u92 92),(R u79 Z752 79)⟩,⟨(R u36 Z1833 36),Z5094,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u124 Z2682 124),Z5978,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,Z6986,(R u65 Z227 65)⟩,⟨Z1006,Z4646,Z1006,Z1006⟩,⟨Z2108,Z5250,Z2108,Z2108⟩,⟨(R (R Z2883 u24 24) u40 40),Z6152,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z4024,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u1 Z411 1)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z4809 u112 112),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2230,(R (R Z5399 u22 22) u112 112),Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R (R Z6394 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4191 u22 22),Z7457,(R u15 Z622 15)⟩,⟨(R u90 Z1539 90),(R Z4965 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5658,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z6683,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z6869,(R u1 Z41 1)⟩,⟨(R u79 Z786 79),(R Z4456 u112 112),(R Z7683 u92 92),(R u79 Z786 79)⟩,⟨(R u102 Z1901 102),Z5142,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2743 113),Z6022,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3828,(R Z7048 u82 82),(R u102 Z277 102)⟩,⟨Z1059,Z4698,Z1059,Z1059⟩,⟨Z2139,Z5292,Z2139,Z2139⟩,⟨(R u113 Z2952 113),(R Z6194 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z470,(R (R Z4058 u22 22) u76 76),(R Z7243 u82 82),Z470⟩,⟨Z1382,Z4886,Z1382,Z1382⟩,⟨(R u36 Z2260 36),(R Z5439 u112 112),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3212,(R Z6472 u92 92),Z3212,Z3212⟩⟩,⟨⟨Z688,(R Z4238 u112 112),(R (R Z7512 u24 24) u88 88),Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5006 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z5732,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,Z6726,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,Z6899,(R u65 Z116 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4510,Z7755,(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5186,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2789 102),Z6066,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3875,(R Z7112 u92 92),(R u15 Z302 15)⟩,⟨(R Z1126 u88 88),(R (R Z4747 u76 76) u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2155,(R Z5321 u22 22),Z2155,Z2155⟩,⟨(R u63 Z3035 63),(R Z6220 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4106 u76 76) u112 112),(R Z7283 u82 82),(R u15 Z513 15)⟩,⟨Z1470,(R Z4918 u76 76),Z1470,Z1470⟩,⟨Z2342,(R Z5490 u112 112),Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z6548,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z711,(R Z4282 u22 22),(R (R Z7533 u24 24) u88 88),Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5046 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),(R Z5828 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,(R Z6758 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z173,Z3722,(R (R Z6949 u24 24) u88 88),Z173⟩,⟨Z966,Z4541,Z7804,Z966⟩,⟨(R u104 Z2010 104),Z5210,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2824 63),(R Z6103 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z349,Z3980,Z7163,Z349⟩,⟨Z1181,Z4781,Z1181,Z1181⟩,⟨(R Z2186 u122 122),(R (R Z5359 u22 22) u112 112),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u124 (R (R Z3120 u92 92) u122 122) 124),(R (R Z6294 u24 24) u88 88),(R u124 (R (R Z3120 u92 92) u122 122) 124),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩⟩,⟨⟨Z577,Z4144,(R Z7341 u92 92),Z577⟩,⟨Z1500,(R (R Z4941 u22 22) u76 76),Z1500,Z1500⟩,⟨(R Z2369 u38 38),(R Z5604 u112 112),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3260 127),(R Z6600 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4318,(R (R Z7557 u24 24) u88 88),(R u15 Z734 15)⟩,⟨(R u36 Z1774 36),Z5070,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2621 113),(R Z5857 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R (R Z6796 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z6839,(R u65 Z28 65)⟩,⟨(R u79 Z757 79),Z4366,(R (R Z7651 u92 92) u122 122),(R u79 Z757 79)⟩,⟨(R (R u36 Z1840 36) u40 40),Z5099,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u124 Z2691 124),Z5990,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,Z6999,(R u65 Z239 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4660 u112 112),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2115,(R Z5254 u112 112),Z2115,Z2115⟩,⟨(R u104 Z2891 104),(R Z6166 u122 122),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z434 65)⟩,⟨Z1341,Z4838,Z1341,Z1341⟩,⟨Z2240,(R Z5405 u22 22),Z2240,Z2240⟩,⟨Z3182,(R (R (R Z6398 u24 24) u88 88) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),Z4208,(R (R Z7497 u24 24) u88 88),(R u79 Z647 79)⟩,⟨(R u90 Z1543 90),(R Z4984 u76 76),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R Z2476 u40 40),(R Z5689 u112 112),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3321,Z6691,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z6876,(R u1 Z45 1)⟩,⟨Z811,Z4468,Z7693,Z811⟩,⟨Z1911,Z5147,Z1911,Z1911⟩,⟨Z2753,(R Z6028 u122 122),Z2753,Z2753⟩⟩,⟨⟨Z284,Z3832,(R (R (R Z7083 u24 24) u88 88) u92 92),Z284⟩,⟨Z1069,(R Z4710 u112 112),Z1069,Z1069⟩,⟨Z2143,(R Z5299 u112 112),Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R Z6199 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4072 u76 76),(R Z7251 u82 82),(R Z483 u26 26)⟩,⟨(R Z1392 u92 92),(R Z4900 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2300,Z5447,Z2300,Z2300⟩,⟨Z3219,(R Z6487 u92 92),Z3219,Z3219⟩⟩,⟨⟨Z692,Z4250,(R (R Z7519 u24 24) u88 88),Z692⟩,⟨Z1629,(R Z5011 u76 76),Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z5737,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z6734 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R Z6908 u82 82),(R u65 Z127 65)⟩,⟨Z940,Z4525,Z7761,Z940⟩,⟨(R u102 Z1969 102),(R Z5193 u22 22),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2794,Z6078,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z315 15),Z3881,Z7118,(R u15 Z315 15)⟩,⟨(R Z1150 u24 24),Z4753,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2163,(R Z5326 u22 22),Z2163,Z2163⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6228 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4118 u76 76),(R Z7290 u82 82),(R u15 Z524 15)⟩,⟨Z1480,(R Z4924 u76 76),Z1480,Z1480⟩,⟨Z2347,Z5498,Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z6563,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,(R Z4288 u22 22),(R (R Z7537 u24 24) u88 88),Z718⟩,⟨Z1712,(R (R Z5051 u76 76) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z5838,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z6762 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3737,(R (R Z6954 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z972,Z4549,Z7813,Z972⟩,⟨(R u104 Z2066 104),(R Z5218 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2840 127),(R (R Z6114 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3990,(R (R Z7176 u82 82) u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1260 u26 26),(R Z4787 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2197,(R Z5366 u22 22),Z2197,Z2197⟩,⟨Z3124,(R Z6348 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z582,Z4164,(R (R Z7401 u24 24) u88 88),Z582⟩,⟨Z1516,(R (R Z4947 u22 22) u76 76),Z1516,Z1516⟩,⟨(R u102 Z2382 102),Z5629,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),Z6614,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4323,(R (R Z7561 u24 24) u88 88),(R u15 Z739 15)⟩,⟨Z1809,(R Z5076 u22 22),Z1809,Z1809⟩,⟨(R u113 Z2632 113),Z5867,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R (R Z6801 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R Z6818 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z745 79),Z4340,(R (R (R Z7566 u24 24) u88 88) u122 122),(R u79 Z745 79)⟩,⟨(R u36 Z1820 36),(R Z5083 u22 22),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2647,Z5960,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z195 1),Z3746,(R Z6971 u92 92),(R u1 Z195 1)⟩,⟨Z980,Z4626,(R Z7845 u122 122),Z980⟩,⟨Z2087,Z5239,Z2087,Z2087⟩,⟨(R u127 Z2850 127),Z6131,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4005,(R Z7192 u82 82),(R u104 Z386 104)⟩,⟨(R u90 Z1268 90),(R (R Z4795 u22 22) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2214,(R Z5372 u22 22),Z2214,Z2214⟩,⟨(R u127 Z3151 127),(R (R Z6364 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z588,(R Z4176 u112 112),(R (R (R Z7410 u24 24) u88 88) u122 122),Z588⟩,⟨(R u90 Z1532 90),(R Z4954 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u102 Z2394 102),Z5640,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3274 63),Z6656,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z6845,(R u65 Z34 65)⟩,⟨(R u15 Z762 15),Z4428,(R (R Z7659 u92 92) u122 122),(R u15 Z762 15)⟩,⟨Z1891,Z5124,Z1891,Z1891⟩,⟨(R u49 Z2719 49),Z5999,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3794,Z7022,(R Z269 u38 38)⟩,⟨(R Z1046 u22 22),(R Z4678 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2131,Z5262,Z2131,Z2131⟩,⟨Z2912,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R (R Z7228 u82 82) u92 92),(R u65 Z447 65)⟩,⟨Z1356,Z4854,Z1356,Z1356⟩,⟨Z2246,(R (R Z5412 u22 22) u112 112),Z2246,Z2246⟩,⟨Z3195,Z6426,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4224,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4991 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),(R Z5702 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,(R Z6714 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R (R Z6887 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4488,(R Z7726 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5175,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6046 u24 24) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3849,(R (R Z7089 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1075,Z4728,Z1075,Z1075⟩,⟨Z2148,(R Z5309 u112 112),Z2148,Z2148⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z6210 u82 82),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4080 u76 76),(R (R Z7256 u82 82) u122 122),(R u90 Z495 90)⟩,⟨Z1411,(R Z4909 u76 76),Z1411,Z1411⟩,⟨Z2326,Z5457,Z2326,Z2326⟩,⟨(R Z3228 u122 122),Z6512,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z703,(R Z4256 u22 22),(R (R Z7525 u24 24) u88 88),Z703⟩,⟨(R Z1656 u88 88),(R Z5037 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2536 113),Z5746,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,Z6744,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3704,(R Z6914 u82 82),Z141⟩,⟨Z950,Z4534,(R Z7768 u122 122),Z950⟩,⟨(R Z1998 u40 40),(R Z5201 u22 22),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u102 Z2799 102),Z6091,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3930,Z7133,(R u79 Z334 79)⟩,⟨Z1167,(R Z4768 u22 22),Z1167,Z1167⟩,⟨Z2171,(R Z5346 u22 22),Z2171,Z2171⟩,⟨(R u127 Z3061 127),Z6256,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4126 u22 22),(R (R Z7310 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1491,(R Z4931 u76 76),Z1491,Z1491⟩,⟨Z2354,Z5507,Z2354,Z2354⟩,⟨(R u127 Z3253 127),Z6578,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z723,(R (R Z4300 u22 22) u112 112),(R (R Z7543 u24 24) u88 88),Z723⟩,⟨(R u102 Z1756 102),Z5060,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2573 113),Z5844,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z6776,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z6825 u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R Z4354 u112 112),(R (R Z7642 u92 92) u122 122),(R u79 Z749 79)⟩,⟨(R u36 Z1827 36),Z5089,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2669 u60 60),Z5972,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R Z6978 u92 92),(R u65 Z221 65)⟩,⟨Z990,(R Z4636 u112 112),Z990,Z990⟩,⟨Z2102,Z5244,Z2102,Z2102⟩,⟨(R Z2880 u40 40),Z6139,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z400 u88 88),Z4018,(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z400 u88 88)⟩,⟨Z1287,Z4802,Z1287,Z1287⟩,⟨Z2223,(R Z5396 u22 22),Z2223,Z2223⟩,⟨(R u127 Z3162 127),(R (R Z6387 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4188,(R (R Z7433 u92 92) u122 122),Z618⟩,⟨Z1536,(R Z4960 u76 76),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5655,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6670 u122 122),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z6853,(R u1 Z38 1)⟩,⟨(R u15 Z766 15),Z4448,(R (R Z7677 u92 92) u122 122),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),Z5135,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2733 113),Z6012,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3817,(R (R (R Z7039 u24 24) u82 82) u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1053,Z4692,Z1053,Z1053⟩,⟨Z2136,Z5267,Z2136,Z2136⟩,⟨(R u49 Z2921 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,(R Z4053 u76 76),(R (R Z7235 u82 82) u92 92),Z459⟩,⟨Z1364,(R Z4879 u112 112),Z1364,Z1364⟩,⟨(R u36 Z2253 36),Z5432,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3200,(R Z6456 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z676,Z4232,(R (R (R Z7509 u24 24) u88 88) u92 92),Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5001 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),(R Z5728 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z6721,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z6893,(R u1 Z91 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4498 u112 112),Z7739,(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5182,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2783,Z6059,Z2783,Z2783⟩⟩,⟨⟨(R u102 Z293 102),Z3868,(R (R Z7093 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4740 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2152,(R Z5316 u22 22),Z2152,Z2152⟩,⟨Z3018,(R Z6216 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z505 90),(R Z4096 u76 76),(R Z7267 u82 82),(R u90 Z505 90)⟩,⟨Z1447,(R Z4915 u76 76),Z1447,Z1447⟩,⟨Z2338,Z5463,Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z6539,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,(R Z4270 u22 22),(R (R Z7529 u24 24) u88 88),Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R Z5819 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3439,(R Z6754 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3716,(R Z6934 u92 92),(R u36 Z159 36)⟩,⟨Z961,(R Z4538 u112 112),Z7789,Z961⟩,⟨(R u104 Z2006 104),(R Z5205 u22 22),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2811 63),(R Z6098 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3962,Z7158,(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z4773,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2180,(R Z5352 u22 22),Z2180,Z2180⟩,⟨(R u124 Z3114 124),Z6276,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z568,Z4132,(R (R Z7317 u24 24) u88 88),Z568⟩,⟨Z1496,(R (R Z4937 u22 22) u76 76),Z1496,Z1496⟩,⟨Z2361,Z5601,Z2361,Z2361⟩,⟨(R u127 Z3257 127),Z6587,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4304 u22 22),(R (R Z7553 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R u36 Z1770 36),Z5067,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2608 49),Z5851,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R (R Z6793 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z6830,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),Z4358,(R Z7647 u92 92),(R u79 Z753 79)⟩,⟨(R u36 Z1834 36),Z5096,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u124 Z2684 124),Z5980,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z6996,(R u65 Z232 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4648,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2110,Z5251,Z2110,Z2110⟩,⟨(R (R Z2884 u24 24) u40 40),Z6155,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z4026,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u1 Z414 1)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),Z4810,(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩,⟨Z2236,(R Z5400 u22 22),Z2236,Z2236⟩,⟨(R u127 Z3166 127),(R (R Z6395 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4192 u22 22),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u15 Z634 15)⟩,⟨Z1540,(R Z4979 u76 76),Z1540,Z1540⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5659 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z6684,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z6870,(R u1 Z42 1)⟩,⟨(R u79 Z787 79),Z4458,(R (R Z7684 u92 92) u122 122),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),Z5143,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),Z6023,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z281,Z3829,(R Z7049 u82 82),Z281⟩,⟨Z1063,Z4700,Z1063,Z1063⟩,⟨Z2140,(R Z5294 u112 112),Z2140,Z2140⟩,⟨(R u113 Z2953 113),(R Z6195 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,(R (R Z4060 u22 22) u76 76),(R Z7244 u82 82),Z472⟩,⟨(R Z1388 u92 92),Z4888,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u124 Z2271 124),Z5440,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3213,(R Z6474 u92 92),Z3213,Z3213⟩⟩,⟨⟨Z689,(R Z4239 u112 112),(R (R Z7513 u24 24) u88 88),Z689⟩,⟨Z1606,(R Z5007 u76 76),Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z5733,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,Z6727,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R (R (R Z6903 u24 24) u82 82) u88 88),(R u65 Z117 65)⟩,⟨Z917,Z4512,(R Z7758 u122 122),Z917⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5187 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2790,Z6067,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z305 15),Z3878,(R Z7113 u92 92),(R u15 Z305 15)⟩,⟨(R Z1127 u82 82),(R Z4750 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2156,(R Z5322 u22 22),Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R Z6223 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4108 u76 76) u112 112),(R Z7285 u82 82),(R u15 Z517 15)⟩,⟨Z1471,(R Z4920 u76 76),Z1471,Z1471⟩,⟨Z2343,Z5491,Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z6551,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z714,(R Z4284 u22 22),(R (R Z7534 u24 24) u88 88),Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5047 u76 76) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),Z5831,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,(R Z6759 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z179,Z3724,(R (R Z6950 u24 24) u88 88),Z179⟩,⟨Z967,Z4542,Z7808,Z967⟩,⟨Z2029,Z5211,Z2029,Z2029⟩,⟨(R u63 Z2826 63),(R Z6104 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3984,(R Z7166 u122 122),Z353⟩,⟨Z1235,Z4783,Z1235,Z1235⟩,⟨(R Z2187 u122 122),(R Z5360 u22 22),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z6302 u92 92),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z579,Z4146,(R (R Z7398 u24 24) u88 88),Z579⟩,⟨Z1503,(R (R Z4944 u22 22) u76 76),Z1503,Z1503⟩,⟨(R Z2372 u38 38),Z5605,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3261 127),Z6607,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4320,(R (R Z7558 u24 24) u88 88),(R u15 Z735 15)⟩,⟨Z1785,Z5072,Z1785,Z1785⟩,⟨(R u113 Z2622 113),(R Z5859 u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,(R (R Z6797 u24 24) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,Z6840,(R u65 Z29 65)⟩,⟨Z758,Z4368,(R Z7652 u92 92),Z758⟩,⟨(R (R u36 Z1841 36) u40 40),Z5101,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R Z2696 u100 100),Z5991,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z244,Z3769,(R Z7000 u122 122),Z244⟩,⟨(R (R Z1021 u88 88) u92 92),Z4662,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2119,Z5255,Z2119,Z2119⟩,⟨(R u104 Z2897 104),(R Z6168 u122 122),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4034 u112 112),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z437 65)⟩,⟨Z1343,Z4848,Z1343,Z1343⟩,⟨Z2241,(R Z5407 u22 22),Z2241,Z2241⟩,⟨Z3185,(R (R (R Z6399 u24 24) u88 88) u122 122),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z648 79),Z4209,(R (R Z7499 u24 24) u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1544 90),(R Z4985 u76 76),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2477,Z5690,Z2477,Z2477⟩,⟨Z3323,Z6695,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z6877 u122 122),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4470,Z7694,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,(R Z5168 u112 112),Z1923,Z1923⟩,⟨Z2755,Z6031,Z2755,Z2755⟩⟩,⟨⟨Z285,Z3842,(R (R Z7084 u24 24) u88 88),Z285⟩,⟨Z1070,(R Z4712 u112 112),Z1070,Z1070⟩,⟨Z2144,Z5302,Z2144,Z2144⟩,⟨(R Z2961 u122 122),(R Z6200 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4076 u76 76),(R Z7252 u82 82),(R Z484 u26 26)⟩,⟨Z1393,(R Z4904 u76 76),Z1393,Z1393⟩,⟨Z2313,(R Z5450 u112 112),Z2313,Z2313⟩,⟨(R Z3224 u122 122),(R Z6488 u92 92),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z693,Z4252,(R (R Z7520 u24 24) u88 88),Z693⟩,⟨(R Z1630 u24 24),(R (R Z5032 u76 76) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),(R Z5739 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z6737,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R Z6909 u82 82),(R u65 Z128 65)⟩,⟨Z941,Z4528,(R Z7762 u122 122),Z941⟩,⟨(R u102 Z1975 102),(R Z5195 u22 22),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2795 102),Z6079,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3884,Z7123,(R u15 Z318 15)⟩,⟨(R Z1151 u24 24),Z4756,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2164,(R Z5340 u22 22),Z2164,Z2164⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6230 u82 82) u122 122),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4120 u76 76),(R (R Z7291 u82 82) u122 122),(R u15 Z525 15)⟩,⟨Z1481,(R Z4925 u76 76),Z1481,Z1481⟩,⟨Z2348,(R Z5499 u112 112),Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z6564,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z719,(R Z4290 u22 22),(R (R (R Z7538 u24 24) u88 88) u122 122),Z719⟩,⟨(R u36 Z1726 36),(R (R Z5053 u76 76) u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2550 49),(R Z5839 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R (R Z6763 u82 82) u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3738,(R (R Z6955 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z973,Z4550,Z7833,Z973⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5219,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2841 127),Z6120,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3992,(R Z7183 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),(R Z4788 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2198,(R Z5367 u22 22),Z2198,Z2198⟩,⟨(R u63 Z3127 63),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z584,Z4168,(R (R Z7402 u24 24) u88 88),Z584⟩,⟨(R u90 Z1527 90),(R (R (R Z4948 u22 22) u76 76) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u102 Z2383 102),(R Z5634 u112 112),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3267 63),Z6615,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4325,(R (R Z7562 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R Z5077 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),(R Z5870 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,(R (R Z6802 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38372 ok38372)

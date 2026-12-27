import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s23083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113260167282716) (lf 57349) (lf 57349)) (node (lf 7852171285) (lf 122609103093802) (lf 7852171285) (lf 7852171285)) (node (lf 121510733373595) (lf 8117459186528457113620) (lf 121510733373595) (lf 121510733373595)) (lf 9482761497348356702400)) (node (node (lf 13624369291) (lf 7600923348458071916596) (lf 13624369291) (lf 13624369291)) (node (lf 1564735) (lf 1004423676470984774) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 972892974139195434) (lf 16443547845) (lf 16443547845)) (lf 3227975)) (node (node (lf 963870385950048390) (lf 122608834625599) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 110514207752328) (lf 666607514460258312) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577880275) (lf 990900775847329862) (lf 16577880275) (lf 16577880275)) (lf 3187075)) (node (node (lf 1368103) (lf 122610042732556) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113170) (lf 97863783038988) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8389615707) (lf 1523770))) (node (node (node (lf 1409359877) (lf 8855364982673246896156) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 1004418177570586674) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 990873289130475540) (lf 68725718605853) (lf 68725718605853)) (lf 3326221)) (node (node (lf 9731956871) (lf 9298140896832749518900) (lf 9731956871) (lf 9731956871)) (node (lf 2105537) (lf 115454224498751) (lf 2105537) (lf 2105537)) (node (lf 8121098313) (lf 97863783284786) (lf 8121098313) (lf 8121098313)) (lf 3260753)) (node (node (lf 15944730714125) (lf 882780300131205128) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206509461643) (lf 1098953083654062088) (lf 129206509461643) (lf 129206509461643)) (node (lf 136905641320629) (lf 134148204101712) (lf 136905641320629) (lf 136905641320629)) (lf 7379400270195359711248)) (node (node (lf 1342130966160039946) (lf 882786897200971796) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7852466197) (lf 108858899480588) (lf 7852466197) (lf 7852466197)) (lf 14020102025499227619420) (lf 113261777895476))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (node (lf 11511308769138242404404) (lf 990896933730746424) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1826911) (lf 945847186716491814) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 3422724115) (lf 8265069196502723313736) (lf 3422724115) (lf 3422724115)) (node (lf 127008023060679) (lf 972892981051457618) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441600868458) (lf 909828287046959160) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3375457)) (node (node (lf 1319067) (lf 105012488142856) (lf 1319067) (lf 1319067)) (node (lf 1071978770998050958) (lf 7969885227341442498568) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 7986667575) (lf 9150422809263519252496)) (node (node (lf 1974465) (lf 81371108990996) (lf 1974465) (lf 1974465)) (node (lf 8191327264458147414166) (lf 7231871355800711905300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105583) (lf 119859653066816))) (node (node (node (lf 9740205138888510980100) (lf 119860189937736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11585104751532957843482) (lf 107764958199876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345474209) (lf 101162317971498) (lf 141302345474209) (lf 141302345474209)) (lf 3391803)) (node (node (lf 1946329107) (lf 9150666037728258162766) (lf 1946329107) (lf 1946329107)) (node (lf 4899528713) (lf 1098997069152944216) (lf 4899528713) (lf 4899528713)) (node (lf 16040714415) (lf 945863679390908484) (lf 16040714415) (lf 16040714415)) (lf 3342697)) (node (node (lf 2214830097) (lf 107758515421196) (lf 2214830097) (lf 2214830097)) (node (lf 12396716473473078722576) (lf 882786895388639244) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 113643749955258445950812216) (lf 8855446040869469945872)) (node (node (lf 133603213631667) (lf 105014501179430) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709622509769) (lf 9002812830075578630164) (lf 123709622509769) (lf 123709622509769)) (lf 8658067553) (lf 138552290541646)))) (node (node (node (node (lf 155655) (lf 138548935098396) (lf 155655) (lf 155655)) (node (lf 12148170901) (lf 122609640030250) (lf 12148170901) (lf 12148170901)) (node (lf 138003407855771) (lf 945837291111841812) (lf 138003407855771) (lf 138003407855771)) (lf 3285391)) (node (node (lf 1206973497100812292) (lf 8855301945472603127860) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1581247) (lf 1099000917913403462) (lf 1581247) (lf 1581247)) (node (lf 843847) (lf 828760193340211250) (lf 843847) (lf 843847)) (lf 3162443)) (node (node (lf 6107144219) (lf 105012487356424) (lf 6107144219) (lf 6107144219)) (node (lf 58829174300683) (lf 7748299118475156291592) (lf 58829174300683) (lf 58829174300683)) (node (lf 16309182643) (lf 990900776921169990) (lf 16309182643) (lf 16309182643)) (lf 3416479)) (node (node (lf 56628540137479) (lf 12818677772) (lf 56628540137479) (lf 56628540137479)) (node (lf 5973368853) (lf 909828284765110284) (lf 5973368853) (lf 5973368853)) (lf 16980599019) (lf 1753174))) (node (node (node (lf 106501) (lf 9298140883638609985564) (lf 106501) (lf 106501)) (node (lf 100617327796375) (lf 1004423675128807474) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 801731998506172454) (lf 8389369885) (lf 8389369885)) (lf 3293461)) (node (node (lf 13892706443) (lf 9150449851752004452406) (lf 13892706443) (lf 13892706443)) (node (lf 13490495621) (lf 118760074313808) (lf 13490495621) (lf 13490495621)) (node (lf 197920146899016) (lf 7305793459875714990136) (lf 197920146899016) (lf 197920146899016)) (lf 3277139)) (node (node (lf 10478164982626875817996) (lf 909801897895477256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1802442) (lf 7231952413996934955016) (lf 1802442) (lf 1802442)) (node (lf 136905641205941) (lf 9003002015344788996178) (lf 136905641205941) (lf 136905641205941)) (lf 9150287701274697891856)) (node (node (lf 61026049810471) (lf 909808494965243924) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852302357) (lf 118753162035212) (lf 7852302357) (lf 7852302357)) (lf 16980599005) (lf 136351522422836))) (node (node (node (lf 11208302727) (lf 109963377180726) (lf 11208302727) (lf 11208302727)) (node (lf 136902151184567) (lf 1004411581708681284) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 1098969576328790054) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 5570453523) (lf 8855419050058031251528) (lf 5570453523) (lf 5570453523)) (node (lf 1035945575865450695) (lf 990907373118521426) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1957999) (lf 990893079265935416) (lf 1957999) (lf 1957999)) (lf 3490145)) (node (node (lf 1826977) (lf 1098953083654496264) (lf 1826977) (lf 1826977)) (node (lf 44535523123217) (lf 972852292208951304) (lf 44535523123217) (lf 44535523123217)) (lf 16712130743) (lf 8043681215233716191248)) (node (node (lf 32439150206995) (lf 105014500868134) (lf 32439150206995) (lf 32439150206995)) (node (lf 1777753) (lf 801722100888190996) (lf 1777753) (lf 1777753)) (lf 2056431) (lf 113263120072776))) (node (node (node (lf 110510650499207) (lf 138552290541646) (lf 110510650499207) (lf 110510650499207)) (node (lf 1126004372998078618) (lf 1098986069003329604) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564909216) (lf 107759387836458) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408193)) (node (node (lf 810733704834072708) (lf 9150566962934502342742) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5973286981) (lf 120953527591004) (lf 5973286981) (lf 5973286981)) (node (lf 8657969261) (lf 1098986069003206724) (lf 8657969261) (lf 8657969261)) (lf 3260781)) (node (node (lf 6509830161) (lf 122608834625548) (lf 6509830161) (lf 6509830161)) (node (lf 5839151123) (lf 990873288056143884) (lf 5839151123) (lf 5839151123)) (lf 141303956283609) (lf 1277980)) (node (node (lf 1089973376486105234) (lf 105014501408806) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1117015867454570696) (lf 7748461254658811691028) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8657969249) (lf 136353804124246)))) (node (node (node (node (lf 1138821) (lf 7084369465202851627036) (lf 1138821) (lf 1138821)) (node (lf 16443187381) (lf 134155384815658) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029609626) (lf 1098959680724140052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 1171471) (lf 8043681235024925491252) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 972888583004946506) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 882803388868755506) (lf 6912794663) (lf 6912794663)) (lf 3293515)) (node (node (lf 14698127515) (lf 666607518017028104) (lf 14698127515) (lf 14698127515)) (node (lf 1486246157188947978) (lf 6789149491433807593480) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 8121131123) (lf 972892974139195472) (lf 8121131123) (lf 8121131123)) (lf 3506559)) (node (node (lf 100617059360903) (lf 134148203995148) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852417093) (lf 101162317971468) (lf 7852417093) (lf 7852417093)) (lf 16846315707) (lf 2031736))) (node (node (node (lf 565253) (lf 117659421818926) (lf 565253) (lf 565253)) (node (lf 9076653869361651826838) (lf 882810542673657912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 7969822193439333613606) (lf 123709890977949) (lf 123709890977949)) (lf 3490077)) (node (node (lf 1187857) (lf 8855337980866691924032) (lf 1187857) (lf 1187857)) (node (lf 47834058006599) (lf 120952655151184) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 882806689282687032) (lf 7315742795) (lf 7315742795)) (lf 3424599)) (node (node (lf 10805813397) (lf 122604673957896) (lf 10805813397) (lf 10805813397)) (node (lf 100949364644900102929465358) (lf 7969822176946659196936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135043461982863540) (lf 123154966773776)) (node (node (lf 16040452263) (lf 122605479264276) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587207) (lf 972892974139195404) (lf 48934106587207) (lf 48934106587207)) (lf 16980549853) (lf 119858981978166))) (node (node (node (lf 11208417415) (lf 113262583201856) (lf 11208417415) (lf 11208417415)) (node (lf 1116998273120780468) (lf 107758515519556) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827023) (lf 909824986230177834) (lf 1827023) (lf 1827023)) (lf 3522863)) (node (node (lf 14161191059) (lf 8265105228598277226574) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575865442438) (lf 1098993765584724050) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194347) (lf 9002956965054864048184) (lf 16175194347) (lf 16175194347)) (lf 3195235)) (node (node (lf 1826971) (lf 122605478772748) (lf 1826971) (lf 1826971)) (node (lf 62128917192777) (lf 8117513223126915891208) (lf 62128917192777) (lf 62128917192777)) (lf 16577781943) (lf 8043708236831480463376)) (node (node (lf 11289920813158069854226) (lf 1004403883113906214) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53332287348809) (lf 990873288056324116) (lf 53332287348809) (lf 53332287348809)) (lf 2023647) (lf 131954818023496))) (node (node (node (lf 900799099506311300) (lf 138555109113976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2072763) (lf 108864469598278) (lf 2072763) (lf 2072763)) (node (lf 194621209395302) (lf 972888576092618794) (lf 194621209395302) (lf 194621209395302)) (lf 3547567)) (node (node (lf 810733704834072708) (lf 8855446081551400173658) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 48933703852041) (lf 1099000919389798492) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852679251) (lf 9002956971651933814852) (lf 7852679251) (lf 7852679251)) (lf 3482023)) (node (node (lf 15100813457) (lf 12818448396) (lf 15100813457) (lf 15100813457)) (node (lf 63228026183699) (lf 91264834125836) (lf 63228026183699) (lf 63228026183699)) (lf 1153058410315284696) (lf 113260167282716)) (node (node (lf 31339638579221) (lf 105015306240042) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354476007624) (lf 882786896194338836) (lf 136354476007624) (lf 136354476007624)) (lf 17249050865) (lf 138553095848026)))) (node (node (node (node (lf 1204363) (lf 8043681221830785957916) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 1004410480989077554) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 9002956945263654748180) (lf 68725987057755) (lf 68725987057755)) (lf 3326217)) (node (node (lf 5301739535) (lf 8265069185507607035956) (lf 5301739535) (lf 5301739535)) (node (lf 1441222253865320480) (lf 111057922941002) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577781927) (lf 909824986633027634) (lf 16577781927) (lf 16577781927)) (lf 3490127)) (node (node (lf 14698111115) (lf 105012487602184) (lf 14698111115) (lf 14698111115)) (node (lf 13893197963) (lf 882780298319052808) (lf 13893197963) (lf 13893197963)) (node (lf 8121131061) (lf 118754504278096) (lf 8121131061) (lf 8121131061)) (lf 98965710602256)) (node (node (lf 126455515504774) (lf 122605478952980) (lf 126455515504774) (lf 126455515504774)) (node (lf 7852499033) (lf 107759387836428) (lf 7852499033) (lf 7852499033)) (lf 2072701) (lf 136351119769646))) (node (node (node (lf 107762072748165) (lf 109963242962996) (lf 107762072748165) (lf 107762072748165)) (node (lf 66524279136309) (lf 101161445752888) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 7969876236634862157862) (lf 15101304989) (lf 15101304989)) (lf 3178789)) (node (node (lf 9731956873) (lf 8265123235300205346880) (lf 9731956873) (lf 9731956873)) (node (lf 12027736550504451858438) (lf 14966161488) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16846250187) (lf 891813888537444408) (lf 16846250187) (lf 16846250187)) (lf 3490139)) (node (node (lf 990879889489084564) (lf 1004421473286946824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131405532717199) (lf 7305793433487435923464) (lf 131405532717199) (lf 131405532717199)) (lf 2023543) (lf 7896017190651223769104)) (node (node (lf 1581231) (lf 972858889748545556) (lf 1581231) (lf 1581231)) (node (lf 135804250415303) (lf 118754504278028) (lf 135804250415303) (lf 135804250415303)) (lf 974943) (lf 136351925076026))) (node (node (node (lf 1122313) (lf 131954281152576) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 1004418178778546244) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 909828284765110314) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309875)) (node (node (lf 14161240211) (lf 9298140911126400680014) (lf 14161240211) (lf 14161240211)) (node (lf 40136939708425) (lf 1004423677678944344) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 1098979471933669432) (lf 16040943823) (lf 16040943823)) (lf 3178857)) (node (node (lf 1564815) (lf 105015306240012) (lf 1564815) (lf 1564815)) (node (lf 12396716473473078771784) (lf 9003001974662858768392) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8658034805) (lf 8265123208911926280208)) (node (node (lf 133602945179827) (lf 1004411579695415334) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120967257) (lf 7305712375291212873748) (lf 8120967257) (lf 8120967257)) (lf 9445859000902036996286) (lf 119860592590926))) (node (node (node (lf 1138699) (lf 7379517383576880857140) (lf 1138699) (lf 1138699)) (node (lf 1482909) (lf 1004418178912763974) (lf 1482909) (lf 1482909)) (node (lf 1925351) (lf 118753162035242) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 14429642899) (lf 9298239996915272777818) (lf 14429642899) (lf 14429642899)) (node (lf 110514274869385) (lf 666607512983797768) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577896691) (lf 9003002007648207601732) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 2392116) (lf 115455096930316) (lf 2392116) (lf 2392116)) (node (lf 133055538446547) (lf 111055640805388) (lf 133055538446547) (lf 133055538446547)) (lf 1153058410315055288) (lf 138548935098396)) (node (node (lf 64324987412501) (lf 122608700391466) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 882786898073387028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249018049) (lf 136355548954736))))) (node (node (node (node (node (lf 90117) (lf 123155772080156) (lf 90117) (lf 90117)) (node (lf 12416622771) (lf 12818448426) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139035) (lf 891794097328144404) (lf 138003542139035) (lf 138003542139035)) (lf 3162371)) (node (node (lf 111061010333835) (lf 7896071253637961613364) (lf 111061010333835) (lf 111061010333835)) (node (lf 532543) (lf 108858899685446) (lf 532543) (lf 532543)) (node (lf 16376438980) (lf 990910671452045354) (lf 16376438980) (lf 16376438980)) (lf 3260743)) (node (node (lf 1269787) (lf 118760074371160) (lf 1269787) (lf 1269787)) (node (lf 118760746303624) (lf 6567707497755597504520) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577880243) (lf 108858899562566) (lf 16577880243) (lf 16577880243)) (lf 3219847)) (node (node (lf 30239724199943) (lf 120959097602060) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241853523) (lf 1098976173398310924) (lf 6241853523) (lf 6241853523)) (lf 8389615675) (lf 1572928))) (node (node (node (lf 73733) (lf 8265105201110486532124) (lf 73733) (lf 73733)) (node (lf 101717107957911) (lf 972882534818578482) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 1098959680724369428) (lf 8389402717) (lf 8389402717)) (lf 3457297)) (node (node (lf 11745239183) (lf 8855446060660679245876) (lf 11745239183) (lf 11745239183)) (node (lf 1613893) (lf 115461539381328) (lf 1613893) (lf 1613893)) (node (lf 1621361844068073544) (lf 1098976173398556722) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3293521)) (node (node (lf 18143888187405) (lf 1004410478170505224) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053962173398212746) (lf 801715505831755784) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104664576181) (lf 8117540285406610391122) (lf 139104664576181) (lf 139104664576181)) (lf 8043483056850111528976)) (node (node (lf 1342130966965346314) (lf 1004410478975811604) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 7852499013) (lf 111056043720716) (lf 7852499013) (lf 7852499013)) (lf 14020102025499227553884) (lf 117659824472116))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (node (lf 11511308769138242404404) (lf 105015709368376) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 794719) (lf 972868784883367974) (lf 794719) (lf 794719)) (lf 3326245)) (node (node (lf 5570207763) (lf 8855365006862502707272) (lf 5570207763) (lf 5570207763)) (node (lf 118210990497927) (lf 972892974609006674) (lf 118210990497927) (lf 118210990497927)) (node (lf 200118633341034) (lf 9002920936257845018680) (lf 200118633341034) (lf 200118633341034)) (lf 3408225)) (node (node (lf 1319063) (lf 74774039224328) (lf 1319063) (lf 1319063)) (node (lf 1071978770998018190) (lf 891787500258377736) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130803) (lf 8855301925681393827856)) (node (node (lf 1974417) (lf 122605479493652) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571222) (lf 747678907372978196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105567) (lf 123158187999296))) (node (node (node (lf 1188989884648439812) (lf 123158724870216) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12550824091) (lf 107759388057668) (lf 12550824091) (lf 12550824091)) (node (lf 1153045214564942040) (lf 1098979471933243434) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506491)) (node (node (lf 3556941843) (lf 9298239990318203011150) (lf 3556941843) (lf 3556941843)) (node (lf 48933703852101) (lf 1098997064119607384) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855513644349823500462) (lf 972885277557784644) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861)) (node (node (lf 4362346525) (lf 122608700391436) (lf 4362346525) (lf 4362346525)) (node (lf 1728595) (lf 81369229328396) (lf 1728595) (lf 1728595)) (lf 136905775554777) (lf 9150593946049359642640)) (node (node (lf 837769598330101906) (lf 1004418176765280294) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 136904298930391) (lf 7231952420594004721684) (lf 136904298930391) (lf 136904298930391)) (lf 8658067521) (lf 119861129461846)))) (node (node (node (node (lf 155659) (lf 7084360458003596869660) (lf 155659) (lf 155659)) (node (lf 16443154611) (lf 118760074313770) (lf 16443154611) (lf 16443154611)) (node (lf 138003407790235) (lf 972858889278717972) (lf 138003407790235) (lf 138003407790235)) (lf 3293443)) (node (node (lf 1206980094371930122) (lf 9298023803242437673012) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1564859) (lf 111057050402890) (lf 1564859) (lf 1564859)) (node (lf 843815) (lf 7969822200036403380274) (lf 843815) (lf 843815)) (lf 3195211)) (node (node (lf 6107389979) (lf 74773166129160) (lf 6107389979) (lf 6107389979)) (node (lf 1486246157188972619) (lf 8117233999950018412552) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9224480056519836713138) (lf 1098987168515063878) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325)) (node (node (lf 1324114369164197927) (lf 7248535564) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 6241804357) (lf 101160438923276) (lf 6241804357) (lf 6241804357)) (lf 16980599003) (lf 1785946))) (node (node (node (lf 4630618117) (lf 8855446047466539712540) (lf 4630618117) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 97863783407666) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861148) (lf 9002812839971183280166) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3375389)) (node (node (lf 11745222791) (lf 9298023804341949300790) (lf 11745222791) (lf 11745222791)) (node (lf 15369543813) (lf 118753631862864) (lf 15369543813) (lf 15369543813)) (node (lf 197920146980936) (lf 882806687403638840) (lf 197920146980936) (lf 197920146980936)) (lf 3424597)) (node (node (lf 10537361557) (lf 1004413776705437704) (lf 10537361557) (lf 10537361557)) (node (lf 1802436) (lf 7305739390291907379208) (lf 1802436) (lf 1802436)) (node (lf 139104664461493) (lf 1098993765584830546) (lf 139104664461493) (lf 139104664461493)) (lf 98965710602256)) (node (node (lf 11142328850567594852366) (lf 1004413777510744084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262711205956) (lf 120952453726220) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 141304224719069) (lf 138550545711156))) (node (node (node (lf 13355786375) (lf 105565599039546) (lf 13355786375) (lf 13355786375)) (node (lf 136902151184565) (lf 909834883244310596) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843423) (lf 9002956955159259398182) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 10134659219) (lf 9150566955237920948296) (lf 10134659219) (lf 10134659219)) (node (lf 963883583378350214) (lf 1004423677276291154) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584211023) (lf 101162318168120) (lf 7584211023) (lf 7584211023)) (lf 3514795)) (node (node (lf 1269911) (lf 1099000913752653832) (lf 1269911) (lf 1269911)) (node (lf 62128917192783) (lf 990866690986868744) (lf 62128917192783) (lf 62128917192783)) (lf 16577880279) (lf 8265042144118633463824)) (node (node (lf 63225878454323) (lf 860285396503117862) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510288983) (lf 828743699055067156) (lf 6510288983) (lf 6510288983)) (lf 2056415) (lf 117661166649416))) (node (node (node (lf 110510650499205) (lf 138553095848026) (lf 110510650499205) (lf 110510650499205)) (node (lf 1581243) (lf 1099000917779185732) (lf 1581243) (lf 1581243)) (node (lf 876647) (lf 909835981346619434) (lf 876647) (lf 876647)) (lf 3440961)) (node (node (lf 85771907383428) (lf 9298140915524447191126) (lf 85771907383428) (lf 85771907383428)) (node (lf 48933166948361) (lf 122610311331932) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194641) (lf 7969939303522319876164) (lf 7584194641) (lf 7584194641)) (lf 3309933)) (node (node (lf 6510092321) (lf 111063492804620) (lf 6510092321) (lf 6510092321)) (node (lf 7718264915) (lf 81371108376588) (lf 7718264915) (lf 7718264915)) (lf 141303956283577) (lf 98966515908636)) (node (node (lf 1089973376620322962) (lf 122606687453222) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123159866687688) (lf 7969822183543728963604) (lf 123159866687688) (lf 123159866687688)) (lf 8657969217) (lf 123159932829786)))) (node (node (node (node (lf 1204357) (lf 9150404801462079504412) (lf 1204357) (lf 1204357)) (node (lf 134702591025301) (lf 860288695843356722) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 7969939277134040809492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178761)) (node (node (lf 1140973579) (lf 8265042163909842763828) (lf 1140973579) (lf 1140973579)) (node (lf 1441187619047669792) (lf 972888576562495562) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040911047) (lf 7969876243231931924530) (lf 16040911047) (lf 16040911047)) (lf 3342667)) (node (node (lf 12550627475) (lf 1004384089891045384) (lf 12550627475) (lf 12550627475)) (node (lf 12175328519692063694858) (lf 747672310303211528) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8389566579) (lf 990907372917112912) (lf 8389566579) (lf 8389566579)) (lf 3539327)) (node (node (lf 127005875364007) (lf 134155384815628) (lf 127005875364007) (lf 127005875364007)) (node (lf 5570600981) (lf 1098979471933243404) (lf 5570600981) (lf 5570600981)) (lf 16846250203) (lf 2064508))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 1004410481391730744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 828753598149492774) (lf 16980353243) (lf 16980353243)) (lf 3522845)) (node (node (lf 44531361882121) (lf 9150485886046581620800) (lf 44531361882121) (lf 44531361882121)) (node (lf 12027736550504854519879) (lf 122610311200848) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7315742763) (lf 9002893914660080746552) (lf 7315742763) (lf 7315742763)) (lf 3293529)) (node (node (lf 121506840682645) (lf 945830694914506760) (lf 121506840682645) (lf 121506840682645)) (node (lf 100949364644900102929432590) (lf 8117396129536604045320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1117027414004498612) (lf 131951059927056)) (node (node (lf 16040452239) (lf 945837291984273428) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151126) (lf 990907372917112844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609606975708) (lf 123157516910646))) (node (node (node (lf 13355901063) (lf 117660629778496) (lf 13355901063) (lf 13355901063)) (node (lf 136351858475188) (lf 122608700489796) (lf 136351858475188) (lf 136351858475188)) (node (lf 1843297) (lf 97861903990826) (lf 1843297) (lf 1843297)) (lf 3162419)) (node (node (lf 12013723795) (lf 8855401038958056620110) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 1099000918718709842) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 972878681830260792) (lf 16175194343) (lf 16175194343)) (lf 3260771)) (node (node (lf 1237135) (lf 105014500835340) (lf 1237135) (lf 1237135)) (node (lf 53331750363153) (lf 9002956938666584981512) (lf 53331750363153) (lf 53331750363153)) (lf 16577650871) (lf 8265069165716397735952)) (node (node (lf 11289920815357093109778) (lf 882810541465698342) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 66526963769431) (lf 1098959680723828756) (lf 66526963769431) (lf 66526963769431)) (lf 2023615) (lf 136352864600136))) (node (node (node (lf 109960357789828) (lf 7379562416274619760686) (lf 109960357789828) (lf 109960357789828)) (node (lf 1581237) (lf 108858027147334) (lf 1581237) (lf 1581237)) (node (lf 1892581) (lf 990902974870536234) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 98966516703364) (lf 9150593986731289870426) (lf 98966516703364) (lf 98966516703364)) (node (lf 5436416009) (lf 134153237332076) (lf 5436416009) (lf 5436416009)) (node (lf 7852679219) (lf 8117540277710028996676) (lf 7852679219) (lf 7852679219)) (lf 3277173)) (node (node (lf 15101075617) (lf 6375997452) (lf 15101075617) (lf 15101075617)) (node (lf 12470512453668972421138) (lf 972868784883023884) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 1153058410315284664) (lf 119857237147676)) (node (node (lf 64325255864371) (lf 105015708942378) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 7748515297854340235284) (lf 1794139) (lf 1794139)) (lf 17249050849) (lf 131956428636256)))) (node (node (node (node (lf 80273610948740) (lf 8265042150715703230492) (lf 80273610948740) (lf 80273610948740)) (node (lf 31339772796967) (lf 1004411580500721714) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 8117540251321749930004) (lf 53332555816989) (lf 53332555816989)) (lf 3178765)) (node (node (lf 3154239495) (lf 8855364995867386429492) (lf 3154239495) (lf 3154239495)) (node (lf 1581241) (lf 122609103372362) (lf 1581241) (lf 1581241)) (node (lf 15503777959) (lf 945853783786258482) (lf 15503777959) (lf 15503777959)) (lf 3178833)) (node (node (lf 14698373275) (lf 860285394489851912) (lf 14698373275) (lf 14698373275)) (node (lf 15772377291) (lf 909801896485928968) (lf 15772377291) (lf 15772377291)) (node (lf 8389566517) (lf 1098997064119550032) (lf 8389566517) (lf 8389566517)) (lf 105562780467216)) (node (node (lf 126456052375686) (lf 1004400583371014164) (lf 126456052375686) (lf 126456052375686)) (node (lf 6241853461) (lf 1098986069003108364) (lf 6241853461) (lf 6241853461)) (lf 68727732084845) (lf 100067638165556))) (node (node (node (lf 1105927) (lf 113261777895476) (lf 1105927) (lf 1105927)) (node (lf 66524816023607) (lf 1004418177973239864) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218653) (lf 9002893904764476096550) (lf 139103322218653) (lf 139103322218653)) (lf 3195173)) (node (node (lf 10805715081) (lf 9298140903429819285568) (lf 10805715081) (lf 10805715081)) (node (lf 118211393167559) (lf 134153237332048) (lf 118211393167559) (lf 118211393167559)) (node (lf 137454927306954) (lf 9002902921859335503928) (lf 137454927306954) (lf 137454927306954)) (lf 3277149)) (node (node (lf 270359) (lf 990896930509520904) (lf 270359) (lf 270359)) (node (lf 131405532684431) (lf 882780299124572168) (lf 131405532684431) (lf 131405532684431)) (lf 8121147507) (lf 8043591143241168617488)) (node (node (lf 1433745) (lf 1004421474092253204) (lf 1433745) (lf 1433745)) (node (lf 119311441649815) (lf 1098997064119549964) (lf 119311441649815) (lf 119311441649815)) (lf 115457138689183988937637950) (lf 109964048269376))) (node (node (node (lf 40133315338247) (lf 138551351017536) (lf 40133315338247) (lf 40133315338247)) (node (lf 32439015923739) (lf 972885278027612228) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471083827036192) (lf 101160438923306) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3211577)) (node (node (lf 14161436819) (lf 8855446074954330406990) (lf 14161436819) (lf 14161436819)) (node (lf 5436416071) (lf 118760074477656) (lf 5436416071) (lf 5436416071)) (node (lf 16040943791) (lf 891820483728162884) (lf 16040943791) (lf 16040943791)) (lf 3211625)) (node (node (lf 1826959) (lf 97862910623756) (lf 1826959) (lf 1826959)) (node (lf 12396644407632502259728) (lf 1098953083654602760) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8121131097) (lf 8855419019271705673744)) (node (node (lf 133603213615283) (lf 909832139229970470) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120901705) (lf 801722102901522452) (lf 8120901705) (lf 8120901705)) (lf 2105473) (lf 123159127523406))) (node (node (node (lf 2885787659) (lf 7896026217641687826484) (lf 2885787659) (lf 2885787659)) (node (lf 2072757) (lf 972886377539240006) (lf 2072757) (lf 2072757)) (node (lf 1990887) (lf 120952453726250) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 12282159239) (lf 9150666047623862812768) (lf 12282159239) (lf 12282159239)) (node (lf 119310502125705) (lf 828737101985054728) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846332147) (lf 1098986069003436100) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 2392068) (lf 122609640030220) (lf 2392068) (lf 2392068)) (node (lf 119861130453138) (lf 134148203560972) (lf 119861130453138) (lf 119861130453138)) (lf 1153058410180837560) (lf 1425454)) (node (node (lf 3825639445) (lf 108864469516330) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825608357357895706) (lf 9002893894868871446548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17248952545) (lf 138554572243056))))) (node (node (node (node (node (lf 155653) (lf 131951865233436) (lf 155653) (lf 155653)) (node (lf 101716973740181) (lf 6375997482) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 9002902902068126203924) (lf 138003407855819) (lf 138003407855819)) (lf 3187075)) (node (node (lf 15944059559947) (lf 8043645206227906461748) (lf 15944059559947) (lf 15944059559947)) (node (lf 516155) (lf 122608834936902) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 118754504278058) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 1946378251) (lf 120959097626716) (lf 1946378251) (lf 1946378251)) (node (lf 118760746287240) (lf 6789068426640514777096) (lf 118760746287240) (lf 118760746287240)) (node (lf 16846315731) (lf 1098987168514834502) (lf 16846315731) (lf 16846315731)) (lf 3375485)) (node (node (lf 56628540203047) (lf 120952655151116) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973368901) (lf 882806686598234124) (lf 5973368901) (lf 5973368901)) (lf 8255135803) (lf 1638472))) (node (node (node (lf 4630585349) (lf 9298122869240100470812) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 1004421476105519154) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 828753594659717158) (lf 6510321693) (lf 6510321693)) (lf 3490065)) (node (node (lf 13892722831) (lf 9298167918430513791028) (lf 13892722831) (lf 13892722831)) (node (lf 178125716103172) (lf 115455096930384) (lf 178125716103172) (lf 178125716103172)) (node (lf 197920146980966) (lf 972875383295377458) (lf 197920146980966) (lf 197920146980966)) (lf 3342673)) (node (node (lf 51129237020685) (lf 891787499385962504) (lf 51129237020685) (lf 51129237020685)) (node (lf 14832722117) (lf 801715507710803976) (lf 14832722117) (lf 14832722117)) (node (lf 139104933028069) (lf 972892975481421906) (lf 139104933028069) (lf 139104933028069)) (lf 8264843985735028801552)) (node (node (lf 1433647) (lf 891794096455729172) (lf 1433647) (lf 1433647)) (node (lf 6241689621) (lf 972888576092618764) (lf 6241689621) (lf 6241689621)) (lf 139105067245789) (lf 123157382692916))) (node (node (node (lf 9597689991) (lf 138550545711156) (lf 9597689991) (lf 9597689991)) (node (lf 1405189058732695604) (lf 1098983324787834936) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 778331) (lf 990883183661285414) (lf 778331) (lf 778331)) (lf 3162407)) (node (node (lf 3422740499) (lf 9150512912042392404040) (lf 3422740499) (lf 3422740499)) (node (lf 127008023109831) (lf 1004421478253002834) (lf 127008023109831) (lf 127008023109831)) (node (lf 200119438647402) (lf 945857082321141816) (lf 200119438647402) (lf 200119438647402)) (lf 3440993)) (node (node (lf 1319055) (lf 122604674187272) (lf 1319055) (lf 1319055)) (node (lf 53331750412361) (lf 909801896888844296) (lf 53331750412361) (lf 53331750412361)) (lf 16712130791) (lf 7600959357463881646096)) (node (node (lf 131954281660560) (lf 1098959680724262932) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061472918) (lf 7748380189865518874644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105535) (lf 131954281152576))) (node (node (node (lf 1188989885118226438) (lf 131954818023496) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16845856947) (lf 122608700719172) (lf 16845856947) (lf 16845856947)) (node (lf 1013431976714764448) (lf 909834881834975274) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3350935)) (node (node (lf 3557007381) (lf 8265123247394833252438) (lf 3557007381) (lf 3557007381)) (node (lf 5436416069) (lf 1099000919121363032) (lf 5436416069) (lf 5436416069)) (node (lf 1974385) (lf 990899676335702084) (lf 1974385) (lf 1974385)) (lf 3195245)) (node (node (lf 6509830173) (lf 108864469516300) (lf 6509830173) (lf 6509830173)) (node (lf 6107619411) (lf 945837291111350284) (lf 6107619411) (lf 6107619411)) (lf 136905775554745) (lf 9150666003643397701648)) (node (node (lf 1089973376620331187) (lf 1004421475300212774) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 136903762043081) (lf 7305739396888977145876) (lf 136903762043081) (lf 136903762043081)) (lf 8658034801) (lf 123159664394326)))) (node (node (node (node (lf 1161938600137375748) (lf 7379508363183486566428) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134702322573461) (lf 122610311200810) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675210) (lf 990873288056635412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163)) (node (node (lf 1206980094170578948) (lf 7600959377255090946100) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564855) (lf 945866978798223434) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 828760195219259442) (lf 7449927719) (lf 7449927719)) (lf 3244363)) (node (node (lf 10537361555) (lf 122604673400840) (lf 10537361555) (lf 10537361555)) (node (lf 1486237360290619402) (lf 666607518889443336) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2007157) (lf 111057922818122) (lf 2007157) (lf 2007157)) (lf 3359103)) (node (node (lf 1324114368627269638) (lf 14966161420) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7852499027) (lf 972878680487821324) (lf 7852499027) (lf 7852499027)) (lf 16980598971) (lf 1835104))) (node (node (node (lf 172037) (lf 9298239962830412316700) (lf 172037) (lf 172037)) (node (lf 9076653869361651925158) (lf 122607492759602) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 7305739406784581795878) (lf 15101305051) (lf 15101305051)) (lf 3391773)) (node (node (lf 13892706439) (lf 7600959383852160712768) (lf 13892706439) (lf 13892706439)) (node (lf 125357748953220) (lf 122610042732624) (lf 125357748953220) (lf 125357748953220)) (node (lf 1925227) (lf 7748515317645549535288) (lf 1925227) (lf 1925227)) (lf 3490133)) (node (node (lf 121506572230805) (lf 105012487913480) (lf 121506572230805) (lf 121506572230805)) (node (lf 1695823) (lf 828737103596027912) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863588) (lf 9003002018643323879512) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 109960827043856)) (node (node (lf 11142328850567594819598) (lf 105013293219860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308436063285182484) (lf 7248412684) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 17249050869) (lf 105565330604086))) (node (node (node (lf 11208351879) (lf 109963645616186) (lf 11208351879) (lf 11208351879)) (node (lf 105565532897460) (lf 1004413780731969604) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827035) (lf 972868786225610790) (lf 1827035) (lf 1827035)) (lf 3359023)) (node (node (lf 10403094675) (lf 8855446071655795523656) (lf 10403094675) (lf 10403094675)) (node (lf 1035941177416278150) (lf 115455969452114) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584210991) (lf 1098979471933440056) (lf 7584210991) (lf 7584210991)) (lf 3539297)) (node (node (lf 1269903) (lf 105013292728332) (lf 1269903) (lf 1269903)) (node (lf 53331750412305) (lf 74774039101448) (lf 53331750412305) (lf 53331750412305)) (lf 16577880247) (lf 8855337954478412857360)) (node (node (lf 11289668611578937106450) (lf 1004400584578973734) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5973401673) (lf 909808493555695636) (lf 5973401673) (lf 5973401673)) (lf 2056383) (lf 119860189937736))) (node (node (node (lf 79174032212100) (lf 131956428636256) (lf 79174032212100) (lf 79174032212100)) (node (lf 1532085) (lf 909835982755938374) (lf 1532085) (lf 1532085)) (node (lf 942183) (lf 108857020432426) (lf 942183) (lf 942183)) (lf 3506497)) (node (node (lf 98966516703378) (lf 8855446079352376918102) (lf 98966516703378) (lf 98966516703378)) (node (lf 4899512329) (lf 1098999268176199772) (lf 4899512329) (lf 4899512329)) (node (lf 17181843694) (lf 8117513256112264724548) (lf 17181843694) (lf 17181843694)) (lf 3342701)) (node (node (lf 10805813393) (lf 111057050353676) (lf 10805813393) (lf 10805813393)) (node (lf 7718199315) (lf 1098959680723648524) (lf 7718199315) (lf 7718199315)) (lf 136905641107641) (lf 105563585773596)) (node (node (lf 1482805) (lf 1098983323579875366) (lf 1482805) (lf 1482805)) (node (lf 136354476007638) (lf 828743702544842772) (lf 136354476007638) (lf 136354476007638)) (lf 8657838145) (lf 131956025983066)))) (node (node (node (node (lf 1138823) (lf 9298023790048298139676) (lf 1138823) (lf 1138823)) (node (lf 16443154581) (lf 1004403883919212594) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 8117513229723985657876) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 1140973575) (lf 8855337974269622157364) (lf 1140973575) (lf 1140973575)) (node (lf 1441222253865320504) (lf 1004421477716131914) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040911015) (lf 9002893911361545863218) (lf 16040911015) (lf 16040911015)) (lf 3359055)) (node (node (lf 14698111123) (lf 860278797419986952) (lf 14698111123) (lf 14698111123)) (node (lf 14698537163) (lf 801715503818424328) (lf 14698537163) (lf 14698537163)) (node (lf 8389599349) (lf 115455969345616) (lf 8389599349) (lf 8389599349)) (lf 85771570872336)) (node (node (lf 100067236438150) (lf 860278798225293332) (lf 100067236438150) (lf 100067236438150)) (node (lf 7852417045) (lf 107757508788236) (lf 7852417045) (lf 7852417045)) (lf 16846119099) (lf 105564793733166))) (node (node (node (lf 13221568645) (lf 102266661453876) (lf 13221568645) (lf 13221568645)) (node (lf 1515577) (lf 1004411580903374904) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 882796791798988838) (lf 14832853149) (lf 14832853149)) (lf 3359007)) (node (node (lf 10035389081661512728588) (lf 8265069192104676802624) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12027664488512367419398) (lf 12818677840) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7181262891) (lf 7453376419664914595896) (lf 7181262891) (lf 7181262891)) (lf 3359067)) (node (node (lf 14832378013) (lf 1004418174752014344) (lf 14832378013) (lf 14832378013)) (node (lf 131405532717255) (lf 828737105475076104) (lf 131405532717255) (lf 131405532717255)) (lf 1135041812513980596) (lf 7084360451406527102992)) (node (node (lf 131403384938639) (lf 1004418175557320724) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 1098993765584617484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1056863) (lf 136351656640566))) (node (node (node (lf 13356032135) (lf 119859653066816) (lf 13356032135) (lf 13356032135)) (node (lf 136352328261814) (lf 945863686705791044) (lf 136352328261814) (lf 136352328261814)) (node (lf 106389051217826615441096736) (lf 1098976173398310954) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3195187)) (node (node (lf 14161207443) (lf 8265123242996786741326) (lf 14161207443) (lf 14161207443)) (node (lf 44535120453701) (lf 990910678095855704) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194319) (lf 9002983986652628320312) (lf 16175194319) (lf 16175194319)) (lf 3309923)) (node (node (lf 1564823) (lf 122606686879756) (lf 1564823) (lf 1564823)) (node (lf 62127843385361) (lf 972852293551194120) (lf 62127843385361) (lf 62127843385361)) (lf 2039929) (lf 8855364976076177129488)) (node (node (lf 102816619602099) (lf 1004410480183771174) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882121) (lf 6789203541226405904404) (lf 66526426882121) (lf 66526426882121)) (lf 1958111) (lf 138551887888456))) (node (node (node (lf 109960827576454) (lf 7600959373956556062766) (lf 109960827576454) (lf 109960827576454)) (node (lf 1581213) (lf 122608834707526) (lf 1581213) (lf 1581213)) (node (lf 1925349) (lf 111057922768938) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 5838921751) (lf 9298167939321234718810) (lf 5838921751) (lf 5838921751)) (node (lf 5973286921) (lf 134148204101727) (lf 5973286921) (lf 5973286921)) (node (lf 7986896947) (lf 972885278900027460) (lf 7986896947) (lf 7986896947)) (lf 3252619)) (node (node (lf 1008911880453062800) (lf 14965932044) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 133605361377491) (lf 97859890659340) (lf 133605361377491) (lf 133605361377491)) (lf 9445854497302812229816) (lf 123155772080156)) (node (node (lf 3557187605) (lf 107764957872170) (lf 3557187605) (lf 3557187605)) (node (lf 51133398278219) (lf 7969876226739257507860) (lf 51133398278219) (lf 51133398278219)) (lf 17249018097) (lf 136354475212896)))) (node (node (node (node (lf 1089541) (lf 8855337961075482624028) (lf 1089541) (lf 1089541)) (node (lf 31339772796951) (lf 105015306485810) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369947) (lf 972858890620960788) (lf 8389369947) (lf 8389369947)) (lf 3244301)) (node (node (lf 5301985295) (lf 8265123228703135580212) (lf 5301985295) (lf 5301985295)) (node (lf 17248559289) (lf 1098989367538212938) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720617126) (lf 972875381953134642) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211601)) (node (node (lf 8043618171440365453450) (lf 1004400582565707784) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698504331) (lf 74772159741960) (lf 14698504331) (lf 14698504331)) (node (lf 13724936103172250681396) (lf 120953527566416) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 123154966773776)) (node (node (lf 1035927981531652230) (lf 860288693830090772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7852466245) (lf 108857020432396) (lf 7852466245) (lf 7852466245)) (lf 70926889558125) (lf 105565196386356))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (node (lf 66524816023605) (lf 972882535221231672) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353181) (lf 891803991053746214) (lf 16980353181) (lf 16980353181)) (lf 3227941)) (node (node (lf 87970662170760) (lf 8855446067257749012544) (lf 87970662170760) (lf 87970662170760)) (node (lf 127007486189767) (lf 134148203995216) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930667) (lf 909828285167910968) (lf 68727060930667) (lf 68727060930667)) (lf 3342685)) (node (node (lf 778273) (lf 990866691188293640) (lf 778273) (lf 778273)) (node (lf 1071978770998051014) (lf 7969876220142187741192) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121147479) (lf 8264952072126085890064)) (node (node (lf 1974447) (lf 990896931314827284) (lf 1974447) (lf 1974447)) (node (lf 135804116164759) (lf 1098999263142838284) (lf 135804116164759) (lf 135804116164759)) (lf 2105595) (lf 113262583201856))) (node (node (node (lf 1188959098322862084) (lf 113263120072776) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 67623924949035) (lf 1004421477313478724) (lf 67623924949035) (lf 67623924949035)) (node (lf 141302345474265) (lf 972878680487821354) (lf 141302345474265) (lf 141302345474265)) (lf 3277113)) (node (node (lf 7748434236364146507923) (lf 9150593980134220103758) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 44535120453641) (lf 118754504335448) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 7969885260326791331908) (lf 16040911055) (lf 16040911055)) (lf 3228009)) (node (node (lf 8191210140627507527822) (lf 105015708942348) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12396716465226540187664) (lf 81366679191564) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8121131065) (lf 9150566924451595370512)) (node (node (lf 133602810945683) (lf 1004413778718703654) (lf 133602810945683) (lf 133602810945683)) (node (lf 66526963769417) (lf 7748434233061047418900) (lf 66526963769417) (lf 66526963769417)) (lf 8658067577) (lf 131955220676686))) (node (node (node (lf 5033271307) (lf 7084387492795500675124) (lf 5033271307) (lf 5033271307)) (node (lf 2072733) (lf 1004421477447696454) (lf 2072733) (lf 2072733)) (node (lf 1990891) (lf 7248412714) (lf 1990891) (lf 1990891)) (lf 3162439)) (node (node (lf 14429642887) (lf 9298240000213807661152) (lf 14429642887) (lf 14429642887)) (node (lf 119310502109321) (lf 74772159496200) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443662547) (lf 945864778902536262) (lf 16443662547) (lf 16443662547)) (lf 3506553)) (node (node (lf 19596214276) (lf 118760074313740) (lf 19596214276) (lf 19596214276)) (node (lf 133055269986450) (lf 882803388063301644) (lf 133055269986450) (lf 133055269986450)) (lf 2056315) (lf 1474612)) (node (node (lf 7852204085) (lf 122608834625578) (lf 7852204085) (lf 7852204085)) (node (lf 121510733439179) (lf 891794095449096212) (lf 121510733439179) (lf 121510733439179)) (lf 17248952513) (lf 105563585773596))))) (node (node (node (node (node (lf 90119) (lf 136349911810076) (lf 90119) (lf 90119)) (node (lf 134702591025331) (lf 14965932074) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 909808493958610964) (lf 120410684874907) (lf 120410684874907)) (lf 3219847)) (node (node (lf 9887580933094851559428) (lf 8265006135112823734324) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 516143) (lf 1098987168514957382) (lf 516143) (lf 516143)) (node (lf 974951) (lf 134148204101674) (lf 974951) (lf 974951)) (lf 3342663)) (node (node (lf 3959660571) (lf 134153237332063) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 666607517010395144) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 972886378411655238) (lf 16846315699) (lf 16846315699)) (lf 3391869)) (node (node (lf 56628003266567) (lf 122610311200780) (lf 56628003266567) (lf 56628003266567)) (node (lf 7852466259) (lf 891813885987192844) (lf 7852466259) (lf 7852466259)) (lf 16980599027) (lf 1687630))) (node (node (node (lf 1409392645) (lf 8265123215508996046876) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669479) (lf 990896933328093234) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 909818389160345638) (lf 68725987057693) (lf 68725987057693)) (lf 3277077)) (node (node (lf 11745222795) (lf 9150422830154240180278) (lf 11745222795) (lf 11745222795)) (node (lf 15369576645) (lf 122609640030288) (lf 15369576645) (lf 15369576645)) (node (lf 197919610028104) (lf 1098976173398786098) (lf 197919610028104) (lf 197919610028104)) (lf 3162451)) (node (node (lf 10478164982626875818004) (lf 1004411577682149384) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1654980) (lf 9002812823478508863496) (lf 1654980) (lf 1654980)) (node (lf 139104933028021) (lf 9002984000946279481426) (lf 139104933028021) (lf 139104933028021)) (lf 8855139796094808195088)) (node (node (lf 25841409253391) (lf 1004411578487455764) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852498965) (lf 115454224498700) (lf 7852498965) (lf 7852498965)) (lf 16980599029) (lf 131953475846196))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (node (lf 136901614297269) (lf 891820484734795844) (lf 136901614297269) (lf 136901614297269)) (node (lf 778327) (lf 91266713518118) (lf 778327) (lf 778327)) (lf 3211559)) (node (node (lf 3422773267) (lf 8265123239698251857992) (lf 3422773267) (lf 3422773267)) (node (lf 118211393151111) (lf 990907379560972370) (lf 118211393151111) (lf 118211393151111)) (node (lf 200119438671981) (lf 972878680488017976) (lf 200119438671981) (lf 200119438671981)) (lf 3473761)) (node (node (lf 1564833) (lf 1098983321566609416) (lf 1564833) (lf 1564833)) (node (lf 62127843434569) (lf 945830694042075144) (lf 62127843434569) (lf 62127843434569)) (lf 16712130775) (lf 7896107262643771342864)) (node (node (lf 1466419) (lf 1099000914557960212) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 9002758786880050085908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056439) (lf 136352327729216))) (node (node (node (lf 1188989885118226436) (lf 123159127523406) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16845856923) (lf 1098986074036666436) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214564941984) (lf 107757508788266) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375425)) (node (node (lf 10182836931262867980292) (lf 8855419057754612645974) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 44535120437257) (lf 120959097733212) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211053) (lf 107759387934788) (lf 7584211053) (lf 7584211053)) (lf 3244397)) (node (node (lf 4362346513) (lf 108858027065356) (lf 4362346513) (lf 4362346513)) (node (lf 7718232147) (lf 972858889278226444) (lf 7718232147) (lf 7718232147)) (lf 136905775325369) (lf 9298239956233342550032)) (node (node (lf 1089971177462849682) (lf 990896932522786854) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 136904298930377) (lf 828743700665794580) (lf 136904298930377) (lf 136904298930377)) (lf 8658034753) (lf 131955757547606)))) (node (node (node (node (lf 1106053) (lf 8264952078723155656732) (lf 1106053) (lf 1106053)) (node (lf 12416622741) (lf 14966161450) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029675162) (lf 81371108868116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211)) (node (node (lf 1206980094371930116) (lf 7896107282434980642868) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1564847) (lf 1004418179181199434) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 9002839868166017318962) (lf 7986798631) (lf 7986798631)) (lf 3260747)) (node (node (lf 10537361547) (lf 860268901815189512) (lf 10537361547) (lf 10537361547)) (node (lf 1486246156383641610) (lf 9002677715489687502856) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 68727597867123) (lf 972888577434910794) (lf 68727597867123) (lf 68727597867123)) (lf 3383707)) (node (node (lf 1324114369164140550) (lf 134153237331980) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 6241804309) (lf 990893079265738764) (lf 6241804309) (lf 6241804309)) (lf 16846315739) (lf 1966192))) (node (node (node (lf 4630683653) (lf 113261375242286) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 1099000916571226162) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 828753596270444582) (lf 139103322218715) (lf 139103322218715)) (lf 3473693)) (node (node (lf 13892968591) (lf 8265042170506912530496) (lf 13892968591) (lf 13892968591)) (node (lf 1630279) (lf 120959097602128) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 7969876246530466807864) (lf 8255283307) (lf 8255283307)) (lf 3408215)) (node (node (lf 14832345243) (lf 74773166686216) (lf 14832345243) (lf 14832345243)) (node (lf 44535523139655) (lf 7748461248061741924360) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298276040563618513076) (lf 1098997064119713880) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 113259361976336)) (node (node (lf 11745419407) (lf 81370236452884) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 134148203872268) (lf 1761367) (lf 1761367)) (lf 17249050845) (lf 113261912113206))) (node (node (node (lf 13355835527) (lf 109964048269376) (lf 13355835527) (lf 13355835527)) (node (lf 1116998273120780468) (lf 107757508788287) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827031) (lf 1098969576329019430) (lf 1827031) (lf 1827031)) (lf 3506479)) (node (node (lf 12013707411) (lf 8043744299713359953998) (lf 12013707411) (lf 12013707411)) (node (lf 1035945575462789254) (lf 122609640243282) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449731119) (lf 7969939296925250109496) (lf 7449731119) (lf 7449731119)) (lf 3162467)) (node (node (lf 1564827) (lf 81370235961356) (lf 1564827) (lf 1564827)) (node (lf 62127843434513) (lf 1098953083654373384) (lf 62127843434513) (lf 62127843434513)) (lf 16577781975) (lf 7896134284241535614992)) (node (node (lf 11289920815357227335731) (lf 860288695038050342) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 8120901719) (lf 81369229508628) (lf 8120901719) (lf 8120901719)) (lf 2023663) (lf 123158724870216))) (node (node (node (lf 900799099506311300) (lf 138553498501216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1532061) (lf 1004413780866187334) (lf 1532061) (lf 1532061)) (node (lf 942187) (lf 111056043720746) (lf 942187) (lf 942187)) (lf 3522881)) (node (node (lf 98966046916740) (lf 9298167937122211463254) (lf 98966046916740) (lf 98966046916740)) (node (lf 5973352521) (lf 1098999263142862940) (lf 5973352521) (lf 5973352521)) (node (lf 1990771) (lf 945863681135755332) (lf 1990771) (lf 1990771)) (lf 3285391)) (node (node (lf 15100813469) (lf 122609103093772) (lf 15100813469) (lf 15100813469)) (node (lf 63228026216531) (lf 828753594659684364) (lf 63228026216531) (lf 63228026216531)) (lf 141303956054201) (lf 109961632350236)) (node (node (lf 3825639475) (lf 1099000915765919782) (lf 3825639475) (lf 3825639475)) (node (lf 136354006221000) (lf 9002839851673342902292) (lf 136354006221000) (lf 136354006221000)) (lf 17249050873) (lf 136354072559706)))) (node (node (node (node (lf 1204359) (lf 7600959364060951412764) (lf 1204359) (lf 1204359)) (node (lf 1098979476296319124) (lf 882810542271004722) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510321755) (lf 945837292856688660) (lf 6510321755) (lf 6510321755)) (lf 3293449)) (node (node (lf 3154255887) (lf 8043708256622689763380) (lf 3154255887) (lf 3154255887)) (node (lf 11806492703664705568800) (lf 1004423676739420234) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 9002902918560800620594) (lf 16577781959) (lf 16577781959)) (lf 3440975)) (node (node (lf 12550627467) (lf 1004393985495842824) (lf 12550627467) (lf 12550627467)) (node (lf 15772278987) (lf 828737101985300488) (lf 15772278987) (lf 15772278987)) (node (lf 68727597867061) (lf 1098993765584617552) (lf 68727597867061) (lf 68727597867061)) (lf 1179664)) (node (node (lf 126456052433063) (lf 1004393986301149204) (lf 126456052433063) (lf 126456052433063)) (node (lf 6241853509) (lf 945863679390810124) (lf 6241853509) (lf 6241853509)) (lf 9298289549712696230074) (lf 123156980039726))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (node (lf 35737953558581) (lf 105015709139000) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 7748515307749944885286) (lf 16980386013) (lf 16980386013)) (lf 3490079)) (node (node (lf 10035389081661512728584) (lf 8855365002464456196160) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12027736546106405347334) (lf 7248535632) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040943819) (lf 891813886658396216) (lf 16040943819) (lf 16040943819)) (lf 3391835)) (node (node (lf 14832345237) (lf 972852292678778888) (lf 14832345237) (lf 14832345237)) (node (lf 113813078204559) (lf 9002839845076273135624) (lf 113813078204559) (lf 113813078204559)) (lf 1135043461982748852) (lf 7600869285471334072336)) (node (node (lf 1071961176664227982) (lf 972882532805312532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 990910671452045324) (lf 119311441748167) (lf 119311441748167)) (lf 1007735) (lf 109963645616186))) (node (node (node (lf 7305658333200028598407) (lf 123158187999296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 136352328261812) (lf 945863680263340100) (lf 136352328261812) (lf 136352328261812)) (node (lf 106390194929471084095537184) (lf 882806686598234154) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3277107)) (node (node (lf 12013756563) (lf 8855419053356566134862) (lf 12013756563) (lf 12013756563)) (node (lf 4899528773) (lf 990910671653404760) (lf 4899528773) (lf 4899528773)) (node (lf 16175194287) (lf 990893080339775544) (lf 16175194287) (lf 16175194287)) (lf 3342691)) (node (node (lf 1826967) (lf 12818137100) (lf 1826967) (lf 1826967)) (node (lf 62128917192721) (lf 990866692060708872) (lf 62128917192721) (lf 62128917192721)) (lf 8121147449) (lf 9150512881256066826256)) (node (node (lf 100617462112403) (lf 891817740720455718) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288969) (lf 7231925398996240449556) (lf 6510288969) (lf 6510288969)) (lf 1958079) (lf 117661569302606))) (node (node (node (lf 109960827576452) (lf 9150485876150976970798) (lf 109960827576452) (lf 109960827576452)) (node (lf 2072769) (lf 945864779774967878) (lf 2072769) (lf 2072769)) (node (lf 1990885) (lf 115454224498730) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 12282159251) (lf 9150666044325327929434) (lf 12282159251) (lf 12282159251)) (node (lf 119310502125765) (lf 134155384815724) (lf 119310502125765) (lf 119310502125765)) (node (lf 7718199347) (lf 9002983993249698086980) (lf 7718199347) (lf 7718199347)) (lf 3375481)) (node (node (lf 19596214276) (lf 115461539381260) (lf 19596214276) (lf 19596214276)) (node (lf 133605092909203) (lf 101158828195852) (lf 133605092909203) (lf 133605092909203)) (lf 1121531563521802424) (lf 131951865233436)) (node (node (lf 7852171315) (lf 107758515421226) (lf 7852171315) (lf 7852171315)) (node (lf 104576584825608357357961290) (lf 8117450179329202356244) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17249018081) (lf 138553498501216)))) (node (node (node (node (lf 872488965) (lf 8265069172313467502620) (lf 872488965) (lf 872488965)) (node (lf 65424633258023) (lf 97862910869554) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869853) (lf 9002983966861419020308) (lf 6241869853) (lf 6241869853)) (lf 3293453)) (node (node (lf 9731956875) (lf 8855419039062914973748) (lf 9731956875) (lf 9731956875)) (node (lf 1581217) (lf 1099000918181838922) (lf 1581217) (lf 1581217)) (node (lf 7584145481) (lf 990889780731052082) (lf 7584145481) (lf 7584145481)) (lf 3244369)) (node (node (lf 1286173) (lf 860288693024784392) (lf 1286173) (lf 1286173)) (node (lf 15772246155) (lf 990866690986557448) (lf 15772246155) (lf 15772246155)) (node (lf 139104933028083) (lf 1098999263142838352) (lf 139104933028083) (lf 139104933028083)) (lf 6641530507245635469328)) (node (node (lf 32438747488267) (lf 882810540257738772) (lf 32438747488267) (lf 32438747488267)) (node (lf 5973254165) (lf 972886377069330444) (lf 5973254165) (lf 5973254165)) (lf 68727329366109) (lf 109963242962996))) (node (node (node (lf 4764803079) (lf 119858847760436) (lf 4764803079) (lf 4764803079)) (node (lf 1405158271937331252) (lf 1004421476508172344) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1135030266232520860) (lf 909818389563260966) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260709)) (node (node (lf 1204243) (lf 8043708267617806041160) (lf 1204243) (lf 1204243)) (node (lf 113812943986823) (lf 134155384815696) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441600868458) (lf 7969903268128231079992) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 1004423672310235144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 999912930287337614) (lf 891787498379329544) (lf 999912930287337614) (lf 999912930287337614)) (lf 8121147447) (lf 8855247882485865283600)) (node (node (lf 1581201) (lf 105013293449236) (lf 1581201) (lf 1581201)) (node (lf 9076798002144061571270) (lf 134148204101644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105591) (lf 117660629778496))) (node (node (node (lf 9740205138888510980100) (lf 117661166649416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11585104751532957909018) (lf 990899676537126980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890961569) (lf 990893079265738794) (lf 123709890961569) (lf 123709890961569)) (lf 3359035)) (node (node (lf 1220629) (lf 9298167932724164952142) (lf 1220629) (lf 1220629)) (node (lf 5973286983) (lf 122610042896472) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 909834882237677636) (lf 16040911023) (lf 16040911023)) (lf 3309929)) (node (node (lf 1318945) (lf 107764957872140) (lf 1318945) (lf 1318945)) (node (lf 12396716473473078771728) (lf 828743699054886924) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8120901689) (lf 9298140877041540218896)) (node (node (lf 102816619585683) (lf 91264834330662) (lf 102816619585683) (lf 102816619585683)) (node (lf 12691900407449987498056) (lf 7969795161945964691476) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 8658067569) (lf 136353267253326))) (node (node (node (lf 5033517067) (lf 7379535397975390371892) (lf 5033517067) (lf 5033517067)) (node (lf 1135012671697354908) (lf 990900776048754758) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 133056612319460) (lf 134148203872298) (lf 133056612319460) (lf 133056612319460)) (lf 3211591)) (node (node (lf 14429905047) (lf 107764958093380) (lf 14429905047) (lf 14429905047)) (node (lf 118760746303684) (lf 74774038544392) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662515) (lf 972886377069412422) (lf 16443662515) (lf 16443662515)) (lf 3539321)) (node (node (lf 19596214276) (lf 118753631862796) (lf 19596214276) (lf 19596214276)) (node (lf 133055538421906) (lf 97861903990796) (lf 133055538421906) (lf 133055538421906)) (lf 8389615731) (lf 1490998)) (node (node (lf 64325255864341) (lf 111063492804650) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 7748524305053594992660) (lf 138003542139083) (lf 138003542139083)) (lf 17248821441) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p23083 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ea381c28d1ba91c061708dda8df7008c6c946f5978a33c2079c02701e51bce1418da08ddf11346ff410b888a042a04bc287012d1b2e6fa87908d7f112c6e046b9850636f2338c02d1ad906ae14381aa88b3110c22c41ad850e06b214bc283052d0a56141829485270a0c14943fb888a0fea198c44906610fde22283f68cdf19c433746518ce2194209fc6cb027d1ab636586ac8c631b2c31846998d961a62332c6cb0d7118963658624801b199400646438cca190a310c6650c41186633286188c171afc30546b38d7e1aca351c6bf0d45187e35f861e8d571bec35546b18df61ac236bc7090e0d1ade38486b68cc31c2433046d18e1e1b42307c70f0c1d1ad638786b48d2b1c3c34a46d58dde1bca35dc6ef0d751976377865c8d3f1bd434f468d8dea1a3230ec6f50c391a76381869c8cb71c0c32d46038e02180a353c7010d4d16ee38985ba8da71c442dd46d18e1a16ea238c6d308e1197e36884708c6f1b5c23846358daa11c209fc637027d183e31a813e801b183c006460b8c160032301c603001918b60b2844308b21b0c384862d020e049c38385830b421b04387865f03f2097e142825e84c30a1413043f9888a0fe21d9c44707650ed622383b48667112419944578886115a22ac44308a934ce1cf8d3299d705ac67540ed889a03b2234c44b08d136ee0b48dba9a6317b46984daf8a1236ba6cec2851b3906de14781b6881b1134206433f88a20cfa19ec45106790d0e2288342845b0a341164231851a08c2119c28d046509a61458268878f113c1e343c5889e0f121e1c44f078508ae146822a845f0a3411743bf889e0efa1e0c44f0781104e2268412881f11342074411889a1042232c44b08c9118e225846288cf112c2334d6b889e35aa6b8c28d1ae1369e09b8076978f126c6d3452f88f614ba5e0cbc1178d381e24c8572836b17640da815c9c0b015424d82d0815702ac053801a99d7110c2f68456986f37e42764bc5978a0e1c1d0839d17e52f165e2839507222fd25e2cc13075233aa5e0cbc1178a0ea461b4bc1872a0e445e04e03884a37aa700c163020e049a6ffc119013e057209dc107088e042c1b286b50d6e1c3c384862b0d5e049c09d83b28c6719c43194deb82d637aa085c10b0b0a0d941fc445b8886116a6fec035055937ee1ec83cf0fc937e626984d108fd1be637d86f89bef110c0b2842508ad37d63c1823b0efd37ce0248df1806601b2678cbfb19ee0e246784ded8b7e171c2d94c4b8a1237b261dc44f0a9e0b041e24bc7978e312c1c98c3a9bdf271c569839314d537b606d837c9bd7110c2f684571b3e0a626f4c0d106fd379e00b806c9bcb113c22583ec9bc701240cd4de1889a113c1bc4ddf893212542ec4ddd81a20df26edc489007e12a40318dd98dbe185e35f86169baf00cc0394dd5846203ec0394097812e06b26e9c48f09ea087c238818f0c221b5a6e8c4df09b611fa6e7c07b034511a62fd84688f6b0bb41708cdc8f371ed43d4879b04761e726e6c5c70b7a15e26e5c5df0b41372614584fb09fe09a233cc6bf0cf118a635f862896a716c42984b5196a20e9c1c78b5296a32d441ca8b589b8f11e423d85969a7f126c69f4dc581ca049a6e1c5cd0b92171c0c9823302a606da6e0c5ff08cd36fe2668287012e06aa6dec5e3052d36ee22185e906ae11626dcc4b300f635fc0d0864b0c7136de2c385ef0bb136d6228844f05a136ce2ff8db28ca71c043294db3889605cc2344db1814a02f26d7c0db070136b62bd86749a630a0c6984dab804a0a926d4c04f015e0b426d3c0551b4b06c40cc4da38cce1936387864c8b13051c0ac80bc8b0f16242c3847e8683114405783409b43110c0b58d3108b2367e33686c98d961b226cec5850216097a6cdc44d051616542ec4d998a12036c0f34d9789f211fc2a285329b2b124402182b89b2705ec6c8c0610c2b18ec2bdc7030c2915de2bd85bf0aed363e23584c29b1b1b9c31e4d8b8b3e13126c4c01f016602226c3c67d0ce51b3e23886e30e021b3a6c2c63902f5360e0d081a50331360631c86058c0a1b3c2384d7f805205fa6bec4eb1af712c42614d798966130a6bbc6770dcf1bd43734d75806205ea306c6790c1a35ce320817a9ae3154c07f822e8d131a2438086729adf04940464d6d840205fa6b5c55301fe0f0a313c63f0dde189a6b4c6890e02186a079c125011d03b62c5840e80ef03cc00980ec80eb01dc00780749acf112c2344d659aba03a26b1c47f09c613ec2ec4d6188d6129a6afc0051ab5357606680cb02b90d0627083409ab713cc0e8464988a20d02308c6110c911a1635f86849ab31c04344467d8c0a19f26abc0cf01dd355633e87010db1192e380864a9aa719fc3454d518536095a354c4b30341182630486a88db7122415b46078c0e1b6a32bc6090cad19fe303867e8c8f191c38186549a9f13146a6c6890e021b8a6a5c7030c8d352606780f08d23183434846458e0219126a3c48b09511bc606880f08d8f1b1c311c6f10c4535160b681389a8703e407e801a9a8303ec07b801a9a7f01540cd4d3d889a0c541a0429985060a6229bc0cf03cd14c629b84770a611ed63da8d3d04721eb269ec7c70f6b08f411b87b49a770f6469cc3cb0fd134de16b82ed05d22d0269ac22104a134ce1c2839718292be6011802d00522be2698c16b052d) (q (ReplayFast.packedGroup 6 0x25ae279817d03a2255e3298638833f3c1c4ac894d033e255a307c60f0ccd067e06081f500620e4c1d2839f075225dc4c1897d131e13f40cf895d062708440e6c56d16a5067e48a821b02fa18e432286531ab207440e6846f08da062c0c7819f007600f4021890912ca0bec1db82cb06f20cb41f983fd062625aa094c16302513c7e2d8827e9e3b12cc2624f1b8ada14c278cc66f0dfd3c5e2f38f158ac21bfc33782969e27179c14b4f118c8a0632786c28b051a3c32787c2d300e93c3627f820b03c93c1e783894d12be3aac1c989769e170a2c14684ff040e0792784c03d00b93c1e145828d041239a2782c2e513593c0e14782890389362e2598d8a9e030bb415249d393a63a8277fcd8d09853be601f8ef89dfb122427582db094d3bee2af84a89df30cbc15b4ef78912129a6a9cd53061d245648a874d1deb175c2e28ef3851e0a242c48ef189da0712777c00f05593bb614782890b120712775c02d0046243a774c4fd06f93b9e00b800f042a03ba772c07b13e93b8e0fe817c9dc3181c2524ac79d562b1a76fc28b051a033c0f54edd87fa0de274cc0311d3205f276dc55d0f5139f60168e7c9da700c47694ed9801e3b5e00b80ee9dab38e42524e998c76181c74c4ed382fa3b463208ecf8cf20a92766c03f00c53b2e0f281e308f6005c0ce4ec985160a345338ea3142d3ad603d80889cb7181c2534aaf8c1a0a924f6c02303ee05f24f4ce39094d279e259860493c30a3414486ca93b712d418749d3955e04944d649cb9c7605f24e4c61502f51b6e31c867d0db5265624d80550339245648a89e892a70be46fe491592a6272448a89e71d6a26544e581ed1afe18f43738d8b042a27b248ac9e1139607b448a89d3064a27a44ed8953139200a46bf807d13af18e4320863d1ab2187c373830f01120d3c261491593c23ad44ca89cb03da00c40bf86410cf20a9416982d505ce275c72d89149d8f190430f808c9d8b12241594eb593c227a44e48eb50c7a1b9c761c4eb09853b0601682a49d7f0edc75ec04b059d3aee03f84b506213ae603e808c9d6f15b412a4eb5805a272c0f6817e9d6718fc758c6d50a393ab614682891d593abe27e852c9d5b155412a4eab85160a34754c0db0a1207aa4e4c4b313913a9e0bb8ea58c82187c0444ea389fe0792750c07b0119373e2598dce8c3b187431e4251851a0a242b682509d3f15541284e9d85c2122401f82b89d3712046fe4e9985ae12242544ddd876e377274bc0331d2b03440774e9389023a4617e8dfc9d1f00cc24082fd05593a360468599023e09fa745c64302fd3a260588e449397272c3be49cf851a0a2412649cb9d12272c146828903de09344e74e8985160a340f28e6909fe265410089ec8e9b0a34147874b80920652142c2850b061b423a2c74d0e8a23041a7874a8e8b0d5c1a587448e9b1d34461834d1199141e1bb83c68a07141c2814e8797ce08046664e858bf63702741c5bf07893a060a58412866302741984e7f804607f473ec0631cf718540be4e798236165420746c38bc21b0a73bc09f0142006a725c5f31c9536f66de82969ceb041c2c1825e8d7f05cc35f4dcb8aa208ca47dc1711acd23866a0801b03ae08ba46ec351068a208240ec34b10391d962ad855f19b10f563fa87cf07aa1f921ebc3d907ae1f4a1eec3dd0ec91de607f83c6883310643bc47658f960f4c3e943dd87ba0f443f440d98a7a158206ac0d901aa05723b1c581083a372a3abc75711f61d941a688e08eaf1d5c1ab834f11b91d5e3b1834b0ead39ce27080af068538360548e0c9ce304c46ae4e6f806e03ba130c2610cc319843344dd582d63752736c109083e3712735c03d031d39a606781e29ccf03fc1e246c388ae1b0c2d04697862a399a1dac3b50d2d399e2de85c10822053432446638c62198a316c4270c59399608483f89cc705342084e6180560a940448e5f8c4219ea72ec6070ce938be0b78e2e9cb7012c6eb4e59806603ba72bc03319e2006a72accf100d9384e2c58e129ca700cc728cd5d01dd393e23a847d0a65393635886c49c9710dc2334e4982de10e471743f786ca0fda094c2990252391e318866c9c8b13940e2443b8be610ea086c10d021e006a721c4fd1bb9390624085329c7f18843764e3d8a961762198c4cf0661140e28185d88357133c0d54e3b895238e6303863a9c6f13cc30246c98cda1b2422d4e35809601ba719c6030c7205fa718c5cf036d38be2fd84669c5b120415645a38532168c715c6d70cd10ed635883b488b305ac22c4e298c0e1b92713c307066138962f984371b81388e6a082309c43150407a83b48c67026417083328c4718cc38540b58252188c05a4e1f8092066270ec4d709d9386e2f182989c330e546704e1789360b3a70ac14d01790fee08484210b020fea709c315082138466bf8e0f9b1a1312706c3190105382e0b7843908cd382615d83430b9e0f126ffc1631bb717ac14c4dbd8c4a19b221dc43b1b7937562f6829888b317b414c8d9f08b137060b884669b7b05bc2334dbb821216041b283f89b4306fc03a462f899e06b2311c6230c5d364e2c083f88d871b5c36146c79b761b1c05b4d6d86560c9c18a843e99e30114023815c8e2704fc369471189aa0d0a387c4d509d91c3615d83c48e13036c28481e88e0f003c00b80f0836b0a3c0da413b883e) (ReplayFast.packedGroup 6 0x41c2aa82d3095609140338e7d0bd6058c04a860f053135ce245848913b212146f14ab9889e11441648db505a600ec03149bb889e11444938e05122d19e6244844b089e2ae46f283eb0aaa26ec33c803100463e0417b8e8f124d19e6169848902fa190431d86790c0e12ac27582a51f020bdc53a4ab98b86112c22785d10ae60fb2516c29b049927462278451146a38144e84a11889e11447a249c99392018a507c56d1bc927ae22784511c2d270e21188d88f471e941e987a293330acc4a8460d8db2128a1b5c2df05ae2972159c36b133218344e189bb05663d2456749bb889e1144245848913750ace5078029056625144f5817b0c82185c03080b315710ace2268451142219f45078029089605ec320863b0c3e19e43038eb5054a129c5328f6915722a141a7835705660d9446a4a1180523612507c2d31eba2a1416d8ab8940f00f437d460d8c1a26642598029140e26c2306c9990052183475086cf8c3e35ca306c36b1332183425980290d9e281e4618ec28d9f00a455986cf118728b437646cf896610a4262460d896600a47a48997064a1b3c30688c28d9f29645298a6b1f0213c4367499986d6281c4cc4a09898e36346bf4a07941e3db45048a0d1ece17542e184ed140e13ac50884c70dda190c6bf8f8983da01da508c44b089a108421388f094133d244cb8a0914220c941c889f89ecf00a422684511ecd3db6014844d08a2047c7b3c17b0c8218f430f86e7011a01e419184ad1d86281a4eec9e902f526ae19782b686d70ca41b589ab13ba12c403e8029153605ea7b0cabf1ef23c066be832f0dc63b5e6ac8f2c9537112c22686410c7a187c54d4a018066379c07749dd805226ac4cb8f49151e2a7c27889dd02f628044f386389cbf04dc675c20f00ed2a6e373808d098a047c7b048ed8896113c4958935126201f425884eb1afa1b8c3758d590c3e3cb41888f35069a0d9447649ab805218344d54a2d8c8605ea4d5ca2d128a2a6c4d58d8513d601f430180bf01de00dc7808a64945b2a6c01989ab1dae00cc03e806d00e602c455c80890c4219ec51688c314c928b67a48acf089e11447b482fd150a2b7c19783b10fad26ae03e8f49159e07b44d58205145a00a46bf80c90c721904301861f007627ac4a2803300da02c404449eb889e114401f803d13772a1470289ea935708547a48acf0b86174457b8573070e379456f4997826e112c2268f6291870a9445fc2ed05ae0ba41728a7512623d54556451182d617b414b8d9f19d50dbe72f82a486d726ac1b5836f134600ac16b82a50ce635644d8832f1e5a270a1b8c3d309450dbe7c185d50b86113c226845113620cbc16d89c309da12c42758f2d1186235c469868b1ab21a4415386070dc618d425184bf09de0dbc28885550b3237842968c1886d726ac4d388bf06d6268c4e18451089e38144cb8f69122600f400f8f6d136a01f47c184b106e21b6479289b086e3180c1b8860486d726ac45f89a71f0600ac4dd82a50cf2270c258863509de37841b589b49377113c22882d305da0b2c0258912917f269c45f89a31ed2244c2ea815b0b86052422689b1017a270c27680b309d61d6a45fc8bf137601f401582e91ecd22fe4d3807d1eaa244c00f88bf13460bb47b3c2a50ce635647b383109f07113c228848b0912265c70289a69ecf12c44e148bf82b6052422689b11ece22fc4d38f69122602f41798f82917f113422882db065e22fa7b3c9b102b60524226845105ee0bf44d38913017a3d9a7c3c44b089e0faa7c2c9351ed229e27c1c0b30e9127762278451091612244ee8e0514dd3d5622784511ea93e062278451091612244ea8e0514913dfe2588a6493cb113c22889e51c0a29f27bec0331ef701240394f79889e11444f78e0515113dde06781e89eeb1a4c3218f73805205ea7b8c4ff019e08340f4474f81660cbc3a742b78086124415b4f6f8896113c17e83ea9edb113c226837b1bc2005c23d8db48ea31a34796474f889e1134228874f06ca1d427b5c04b1b693da6227845100960be41654f6781660cbc3a84f6589fe07a27b1c5b1087d3d862cc843e9ebf113c2268dae9ebb113c226845105920b2c23c801506453d6e13e80768ee71dcc3f8c41f0fd6109c3f84f5989fe14d27abc14902a204e20d5c09d03553d5617d8e169ea7112c22784510fae1f941a587e69ea317ac14a4e2b9c5616827a7c3851e9225ea69ac29b1a693d36110824c9e93113c2268f489e9713f46f04f4981a20dea7a3c55507d93d164b48e0512a9385e02582ca8b47178c2c085a291bb015470b481d91ba207440b47738ee6106620c87749e8717d42bc4e5d9cba129a70ac1411c293d062fb8dc0960707dc1008b0293af01f425889d69e7f17d42b88f3d8b9e13b2367c6cf1d853cee77e8f399c7205ea79bc007010d3cd603e80889e670cb41874f3183ee2f6a796c07d1e593cbe24482e1007e0ada796c4b1061d3be624482e11df13cae110819a9e53122c7354f2789120b842544f2585e613ac2534f1f875e15541f747798aa61de26a7c2c905a2012c182497780fa12c46a7830e84a3256412881ed03de273c4ae42519e3e260c10a8031122a0e2c4bb84fd072e25f41288ddd12ba259410d8491008605f40c78d4b0c753c7e10a828b051204dc78f4f2389fa0ff46f44f21806205fa0cfc19f12bd))) (q (ReplayFast.packedGroup 6 0x279459c49fd85da0bcc66d418d891606324f7c9ef03ea080465149ef9e6230424f6c9ed03ee07d460249ed97b2080464b49e585ca0b5c59f425184a2257a281c50303d1276622880a502b927560b181670e2926ee3b680e50f3925561b2841f182918ce69d87f48c4b132c04c866d0c4a1a6431980b6927f136423f4697885a0c5434b84670282051420885c90c911bce2f686f291db02641a784cb0665234e27f852c8e0317042e485b28bab17bc2b843e982da36c2184c38907420e7c1848a6a839b059409340e3839a038c1f4898081c73d2c2ea821d0762038c06f82b312023d4c4ba40e381c6266237ec4eb065e0ec44694659840e079a32bc6f90ac10c267a58a58839b196432b8a650cb2195c52986590cae07341598962839b196432b821d1dfa1b8432181cd005a0eac0be8a3303ea15b41848a188caf038c159898d0566195c4ba821d1dfa1b84356c64314f1195e74986568cf30acc486465981c60a8c4cc89970655195e1f4890c8bab0fa44bd44718ada0ae21f4c0e305650eae0fd817c8613081c69a42b9842235420e6c0e305662552071c0e305723d2c18481ed03f6073452c8a330712283c52e41cd9e960e7c1d28393158a2b2c0e68a3a86130ae47a5821d0896113c184839f07262b147a38e9886130ae47a5802d01c6087452c838914ba05f431d86070756155418443ab8c76181c04a84a905b6294a184c0950896113c1f482d3094e294c2758a64857300b4071821d012a113c2268451057227545358201072a29646d7837b1bc2286405f801908f613bc23e8323149a0c244918de30432074432b8f7f08e10ae601680e301be0874227844d07520b5c6f789ef1b5e0dec6f08a2f017e005c23d84ef03ea0ae40e8821903350c2601f817d0c7219f4301860506123cba15ccecf0cb1038e10e80e308ee378424089e5064a0eac1ca82b881c708740718e9113760c942ea83a107120eac7a582b88bab2a544c08aad1e022b7a1d5c97b151e2a9c7808ace85732a7c4c98f6115ed038e15180df043a19e41928af905723d2c07180df15f22434495894b128a24c41b3c9d70ce10ae606f8af9064a17542e182b9121a13b447689448573037c57c83250546038e01f82e1082a025476687010c2618642bd85550cfa1b8431d8f2f0572129c0be83cf0a7a17940f6820103f6038c2b086030dfa1ab41d583670c0a0c245a98a9e8cf3276433c838f126a2a9c01182e1007e018c30c86e11dfa2b3a33cc93f15660b8433c86190dc23bf457549e593ca2bc41ca8aca93cb0e9c1c78ad293b3113c22684511b5e3d2c1bd8de1003211f419189e5074e252c5178a9f157e008c0fa832f13b205f24f2caf1127e2acc54b8a29065e27b44eccf2f0d0b1a1432049bb93763d2c4ec8af107422b624ecc3a707362b924ddc9bb139b0e6c1c78ac493772b2c1c48ad88cf324fc0108ecc843b087433c462985ee3e1a10ec9cd1376008c227845114ea279410e8629072a0e4c1c78f7913b238144ea82f709023bbc16549d994922a041928a1114de2a140bd807d09622a6a10eca1b089e11346d78f4b06f6378410e8f79002e11ec0fb896b1b6a08644ec819d142206945428db913f9286e06180c1143618a4284821c94f3008c0bd4a758896113c4e8c78d07961e224e6c9cd14ea28444e689d900920acc54289fd00f612cc76186e30dda192c32181a11afe06940fa81fb032a087411089d09437113c22680bf01860e0431449cd88a2113c7028f6913aa3d544f289cd073e26624e6c0df0cf1183e1698072812b183c04a49178442079c00b8f2a812b122424586790912122c04a89cd1ef10876227845104390256244848b13ca283c48b848909162744244848b14f23de44f280951f023d2c1c98628812b0254244848b143627440fd891694f307f404a4a1b922e121453c809503da122424589cd1ef215b4240853309fe278e0fa8a1a939b080404a49178912122c33c40958912122c242860f13ca245c7c08a7913b227344dd80950cf1273617e8927806a3dea04ac4890916249c7bc84850c1e279448b8f8114f2276404a846d089e1134010817d0c72194c4e683950c52278c1bd4ab9848e0fb253cc44f08a20bdc16449278912122c30789e5141e025248bc4890916249c1d48393122e3de24f1c0170335273610c8221143603040e849278912122c30789e5012a26647a48a0f0c520e447bc49179e9618a2480c5d50b8613b2307c4890916183c4808f788c1f122424583870742183c31449018912122c7a58629071219e61598a108c1f3d244cc421d943638144e64095812a122424589e513a217442e185790abe112c3fa844f1a71025624584890896113c04a8f5f043a183c31483eb07263e0417b8a7505ee0b4c2458489137600840be89690c8202cc30b80668c53113c22889e31c0a29e2307c6791331087604a8f5f09123d5453c86791f0612242458393072a3e047498f78812b122c244848502ae174411786791f0608744ec80950042378c493421d89161214227844d08a238141648db505ee005c7c0839306f6278a04ac48b090a113c228817d0c82185c04a8e051eaa2ae448b4095891612244e8817d0c76181c31f865d0c82185c31486390ca619e47c181570ba208bc236844b089e11044808a1b0182074c0e8821d1ae626ec0738de507d6) (q (ReplayFast.packedGroup 6 0x28fe56583590d3e19da317c4fb09f2176204ec09d0c5d28f651f8a3d02b9406e2a2854308fd02de0b380b6a033151c6dec2bb0e1a054c1a14d699e6a35a479640b79b7a02da80bc5ef0b65335664581f719a9019e2a383c480cb019c0008064a02b17dc1f38462a0270b241ee9011892e1762807c329064611d4156832a90e3146443848758996133443a48718f52146c438500d8942210a718ce310465402e21c8a3aa01311cc156404f809e0b2a313c1670531187630e8ea08c4b059c2f586250531039e016817d0c4e039a798c4fd06f11a46038804500960d0a327c5c90b7a13b21b6c0ff14de35ac7678f30835706ac19886990c9d0c3e2fb8d66801b0c3c3498691001a0db431a500785d232aa784c0211e113e9e2a68fa6a00b008c0be4fb58bee3ed27b3c5531ecd3b3e24d8ece8a0f03e42834f2b80963caa801c49308fd1f4e01487d2a003004c00b80729f533ea46b54fff85d20b7c66d4ffd8096286a7fdcba9160631e27fccb031905306637a8bc5073e0e1460c4ff789260cd469d4ff580923dfa7f9c081080e04727f8c395172d0bc66d682e305e22ca27f7c1711b61125624a81969fdb1de41f64fdb85c200fc6c840a3814602f27cec52707e13e663e487d093b701fc4ed4d2987120e6c6944c1587420e641c38c1497df2f8c5f7839117d13dfe24a81989d4f00c44e54da5892a3692747c48b139533467e88216996732cc1d4839319a132ce6598395195914ae11886ca8a4714ac2918df89bab09541018f969b5b32ac1768b2c963336b458c82e5163936b61798f989b3f00f46c84d9d9b5600946d6451d89e21472654c5091fb51f4e03d8ea6879b0f343e947e99b3a1fa2457c10702511fd67ce82e505b632a23f4c7e90f85116e06a837a8837058c3b741cd8212106c0e643db87b622bc22d88b087b73a3c1a88f7e87af0f5c3e783db0fe922b61e283d48bdb033c075445b869622b20b5c16b0bda116c6cf8dd49fd7149c2b94fe9862a0cfa7f3c14302a602f26cec7e902c61dd21fcc581021210841fc46639b3a198c73647b5879a1ed27f2c43706553f8e021818e987730ec23f4fe185ca2aba7efc55b19993f76663855d1a353f6e06d837e9fb310bc2d94f8f84da3e3a7a3cf471acd3f5e0ec850a9fab0b5c77b47c99faa1f243e74fd586a20d1c3ed4fd38bd60a5a7e8c0d101d50f4e3fc87f307a61f9a7e7c3b706013f3624982d09f97029419f40578142015a7e4c02312d536460118d9102ed2d067e482f305b62d027e4cb4905c233fa3f4c16b02ca1db23e9c7cb079e1f4a1e6c3db079a1fa27e3cb4905da338a7e2ca6f07a90f7624982c887ab0f741ea4fc3847a1e7a43dc53d10f53f0629e86b89f7f013c1664fa981fe3ea41194fbd803203aa3e4c34b0f913ebe1ba8433081d353e6a782fe81eb02741a280f49e33058c14b46b982c61ae478c8fae9f7711ec23e84e29f7308bc11680fb03313ede2e485cf03c23ece7d982328c4710a43114dc5820e37127dac3e711f53ece0a582689f630a142c187058e0a168249fc4dd127d3ebe2ee85150ac12fe660b838517f13eb621c8dc09f570f0c1df80fd05993ea6284847e9f4f07641174fa59a860f127d1c4fd0a6534de1e28d37077d3e8667182d719fd0ac604e80f581ea0ac27cfc5810212188e2d08623024d0cce28d87a885630ac42a083329f3b32dc16b8caa9f370d8c1e34f9985da319a7cbc0ff04653e560b98e4a9f2727b4170862c876703d41d94f838b82173c7c14f91849215ca7c7c1eb042d3e362ae8bae9f172bf41768b94876b012c19f4333876a0cca7c1c3e70ae13e0621385109cf70f845374d3781f20dfa636cc6d05ae319a206c411081a04541be47b58f6a34da02ece7b00b93dfe1a388b49ef3035c0ae411b8236044c1bf4f6d804629e4170803f1b213d9e07f82309ec30f8c2bc4f119e2218e27aec01700dd3d4e5a682e11a052abe0188aae9e8f050c1e24f4581ae386a79dc1630d712c3e35b86688a27144c3024b0380521b3c75a473f80521b3c001462d96062c3c0fa8b268bc31784316473391361cfc1a688a28e631054195472f8e661cbc1a5873090af0d2c42b4f318e1208ca795c047078d3bf621985b29ddf046c1344ecf80aa0662747c8b7068a22f273ec2111ccf15b412b4dad9b5a019a6b9c0511ae534de69b8b3c9c37098c0f44e138b92170421b85b29bc3004400a80729b7715b42414db58092011c1194d858a2e25da6b9c22503351b260b585ed0d9234c2047c55d1a5d022e2b683f08007023c001808a9aa336b46d54d3b80960b3269cce5d0549002e005808c9a6b03046ad46f78dee1582312c3550c492a5e2a58a9684a33c1c1284c3d80523cea4b5c1f712d5301610a807697b307ec73e46339bf618ca1d5c02d07552ce610989ce95ef107c6dd45078a96141a578c1631c352b662198e12959700c41524a9b8912122c61e46a980f61aa254bcd4300360b0c1e24a85863202a419f4a818066120417c82ac94eb012c17d8dd694df154c733475389fe081c29947458ea61d12526c111081d28ee0b784648ec3014c16547558296050c09c47538eaa1d4c1a4835511b51d4e3aa8753068e1d82514c4b706451d561a98351068a1d5250dc49305992846027815c93fb05b4050815c93cb27f417089fd13ca0b6c59d49fd93fa) (ReplayFast.packedGroup 6 0xe4401584be8d170ad43458a6305ca0e7456e83a307520e4457489c1159a1bb41db8a8311b619f43398aca8ddb0344350c37b07fa0c9a34fc2db11b51a2e4c580050d162b74748894305e60ad4224844301660d6c34d867d1ab2236c1868a8315320bdc19282ad15d200dc1d389c08d17001415a844908860bbc1cc8ae9064a262c54c830d0d1619fc34e88db06b62a0c059895312851a3e2fb84628d131a7c340460f80560c3434482a4897f25e44838967121611ec4bf83ad85f63afa1bac5f311f5001615a84830d42001416d82f31506250c02580350c1d0b8e2f98462800b0b4c16d82f305de13ac1718375000a24a45368a93072a29d44d4400589e21114223830b097e1a4c34786430c120dcc28d800502f90dd623983ad06ea24a45498ebf14d912fe258830b1a9a12fa1d6ca8d06eb0dd418542e385de0bcc16d82d3130a11cc23b82ab064a13ac17186ed062a0eb2376c2c91a7624dc1db893285c7259c4928a7f14ee167c1718a08875b0eb449b894912650eb675e8ac9075a2b0c6f483a713710eb62cf804b09d6111422183b712f2131c1d686ed0d76190c21586711afe047c7c489b295932b241db8ad6930b13ac17982db05a611cc222844709e20aac1c68325127a29fc0258d3b075a0c64304898500351a8624186a10569145e275844908860d64352869d0d46190c37286df0a2e401261dc44908860c2c1ac8af58d3a1a2a577c4eb0892110c2cf83590d3a1b942634a698bea13b2515c5470ae1261605f837292db236c340869f06b1239e02588e692b7005c075494f85fa01d2350c477129e1a84275895b153a262c5748f730c7219f446d8a83074e0e641c689c115ba3774566495b8d4213ac4c5894f0892110c4b68a8311b61a1c34086430d3e0d6c059894312b60bf4574839915b925b635084eb131600a44a7811f05f2250c059844908860d6c35286190c423cdc816495b9afe080409b89c08d43253c08f8449088a110c1538359153a1a9435086430d76256c4c58ae914d210aa4adc44508862b8c4c2859f0855253e2398a2b0556262c2758449088a110c4a7895b06b21a6c352867d1ab2190c46d830b200a259c4b6890b1a763fdc18a88c7119217ec276495b95de242c011817d0c7218ec33e860711b612ac4b3855b05ee25fa4a7c20112b6253a577c2f905fa259c4bf860d8912236c2ad867d0c19256e0f681f701e2033c4ad4a2b95c611242218a2b0c72190433e86a311b60d6c54180b10166250c568c03505f238d2515cae31afe07b410081f713822b445154ae38892110c27583590d4a1a7435186430dca1b7c6bf85178986131c235851709452b4601b8d48953b111422184350872231a543c01100d925de4bb8a698a3635fa4fbc4b31c1d27161c683a714ae37744d049a58892110c8194991840240124a4c3b706f10c3622484450619241e4bc894f12ce37744bf41cf89e607dc0e748c19af227da45cd00101d51aae6eb89a085c707b41008e9713490ad645c8a6905c627142248445056a2524460869b0d4a3564310899101661aac1868a9c8d570c940798aee8617112422284b106150ad635588c10d3619f415a88b914d200d446d8a8711cf0be403948db8892111c76248c18d56110c22488c091731aac2248443117219d434e88c186b213ac57a430d80fa0c3245cc2e3138a3b04355c6ab05ca29a2355c6ab05e62522355c6ab13210d7e1af80b11c691aae17189c505a600d457a8449088a111c156847305b60bbc2758a8715c6012c75e83b715a2030c1d6860906e60e3c2378aef1d860c943718ed715390eb622484430d420d7c058807085c70b8c54e8449088a2bd4258830b06eb35643718d7c85c70b8c534832515de0b8c53480370892111c22183ad063a0c6c18a86ab11a2350c45c8ae307062b441ba88cf05de2302467c2a7187522e657a82e314d21124223844309d622e416982fd05ee0d644a48a870d3619f474e48b98892110c57a84eb11b60fc446085f505e60b6c27689491ffa2a1a355caf515de0b8c534803709d611243558e2f0fb91aae7e880eb019a103c07685bd0b9213b4410842911c50eb657782e314d200dc1d686ab15c628ec7e8838315a11aae1d682e314d22bd401b8449088a111c27586ab119e235c1f08e491f7a403a355caf509d60eb4222844706321aac81a88e68d572bd41718a6909d6264401b890708820f8474289490d560cdc163801b00de02ec6ae46ab888a2a1c81282db11910eb657a8aef05c629a401b80df120e11242228441027a16d4223844311ca235418c8d4320720f2427588f109aa13b42df85f10bfa23d445c84290532209c335812b02621aac0ae83ad066e3e6a81cc03715c60e0c56880d11bd211dc54b82aca06f17ec2314e85888a110c17980b3118e23247428748a06b17ec387503389d60d62171c2e312920bcc2248443159619d434e835b01662642171c2e3006611242218acb0ce619d433e869d06b602c403682b58892111c01d804b056a2a1a51fc449088628fa818c4f706e50b8e17182d515c629d4543502f89ee0742188c4b1062140b600f8060a0571ab4343502986ae0d3c44c50278a3e149449f5021851a15242ec405580aa4082812c5fb09aa119c0a28342a04708040fb8bd6a043126c166501f8a9e0f12199c5150665407628285010bb1)))) (q (q (ReplayFast.packedGroup 6 0x1aba09ec28f09be1762002c44909f20d7c19d82c50892111c217833b085a1afc16284490f7a0cec1af844107c610b4002813d08760b542968481065504f619d835f08820f8c1628449027a1f7c16284490ee20cec1af83e307920b1400285310b7211243f086b9066a08d44bc87ae827b0cec1af844107c60b1400285b9089204f42da85f30b16392c0a08faf02320edc13d85330902250c4628fc306711106162869a885f0f843eb435f867600142208517085a10bc240846508c605042fb8eaf06bd11062208517889213e6162869c88830cac216833a885f17cc217846286bf103c2de8462823310bc07641158232045219dc69f058b0cec18a82c509f20012162c2c50676164c2e08005062a192428b80a508860d7c22082c50dda24f43e787f306aa1c72376c35f0fc5145e2fa85f10a5911061af833b058a17042de80050ad20c5419e8441076e0fb21e2c3f107da0aec1e2435f8d2e0cee162835f0bfe17cc37682350676155400284450a62145c4bc870a8ddb111422187eb0dda0b142fd84450fd91bb616285ff0676001428685b9088a16d437683c90ac21bfc33787c1027a16d414b46ed8b260014376848109d624ca376c2c50be60cec2aa85930a5a001219dc2c50e1a0b1437685930b820014222844311e615a42fa901911e2231c19d83550eb202944a989070c911c3622285f70fdd1bb62228447088623942fb88e88caf05c42324593858a11142c986570bee1fbc32b8005058a13fc2c985ff0a2e111437682351ae21c2e3e0823b0f611bb61628657000a1bb42c985ff0792111438587c08ddb164c37685168e1714342dc813d0b6a3c52376c2c50cae164c00284fd0b8216fc1e282bb0786050c0a984650c92244419289608caf0d7c2c9c2c50b7a170400284fd062a110619e89370c910f164608342867700142408960867314342d88f1308c619ac1e48656866b08ec35c42d589f613f452642c585aa110c16286ec85331c2c337829885ab1a5c16a42e7828e119a16ac517058b111419a814502a6029416282d505ce359c1f083e311961d741aa870f11ed0b9e22284430eb223cc16e88c706aa1c3c47842dd8a8e0f9438642d5858a0d7c2aa8335028a0014233833905aa120419284371d5e234216ac339066a05146b383e1058a029448882dd05ce0b5403a892485cf01d449042dd85ce0b745234339866a05146b384670aaa0564002844106760cdc1dc862f0bb2169446442c586720c5419e82bb066a053456c869702b21104002862f058a0f5c29683f10902296c4a48adc858b0ce418a833d066a056422080050c5e151c2ec8593058a259c18a832686730cd40a980050886173c26e84d906760f141e384fd06720f941f1896712861f3a19cc5cf066a054c19d83c7000a13f419c814d15b2232629684f989020c9a19ac8c9066a0aec7f44335919234f419a896d09aa110c3e784f90fe525e61058d7092db1a5c4644967890211fa4a9c4dd058a0d0a4a1c2e505b6291a464c4450f1513e600284eb05ca0bcc5318e9312850cd6002844508860cd427c85cf119213f41e181431ace1faa464c5cf09b2001469b82bb1192120480148c989aa1114499896109d6232227cc335000a1104324834309f20aec16289531222258617282ef14b5254e24089069267298c56e839f070a27046f48acc866b0cd469e44f98c5e13f427c815507850cd619a831512650cd6002833509fa24fa499c005090224cc4a48a4b14b60bbc2758c3a92930b942758a3e926700142408a9914c60b94307898a866b173c19a8932927b17042df8dbc822b045400d43358b920cd474083c2926f053419b841292670f041df81530b9e0d0a494ce47052d244622287cc921700cc7e84907862e11fa468c33d067e173c460c153078d1f8e22186ed888e1f9236fc33d067e172473146ab93ae35fa34fc44308921f6a34ec4450fb1163e2c7859308fd1a6e22384490fad1a2e05283428c1b00dc1564517888a111c3f144bf8892111c221842d062a23421afc44508861faa1acc5cf066a0f1a15ac0111f79001600282b50d1612fc4b082b50d162b8c0028359056a0d7c345436783763b3a1afc4bf05e6248402582d30d5612fc179892106ce0b4c2758449088619c432086a306bd0d9e25f84eb00662684338863d0dce2302002c69b06b2183434582b5000a0bdc4a982ad064a007401b851715c60bcc49483671221145e28b890a8d371a6c34e83590d160ad400289530a2e24f234ec68b056a145c1ac860d05ee001415a83a712a60ab401b89108d370d6430682b50d1612fc52f838d14ae1a6c1798921075a11ec4e2469b856a2bbc34543598d1613ac37686df056a112422183590d361a7433e86e50d3e19d453f46ed8c1a0ad434584bf000a1bb236fc60d056a1a2c25f80050dbe1bb616d82f3148e3a4449246df856a1a2c25f84eb187624cc34584eb0892110c4b6460d856a1a2c25f84eb0892110c36f86ed1876241c306896d1267291c1928a6c920f1bb4275844908860d6434d867d0d3e0e6453d460d95ae183453f46ed85b60bbc53d46df856a1a2c275844908861bb4177855b06b21a7435186e50dbe363c25146ed856a1a2c25f8a5b000a1bb44a989368ddb0ad4345851785e6145a33ac59f098d12fe17289a5073a1a6c34e867d0cea1a7c1d482a51b56) (q (ReplayFast.packedGroup 6 0x13b2554ce91064d2a662168322952717dc233454182a606da162c2c502150ce62a0833889b7136c0db4a6394c615dc2a4824c9523077c1344a8d876e2372543c5f5186d2a0e2b185690bb129fe2e785c10ae126a60a2814d064a04e24d2c54509391bd65e286f5134a26a2038c03500e129ee2f18e2b052929de68b84f7194529b649e870e94cf275414944cf878e0faa07ac4cf01e9298e2fa8570876715041d94a61884a371252fc77907d5296e2f78fea8cb7196c31d4a578a9208c24dbc025136d158629f823b0ac10ce61d982c5067129562de846694972e5451fca3f174d0ece1b283b2948f35547934a3f87222eba518cbc903ee2f4a511c38919d9285e1c18bf2941b058c08481268b4316042f185a09417198473a4a0982a217624fac5490459275e10d86b70caa352c4d949cf85ca3e821b9c447088a0dca4e2c02900fa38ca4e0c4b11b0205fa4dcc5b10a6926de6a88062936712447f149a9983e0e4c69349a5879230624d0c2270335267e1f388709317135419e47059eca1c2406b80ec8d6b160457b85dd0a2a1ad438245058a0a0de24c3c40112fd2616219827e92ff004c008812f023925f62ec8405039d25e6294857692db045c041496799c6346c1d48c0a92c3125c2a38ebc92bf0d14451495789aa3ff24a4c171061d250e16085531f5124de27e85348f4f1ddc07287a6926717bc2bc492587fa10fa490c5290905244633f80db1ad5240e07c88c491ff13f41bf48f78b9e17042bc432181520c82479c51f0a4a11fa474c63b08d6396a465cbfb07322fda464c607094d231e1688479064523162a383c286ef0b0407c83c306ee11fa460c02b1157122c69c48718be610dc231432186421922433cfb500d9204626a8fcc8fdb17dc1f188fa8cff154c7cb465f87fa32a231ac2bb0d15186e01e806286d300fc244801f00f612cc32f86350cfe182c1b48e9c891b376425441cfa03a0dfa0e5c4810a69072627e818787fa0dfa0c2c1ed10e1031e23a847d0a6903164be8a0b00f603140148ec71ee5031656d897d0b9a031c06282890516047c13f85c50b66061c56a859902aa05640a3814f051a049470889b71cd2061451141878966282a063c11f12fa0314144828b04fe16c45708adb0b32282c06384b31c21031e062828b051a1fb2062c0c714463aac0628ad51582082c1c68ae0818b07b4062818312fa0c9456d8a910b722aa2063c915028e053c0aa8159018e083c51e821b042a2b840628183006e07b413c81790c72194c6ad80c91fa22b02063c97d136e00b40f6828f05122b6c6bf86410c7a187c3738a0b00f635e47448088818b2b6c14580c715c203145118eab1ee22b041c989b6830b07bc59c8a3c818b282c259891512fa00ac03d80c5023e3a8430d861f0c9619046e786a9030e05fa062ca0b12fa01ec01584b3018e2b84481891502aa0a2c0ac8281028e053c14481850c96373c354825b04ba06a40c38d7f1c2219042cc861f04fe02341088a3d043603120c3c1cb039218140c38602830b0a2c14486390dc605fc78e81ed0b3209fa063ca0b00620e445608eab144607dc279891512060a04259817f0c72190431e864b0ca6181430f86e7091a06146ad81cf018e09744be8ea1018a13120c2c915030a1aa44be41898ca613cc06086050c0606246ad47ed840207dc4db8e6914451f8e3368699069e132c04c8e2706511f5e2278e3c8f8306bc0cc47b184c607aa3d7c0a51fce3822094c5e30212108409447598a9a08c411981d904ad09866ff810704c11c761f38db2881b0c6c206471385763f2a386c47308f614d2385ccb317dd1bfe28a88448ddb35c41f746b98aa60fba35bc0c9205d1abe0648957205d1aae2e78ff50461078e13781e28d3b408c64a81f517f5000e172800286df00ac152400386de000a34dccaf199e0e4c5f545b980521aaa247ca6f1d9e3d9a0d3c28d01ee3de40d1c549045d04fe0eb822a818b00a40bb86390c961aa40d384b30c7a1b9c32986450c862c0c6bc81610bbe03140c780410b7218da062c46d091e074436980c5027d060e144828d0502245447f869d03da09e413d89f512be298477280291afe36e431c86410ca61abc533869b010e28c4107899f0182356c0c1860a810f12cc6bf86390c96068c31e86e70c7e1974320861f0ca636e40d381a90052021a34dc6af14ce1a74145828d142e3aa4104869a810f12cc12d825d09e6086c0e88009018a374c260808702c608fa043c08702ce2042357c9f514c212cc4af8ee50d3a07b46bf86390c96068c31e86e70c7e197432989151b72069c0d4802904f623fc140828d0512082c10a8211142e267c518825b04ba030410d81d109ea180c02084c10246039a260c13f0cda1b4c35788ab1bb61302357c5e30bba090234ec69d0d5e07d40fb81ef133e299c59c8a308d5f1a7448a828d139e28c434fc21b10651a76145828d142e3b247548e690d3729541ca899e8b7313d438945b59dfe3dca253c48b094d164e145828d040a078a28bc517183a33d41c98d248a2f2fe41cf838919dd0ac626782b089f30cbc42e4441888219da26fc015150d11063738d78885f261c5758f730c7a1b9c50684b3089611442618b0315660d3c1ab886685d70bac557435f94f238e4793433b9e2205ea19cc41d02150cd620f8e6485ab151c1df42c58d6e) (ReplayFast.packedGroup 6 0x112c22789511e9e26046f283eb0aaa0b4c04a8ea6804f00341c9800d005e009c152867b0c8610640a4842f1afe264a217c00d005e009c152867b0c8605247a58d7f12f510661d4800c82af13ac6bc4027917e00360ab800d083210bc19280270899055e0068f6f02ad08762888850801b294c0068a6b19da27e453284b3012a279c3718ec281c735fc0148ea4804f00341e4848c801b00344b1800d004e201c4d14027804e003452e844b089e18cc0068a5d043a02540a485551175009e00684510566009c071445180f627e2071cf4b001a296406181571eaa29240718043141e28cc30186390755003620c842f1e96055c7498f69006a1204156832505a6038c480809508a20acc01385c30aea29f456f8a95155a010c258807d065e00322e1c15700b23e145478aa7159e26ac19787510d0115d60ab8419085e3d2c7498f69064a24042288389056511462278451130226344b7897512f61bf44b4444d82922b7c54a89810b722ab21b5c279087d055e226802302ae052404a8de506d63e1a226c149083210bc486844d12460c9449589450b7224c2226c67907520e4c4a58f4b12690dae16985551395055e0ab836b14ba2ab420c842f130211341928a94889b05242dc8ade86d70dac0a48ed2879718ec3038ef686d70b4c2e58aac82af055c1b582ef12610dae1e5894b11b215540718d4706d61b821e5c3cb0742244a1e5cf49070e24d21b5c643029235fc486415782ae2362184c29b04a9055e17a85c30ba2055c2b841e78046272a0adc7cf07961f2a0abc14901c605460f39004829307b420c842f1b4e0524100899882930dac225844f07d6054420c842f02ae0dac1928a9f132615d4226815b02920bf430d8309017a1d3a0abc15102ae37ba2bac36b02ae05442ba8999040218a46f7457582a215d44d3461b82a2252c100891286130c244d8436b83da10642178da706d626622bac20115110dae1b58151091b170c2e8857111b10c260a8830886d705441008ae48613080455f421d85a60ba41b5415182a2106421783130612087424682d306d60ba41768938843b0c2420c842f0b62265c0a883130fe207b4240853509fe289410e891c891b038c1848aaf1246258c7b981e78c2a079a184c0e302a2106421783131e960c24246857512c6296452e861b08e63dac5248f730d0a0ec230dc3090fe215d44758a188aeb054420c842f06260c2424680e3012a16c44cb8f4b0fe207b45a984811ed2155429a84a909fe1b645108a250e4a19f41d8448d85a63a6c1b54309891a1064217815106263d2c184839315890c261518309091b106421789971331087617a821d012a112c2278999004237ec24641e78046186a0abc3631e963d24226415183ce17442e185730aea113c0ad8157089605240a8863307da28f20f3c5750fe228540f68419085e055c22785d108a213fc07181810462079c00b85b11eb211cc24082d1146628d416b8aae91d713fc0f68419137210ba3f8c1f51332106421781ed1b4d15d62ba81fb133115d611a85d10b86201c2b98de5046a174440385c30fe215d446cc44b089e18ca403c419132e10ba3f8c1fd15c91d7e134827e8e4b278c4d345cb85e60b6c2e5893886d70dac227845114ba292417a8e1712450ec61d88d94889b1134227899b1b5e271c4da47238942201a2e5c9eb14f9106620c85cb071e1d7c60289988b9710647a5875f0b9629641d287228b9710647a5875f0b961c8e60289b48b9710643af8f4b139a3a4c49a8aa712f6056c2258149089a049405980bd0e4a105c39144198b86172c20a85b30ebe112c22687f10832113422587f11052108c41348bb805a272a3afc75f082a3d5a3afc27d1e92037c45d841d0ebe23bc159897a91771d7c226844b0fd51d7e2268423082e23643af827d04ea22ea46cc44f089a09f4475475f84fa105c575875f03862362477c44b089e1134477836511e91d7e20b844d08a21d7c1a689c28ebf108c3af48d9889a114421188f9069623624e3c20115a5266e51789c703ee266a517c20103ea28ba10ec03d007e0872676c4f109e629647af8a18999f08045b545298a52148423f4cb38f1a0f643c84c3b9d9e29ba61bc0cf041a03ba523ca471d392f561008bd49833162c77e4bf394f218e431d86450c0e3ca410c8bf293ef27dc7b94bfb8bee382a5fbcc1b1a662fda56bc5df15ad1086210810897f310dc1944bf39d3e12a25f7c5ff1c15284621a81111a89014e0298a1097d7395c09c4bc9821a04e25e2c0ad003504260848d93161e3cea363cecf068201520b4c35702d21b1a59cc26704fd2bbe2e785c10ae52bae1e5816a892700dc74a40218042018a1d9c49320210b1616283b28f471e8c3d44ae996ba08045bd4ae3862a2b0a570c0271ad12b76172836e95b713545344ac995920c9a56cc67f04a928260a78a0894c30fb4181416582ca298207ac3d101e92a460898a90935f08546d347b181ae1ec209fc0f7027d0c8626c83208b27033c2c94005800a26ba528c00514a124be002892e956300145584a39800a28e24b9c00512e52ade0028ab6951700145454aa5800a2a9255ec005157929ce0028a72955700145554ad788423e7a56ac3a11a512b360b18e6c95930cac21a8322958702943244a05800a281250fc005143d2b0634689da956719fc1f645f18be2))) (q (ReplayFast.packedGroup 6 0x23361f68d710cbe1de2458c8b10a22233244cc94911312016014802d16c11b26364878287b70f6c701880492a325f44d2868b12a132162e385bd0ae122664da832a90570ff4195482187fe04f44d3481d95060caa364c6c90f1903d636480f4900b207440d889910551c8e39188048e4f2084393834d10551fae7698ce28a5b14b475787ea989b24fc1a14be9885a11744afcdc70895232e0098de68bcf3b4c465450985ca257a013c509004d15862f385608cb313fc32c4a9988ee0dfa225c18108952a5e24c815c810f07cc04346b5883e1ad24a1c94314dd0db62a9836c9177122c45d49a7936a142c529847e91972a5c4d388ca952f33cc67b83a717e901fe6268d0f1a0e346403f8c84915b22b45f1838919592a0e54c8326915b0e141cf8be88fef2a0c74347b199562f9c1d48ccc8f2b2a5c19346c18f62085a34acdb512c111566a0822e8237142408d870886631b2422a86c10d2a1e5419887bc8fd7152c1df4775879222b206bc0d7029104263fb87750fd61dcc0844cf19a860f0a677c0d5039d03d622980f499db151c4994cdd87e203123ebc7d702b9093e0f6824e80a301440cc426584ca080c2814ccf9d9e0c0249bc16d017201a40358936817b05b405e40038056000a646c5e70529014e1468052945713442698a2a917300cc45c4c8b89a2134c2948aee987739e46258a58981706040cb844b922a112a602c525150d2fae3b08bea947b0ecc51e4beb9d9e372c1644bdb89da1c3c5144b8f987619fa430c0810035217e0778d44909321344248861058a217a0edc1db03c20932208c17101790b0e16082c308212d0e0a580831a812bd652c843e84a3312c37a419f84a2067a4b0c28d1a82006c0a480d704651f0e4b0857281eb1eec07a87c2949338542c48db11491202615980ea820311340804425884a108c4044a2187920c0c51049cf802a0b42486c90d05de273c16d8cdc91cf00d447349fd8a9e27f226bc4d71fe92bae21f832a95cb15c410888f682531da43c9878302521e2a02ec02300b92b7e2e285d709d92b3e6d682f3159d2b4e2df8f3c959f0b9459448ab806222aa562c5731d2615e255fc22504a92ab60f68530954f350412a4a9f88e611ec2964a9786461006200832a952b020408a8322951f3d4c16d82f31685276e6ea825693570cbc1ae8af513b51a264d5832f0d1112d66198cb9198201fe25a807f065e354c4d547e58d961ece7b383ee847b1df43c1823d0f211e5e5aa8fdb1a0d0ac63d987db0f2e0ac43f24a898faa1eec3b781290f992a0e0fd81fd182129f62a8822e91e333a470c8bf087a31e341e8878886ef2a5c1bb8506917b23c421088bc8b2316441344a5d8b8e2972535d01b0ae1099e133840312fd1eb62e98155115a031207ac7ad0f7e1e5407a87bc94cb381c2b985490339297625d855094b316547774a53864e0cac18d843e949300341684319863219223a7c55d177517e62fc874e947b003416745af80a206522d4c5a90b5d28d600682ca946708c41198a2f8406095a427c84f0d92218a515ca7f11ee14a4126499993322fb2512c5ef0b8528861e48fc49433112c0cd4a15844e0572507c17504aa08940a447d78fae153c23f4a098d3a0b944f749fd858212724fcc28f076636a24f5c55d1a41023e3b2808e93c70e4c1d48bb4939b03541be49c796c22db41c88b648b5f16bc0ae49c38ab62e324dcc13508be05d24dac925064d26c65c98b5f074e2e3a4d3c39f07420e6c67c49a3965a0b8465b45518aa2153423f44118b1e045420849a1897205724cdc8dd168126660fa8c8c932f15942b5815c93272e7416b8b94931b0acc10b498183ee2dfa4bec5670ade05724bdd01b0ae525d67c68b8a8b0f12742c3496f893226824b4ccd919ae0e9c5f649638b8e16f42b946898d120d72080c1010291257e72e836e926f04340a443b5808a0ed238cc481126d1c5638c80e50e2925462c78930929702040a44945822a103a0a7c14f028e04e249ccec702ed24d60718b8e8ceb363433a46cf80521b3c44f43c19a860f0244fc0291e690f461e887849137333c5df4899868e207a446c88d11320d1c4af4899911a226c1a88898912f227c44e834b112d021e03d80868817102c498c4b9064524ae2048a0892530c6c25d4923822a0c74041491d923a07ec0f78bda923b2f9c0fa8c88912b07d40fd8c8a9127302c0fa8c9c911b2254446834b1125244e30384aa88cb119423181431d0524367ff8fa0920339dc05e46918d161a4247ac2f7151923be05581b680a30144026814891d700fc170802091b302ec0a448bf83f234d2403c01901dd1fc672184fd07ca14ca07cc3c301f203ba3a8c0330ae91d3e2a48f908e4b08246d340538aa603fc1b68911003639dc08b8148801b003402946fd801a39521d9c00d07651a160068bea8cf30034541462f801a25f20e7c00d039d18a60068e50827b003409e461b801a394a0d3c00d034d116e006845a8a07003428145d9801a40722e8c00d0c5d172e00690128b8700348104575801a3592246c00d13f911460068e7081ab003406a444f801a395a226c00d19e106d600681b4889700346ef442f801a36da20cc00d1ac50ace0068d5c82bb00342ec4149801a057204ac16312523802017c5f707c628aa013c47b0a02387c119400d804e0acc013800d0292) (q (ReplayFast.packedGroup 6 0xc9a03fc05306da06ec136827b097607b405c833f00d601a405d80b105a608d403f8181157e052408a80d90bb6035a06cc0d910a61f1c42d87fd0d6a215206cc2950cd6199c37c864d04a215f406c85150f2515f63ef809d0f310946333864d0f0e0274418407f80fe094407185b900f631c225dc255079229bc31988fb0bb6195c12a83c914de18cc085c235097610b408544bb8f7e0f3c3e3410b852a19b43c483cf0cca1fbc08587b886db09e41b644619176303a1fbc7bd06961f121b6c0b900d60db40a580831a860db40a58fb5048e02e405d810101aa0c9c19482fd054e29fc64284bb082629ac2f7843e87030f94033436d817201a40358fb501760524194826584f6045421f425197722e945cf868916e505a6195815f924610fa04cc4791bc6136a029c8e705f6014c04c88cb02be09bc13c8f65049a09441b680ff02d219fa128c46100a615ac04c815f04f20934465826f1eca0bec025856511ce15040e28d69132e17446e18d4f068212dc128415f81321184029815f0422093446582fb1ad613f413283811a1e14946e88996870315ac6b584fd0422159413f837f14b2366c2ca8221036630e40ba842d0d1d099612682fb11ce20ac5c7415f80a60844126804b013237c446584610ad6159428688e705f608d42a081c51ad2265c2e8857d1a1e2ce4132827f1b86366c6d48d4f070206dc1a08225060e0cac0a4841502be1bcc2f3889307ee26ec604838517e10fde5338a7b0cda18c433283f7159a21aa1fbc82907ee20922f3c5e711122214405888b13762b5a379c6f30a2e1c9c27587c48e4f299c53d866d0c6213ac4168acd11f11bce3ce85e794f61eaa2a0c81109d9094619582511a0e165a128c327118e0caa04cc46100a60bec02580b9017601ac04c824d04a203fc6b5814901aa04543ee42518376012c02980b90176094404c824d19de1184035856505f6239c7678233029603dc42f814b038609f41378ecf14ba2d0c2b2856b096e231c7068fcd118a165c4cb42518376026412684611f6a01ac05d80b900a615940258ecf04a2088c5078a5c84a3239c19585b1016f2bd413f40998422014e23082fb11ce3cfc2f3824d0a92014c0e2809904de02dc07f8d6b0e1205a411940b785f6118479f8053038a02641378a7f0bce09342a488e7016e08940b4c1af025e0caa05bc1c51196150411981e908f636a40db40998096014c17d84611e7e07146f88a7f190a179c12685c30bb628942a48cf511ce08d402c827f04a2088452c8743057635ac1b1809913de05a439340998e7a1cc439980b70e6a1bcc04c88808e8709fc52c81af02ea241a39ec80f113a221c21088a484a30bec4738fb30906094452989428e4f1c9c3b3873d0e860d3445e474391ae108445b473d8eb610843a141698e5e0d3c1ab88df103e22d421088d4816f1ccc39a80b7110e05a444447358e6a1bcc39e405380d602ec05c846105f6321453f85e7049a28942a488e7009606ec767805316fa30e413f875519df088c49b475580d602e42a4823301ee1d5437a83fd168530e67d98b978446098c0a44b7d8176179c03580b90c51179e17d846114fe3cfc473804b05a607b41238d3f16fa37c40e2827b04f206dc0a2830f0bcd2df6473846104f20bec13d8fb505a6083c0f685e78dea26d42f34a0f803233bc0a4496f97ea22ec61c4461941e0bec2308657085a23ec2df81bb1d9e02ec05c88e704ae0ae410789db120f116c37a462f900a36f476986390c82194c30f8089172e1adc5be4461941e241c17d804b00da37c446581c511ce095c12a82b904da36dc4b78225178e06bc193832b085a25fc0a484610c5e1bd26dec80502fd283e12b827b120e283c0dd860104ae095417d88e7009609e41018b8f064e0cac21f88c7863a0c544634a0f920e283c12b8255009607146dbc2030cfe35a40db81531b9636a26d8cdc7076535a62708fcc941f095c473804b12de3b3c24d8bc7037606bc26f88cb057209e413d826d0906283c3008d69023936be5698a32920f241c17d84690286095c12a8203037a3b3c5698232920f095c108825704f6239c02581c3065637c417d8279136a1bd2431c2bd120d20ae6b58ca9026b20ac193412f826a04bc0a4484f90c6219442e834b109d1a2627586889b5b04542094dab91f618ca52ec54912c123f63c6878f06961e1a2b8c5d30b8a15c2471c5cf14b914be239852e8ecf1d9c47e834d11c5035e4b78e1f1fea371c0ae40d381a6035a6c9cd6b05f61de24fec9fd1b1f073c6b4c58f02b9110627584409acb134c24e4d638ba617142bc4d5d8a9215c22f0c5e10f1908de3bf82370f0535562e985c50ae5354e131812f04fd17863b4877d0f0217843c94d519c7605ea677c233022e3d92495c92b19dd20e63d4900d10713536526827e9a8b17bc2b949a1885a3d0242bc7bd10ae1f12462cfbb0ba112de25b89a08fbb23fc46247c9926228a42e143459f321f243ee83450fe534de49f868a91e312dc25c897c87fb0ff41bd48c785fe231c6a783ff07651cde76988f08e671ccc814873706961cf269acf391a8d34a6420883b0696210a692ce171d7a1374561413d827a35cc0da4d0f8b4e3212683c5a5190933e62e18a1899ef36d41264cf59f0617dc2bb8c8519e7170c1264cad8b9e17045724805806220125b0c54911c1) (ReplayFast.packedGroup 6 0x1bd2055c54705aa3e9401a8898813301d40dd80bb017240046f0810104da047404c88e70802349204cc0750172070c7f489d1109e0d1407a82b0810309ec123800300ea02ec05c90010102012c4738073064e0cac7fb897d07fe09e421f83e304ce0402040c567000601d40dd80bb0172070c8008de1010200d46fe801b08e611d423b8047089a026419f8315064a0dfc7a084ce8133138c4be840b065209b420185968103159c2b7800300ea06ec123874b1bc208d4490832711e225442e4807506560c9c49080bb017240046f08081062a24fc1b583e31f5a04041fe811d04c6142a040c07506560f240e18de115062b2436483db0f19014e1b28420804f152407f87790292046c4958ff50465000e0018053004e0ae40e1856d0aca15ac17f8035090201b42768a87145613fc6da402780060ae400180530aca009c0358069017602e4108824d0132258454280030ad615940138081042209347da806b017202ec04c806912c2283c5a184b70446014c085856d05fe12042aa8419118a121417f8019090201ac03480b901620b4c0778535064a09f4491859913a23fec0558265183a07d465240ab8212225c20f8417101d0266108856b00d202ec05c8da519f208942d3893716720522040c1bb004f000c02981c5057215b42b282ff006a120403680270a4213fc67b402780da012446580ab04a1000e001802704ae093404085f514c60bf46dd84ed1bf2134426b870f09be3edc1938bdb06562b244c240818006071401382570132020402982fe8103014c00181c51ce6009c12b824d0a92137c17e856f1b760c9c47887c906562b24219808107fe26e413f85c3036630e204cc8cb0225020602481b10326163c67c40278006014c04c808104aa29bc07f8d9305fa036446581bd004e04d41bf40d984aa29bc17e84831b2639ec46581c501b209ec30040d981fe154c06c82330362064c6c740d98aa608840ec8dd113f9026604c80810006014c12a80d9006a01b402484df1a8236ba06cc4830c9e095456988cb01b217ec27684d71bf20764285875906f6050c21684668133000c0e2808104aa232c26f8099006a01b46a080ab009209540e282031c61026600180810132014c17f8175038a39cc12a81ed027a0c9c00181c5034a095410c88cb06560ff45e08dbd0c721914245818a827b137c024822706560c9c036826d08be2a0c22e842d097225fc09e4099838a026412a41758006071404082551196137c0ba8035054e01b46a080ab00921d64128cdd1036d05d6040805301b30fb417f40999196137c0198df3040a35040558e308103091c00184df00a602041f3830f0bee1a3c0a280d9038a39cc04c8a83054e29aa06cc0d905fd020613d8203000602040ba80d9065505d646581c50656044e01a82fd00da02ac53f8049036d020602980810bea036417f856704f2193c276848309a6269a06cc2fd1e7d02060298003048e071413c8e7302ea020401a832705fe36ec2b7856710422baa040c8cb09be01b405586fd009202640db879505fa32b2001c05301b2095c126810b000501fe3808586800702e405d806900d601fc06c8257049a152410c80b105a618a408982fd0ade0cac0018c190b52116c6d28a5d00f202040a4822304a218ba132c4eb094638a42634251955e1a72001c11305fa0cac06c8257017202ec1268fb5000602de1118d530291000e19580b7065602e405d806b0c52086405882d3023e24dc21a8d4108b601e4317869d13de000c44d8ae908822b2a089c0b9017601a4035807f01b2095c12685490226175405c80bb00d618a4034827f126e2f2407b832507fa1bd2089cb97190a09a4548886081b301fc0358069017602e406c8255022603fc6c9814901aa2182089c20f03da02ec05c80b105a6044c17e832b04a2114c216845b0e6e3b4c13283610d4a190c6de426589d62e643e98c6884a3044c06c83ec822701fc02981130cae0c9417f411381b2083c0f6807f00d601a405d80b901620944319811301aa116c18e801a84a30c9413c827b02d2099414a40d984a2014c1f2806b01b2019c16a827904f63ed40f6807f016224940848773063a350a128c27904f63ed405c805304a21a2c65682fd1fd22baa128c0b9017601fc123826d04f2094406a8ff30201094606c8fb504f21fa40dd807f060e070c11a825105fa0cac20a829306621e32149c78d0a220fda128c0d9041e07b403f80b100a60bfc19281138212044c1c6838f183d044e64087d3176104265db87d31905036602983c901b2151c084868b127a2b92084c1c300fe0f2402980d905aa0d8c2a38fb504f209ec107806b046a2494084811307360e6460841139a3e0e84606410987920c1c7d2831d0f1e1fa442b82930cda1994084834b0fc21dc41fd87d881b33ed44e8407f80fe095c06c824c82170f9453740d98a9203642ea82fd1b762aa206cc06b00d202ec05c8b43126e052413f811301af25b400d407f84f2036402980b90176080c1b6825504f6094413681bb00fe07b405880d718f21f4c5d440d784aa01ac03480bb0172070c5a18149022a12ec06b85db0c02195c20a810a8977095411985bf1b550a56553814880ff0db412a82030172014c05d827b04a201fc20a832884a301a40e18a6f07c2154c07f8d930cfe18040a48da5125501fe03f80d985fa))))) (q (q (q (ReplayFast.packedGroup 6 0x17662e7867f046603ec408442593aa1db208dc425023621ba033c5d900cd1e56225819c893b16fc24e4197832e12546e38a968e7b03bc74a873c8ee317dc1f38578857b0af4626476786023b3c012441d93d205f220bc417114a107444e475780f601f4639454f9a020d7c5a54099879202621e7c24716c10b062a782c083f317dc1e7418983f206221bbc47706ed02d60b080b4811f08d404743d987b21d5a3b0c75506311d6e59b838d165d1d5615f86a08bb3052c0a985d88ea32da45de839517651d0e01489388e7b032c1e343f787ee08ba1bccca906f20dfc33f81af01a91cde23d854d1f71142e2df850a8e6b3f74399c55f1fbd0bfe17f8cbe877f2d9c5dd839517610b0616083be8de702cc6c8410f821e020a1a0c6f3074e0e346044071809201c2056c3411d9e02b2398c93f0c911cbe7a28138884327bc179862c86c70d8c2104727805a00a45b146ff8de6344c1ca8c0c8de7304468b838f1a3d1ba660d8d2d072a348a07cc54b01f10f0606883c08d9304c4095844c8d73004c7ae46b5829a0d0c54a46a181520d0a26bc11509ad0c6600d80a9063118064ec8a348b0f17cc6e0429d853a1802006c00d0b0d14fe29f887a8cb719fc5f543d987b2196a096c12d02691a561108eca815b0cfc19e80ad1efd1a461db8c4a8d13179c0778d41019e08ca33acecf0465064e0c982ef05d20bd459d465b8e5e1f6c1a787f289c7138c0ae40a981522f1224ec5c1093919660df825689971334265882e8c5f060c17480c482670f8c12b412d826604b40a445e78022201a271c44b09c5176e30e817e8bb3020c6a1433b89160cea2e5cd41046516561db836c8a0b162c282458f92be06622c3c3e707c60b2a20bc417084622822becab304a915be1768aae8acf3684001451780f638ca285c5c70b9e174c3eb44038806130a26bc58f082506160c286ff0f51133e4e389e31fe22e6a08dc429100502de05b8015002e046a25dce4d1c4112e65788850892f3884429444188822502227cd8d02f10f3e2a38f6083170f9c1824025879e17ec0c5802507c6125c1f38784804b062c01283cf0bf6113c3c281c10d963d9c24b444f8bf60f8418084ed0e1e1504268844e892f0b4c327870f15be172c4f243218642273a012c02508b70f3c2fd84ed09a21c3c182830107c22044227c015103911061bd89188867372429a442f86fa1c2a20cc5a70cf1102e6458a6887b73ac4374437b89660dea012c1c309ca2b3c396802507b5100e6bb82a4879f07041e7832b082a1e34200cdeb0f050fde0a98b42804b00940598b2911822c42012cafb170a00945b7848b1a722e121edccab185e23045c543cf8792062e0c581bd079e3b3c07e83050f6a1e121e7c5f511ee37342e18c0a85e306f4767418b84ca1394182818b060a07040de86cb0f0a123c1e681928317062c1788784877b27d41b2437b9dfe05fa1b6c5d906f10426084877c86d719d40bd4365846e1df2198c7a907b21e9217fc55b19850b5610a8b52848b091432d817c80a3112c02842cf877a2732051c171014506ce02a81b285631e2414ac3cf0f210a4e2fd8e1c820304046444269842a14c2133c5fd0e1d099647b8a6884a3120475742259c0a27e426d42239692367c62142078aa208c20d9cf6705921d8424b823082eb13840ba41939f8e0bcc1728b3c83172cc465782ed18622e344608cae82eb02bc0db413d8aba079a09ac00f12b504be7678302823704740064039855200e2089c9c3172504263c882390efd04060fb8ccc81fb123c0ca8ecf032e03f480f40f581a607a2001c003051a09341088003051a0934107810100060a3412a85710162000c146824d03da03d447382fd0f0a04244b887d31405042608482db0fa627ea084c2db12c903d60c180f51e0a0b941d48aba8203175c2e2828f1de103d67698182815702ac5fa40d9946207d41008c54815707d464940999a6602641cd8a16813334cc5118bf6810339e46a6402786560c9c1ff89308007009c15c802704ae083c013808104aa000c03a81c3017602e40588de10132239c01a8f7b0d2a19fc2df85cf0d720f3447d8691068a3fea04cc0270102095400180752002026433f83ef0156195c35086f4815701d412b82550cfe0fbc1e6827b04f2070c0dd823506560c9c21f8315109e2fac4864099804e000c03a81bb017602e46f08ecf157e3fd470f81490d1611e43ca4081945e009e0018075017602e48008de1004e159404080990066084c7be86950499026601380031d36000c8008075017202ec01380810ada25242b58565046a02641268075015640040dd8b8f1dd236d419584150b6209fc50880b7121a145c0ad8075038602c47fd84eb116102de6d882ce815709bc52c8f630655026610880268103081c32c8b971ec9009e0018075017602e48008de10102009c3a8812b089d009e0018081049a15240138075017602e48008de1006a37f400d8f7b0d2a11dc70d844c804f02041268549000601d405d80b90132009c2ea80d8804f000c03a8327065602041268549037602ec05c8de10ade36ec05584331c4a1f241f5895301fe009c21783ad06b102ae0018075017202ec040824d065602dc3c28a090ef902661958439142204bc07f83eb120d020613d800300ea02044a4824704f222e46f08235013202ac47380d99132) (q (ReplayFast.packedGroup 6 0x2014259840281ff247416540f581ea0bf419540f5817606ec3a58e1f093201ac03480b90e9a11ec069845500f235c404e806701ea18cc66a40f581621ea4071811281af02ec0dd874b1c3e1264035806901721d3423d80d308aa01e46b88da5013a019c058827d0b5215d42c3832b05fa035c5c68cd501c5035e0e187a307a62664275810081a7034c06a80d701e9035606982291296006a04ec06b0376387c2398069017602e43a581a7003601e407f854901aa219c6d2874d00ce02c404e81030f5609e4491815f0ee624d2081c74d00d202ec6d281bb0e96152470f809d00d602e40d3801b1d9e042c07f886700ce0bf40b482790c521c34217409d94b624cc04e8d4481ff11ec0dd8e1e81ab06ec0358069017602e43a581a71d9e042c70f847308f615240f68da50e9a019c3d5837d01de0bf40f6847308f61eac385809d88321c32033c1bf00d601a405c80bb00ce045411e81c30f1e1b2c4f082350f0602743c485531ae203fc47081c702921bbc081810d0f161da42c28dff0cc2097a04ec1bb00ce1e4429e844703861e3c2f28783017203540c0823d0d9608d4129877b1c3e11cc15e8787021e027413e864d0ed2199c6ff41158f0209b411e40d580ce1e443c181c300ce1e3c2f282350d9603547b38789088e14f4087c793047a070c3c781bb04da1dec3c084cd050a199c6ff82790ed10356033827b0479019e08b827901aa08d40878577022e148413d8d631b9a02ec035806910ce02e4169843f022a239c1928dad00ce273208ac2351ac609ec21f8115029223dc69e815f1a8627440f681c311fa1faa06ac32b00d6043c11a88f70172239c1a180bb00d2358c43381dd01aa240c0e180b113a223f47fd41dd80d6043c11a811712f20ca4034886704f215dc290827b03da02c400d8079063a0c7c1bf847f05821dcc4e886fe822f08d408780bb00d601a405c8365034e006c0ee80ef179208d447b832b0aee12046e68365144a09fc08b843283bb08d40878dcd11ee0d940358069017602e40d38a25037615242bb886700361274137815e821f02ec035806910ce02e417e83e503ba0cac11a8365034e006c0778549037602c41b7815f023e09bc08783fd093a1cfc267449d8e1a3d947dc436f8b6235120eec3e505fa0bec1e480bb037601ac0348867046a02e413d826d04f22484195841502be10fc193801b079e0c6c25f81950f260dbc23f852903ba35544c6436f8fd208d40e1849d134a25ec264850d0f1a1e3c6f585e90d86212c2db8fb084a7076439b4065800e00ec6c1406180ca2c6c417806080cb1f7c032406184a6309c30d836f03da00fc01180650162018430c86e11e4e155432c436f81623f6a032cc5900ca2f341b78c6504a6309c05883ab0c76181c2bd8b1b105e184a2bdc049006a239c0398c6b05a60bf42448efb18e1019662c8253184e02c442b8b1b00ca07b433d406586de31940328c71006e094c61380b113fe39bc03b8d57019a032c0b6845118a227640f78fdb18d6126c17b8fbe80cb008c1b78c65006e02c417a80650af618ec0be81ed03de355c628485786de319401b8253184e27fc02480bb01720acc00d810f01d519ee7ed861b86ce31aa1b7c36f163631bc17280b11b390dbe42b8c6f16f20b941b7867b0c8602e405d89ff07563c845e681ed0c35184e30a83aa84a7094c42c8c651fc231ba129cb1b18de008c01e80b109160bcc6cf806103da184c30c86450dc23ca425482190aaa08e41298c5890b331bc4738c6b16f230f463a48578fbe3162237c02903fa20442378e1090ab008c77146158c2a0192417c2f318dd20b64168c2b194620bc59382f3007a2e0c05986fa905f20bc651885505ca0b6c64a8ad1192d215642a882d1856122c6518ca709d6277242ac029170520be651882f192e2e0c61e8ca6905f21544178c9490ab3f84651482f994620bc17988e7164d20be47380b1105a30ac5038b26905b2154593882d14f218e4653864b105e2e0a42acca7105a06ec0248c55034a2154647806d00662e0c5f081fb1b71215641681b9000520b642a882d194d21567678b83192e3dcc31d86071dee0b6c65143cb94f20b841e54853896616d23e9c03f0fa51cf639e8a60909f15246a24847848e068a418c61f1b1120be0d286a918a920b62758ca28d0f02e446c446b9ee616d431d846b1dc1184624586870cfa184432186d9031e05f411c8d469057057433c8e4f1b2d20a68158f2e904b00f43e943b9877228f2410c9630b6520460fe8eb302f91d4e2b68752901f3a8471f8f1c900f11dc2398916880713ac17284029007070c03a47ff8b82173c1f08f468493092400147fd98b62e2c03d82ca8fe70a6c00147ef842e1d7a1dec3bd04791f864d7832a8fbf06fc00147dd94162bc23edc93f06311f667558cd08faf070c1a241c981aa07223e9c0231391125e24b88468f8f2164288886c8cb73b3c32d46ff81c62eda1a0c3410dfd1efe1708b9c8f7b0fb47e783f080ff16cc6f6807e8f73122c0c7469b915a1a6a3dace0f1ee51eae2bb89330a690b4633f8dcb05a108761a5821c8597038c5c542c985960b2400790088e471c8c3ff47a589d626aa20fc4810c190b1620f82c48f3b06c450a4799911237ac451476d8a160f1a0ffc1ff1db50f7646e81b702ea0f72204cc0b081216ba074c12b01d1) (ReplayFast.packedGroup 6 0x21c19286491a763a6c06285d30b8a2b1401a816902aa0a2c144814f01ea10dc1f783c70fb209fa0b4c0c5028e175c2e285d302d22b147794169810e10e40a7c19f03fd021e043814f010e03140cf81470516171414685d3051205a411b8ac50af23554240828f055a046c0098f9d0a3e07ac1b28a13133a063c48f4237833e0a3c0ffc3d719b905a60628a4102d2278404389bd018a051c14585c5051a174c5628d550a4e24ec127851f03c905a604389bd018a051c2e285d302d22b146aa893b1e1a093a0b4c19f028e05a424088d31d3608dc49d4169810e26f40628a4115da07fc10b8395158d021e062819f028e24542e6828b0b8a0a041468289083e18346aa84770b663b7c0b482e51482260c4828aed144e2b9c2ae846f010e086c2cd846b114e22a4130881285cb05a40a3819f083e17142e685b302360a3e2e282e682d3051c0cf80c5083e35541468289023e09e43cd895d1482291452189f3005205a2062c28f018a3c2c0a3819f083e3a6c775890f123624240fa817d0c82187c48c8147033e107c487828b05123a8408f8125127616c4108827e851f016477a4237828e067c20f824f129a29e431d86070c82187c0118237021e26fa127ca790c82187c011818f144e25640928ea113e1063e53c863b0c0e2454245818f13123c944b8418f83ea051c0cf841f14f218ec30386410c3e008c11b82f3021e063a0d5c02305ea34d2062c0c5051206ac001894683572bcc53c863b0c0e24542458f25157503161448003018a2424127890f040206aa127c593123607dc0d5c92d128200a42758440818b008c062824f05e60b84756828f035607dc4d68593143906ae48a848b02fa18e431f863b0daa181c25284e505ca051c2c489ad14e22a8c24983b703550b96278851d0c0a12f455a42958c1a11dc6ee428f922a122c4c8863b0c0e1324252424f8046245401e828f0512093c0be8d910c7602c43038e45094d093e48a848b051207b45f940c5922a122c1468289018a15c417a855b049e079a0d5c19f051e06ac1f7423793a6280a0cfc5d70b8a3bcc56f80431e05063e48a803d0de626220c1c2950849051e144818f0006067c0c781470306243c55783a90c5e0e944a383131275067e0a38289031e000c0c18aaf05a618bc72f808b12760e8c4a3418f831e060c7f08a36831f24542458183051a0a3c1448df5046e063c015817d1d1e18ec1728607094a13940e280b1099d063e48a848b03063c1c0cf803102fa18e44c789590c8a086c0c741478306051c48a44cf9606280a264c4e51dd912fe1db8ee8896b17ac78c449d80923df40218df0867f300c0928ba0815302a419f443389fe072a217c50b19e110760928b568807086469f43db89d215641ed84c682bf057c56a83a7071e349a036c04300d9017e059801f0c32188402f80071b110f7626681ac87a7091c52b418f92d600240c743cf89120b7c254437788fa0dda1bfc54d1fad054e0a1815286f3010c692437180861eba160c5f305810dbe02687c08677010c05e431f851a0de2167c00f0ea9054e0a982ce863b10dc5f44311955e2e12165c8f3202d0b062c58fd8857b00dc378429582c2058c38d428585b60bcc595425f8ea2097c08a838f1769097e1c683a716c9092e1c68b08845325e415641dd80861f5a037c03505fa01ba029c7890f161e4c3b480530f05071e011802d160d06ae12581c4834f17ec2a041698b3e203a0afcad50dd1051e01e82ed136d045e1f98310822b2db46118c1109d616d42598bd2821f0bcc085410d806a01ca085c4eb1ac216d2081cc4b043620b207fc1ef105903ee3df8afc81ef122c20e40f5828e359c3d640e9829a051409c408b8426022c03b843b1e35013e46e8175009e0f72071cd430ed9036666584b518c1035e07d822a81ab16fc2e385cf1055034e2cc8f1c819b0f3c376409d813a222c13e880a813b09ec13c8273102901e60fd81ef17ae0e145ee406b819a03a2021c7df0085019e0148eb480a30b4c557404380a2019c03582fd11ce010c65c8cd318662e4416980691ee6155431c867d052a3652021c06b11ce0bf4028806705a602740588043187a30b4275848b13d23dca021cc2f196e010c03c802916060cec7b9807d03561b6a04ec0b117162e345c384eb16de02746bc8b76813b122c37186eb0dca19f435186071b2a0dc41b0406b80a2019c169806b17162e445b78b8509d622aa035c06700a20b4c058806b00f6316c6128c5718c2122c275850880d73984035407980523a947b9406b9606315a034c0291a69014603380bb017201a403580b105a61d340dd874b1c3e3b3c24c805103da238403c809d01aa1ff40718b8716ee2e443d28b88813b014413c80bb01721d34035809d1012085a04ec05104f606ec70f809d153d014605d81bb1c3e126423d84791d9e1d2c04e80691b4a1d3405c806b01a60fdc35a80d70a5e169c2d6805081af02ec0dd874b1c3e11e4035806901721d3423d80d31d9e369424c83f70d6a035c06c80f705fa03d419540f7837e02ec05c88fb201616f42ba87ee81eb02ec0dd874b1c3e01ac03480b90e9a11ec069847308f229f407b8d7100ce0bf46d3842e81b302ec0dd874b1c3e1264035806901721d3423d80d308aa01e41fb8da51d9e0d0c03381c3016203d41928da701fe34a434e899901b2))) (q (ReplayFast.packedGroup 6 0x205c40d8697103106461928a8b1eea0c320c1c279023e00140c88aab03462ac409d8e93125e07ac09d8445088610ac2cc838f0305068e09d8a9d064a10d421e82f70e3210e42248445088e110c46a88d111c90646002813b03222ac41c48aa5087a1c620c8c39b000903c64b9813b01e2294420f8a8105ee24bc555801f03462ac40e78077023e06440f5c6ad0d79073e09d8447088607b4109817d147219042af86b307bd068e1928ab715160c2c356869281e329cc09d8445088e110c52888db0d061a0430486bb0d1a0c34545832515620854078811f085606442cc8aab0a623a4c2aa8a47125d03c601b813b088a111c15e820d01e22a9450f80bf2061064609d8445088610ac1c1859903071c6455240c989ee03241b9413b92e62af455b8183156204ec1d3800482770e6455583a314a2068c552813b14e60bdc14a413b83462a942cf8449027620a44974183957a2adc0d18aa5039e2aac0c18a510752001406881911516197c1fe8a1f076e07dc53982d71da5073e0c1839d14a1060e1928a8b08923cb434986430c42068c55280290ce235fc75c81830009068e1c88a5103222a2c1c68325156106462248176830707b408f82bc82ef3cb4349864312ed05d62ae846e8277034422284431216396408f81ed085604ec6bf415f854a361c46d413b8c861af208cca75125d03b670a808281c30d940d1823c80fb09d40e2406180f601f403040d5955e2ca203cc55d1daa3b8a027c69b00f207bc44a8bde8073010c01c401d87ba368c25a400f84f6007402784370be6003c4cf82ad0022004c06a81f91dd221c40438bf9089a119c0a080ed0646409c20c40dd867e342206ac01d001e15b4438409d9c1e05ea007c01d009e3e8c21b85f308c6119c04381430a660a2404e8e2d07de0ca400783c706b2286a04ec437003a17cc027846308ce050c0a0843b1f4603b47128f9503060354138859907c2021c12b853309fe0f24286822f0f3603743d4853f1e2e027443e8883137604ec44240dd8a6613fc03b8999123a13ac3c740d5803a013c21d84371f2a17cc2cc84e50be20354231827b1cfa37e44cf8e9300ee2be427f823d0efa266446184c681ab00742f984371c5a004419484670282013c2f8864f17b6134c268852302320b2c7d1401d84f60072042c51d02be305408a401d886e17cc00e846307c2021428285b2810b10ec03b801d086e0d04725814101da013c2f984631d22092c1f0899f1c4a3e540c1827104be037405980d4803b09c400e802f086e10ec03b804f1bfa0ab400982c10322092c12f85f31c4a1c041458341016607ac21080d4803b10dc21d8077009e0ab400982c1032237f4125825f003a38942cc81750f521e7c0bb876b0c8218f437381cf0e2a038402d80850c15073e08a8503182e0e3461041918be6384c0e74175809e0ab40098dfd087638947ca8183086e17cc233814101ba306438081ce81bb01dc12f824b01da0d040598715022a14640fb87290e82198c3ae40a7814e04540fa882c814f07dc5ea408d961a107457f404f8902013c285843704f617cc7ca8a2d0b3220843cd8969011a27dc4d8408d98be318c1d38bca809f120413d80dd0a160aac15382490ace10dc2f985b30c9e1c0423b847508e63e5471281c5011a201c1b78191014e0d0c2318133009d029e1668f93107620dc42186250e5502367128f95086e17cc2d9864f038a2be43808c19087606dc0ba88ef028a029c7df8323017e0c7c12f824b058a02340928768811b1d5c0bd86410c3e023404480e500b638ca162c115058a0e342788bd118420da460042c585c22ffa125cb51022a092c5854249886e120413d80dd0a1637b415582a71c4a09240388702849317cc21b88210b6616346f68f951c9608f40a1822f0e120d04179850881bb09ec28584370be612042d9858d0e0237b460c82ab054e11dc2398e2508763e54229846308ce0ca432781410286051416282490a7a0374196870903d21ae457c825f068205ec320863b0d46181c1ad80b316a2042c586424987de258c12481c5036e013c403852e858b0f240f280dd06da0fbc4b18003058a27bc31681eb84be02cc0f540dd8a7a0d0c22882c701ba0c6229ec931002a006416681cf078d0b16447880d112221fc16288788a5f095c2aa879f06bf18b41af89ec8a3b057c3748115071a304a285c43b04f601da284c75b1665140e25084c681ab1c5439c873b12aa1c7a043c08701a9138e04386c88773021c1dc400d810e0032267c0870d0d072604381c88993021c3ce4409810e10220cbc087032d12de0438600825b021c096448d810e138a228c0870b291066043841886db021c1b640b7810e02da0a9c08702a5113604384b68883021c50c4425810e265a1d9c0870b5d0b9e04386fc85cb021c1d942b3810e1a12147c0870cf1073e04381ce851b021c314428b810e140a144c0870ba10a16043848c8503021c2284261810e1132127c08705650576043815c8293021c0a441b183623fd211bc285134508361068d4883ff07f408a41eb80ee1c543a3872112aa1d220cfccc91a3e15742a7418f8fee3a8c48e41698026077c22a415990c61cc20aac39d073e0452087c10f1c723dca0a7c29b1715051e0218fe681eb390418040c58ed203943be40878b8a175c779819f028e37f423981590bae) (q (ReplayFast.packedGroup 6 0x40e216846281ff00cc03684e30e0d023e04780ff021a33ec7f08d2081ff088c08a802d0092313c0258d0b0076040c04780ff19b2073c690849105b618444e58f1f1b290b8616d84f8844703fc1118cd882070b0c07fc567011f1fcc66c808f19f60b4c07f81cf1da503fe0478cfb00620b4c76887f319b2023c67d80331e4207b46ab80fe811f1fcc66c804305a60bf45688d2f011e342c1e786d90dc219f432286430756045424e8c4f1b2a0ec44d983af020634aa111cbbf05c2127462782d304450b0e04782b78aee1e42111c03300da012c685803b0052184415b82c30052011402380f703da088a161cd210586321a170c03300da012c6858d2105b61e12165c2a906ee233a14bc6330581088e0958706819f033c73741f18b0629ea0acc1591899029e05381fd03e1051e5788b0f07f502b60e1878f082a17a41a8834b015a088c3c281bf028e0a5c1e483710f0d0a5e3f484570d9a19bc14b82bf10010a5e16e827b0cb208f414b82ca857f380c428422393a206fc20040ad882a10fc05687850f0e0c5438940ad8bd206fc3f489d108ae1b1436686b10cde088c18a80ac844721a425c8800815b06fc0568fcb15c60abc1bc85cf0b9238547f38413189608cc6ed8496843b06fc3c141d78f261e2c14c878281b70bdc1538d6508fd021636582550581005e02183030376036c5c781471b9629240a281bf010a1d6418282a702b2005a06dc147008606fc04287590446095c18282a9054e0c0c0eb8017057e1f6a042c14700860c141538223048e1524119808505c23572042c1470a9208cc02183050552088c123868912920a9c2b585ef043a021406d421d8b8216f46b58943125232a206dc043060a0aa473b833b0b821d842f78223129206fc11a81c30162274408d878d0f8e08747fd40859222036c0ef81bf016209fc08f89d10e7e0efa00bc2230572051c02181bf0eb20c140dd8e1505520a9c1818383171e08cc1688017050a03ac1be8085064a238a1c1c1bf145e088a190c3670605088e021830306ce088c02183051fce08c415385508447010c0dd848f06060c1419082a904450c8623c83208447010c18183670376123c0df81c301620b4c1c18e231a8216fc11588fb0c660b0411e878d0f1e07b40eb801b057e1e1c1a5822285af0b5c11e443d91c6172a1e0c1af1d9d006600c83c0886f1cd43c8408f8eca023c160400983e6002218cc4d506310ee62e383b886ef152c1bb4169803205a2167c017059d054e2808152877316fc1dc43bd846a0ef221ac23d0d96075411540ad862a02b20f8c115105a07c4053412d825a375a215c00f1fc910763c7879109421e121fec2750bc10fde130806c83b7076c2c843f3807e39fa1efc55b197506462d385ad088213240c8410181fe04021eec03100522e521d2ca4d026a25121cfc5f712f50e6603b827d018d0e5e239847b0a8a1eaa1c8c68b03b90e2e24084ff1bf10e161f28256870715247114139827218121b9c3f31d750a662f182990b410db67678495068503d6181830101ea14c427e800f1fd90da63ef894e86b707743a2434192261b9219fc4891aa10cce47183f6863f00d4036430d809201b2185c59f0f69002632986450436356c00487b885db082c170c4ff030614d209dc489090e23b434c813a80db01b403942d794ae0d92166c077041a043a165c0771376043a163c2c105de401a162c53106660452161c34f16050b066638c5d171a334c0a4c4eb10a504e629d857f0a1e177409c86f6825704ac0988148857b033c1028e6e84bf097c11e42ab8ef22ae2085cf731c72042a0abc2090a6d03fe0fe80fe821f2f9c5af810f160a2fb40ab8be311ce30f45f2410f821e2fb20abcb5f17da2b7433b86e702ae2f2a152cef9065e2b0434042958aca046428f85251ba10836106876e851702cc7b986fb0c82001c418425f909e0d920aec5a50b560572124c48b00f108be41b85111081084e6258f671b310836072879e83ff12c40bd809d0a2618e20dac47b09f606d40ce412d808a011c09640618162018404441eb8536080c56c41e983de275a0f2cb4f0b3e2d320e7c1fb03fd068e0f786af02f1060e0c185b10655060e10585b109fe120413881e903ca1c1400c853303060ca20c8c44b0331060e2d685a70b86409c3e44005800a13020b7c0051f61057e00285ba827700143694139800a1b4208cc5ad0b4e0572078ccc909d6335a064c2f71c5900ae242819a800b25cc55b8139005604ec0b78005030603c47918aa5070a2aac0af82ed023229ca015c0f1030605bc0028973005604ec152860f0ce62a2c35381a3143e03240c841a3956e25cc078802b054a19cc325816f000a04ec7b882591b9e28120c8cf231549060e55880f102de001409d839707162aac55284fd1bba057c539416f81e205bc1d28ab082df03c40b7839f155505be0af8a73027605bc55280f109fa0a8c1db8edd064d057e4b980f100560b5c0af416f872603c64b9813b01e20b4c528841f0902001474d82ad125e05bc00982e1155629cc25f8aa5071e0644558416f85ea24ba09cca8b08923dd47964111886204440b7813881e303c44b98a51000a060c0c88ab1024a04ec2408449088a111c22181a30552073c40f882710460c5416186de839f2ac409d8481202a003c757838f1549068e22484450886) (ReplayFast.packedGroup 6 0x179c51d842f13a100060028037000201e407a80df185e31242408e93083e08540648c3716260b4c54d8c2903de079c0438555045a042206fc0ff083e348406f8c7f175e12cc58180291ee61ed42da86390c8213a4325861f1b9e3a842c18161020e188a07fc0f505fa0b4c07f8825169d03fe07a82f705fa01e401b8481042a1fc461b80ff168e2cb459181e9167d03fe07a848b00f20bdc169802302a2049c6a882390fa632da07ac079006e310c1608d1b083e08542498c371a2232740f7821b13ae1adc67f865505f2352c7948b4880f301e46218d1b083e0b4c245820f0536000c5f98b4880f30af410784930fe6034c5a78c491a4201e463f40d38fe60a6c1078037083e3adc2b680c901e901e62598a770916360453c4001800a000410782bd1cbe01dc24980791a2a0e3468e4079806e03bc05f811f092601e46208aa119362e9c68984f303ee00a47b9859f0e8625ac31c873f06d61ed440783db000e087c32284e7095e057c0c686511b7d01e603c838d188901e6278838d1756122c7b9863913ce31ea000c0050002082406740018a1a001400084930202034c6148c8916fe326c2ae848b005213c4408807902fa18e430284bd1941034e286810109e6034c6178b8b091600a40be86390c0a332c2598c5a81a707cc2ae87a913ea03fc5b8802901a503fe0f9869e800300140f680ff000200a45c58b7116fe086c6af86470f7103fe07f8c2919122dfc2458ca102ea167c64f832503fe326207fc4f303da05f431e86e701a630bc665848b138232f41928cc91b16316a069c4f302fa190430f86390aba002440889df16e2311c2cf859d0b3611ac62284e7064a30fc4e081770276227a04dc1570201025e095807681171204176407b8536080c7a64067806a0c32032c03300d90106646866b0df21582002cc6719ce010459d8065000a2e546e7864b0c7235fc0f680fe80cb019459d804194f2001402040658fe62fc40168005195607ec0bf80418c72192c6e78b94800b2e5412c84b3005201ec0338ce900ca32ac7b986390c8218fc31e864b0c3e197437381a1034a001410a8f71192207bc02082910322155406985308083085403d80291d1a3c72002cf730c82187c0148ea10116019c674807b00ca32ac7b986410c3e2fc404b85b103f612cc31c864b0342069431e86e70c7e197430b8d590ca600a412c811f0242048c13f820b1922030412e8205000a086c100823b186a126c19f40059922069465581a303a2338427784f5136a38cc01d8005008235c40fc8a9f033901067988edd032d001604d8c911956068c67084b3149e30d40d48041000a08ac0a9822c840b2fc46488cab03f606442aa8a9f047e080610c821b186a265470f8cdb11d62cea0c8c241067e086410d89951869022e0338ce900f601946558f730c82187c5f880970b6210540fd84b30c72192c0d080290522070413988450f1e1334274816f0aae0912032c06704b201940d286a90c9618e453c820080cb33a4108807b005212cc0458bf1040a1a5464881f5018205fc31c864b0c0600ec03281910e190816108829b00f630d47b986410c3e025c1898ce3031208063f98b3a8313122c17a8bf2812f00a46b78ce4811733a4108829b00062cec04b8c3509162fcc169808b0325025e6748ecf08e2336c48687d280cf09640c48bf100ce324404b82051cd208641108c350536000c59d812794f218e43228f28812f019c648818917e200a465581fd02fe18f43738d8b0e4a3392033c18917e200a40fb817f0c7a1b9c6c58ce51cbe07dc0c4802902fe18f43738d8b0402190430f825b1956025c093816100cd025e01481f702fe18f437386410c3e18e46dc84b30c56193426184cd1d6a002404b42018052176a0cbc37319bd0626259807b040236e41fa8e19034a09640cb81890a2a38420c4c2010052384408f86710c7e197432186410c72080412c859904fe090c10086530182356c10c84f30c1618dc0c4803b090a067461a424384b232443ee8ea9040608641218caa832f19c431c865305360a8414f827704e632ac70c82010e1232440608d5b0432086c61a8409032d0fd633880290c390cfe66d8115067d0efe3c783bd8f1a0d443c243b18aee10da1d7cb37079632ea1c1ca9905590df6019813500d90de600a801100d90dde0a6814514aa103a1b8c2d310050db6107825686b70fac160434f80ee1e9c087433b87c2195a19cc2bb062a1b7a076c09f01d90b9e0a383f907ea168a07bc0f716e50b6e4c08bae82ab05544b342c596c62c0c5e741eb85a60fbc1e68b40805f00bc099c1eb0265091e7fc8bb6843b166416242138bf60f9c20584ed048e28aa0f2c1e51695075e42e872d069e21920cac195009a0db20b1c14d028a0b9a096c845106a20cc41e8339107d045616989e500ea043605889e505a61f7c08a810d03860d6c0b1410d93ca0cac216890d08ba0b4c3ef8115064e1fd48008de1025a009c40e8a2908fa06fc08687c9051e3e3c1b2416398da2c0c4c9411593ca0b4c800868b036202e43fa890d037e043434584dd09b22bbc29483bd0b82084c1b28a5f1b823fa408a410d8fea04343654115882a2bbc479850d0a520ef47b2826f043a1da40b181d6821b2794086811505a637840d8868b0376387c111c4791039045648682d30f65043616983f11219)))) (q (q (ReplayFast.packedGroup 6 0x18e16c83f280bb2e7401082a3022a122401082a307ba354201ec41d05a600f2018c05100e900260108baf006207f47718e990c722e7417d805d151a0edc5b8800918962dfa02eca3f004100fe01082a31f1600f6557802180022d8c0108baf007a0e845d44021807e00840008b6303ea01745bf4021975a2e540008b63005a00f45d4817d0c7219041c4839b1ab2185c74d8e2d174e2eac57e8013064a0bd401088ff1746001c08b403f85a600fa02ec08b172900fe5d68b95090200045b1802d007a2ea41768b7f018207d40be8389073618e431d8ba71756194c30384fd0b623abc29a8555042212a42558b8b08da13a412281d3115e039a01ec001172a2d8c03184811d262bf401e8b9d01f600fc5ec8b8b0ea62dfc0fa80c100b900f65ca8b6300c63a4c57e848101920bdc00984bf174e030c0498b8b0ea62dfc0fa805d007a0e3c5b88bab064a1b1a049cb6300c62e540648013097e2e9c06182f7175a3a4c57e81fb07560e3c02e86391756001c01e8d59064a2dc45d1805509623cca031cbaf00022d8c3388639172a0e545d383a717560c945d18bad0962018c47a83b716e2312c2458e3716fd018e0008b63172a0e9c5d58bad005a0c945d18b9d091207fa02ecb95005a05f431e86e70c82185c02c805d1716018c240875316fe2eb401682d301f638b400984bf174e0e3c27b8bab064a2e8c6bd849f138101765ca802d02fa18e402c8bd901ce017416980fb1c5a004c25f8ba7071e180c04981050169033627086aa81970bd416f8b3e80c300d41fb405180a200142b780ca80a301441518001016201845b186cf064a301a030c0cb0162018453c8f6d0c822e7430b83671e122dc2030c051019601641518001038e032c53c86410c3e0182028c051019606fc06683c903861e0c20e816b1e821e32066c6570f0a1e0c3c682f502d5032e05880cd01962bf2066c0cd000a000405880d3175a303c39f81250d9e347406fc3251a19034e066800501a60c9402880010e4e00d40bd863d0dce037c5b18ba31af606fc05d856700ce239c0368b8b15361e14023826103f60b5c4e0806907a613bc71686c081bf033400080050e4e05ec320861f01a60186192806081a702c40698bab160631ea069c0cd000202c416280cd03861e3c0288001000a1c9c0bd86410c3e02c40798035037e159c033806d17161e1402383a705ae01a45d78e930451033606682a300a2159c06980df009601cc019815509060c9c19580eb01c61ec2075ce1707d60fbc18b839e81c70d9c0df8f6707760d94267826d130d037e1518115155d034e06682a30fc202ec05c82a301620cac19382c503920e4c5d38b0318ed033657e80b101972c0c58e40bf9a063b3c623405180860b4c05881bb017e01445838a070df62f0c01f8ecf17f901460288043017e071c05880cb15fa3dcc320861f1e6a03cc5a283251695032e16980b10c2a05ea05fc0bf00a3014400240bf8546000204bcf67040619fa043c5150ec501e603c805502e238547f38193001a04cc25b407980063fba035c9d1070232ca034c4a10f2100ae1f081a6803311941584001800a000400c841f00d200ac1d840698c1a11cc015803706de01ac2f6813500ee0ad4034406b806e04c413c828c80d303340cd402b841e01dc3068e6f08e60dbc1404019800a000400c849d00560c0c24d820f06de35cc04b402b81a6083c17b8e5f057a124c24e82d300562d3c3e98d04805700ac16d81f7193e32842cf89f718a500ae17b82d300562d1c1c68b4a8057008c0be86410c2e3b34680838d19f900660028001003201a4035820903da0bdc17e82d3006e09e4136827b1fa204d407580bf019601e4192819f054e021c06f802b02f218f437380e3165a07945a6817515f9038e0718d8b199627ac0f340e3827a316a06fcb4f1a0a2ebc63f803f0046145a043c21914fa12b404380df105a068c68b40df81be2d347e48ca081bf167c22784c4810f332c666830b171501e601b80eb056a04d47e882f706520a9c1998087087e117c18e8079049d021e21684d71b5a11e44b180e307d901e60d7819c80d701a417b806b006e033c24980771cde179c76c8da70262032c140807907da1afc21d84670b7e11543cd8185199901e63bc83c70b7e171c0d7879480d7033c03482f705fa0f9c01b8da70926258c1d290170202105c0cf4069806e120410a82ed010e01a42b480771cde01ac2f38ee7026209f40658455036a14d2034c2150902021c17b82fd006e09a4007873c80330014000801905f201a200cc005000200641d88481042a0bb464e8019092634441818b490582008c0f7817d0c72194c20186b680d31274181401980d215541e480370032085416a85311c823a5417180f90c65006600c873300d301a400cc037041e0f2467580ef00f20a041e083c900322742034c49d00d21e4203cc137147501a61e48069083e0c0c6e68215092600dc03b89af073239bc1d285e706520a0419b832280d30f242bb4001800a00041e4807900d231242ad82b700d201e4624820f09260e1c620406980f20f24034820f076101a6034855b0356124c03c83c9056e0a6c0018387168d01a603c83c901be1cd403440df853606240018b4e80d301e403481ab169d01a603c8baf00d20b7c4738d0480f308542498481006e0f2403b89af0732) (q (ReplayFast.packedGroup 6 0x1d47f3808b057618d438983591fd224943b980f10f1d022e02083ed00820a5a018c01107d100a6039806d005200c403ac0a5008200441f48d6d054e0564290857715de0bdc34540318082012a014c06d00821e3413c8031008200a4028403184f21b2c153803080e701cc13d823d00223f9c070825f0a4a0bb2039c27b04fa01c603b80c5021d01b60e187d100820ef4028406187a20d6a020c04100bb00447f7805103861e143c7804d868e1e1a020c04d00820044208836f08f211cc7f38171037638541d98a7d013e3fbc1b38e7b18960ddc1918328809b0104008841106de05c40dd8e1507660d9c0268ccf060612640b8801105520c740b48900809b010400881bf06ce013402e823d046e10e4166405d80820044208836f08f211cc7f38171037638541d98a7d06ce01340ea831d01fa07ac3c2404d808205c400885f7037610447f38e15009a0dbc1d98a6508e611e41768a7c80b7014400880d505160c42020c04100873ed4021404180b606fc00887910d963f9c712805d07921e0c3c9877f0a2a010202ece250582195c47d900b056210b42df87830f261e2c3b483630785016e0e1878f00b615243c885e50b7e370420a8f670a7206fc0088e2503763eb42168fef1fce1e4c26580530f22145421a816f0f01016e0088fe70461016600880748097070c47e80508087070c3c7805100221e141a383510f0e3fbc3c64031802201440e1878f0f1a0d2c7f382351f4e1da40188a211a6e0afa018c0510f1a0d9c00b82f7005302b41954027897a04e2008c1c30086009c3ef802900ba00c4086804b00da00cc00885f70f8500fe0e1878e807b016c0284029808636843ef80bb004e01444738061029600a40ee83910b9e2bbc066877507e21b2c1604029807a0c9405d80610086239c01a806d06f2195c5498467005216fc3458035055a0fbc23a8f2b080e0c8a01ec0bb00c2010c3ef803500da249c80083791b42009c02881c3076a0ca40ee8439085a0df408e826301ae085c0538365069e043c10683470f41009e03980431b4201c43ef805906ce1f940218071007a01647fb803f06560de42b18569051e0574226828907fe009c2cb826f1ada0f8c75e826d0e19016601f805880e7070c3c787df007e01442758fe1196101c601f87df00a2010c03881dd06ea252432b88fb0b7e4004039842d153e23fc7d5407380a207744a480730582010c1e64073837e010c3c286cb03660432038c04303763684052803f0fbe01c4247895300e6022c47b8ac3062e14a41b282c70061022e02183d7010901ce02189490d960b1c3c24071808600fc02c8ebd00ba0dd44a48a9e80c70d443c6405d80a2010c02dc1c3077d01660218049822a1e1201fc0431d3500f674d83268063010c3c24029817600d403680432002173c2e084671ace0fbc21683831e55008e01182790026070c0e0827d04ca280429888cb047a06f416086330662123c0f180a6804b08f41b28dcd0b85008e40182790026070c1e482fb15a6070413e88cb09be008c26a8adb0686262c350823d029a051401982b3082a14c41e288cd1b32029c11740238386200c26f88cb04fa070417e827915920cac1938a0108ea11f40638a87030e08f438540138bf613b426881c309be40d440e81c10bf6200c15382fd05f211a456984ed0ee2050c26881b10ffe081c36582b105810046018801300ea01240398011017236940dd8367068606641118390802700c4009878f00ea06fc01183bd0cae10b465486f480470c9c1f78f670f2237d4195865f0e15004e10b80a71071002e28a885a801300fc0008009007e3dcc31e86e70c82187c00280290026139423580251af2131c01185550b320c9463d81250b3e31fc556800a804735ec6bc8c6e8043032c5a04013804200f401080231996004c01f800503860bf47498071000227ac3fb8461188d00860118ccb002600fc00281c309ca0b4c0008c0f005a00845a68e9300e234841248c468043008c665803f00020084320861f181e07ec009800500b22a3c004802d0016049468e83251a1a1b3c02d808b0186030402e4023802600fc00284e506d22d340118063151e06f4767817b188e18e431d848b0c8a181c73584a504321554184408b8016049468e89c501bd018e009803f000a0da401ecb4d004613940bd863b0c0e129c0318c468027139468c8009037a004c0148b4d05ea05ec1e5803d0c75018e27282f10796340a02ecd150d22328201fc2a300261394004803f0b6a2abc2598b18807f004c2b78b4c807b232405f402589ca303c6bc8bce8017002c07340218756303a009c371037a13940048029002631f40bd88e90b69004e7b9863d0c761b9c3038d791dee129c05f4009804235d431d8607002613947ea8b9d0012129c1788b708013004c27280211aea18ec3038fd5173a193c0128afd00122ebc16982e912ae2ea414785f104d22d8c1c98ba7153e0eb2012c059007d00260048afd0a1a004c272802105460e741d483a314962ea45b18bab1cbe2e2c012806310aa2e7431d8a8d0c0e0b4c4ba84aa801300245d4839d00410026286803d171625d4004401380a2004c0108f0f155d00f60018235029d004e0098ba915fa0bac0104013807a155402e803f00420bec0258a7500e62d8c2b380131716002425f8393174d017601e855500b9) (ReplayFast.packedGroup 6 0x40d426a85f11ad900a600b826700060c0c56d903514da00a400482d304ae07b457c84e50c660bc407b800d0166042c5aa401789aa099c81a8ad30be200a456d82cf065a002427282d3005e0bdc00b8711131639cc1f683c5028a0c9418a8317055232a418c8bc90a0e1dcc06d81951ae2095c0f68af9006204a4059805f0d4a0d72018c4e516ae0dec58f402f84ce40d456984d50be22b6c1f683c505761ef44c58003004624941954029805e00a438785fd0bf616fc56d84d5059e019422d803306060bc4018403385ee1a8406883c480632b6c5368633010a0b041168209047900be0148033006e116a014c70f0bfa2b6c1b6400b80160f62013c00b02c5007600581d68037002c03e4017801601ba008c00b0389003638b800b801600a4008800d17de018a006c01100160fa4025400b802200a414d800b042200bc13f80551c2a076c0e5400b80223f9c00680290386006c101800b108e005c01382af003a00c401c83e5007a1e3a018c011007d0076028801107920bbc182801c802f004400b803900163f9c00689d105ba012a00bc017001a00bc05880430236091a00bc00d00a2070c00b80310039005e00b800b07ca00a414d802f046a014a00bc2f7002e02947f44017801a012a005c011001a005c0208321008600bc00681c300520a7400b801b05360954113805700820bdc15583ed0376002c0e1833906520c6c202848c801700a4008801b0536005c006804105a609b40dd83c9005e070c14e81ed046a02c43b9858f00761e443c68d910a22002c5ac404180520a6c12a83f10081015e1b38026808301041b38a6e8083007400883d51335005e0e18017003a01a43c74017802200a400d829b0406003400b857d0605005e014829b04aa005c014801100360a6c101800d0afa0c1200dc01b00a900fe18281930039006e0148a2d00da00fc03d801b0072005e17b8016803700440148a2d053600bc13f806d007e077c03d8e1503b6006c69b82a700730074006805a803700bc0068029046a004400d804106060e1461d8052803700447f38057001a0c94076801b0072010201fc02f002200a414d8e150ebe095c00685c9145a3f9c2a4823306ce1a2c2aa807300e100be0088fe7001a00a40dd802f04f628b402e8549030619d401f405d80aa010c017802904f628b42a485ef0aaa003438085d500ee017417b868b00e201cc03d82a700fd01ce008835e80e301440e18d2880bb09ec0148011005e28b42a4807700861c047f3800d00a2070c00e805d046610841b3868b11190176021801104e209ec384801d00ee0144179824a80ab0cac021c00d00a202b43c6403f805200442b68b8f060600741e88b40801b3894006402f805209ec32c402780220454180801c801b06fc006401d8386009a006c1710022028c0068a931b8216fc7f38029061228cc20880910cae0f2411a81c300ba0cec00e87e70eee1f143fd8fc10ff100760c08029046a1dec3b4801d0f05009e01387d0801b00347da8071005200441018255005e11741368411013e02847f380a31fde083c21680390b1e0b440088301064a0a9c21e402f80223f9c05188fb0b7e04bc119400d807e00440138fef01460034014801102e20c3c12b82550406196c5c781ea801b004420880a11c2a028c7f7803f00a2009c1a381710052117472f8313085a01cc006802f076608842c78f9304da1e82017c029062600bc02183ee801b05c401482c900aa00341dc89da80e700a40088079021901c612b8028804f01c401387d480db33ac014406397f610e405e836d01d1009e0368029046a009c3f689a117f6018c20d8fd30cda19943b787cd15ee1f2a013c01100da3fbc0dd8411005206fc12a825704f233ac13682030cb601cc04b8b8f06de0c740138011038602c439180dd1eda0232013c02900da00440df825704aa080c0dd8073171e025c208836f090a0f240c0827919d62be40f680911fde21d411a817f0c72022c4598873050e009a045c2831ea2199c32681ad004e21da039c029002206fc12a806d03763fbc12b82030cb607b402880b107de0f34275879680e33894036c05103860d143e781bf0f7600441f4876f005208d403681bb00e23e0403983c9005206fc1268b8f02b501ce0148235037e00441f487e900da19640388f8107921664196808b062a01cc21983268117166401482351a6219b43328631037e02c43e68a89028e073457082e680e729fc571407180e21f5413887b680e31e7c01482351a6219b4318816480db00441f4826d04f6018c3ea876f005208d42f48f81084e21340148235012a0e840f84063837e1eea020c7d700a100f63c687690f121dfc2f484bb1bed00a60df802905a6010401e405b80a2070c018c0630f1d00a600881bb1fce00a4039806d008200c402d80e105ae333c15380cf1eb201440e181cf1a51016e014807100da00a4008805b054e06ec70a8fe700e601040e1811f02da0a1405e826f01260d9c0cc83b308f211ec386830314fa3ddc1e4872f1352105404583af0f32146c3fd409381621cfc00880b115f6281c5b74031805201cc0368031014a00447f380411ada0a9c13f809306ca03840f08158812700c4038408b80a2004403a808b166a31841528cb8811713ac028407589d63302014c041009600a4039806d008200440e180a50062))) (q (q (ReplayFast.packedGroup 5 0x35e45df88bf170100be5ba88bf16f500b62728b6b06f62d72014caf909ca05fc31c863d0ca61b9c0148b0106f62c32014c4e5005235e401b88bf164900a659088bf1629009e00782b9002317ec005800309da084c7c180110315003e007800a8043002c724800f801e0022008c00b0006193c7338303002209341c58bc70bb1002e3c2802100160022010c5fb0e1e0082011c2350a5500863c28009001a0d243c3401989ca0f2c5c3401184ae17d46798256801f005c006878d069a1e1a005c78d06a60032002c02100450006013800100b232c4169800502162e12000c027003200a4000802d0aaa003c47382c100b2019c18f8379008e0114018800b1b66004473984db0646040c2e081b6801718cc704800a801f239c2aa82c1005e003c018c01315a600d2007c31f076a0b04005848111ce0b04007852d056100be16083df005e0bfc19785b91b0a00c2016c2c10032009c01688e7007201d465a82ef0912128c36e86e71af2316201cc03915a63d0c00982c1006b239c01a83791f4a18ca01cc03b11fa00e43c8403b91ce39cc0088db30582016418f8379008e0b3c18b82cb11ee18ca01cc3250d1d00b616084eb05de0d046be4001805200e40008cbd09620b04087802d0076155439a803d0712331201ec2510b32027201dc10f005a05ec31d860705820f3c4738cb6807300a41608325199200041cd810e80633c044738cba8033009c00c802985fa016200cc0270052330416088e700620c7c023832500d6405400c40319d360b0a014c0270052332c47382c105de0c1c03380d88053009c6658307006a0bf480088e701520b8465c4027965a2bec59a8149162d009613a827300ed008e6879016804309dc2d3803b0a3e149401480210b620b8a010c023004a00ec2f785a700420b94479802719da089400840278bde169c01082e511e616c42b2844d065100860c18023004a00fc01d80270a4e0c0c1a2802100620a5401c4031923a1e7a011c03b0a3e14942b18023023100968138419204e00ec28f85250a4e17bc2d3842519da10940128011015e0562012c02500c1009e2d880271d260caa013c0270fe623da013c0270b4e1092013c5f10a4a147c2d88ced0a4e1eac80d8549072e378c6e6818304fa155401e807700b20b4c0138099009e3b4c01840279bc600d401384db04ee004201ec03d1e6100fe2938f5a807b151c206901a8077147c60240398012004201bc08f16b500ce0f6818e806302ac4b7402f8226157c3a74029851e008e6e88010802f2b6c26a82cf002e40d41338a6d0052008c18f830305e218cc56d82c1010a08f409f82a90631008e014845b0046) (ReplayFast.packedGroup 4 0x34001842b0f26177c31386690dae2fec0058791010e1e2a000c27700060034000878d06ae09ac13983fc800317fc2158e0b0ed21e4c00082730011001e578866d0cca18c42148581000e0a62005c4310856382c19581110b7a09e4249808080131df403b80e50439001e50683950669000638e829b02e617fc0fc86bf000210ac0dc800704d610b405b8048800336cc01286bf082a0a6c0b985ff03f210ac1e4827504e606e4135842d064a02dc00081cb08661cdc0968849000600cc1aa800c800315cc57785f90a860cf4096800900060134000400981361fda000c0010039001e000801a80071e3c000c1c100162b4c00785fb052613b426984d10006004c3b8876705460a9c23f801100120004003801880131b2c129823c800f002c007845300120b4c272801f01660d8435286190c420224003902c8023000c005800f0526004c3b38ad30ee20bdc76784690286008c16082b1001e002c234814502860504001829300261d9c81b83250bf613b426880830595000e005800f0bf613b4268801700060044182881d0602005401540118016003c00882550432095c0f685fb000613b426884d308a6193c010800905a6139415482a708fe0764013837f1fa22be4014802d01660d8474586a4805b13940bf86390c7a194c373802d005e)) (q (ReplayFast.packedGroup 1 0x1e34001800d06ae1e0c22c84230f25001e000800308561e4c2ef800d0f06059c31380090ed2002c003878a8017000c006842d0d2e1f8c3c340098f06) (ReplayFast.packedGroup 0 0x43c18003001a001c3c6835702d611641e48415001200146594009800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23083 : (runProg 6 (evenMask 217) (s23083,get4 s23083 0) p23083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h20 h38 h52 h76 h84 h86 h88 h94 h104 h106 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u52 (R u49 (R u18 Z2545 18) 49) 52)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4053 u12 12) u20 20) u76 76) u84 84)
  have u81 := (R (R (R (R Z4054 u12 12) u20 20) u76 76) u84 84)
  have u33 := (R (R (R (R Z4055 u12 12) u20 20) u76 76) u84 84)
  have u97 := (R (R (R (R Z4056 u12 12) u20 20) u76 76) u84 84)
  have u102 := (R (R (R (R (R Z4928 u12 12) u20 20) u38 38) u76 76) u84 84)
  have u42 := (R (R (R (R (R Z4930 u12 12) u20 20) u76 76) u84 84) u106 106)
  have good : Claims4 f s23083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5065 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z1308 18),(R Z6320 u85 85),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2330,Z7141,Z2330,Z2330⟩,Z3316⟩,⟨⟨(R u65 Z238 65),Z5534,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1553,Z6588,Z1553,Z1553⟩,⟨(R u113 Z2575 113),(R Z7474 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3645⟩,⟨⟨(R Z562 u76 76),Z5918,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6733 u85 85),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2952 113),(R Z7778 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3866⟩,⟨⟨Z917,(R Z6084 u70 70),Z917,Z917⟩,⟨(R Z2135 u97 97),(R (R Z6969 u70 70) u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3127 63),(R (R (R (R Z4925 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5169,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,Z6428,Z1369,Z1369⟩,⟨Z2358,(R Z7168 u118 118),Z2358,Z2358⟩,Z3380⟩,⟨⟨(R u79 Z331 79),Z5580,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6629 u104 104),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u52 Z2664 52),(R (R Z7616 u104 104) u118 118),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3692⟩,⟨⟨Z676,Z5991,Z676,Z676⟩,⟨Z1913,(R Z6792 u85 85),Z1913,Z1913⟩,⟨Z2995,(R (R Z7832 u104 104) u118 118),Z2995,Z2995⟩,Z4758⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6131,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u42 Z2152 42),(R (R Z7007 u70 70) u118 118),(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R Z3200 u30 30),(R (R Z4971 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5231 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1416 u20 20),Z6478,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2401,(R Z7377 u104 104),Z2401,Z2401⟩,Z3495⟩,⟨⟨(R u1 Z414 1),Z5764,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1799,Z6654,Z1799,Z1799⟩,⟨(R (R Z2775 u22 22) u50 50),(R Z7665 u118 118),(R (R Z2775 u22 22) u50 50),(R (R Z2775 u22 22) u50 50)⟩,Z3758⟩,⟨⟨(R u79 Z742 79),(R Z6022 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2027 u104 104),Z6851,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3037 63),Z4847⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z6163 u118 118),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2237,Z7058,Z2237,Z2237⟩,(R u127 Z3250 127),(R (R Z5007 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5272 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1471 u30 30),(R Z6562 u118 118),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2496,(R (R Z7432 u85 85) u118 118),Z2496,Z2496⟩,Z3591⟩,⟨⟨(R u42 Z466 42),Z5835,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u52 Z1828 52),Z6686,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u127 Z2852 127),(R Z7748 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩,⟨⟨(R u15 Z760 15),(R Z6063 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2056 u38 38),(R Z6891 u70 70),(R Z2056 u38 38),(R Z2056 u38 38)⟩,Z3094,Z4898⟩,⟨⟨Z1274,(R Z6266 u104 104),Z1274,Z1274⟩,⟨Z2273,Z7106,Z2273,Z2273⟩,(R u63 Z3267 63),(R (R Z5035 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5072 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u94 Z1320 94),(R Z6328 u85 85),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2340,(R Z7152 u104 104),Z2340,Z2340⟩,Z3324⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5539,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6600,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z7571 u104 104),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3661⟩,⟨⟨(R u15 Z622 15),(R Z5954 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1887,Z6742,Z1887,Z1887⟩,⟨(R u113 Z2958 113),(R Z7792 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3875⟩,⟨⟨Z937,(R (R Z6094 u70 70) u118 118),Z937,Z937⟩,⟨(R u42 Z2140 42),(R Z6974 u70 70),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u127 Z3152 127),(R (R (R (R Z4931 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5186,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1381,Z6436,Z1381,Z1381⟩,⟨(R u42 Z2367 42),(R Z7325 u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3418⟩,⟨⟨(R u79 Z341 79),Z5606,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u102 Z1751 102),(R Z6634 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 (R (R Z2671 u20 20) u50 50) 52),Z7643,(R u52 (R (R Z2671 u20 20) u50 50) 52),(R u52 (R (R Z2671 u20 20) u50 50) 52)⟩,Z3703⟩,⟨⟨(R Z695 u30 30),Z5999,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),Z6819,(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118)⟩,⟨Z3006,Z7839,Z3006,Z3006⟩,Z4766⟩,⟨⟨Z1142,Z6139,Z1142,Z1142⟩,⟨(R u42 Z2156 42),(R (R Z7017 u70 70) u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u94 Z3213 94),(R (R Z4977 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5237 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1427,Z6536,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7382 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3506⟩,⟨⟨(R u1 Z426 1),Z5780,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1812 u97 97),Z6659,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2806,(R Z7669 u104 104),Z2806,Z2806⟩,Z3762⟩,⟨⟨(R u79 Z746 79),Z6027,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2037,(R Z6864 u104 104),Z2037,Z2037⟩,(R u127 Z3051 127),Z4863⟩,⟨⟨Z1241,(R Z6234 u85 85),Z1241,Z1241⟩,⟨Z2242,(R Z7069 u85 85),Z2242,Z2242⟩,(R u127 Z3254 127),(R (R Z5013 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z5291 u20 20) u84 84),Z174,Z174⟩,⟨(R Z1499 u85 85),Z6567,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2505 u104 104),(R (R Z7451 u85 85) u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3615⟩,⟨⟨(R Z506 u76 76),Z5855,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u52 Z1832 52),(R Z6695 u118 118),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2870 52),(R Z7753 u104 104),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3814⟩,⟨⟨(R u15 Z767 15),(R Z6068 u70 70),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2087 42),(R Z6897 u70 70),(R u42 Z2087 42),(R u42 Z2087 42)⟩,Z3109,(R (R (R (R Z4904 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1286 u81 81),(R Z6286 u118 118),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2289 u106 106),Z7112,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u63 Z3272 63),(R (R Z5045 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1327 94),(R Z6348 u85 85),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2345,(R Z7157 u104 104),Z2345,Z2345⟩,Z3328⟩,⟨⟨Z300,Z5546,Z300,Z300⟩,⟨Z1606,Z6610,Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R Z7590 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3668⟩,⟨⟨(R u79 Z648 79),Z5959,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6767,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u42 Z2968 42),(R Z7818 u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3885⟩,⟨⟨Z960,(R Z6099 u70 70),Z960,Z960⟩,⟨(R u42 Z2144 42),(R (R Z6980 u70 70) u118 118),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u127 Z3163 127),(R (R (R (R Z4935 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5216 u20 20) u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1392,Z6454,Z1392,Z1392⟩,⟨Z2378,Z7338,Z2378,Z2378⟩,Z3456⟩,⟨⟨Z353,Z5714,Z353,Z353⟩,⟨Z1770,(R Z6639 u104 104),Z1770,Z1770⟩,⟨(R u49 Z2706 49),(R Z7650 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3719⟩,⟨⟨(R u94 Z709 94),(R Z6004 u104 104),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2001,Z6824,Z2001,Z2001⟩,(R Z3014 u106 106),(R (R Z4780 u20 20) u84 84)⟩,⟨⟨(R u88 Z1162 88),(R Z6144 u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2191,(R Z7022 u70 70),Z2191,Z2191⟩,(R u94 Z3222 94),(R (R Z4986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5260 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1443 u76 76),(R Z6543 u104 104),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7415 u85 85),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3543⟩,⟨⟨(R u65 Z441 65),Z5824,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1817 u97 97),Z6671,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2834 127),Z7677,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3767⟩,⟨⟨(R u79 Z750 79),(R Z6032 u70 70),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2047,Z6870,Z2047,Z2047⟩,(R u127 Z3062 127),Z4878⟩,⟨⟨(R Z1259 u17 17),Z6248,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2247,(R Z7078 u85 85),Z2247,Z2247⟩,(R u127 Z3258 127),(R (R Z5018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5312 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6574 u104 104),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),(R Z7463 u85 85),(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50)⟩,Z3620⟩,⟨⟨(R Z510 u106 106),Z5863,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1836,Z6700,Z1836,Z1836⟩,⟨(R u49 Z2920 49),Z7758,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩,⟨⟨(R u79 Z793 79),(R (R Z6074 u70 70) u104 104),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2102,(R (R Z6925 u70 70) u104 104),Z2102,Z2102⟩,(R Z3118 u116 116),(R (R Z4913 u12 12) u76 76)⟩,⟨⟨Z1291,(R Z6298 u85 85),Z1291,Z1291⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7130 u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u127 Z3292 127),(R (R Z5050 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5152,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,Z6412,Z1341,Z1341⟩,⟨Z2351,Z7162,Z2351,Z2351⟩,Z3359⟩,⟨⟨(R u15 Z309 15),Z5562,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6623 u118 118),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),(R Z7605 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3686⟩,⟨⟨(R u79 Z659 79),(R Z5970 u85 85),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1901 102),(R Z6783 u85 85),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u42 Z2981 42),(R (R Z7825 u104 104) u118 118),(R u42 Z2981 42),(R u42 Z2981 42)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6112 u85 85),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u42 Z2148 42),(R (R Z6999 u70 70) u118 118),(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3177,(R (R Z4964 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z5225 u20 20) u84 84),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1398,(R Z6467 u104 104),Z1398,Z1398⟩,⟨(R u102 Z2389 102),Z7357,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3488⟩,⟨⟨(R u88 Z385 88),Z5743,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1789 u33 33),(R (R Z6648 u104 104) u118 118),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2743 113),(R Z7658 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩,⟨⟨(R Z719 u70 70),Z6012,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2019,Z6839,Z2019,Z2019⟩,Z3018,Z4820⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z6151,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2223,(R (R Z7029 u70 70) u118 118),Z2223,Z2223⟩,(R u63 Z3242 63),(R (R Z5000 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5265 u20 20) u84 84),Z141,Z141⟩,⟨Z1447,Z6548,Z1447,Z1447⟩,⟨Z2478,(R Z7426 u85 85),Z2478,Z2478⟩,Z3560⟩,⟨⟨(R u65 Z450 65),Z5831,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1822,Z6676,Z1822,Z1822⟩,⟨(R u127 Z2846 127),(R Z7687 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3793⟩,⟨⟨(R u79 Z754 79),(R Z6050 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2051 u38 38),Z6880,(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u52 Z3082 52),Z4894⟩,⟨⟨Z1265,Z6260,Z1265,Z1265⟩,⟨(R u42 Z2254 42),Z7098,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u127 Z3263 127),(R (R Z5031 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z5511,Z194,Z194⟩,⟨(R u94 (R u86 Z1543 86) 94),Z6580,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2530 113),(R (R Z7469 u85 85) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3639⟩,⟨⟨(R u79 Z551 79),Z5867,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1848,(R Z6713 u70 70),Z1848,Z1848⟩,⟨(R u113 Z2940 113),Z7765,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u50 50),(R Z6079 u70 70),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u50 50),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u50 50)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z6938 u70 70) u85 85),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R Z3122 u116 116),(R (R Z4920 u12 12) u76 76)⟩,⟨⟨Z1298,(R Z6312 u85 85),Z1298,Z1298⟩,⟨Z2318,(R Z7135 u118 118),Z2318,Z2318⟩,(R u127 Z3297 127),(R (R Z5054 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5069 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z1315 94),(R (R Z6322 u85 85) u104 104),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2331,(R Z7143 u118 118),Z2331,Z2331⟩,Z3317⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z5536,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6595 u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7479 u85 85),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3647⟩,⟨⟨Z618,Z5935,Z618,Z618⟩,⟨(R (R Z1869 u104 104) u116 116),Z6735,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2953 113),(R (R Z7780 u104 104) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3868⟩,⟨⟨Z934,(R Z6086 u70 70),Z934,Z934⟩,⟨(R u42 Z2137 42),(R Z6970 u70 70),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u63 Z3128 63),(R (R (R (R Z4926 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5179,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1370,Z6430,Z1370,Z1370⟩,⟨(R u42 Z2360 42),(R Z7172 u118 118),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3395⟩,⟨⟨(R u79 Z334 79),Z5581,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1712,(R Z6630 u104 104),Z1712,Z1712⟩,⟨(R u52 (R Z2668 u50 50) 52),(R Z7617 u104 104),(R u52 (R Z2668 u50 50) 52),(R u52 (R Z2668 u50 50) 52)⟩,Z3694⟩,⟨⟨Z682,Z5992,Z682,Z682⟩,⟨(R Z1923 u97 97),(R Z6811 u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2998,Z7833,Z2998,Z2998⟩,Z4763⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6132,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u42 Z2153 42),(R (R Z7009 u70 70) u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R Z3201 u30 30),(R (R Z4973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5232 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1417 u12 12),(R Z6486 u118 118),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7378 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3496⟩,⟨⟨(R u1 Z415 1),Z5765,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1800,Z6655,Z1800,Z1800⟩,⟨(R (R (R Z2776 u22 22) u38 38) u50 50),Z7666,(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z2776 u22 22) u38 38) u50 50)⟩,Z3759⟩,⟨⟨(R u79 Z743 79),(R Z6023 u118 118),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2028 u104 104),(R Z6854 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3045 127),Z4856⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z6164 u118 118),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2238,(R Z7061 u104 104),Z2238,Z2238⟩,(R u127 Z3251 127),(R (R Z5008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5273 u20 20) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u94 Z1479 94),(R Z6563 u118 118),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2501 u104 104),(R Z7433 u85 85),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3595⟩,⟨⟨(R u42 Z469 42),Z5836,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1829,Z6687,Z1829,Z1829⟩,⟨Z2855,(R Z7749 u104 104),Z2855,Z2855⟩,Z3810⟩,⟨⟨(R u15 Z761 15),(R Z6064 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2083,(R (R Z6894 u70 70) u104 104),Z2083,Z2083⟩,Z3100,Z4899⟩,⟨⟨(R Z1282 u81 81),Z6272,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2274,Z7108,Z2274,Z2274⟩,(R u63 Z3268 63),(R (R Z5042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5104,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 Z1321 94),(R Z6330 u85 85),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2341,(R Z7153 u104 104),Z2341,Z2341⟩,Z3325⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5541,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6603 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z7573,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3663⟩,⟨⟨(R u15 Z634 15),(R Z5955 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6744,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2961,(R Z7796 u118 118),Z2961,Z2961⟩,Z3879⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R (R Z6095 u70 70) u118 118),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u42 Z2141 42),(R (R Z6975 u70 70) u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u127 Z3153 127),(R (R (R (R Z4932 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5187,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1388,(R Z6443 u118 118),Z1388,Z1388⟩,⟨(R Z2372 u38 38),Z7331,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3451⟩,⟨⟨(R u79 Z343 79),Z5607,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u102 Z1757 102),(R Z6635 u104 104),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 (R (R Z2673 u20 20) u50 50) 52),(R Z7645 u104 104),(R u52 (R (R Z2673 u20 20) u50 50) 52),(R u52 (R (R Z2673 u20 20) u50 50) 52)⟩,Z3710⟩,⟨⟨(R u94 Z703 94),Z6000,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118),Z6820,(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118)⟩,⟨Z3009,(R Z7842 u118 118),Z3009,Z3009⟩,(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R Z1153 u24 24),Z6140,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2157 42),(R (R Z7018 u70 70) u104 104),(R u42 Z2157 42),(R u42 Z2157 42)⟩,Z3215,(R (R Z4978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5247 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1433,Z6539,Z1433,Z1433⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7387,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3517⟩,⟨⟨(R u65 Z434 65),Z5781,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1813 u97 97),Z6660,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u63 Z2814 63),(R (R Z7671 u104 104) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩,⟨⟨(R u79 Z747 79),Z6028,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2038,(R Z6865 u104 104),Z2038,Z2038⟩,(R u127 Z3056 127),Z4864⟩,⟨⟨Z1242,Z6242,Z1242,Z1242⟩,⟨(R u42 Z2243 42),(R Z7070 u85 85),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u127 Z3255 127),(R (R Z5015 u12 12) u76 76)⟩⟩,⟨⟨⟨Z180,(R (R Z5306 u20 20) u84 84),Z180,Z180⟩,⟨(R u94 (R u86 Z1528 86) 94),Z6568,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2514 49),(R Z7453 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3616⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5856,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1833,(R Z6696 u118 118),Z1833,Z1833⟩,⟨(R u52 Z2871 52),Z7754,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3816⟩,⟨⟨(R u15 Z768 15),(R Z6070 u70 70),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2089 42),(R (R Z6899 u70 70) u118 118),(R u42 Z2089 42),(R u42 Z2089 42)⟩,Z3110,(R (R Z4907 u12 12) u76 76)⟩,⟨⟨(R Z1287 u81 81),(R Z6288 u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2290 u76 76) u106 106),Z7113,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3273 63),(R (R Z5047 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5125,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1330,Z6402,Z1330,Z1330⟩,⟨Z2347,Z7158,Z2347,Z2347⟩,Z3351⟩,⟨⟨(R u15 Z302 15),Z5547,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6611,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),Z7592,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3670⟩,⟨⟨(R u79 Z656 79),Z5960,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1897 u33 33),(R Z6772 u104 104),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u42 Z2971 42),(R Z7819 u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3886⟩,⟨⟨Z961,(R Z6100 u70 70),Z961,Z961⟩,⟨(R u42 Z2145 42),(R Z6981 u70 70),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u127 Z3164 127),(R (R (R (R Z4936 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5222 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,Z6456,Z1393,Z1393⟩,⟨(R u102 Z2382 102),(R Z7341 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3458⟩,⟨⟨Z366,Z5715,Z366,Z366⟩,⟨(R Z1786 u33 33),(R Z6640 u104 104),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2707 49),Z7651,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3730⟩,⟨⟨Z710,Z6007,Z710,Z710⟩,⟨Z2002,Z6825,Z2002,Z2002⟩,(R Z3015 u106 106),(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R u88 Z1165 88),Z6147,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2212,(R Z7023 u70 70),Z2212,Z2212⟩,(R Z3224 u118 118),(R (R Z4987 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5262 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6544 u104 104),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2454,(R (R Z7416 u85 85) u104 104),Z2454,Z2454⟩,Z3553⟩,⟨⟨(R u65 Z446 65),Z5825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1818,Z6672,Z1818,Z1818⟩,⟨(R u127 Z2837 127),(R Z7680 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3771⟩,⟨⟨(R u79 Z751 79),(R Z6038 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2048,Z6873,Z2048,Z2048⟩,(R u127 Z3063 127),Z4879⟩,⟨⟨(R Z1260 u17 17),Z6254,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2248,(R Z7081 u85 85),Z2248,Z2248⟩,(R u127 Z3259 127),(R (R Z5019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5454,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z6575 u104 104),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2525 113),(R Z7464 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3632⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5864,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u52 Z1837 52),(R Z6710 u118 118),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u49 Z2921 49),Z7759,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3847⟩,⟨⟨(R u79 Z794 79),(R (R Z6075 u70 70) u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2109 u33 33),(R Z6927 u70 70),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R Z3119 u116 116),(R (R Z4916 u12 12) u76 76)⟩,⟨⟨Z1292,(R Z6302 u85 85),Z1292,Z1292⟩,⟨Z2295,Z7131,Z2295,Z2295⟩,(R u127 Z3293 127),(R (R Z5051 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5153,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1343,Z6416,Z1343,Z1343⟩,⟨Z2352,Z7163,Z2352,Z2352⟩,Z3372⟩,⟨⟨(R u15 Z317 15),Z5563,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6624 u118 118),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2636 113),(R Z7612 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3689⟩,⟨⟨(R u79 Z660 79),Z5978,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1905 102),(R Z6785 u85 85),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u42 Z2984 42),(R Z7826 u104 104),(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6120,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u42 Z2149 42),(R Z7000 u70 70),(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3182,(R (R Z4966 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5227 u20 20) u84 84),Z88,Z88⟩,⟨Z1401,Z6472,Z1401,Z1401⟩,⟨Z2390,Z7361,Z2390,Z2390⟩,Z3489⟩,⟨⟨(R u88 Z396 88),Z5746,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1796,(R Z6650 u104 104),Z1796,Z1796⟩,⟨(R (R Z2750 u85 85) u118 118),Z7659,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3746⟩,⟨⟨(R u15 Z727 15),Z6014,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2022,(R Z6841 u104 104),Z2022,Z2022⟩,(R u63 Z3019 63),Z4821⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z6152,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2224,(R Z7030 u70 70),Z2224,Z2224⟩,(R u63 Z3247 63),(R (R Z5002 u12 12) u76 76)⟩⟩,⟨⟨⟨Z148,(R (R Z5267 u20 20) u84 84),Z148,Z148⟩,⟨Z1464,Z6551,Z1464,Z1464⟩,⟨Z2479,(R (R Z7427 u85 85) u104 104),Z2479,Z2479⟩,Z3582⟩,⟨⟨(R u65 Z452 65),Z5832,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u52 Z1824 52),(R Z6682 u118 118),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u127 Z2847 127),(R Z7734 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3794⟩,⟨⟨(R u79 Z755 79),(R Z6051 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2052 u38 38),(R Z6883 u118 118),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u52 Z3085 52),Z4895⟩,⟨⟨Z1268,Z6262,Z1268,Z1268⟩,⟨(R u42 Z2256 42),(R Z7100 u104 104),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3264,(R (R Z5032 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5515,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z6583,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2531 113),(R (R Z7470 u85 85) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3641⟩,⟨⟨(R u79 Z555 79),Z5869,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1853,(R Z6719 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2943 113),(R Z7768 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩,⟨⟨(R (R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22) u50 50),(R Z6080 u70 70),(R (R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22) u50 50),(R (R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22) u50 50)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z6945 u70 70) u85 85),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R Z3123 u116 116),(R (R (R (R Z4922 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u18 Z1302 18),(R Z6314 u85 85),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2319,Z7136,Z2319,Z2319⟩,(R u127 Z3298 127),(R (R Z5055 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5070 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1317,(R (R Z6323 u85 85) u104 104),Z1317,Z1317⟩,⟨Z2338,Z7144,Z2338,Z2338⟩,Z3318⟩,⟨⟨Z249,Z5537,Z249,Z249⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6596 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R (R Z7481 u85 85) u118 118),Z2594,Z2594⟩,Z3649⟩,⟨⟨(R u15 Z620 15),Z5939,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6736,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R Z7781 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3873⟩,⟨⟨Z935,(R Z6087 u70 70),Z935,Z935⟩,⟨(R u42 Z2138 42),(R Z6972 u70 70),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u63 Z3140 63),(R (R (R (R Z4927 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5182,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1375,Z6432,Z1375,Z1375⟩,⟨(R u42 Z2361 42),(R Z7295 u85 85),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3397⟩,⟨⟨(R u79 Z335 79),Z5583,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1735 u33 33) u38 38) u50 50),(R Z6631 u104 104),(R (R (R Z1735 u33 33) u38 38) u50 50),(R (R (R Z1735 u33 33) u38 38) u50 50)⟩,⟨(R u52 (R (R Z2669 u20 20) u50 50) 52),(R Z7625 u118 118),(R u52 (R (R Z2669 u20 20) u50 50) 52),(R u52 (R (R Z2669 u20 20) u50 50) 52)⟩,Z3696⟩,⟨⟨Z689,Z5995,Z689,Z689⟩,⟨(R u102 Z1955 102),(R Z6816 u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3002,(R Z7835 u118 118),Z3002,Z3002⟩,Z4764⟩,⟨⟨Z1129,Z6135,Z1129,Z1129⟩,⟨(R u42 Z2154 42),(R Z7011 u70 70),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3209,(R (R Z4975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5234 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1420 u12 12) u20 20),Z6490,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7379 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3498⟩,⟨⟨(R u1 Z420 1),Z5766,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1808,Z6656,Z1808,Z1808⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),(R Z7667 u104 104),(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩,Z3760⟩,⟨⟨(R u79 Z744 79),(R Z6024 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2035,(R Z6856 u104 104),Z2035,Z2035⟩,(R u127 Z3049 127),Z4860⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z6167,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2240,Z7062,Z2240,Z2240⟩,(R u127 Z3252 127),(R (R Z5009 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5274 u20 20) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u94 Z1480 94),(R Z6564 u118 118),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2502 u104 104),(R Z7445 u85 85),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3613⟩,⟨⟨(R u42 Z478 42),Z5853,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u52 Z1830 52),Z6688,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2859,(R Z7750 u104 104),Z2859,Z2859⟩,Z3811⟩,⟨⟨(R u15 Z762 15),(R Z6066 u70 70),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2084 42),(R Z6895 u70 70),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3101,Z4901⟩,⟨⟨(R Z1283 u81 81),Z6276,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2276,Z7109,Z2276,Z2276⟩,(R u63 Z3269 63),(R (R Z5043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5105,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1324,(R Z6336 u85 85),Z1324,Z1324⟩,⟨Z2342,(R Z7154 u104 104),Z2342,Z2342⟩,Z3326⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5543,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6607,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),(R Z7576 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3665⟩,⟨⟨(R u79 Z645 79),(R Z5956 u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6746 u118 118),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2965,(R (R Z7801 u104 104) u118 118),Z2965,Z2965⟩,Z3880⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z6096 u70 70) u118 118),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u42 Z2142 42),(R Z6977 u70 70),(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u127 Z3154 127),(R (R (R (R Z4933 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5191,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1389,(R Z6444 u118 118),Z1389,Z1389⟩,⟨(R u102 Z2376 102),Z7334,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3452⟩,⟨⟨(R u79 Z344 79),Z5709,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6636 u104 104),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2700,Z7646,Z2700,Z2700⟩,Z3713⟩,⟨⟨Z704,(R Z6002 u104 104),Z704,Z704⟩,⟨Z1977,(R Z6822 u104 104),Z1977,Z1977⟩,⟨(R Z3012 u106 106),Z7845,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4774 u20 20) u84 84)⟩,⟨⟨(R Z1154 u24 24),(R Z6142 u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2160 42),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u94 Z3216 94),(R (R Z4980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5248 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6540,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7390 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3536⟩,⟨⟨(R u65 Z437 65),Z5783,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1814 u97 97),(R Z6667 u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u63 Z2815 63),(R Z7672 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3764⟩,⟨⟨(R u79 Z748 79),(R Z6030 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2039,(R (R Z6867 u104 104) u118 118),Z2039,Z2039⟩,(R u127 Z3057 127),Z4865⟩,⟨⟨(R Z1256 u17 17),Z6244,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u42 Z2244 42),(R Z7074 u85 85),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u127 Z3256 127),(R (R Z5016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5307 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z6571,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2515 49),(R (R Z7454 u85 85) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3618⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5857,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u52 Z1834 52),Z6698,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7755,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3817⟩,⟨⟨(R u79 Z786 79),(R Z6071 u70 70),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2093 42),(R Z6900 u70 70),(R u42 Z2093 42),(R u42 Z2093 42)⟩,Z3113,(R (R Z4910 u12 12) u76 76)⟩,⟨⟨Z1288,Z6290,Z1288,Z1288⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z7116 u118 118),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u63 Z3274 63),(R (R Z5048 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5147,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1333 94),Z6404,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2348,Z7159,Z2348,Z2348⟩,Z3352⟩,⟨⟨(R u15 Z305 15),Z5548,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6612,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),Z7596,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3680⟩,⟨⟨(R u79 Z657 79),Z5966,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1899 102),(R Z6780 u85 85),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u42 Z2977 42),(R (R Z7821 u104 104) u118 118),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6106,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u42 Z2146 42),(R (R Z6994 u70 70) u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u127 Z3166 127),(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5223 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1394,Z6460,Z1394,Z1394⟩,⟨(R u102 Z2383 102),(R Z7355 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3460⟩,⟨⟨(R Z377 u24 24),Z5728,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1787 u33 33),(R (R Z6646 u104 104) u118 118),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2719 49),Z7652,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3733⟩,⟨⟨(R u94 Z713 94),Z6008,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z2015,(R Z6827 u118 118),Z2015,Z2015⟩,(R Z3016 u106 106),Z4815⟩,⟨⟨Z1174,Z6148,Z1174,Z1174⟩,⟨Z2214,(R Z7026 u70 70),Z2214,Z2214⟩,(R u63 Z3235 63),(R (R Z4989 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5263 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6546,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2476,(R Z7422 u85 85),Z2476,Z2476⟩,Z3555⟩,⟨⟨(R u65 Z447 65),Z5828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1819,Z6674,Z1819,Z1819⟩,⟨(R u127 Z2840 127),Z7681,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3773⟩,⟨⟨(R u79 Z752 79),(R Z6040 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2049,(R Z6876 u118 118),Z2049,Z2049⟩,Z3071,Z4880⟩,⟨⟨Z1262,Z6256,Z1262,Z1262⟩,⟨Z2250,Z7095,Z2250,Z2250⟩,(R u127 Z3260 127),(R (R Z5020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5465,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z6576 u104 104),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2526 113),(R (R Z7466 u85 85) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3633⟩,⟨⟨(R u15 Z531 15),Z5865,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u52 Z1838 52),(R Z6711 u118 118),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u49 Z2927 49),(R Z7761 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3854⟩,⟨⟨(R Z810 u76 76),(R (R Z6076 u70 70) u104 104),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2121,(R (R Z6933 u70 70) u85 85),Z2121,Z2121⟩,Z3120,(R (R Z4917 u12 12) u76 76)⟩,⟨⟨(R u18 Z1296 18),(R Z6310 u85 85),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2300,Z7132,Z2300,Z2300⟩,(R u127 Z3295 127),(R (R Z5052 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5154,Z35,Z35⟩,⟨Z1344,(R Z6422 u104 104),Z1344,Z1344⟩,⟨(R u42 Z2354 42),(R Z7165 u118 118),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3375⟩,⟨⟨(R u15 Z320 15),Z5577,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1645 94),Z6627,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2645 u116 116),(R Z7613 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3690⟩,⟨⟨Z669,Z5980,Z669,Z669⟩,⟨(R u102 Z1906 102),(R (R Z6786 u85 85) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2987 u50 50),(R (R Z7828 u104 104) u118 118),(R Z2987 u50 50),(R Z2987 u50 50)⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R Z969 u81 81),Z6122,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u42 Z2150 42),(R (R Z7002 u70 70) u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3188,(R (R Z4968 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5229 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,Z6474,Z1407,Z1407⟩,⟨(R u102 Z2394 102),(R Z7363 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3491⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5747,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1797,(R Z6651 u104 104),Z1797,Z1797⟩,⟨Z2755,(R Z7660 u104 104),Z2755,Z2755⟩,Z3749⟩,⟨⟨(R u15 Z730 15),Z6015,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2024 u104 104),Z6843,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3024 63),Z4822⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z6154,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2231,(R Z7033 u70 70),Z2231,Z2231⟩,(R u127 Z3248 127),(R (R Z5004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5269 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1465,Z6552,Z1465,Z1465⟩,⟨Z2492,(R Z7429 u85 85),Z2492,Z2492⟩,Z3585⟩,⟨⟨Z455,Z5833,Z455,Z455⟩,⟨Z1825,(R Z6683 u118 118),Z1825,Z1825⟩,⟨(R u127 Z2849 127),Z7736,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3795⟩,⟨⟨(R u79 Z757 79),(R Z6054 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2053 u38 38),(R (R Z6886 u70 70) u85 85),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u52 Z3086 52),Z4896⟩,⟨⟨Z1271,Z6264,Z1271,Z1271⟩,⟨Z2259,Z7101,Z2259,Z2259⟩,(R u63 Z3265 63),(R (R Z5033 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5521,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z6584,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2534 113),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3642⟩,⟨⟨(R u79 Z556 79),Z5870,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1859,(R (R Z6724 u70 70) u104 104),Z1859,Z1859⟩,⟨(R u113 Z2946 113),(R Z7776 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3863⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u50 50),(R Z6082 u70 70),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u50 50),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u50 50)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6961 u70 70),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3124,(R (R (R (R Z4923 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u18 Z1303 18),(R Z6316 u85 85),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2326,(R Z7138 u104 104),Z2326,Z2326⟩,(R u127 Z3299 127),(R (R Z5062 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5071 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1318,(R (R Z6324 u85 85) u104 104),Z1318,Z1318⟩,⟨Z2339,(R Z7145 u104 104),Z2339,Z2339⟩,Z3320⟩,⟨⟨(R Z268 u22 22),Z5538,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6599,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u49 Z2596 49) 52),(R (R Z7488 u85 85) u118 118),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,Z3651⟩,⟨⟨(R u15 Z621 15),Z5951,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1871,(R Z6741 u104 104),Z1871,Z1871⟩,⟨(R u113 Z2956 113),(R Z7789 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3874⟩,⟨⟨Z936,(R Z6088 u70 70),Z936,Z936⟩,⟨(R u42 Z2139 42),(R Z6973 u70 70),(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u127 Z3151 127),(R (R (R (R Z4929 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5183,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1376,Z6434,Z1376,Z1376⟩,⟨Z2364,(R Z7299 u85 85),Z2364,Z2364⟩,Z3417⟩,⟨⟨(R u79 Z340 79),Z5596,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u102 Z1750 102),(R Z6632 u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 (R (R Z2670 u20 20) u50 50) 52),(R Z7632 u118 118),(R u52 (R (R Z2670 u20 20) u50 50) 52),(R u52 (R (R Z2670 u20 20) u50 50) 52)⟩,Z3697⟩,⟨⟨(R Z694 u30 30),Z5996,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118),Z6817,(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118)⟩,⟨Z3004,Z7836,Z3004,Z3004⟩,Z4765⟩,⟨⟨Z1141,Z6136,Z1141,Z1141⟩,⟨(R u42 Z2155 42),(R (R Z7016 u70 70) u104 104),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u94 Z3210 94),(R (R Z4976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5236 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1424,Z6535,Z1424,Z1424⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7381 u104 104) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3500⟩,⟨⟨(R u1 Z423 1),Z5779,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1809,Z6658,Z1809,Z1809⟩,⟨(R (R (R Z2779 u22 22) u38 38) u50 50),(R Z7668 u104 104),(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z2779 u22 22) u38 38) u50 50)⟩,Z3761⟩,⟨⟨(R u79 Z745 79),Z6026,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2036,(R Z6863 u104 104),Z2036,Z2036⟩,(R u127 Z3050 127),Z4862⟩,⟨⟨Z1235,Z6168,Z1235,Z1235⟩,⟨Z2241,Z7067,Z2241,Z2241⟩,(R u127 Z3253 127),(R (R Z5010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5288 u20 20) u84 84),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u94 Z1483 94),Z6566,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2504 u104 104),(R (R Z7446 u85 85) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3614⟩,⟨⟨(R Z480 u12 12),Z5854,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1831,(R Z6694 u118 118),Z1831,Z1831⟩,⟨(R u52 Z2860 52),(R (R Z7752 u104 104) u118 118),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3813⟩,⟨⟨(R u15 Z766 15),(R Z6067 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2086 42),(R Z6896 u70 70),(R u42 Z2086 42),(R u42 Z2086 42)⟩,Z3107,Z4902⟩,⟨⟨(R Z1285 u81 81),Z6278,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2285,(R Z7111 u104 104),Z2285,Z2285⟩,(R u63 Z3271 63),(R (R Z5044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5111,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1326 94),(R (R Z6344 u85 85) u118 118),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2344,(R (R Z7156 u104 104) u118 118),Z2344,Z2344⟩,Z3327⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5545,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6608,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),Z7577,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3666⟩,⟨⟨(R u79 Z646 79),Z5958,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6747,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2966,(R Z7810 u118 118),Z2966,Z2966⟩,Z3881⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6098 u70 70),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u42 Z2143 42),(R Z6978 u70 70),(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u127 Z3162 127),(R (R (R (R Z4934 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5214 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1390,Z6448,Z1390,Z1390⟩,⟨Z2377,(R Z7336 u104 104),Z2377,Z2377⟩,Z3455⟩,⟨⟨(R u79 Z346 79),Z5713,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1765,(R Z6638 u104 104),Z1765,Z1765⟩,⟨(R u49 Z2705 49),Z7647,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3718⟩,⟨⟨(R u94 Z707 94),(R Z6003 u104 104),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1978,Z6823,Z1978,Z1978⟩,⟨Z3013,(R Z7848 u118 118),Z3013,Z3013⟩,(R (R Z4776 u20 20) u84 84)⟩,⟨⟨(R u88 Z1161 88),(R Z6143 u104 104),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R (R Z7021 u70 70) u104 104),Z2189,Z2189⟩,(R u94 Z3219 94),(R (R Z4983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5258 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1442 u84 84),(R Z6541 u104 104),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7397 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3542⟩,⟨⟨(R u65 Z440 65),Z5823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1815 u97 97),(R Z6668 u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u63 Z2826 63),Z7673,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩,⟨⟨(R u79 Z749 79),(R Z6031 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2040,(R Z6868 u104 104),Z2040,Z2040⟩,(R u127 Z3061 127),Z4877⟩,⟨⟨(R Z1257 u17 17),Z6246,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u42 Z2245 42),(R (R Z7075 u85 85) u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u127 Z3257 127),(R (R Z5017 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5309 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z6572,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2518 49),(R (R Z7461 u85 85) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3619⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5859,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u52 Z1835 52),Z6699,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2912,(R Z7757 u118 118),Z2912,Z2912⟩,Z3823⟩,⟨⟨(R u79 Z788 79),(R Z6072 u70 70),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2095,(R Z6920 u70 70),Z2095,Z2095⟩,Z3116,(R (R Z4911 u12 12) u76 76)⟩,⟨⟨(R u18 Z1290 18),Z6292,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2292 u76 76) u106 106),Z7117,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3291 127),(R (R Z5049 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5149,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1338 u82 82),Z6410,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u42 Z2349 42),(R Z7161 u118 118),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3357⟩,⟨⟨(R u15 Z308 15),Z5561,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1629 u30 30),Z6616,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2634 113),Z7604,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3683⟩,⟨⟨(R u79 Z658 79),Z5968,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1900 102),(R Z6781 u85 85),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2978,(R Z7822 u104 104),Z2978,Z2978⟩,(R (R (R (R Z4734 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6108,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u42 Z2147 42),(R Z6995 u70 70),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3175,(R (R Z4962 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5224 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1395,(R Z6466 u104 104),Z1395,Z1395⟩,⟨(R u102 Z2388 102),Z7356,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3465⟩,⟨⟨(R Z378 u24 24),Z5729,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1788 u33 33),(R (R Z6647 u104 104) u118 118),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2738 113),(R Z7653 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩,⟨⟨(R u94 Z716 94),Z6011,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2016,Z6828,Z2016,Z2016⟩,(R Z3017 u106 106),Z4818⟩,⟨⟨(R Z1181 u85 85),Z6150,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2217,(R Z7027 u70 70),Z2217,Z2217⟩,(R u63 Z3237 63),(R (R Z4992 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z5264 u20 20) u84 84),Z139,Z139⟩,⟨(R (R Z1446 u76 76) u84 84),Z6547,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2477,(R Z7424 u85 85),Z2477,Z2477⟩,Z3559⟩,⟨⟨(R u65 Z449 65),Z5829,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u52 Z1821 52),Z6675,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u127 Z2841 127),(R Z7683 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3774⟩,⟨⟨(R u79 Z753 79),(R (R Z6042 u70 70) u85 85),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2050,(R Z6879 u118 118),Z2050,Z2050⟩,(R u52 Z3080 52),Z4881⟩,⟨⟨Z1264,Z6258,Z1264,Z1264⟩,⟨(R u42 Z2253 42),Z7097,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u127 Z3261 127),(R (R Z5030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5471,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z6579,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2527 113),(R (R Z7468 u85 85) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3635⟩,⟨⟨(R u79 Z550 79),Z5866,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1846,(R Z6712 u118 118),Z1846,Z1846⟩,⟨(R u49 Z2932 49),Z7762,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3858⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R Z6078 u70 70),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨Z2125,(R (R Z6934 u70 70) u85 85),Z2125,Z2125⟩,(R Z3121 u116 116),(R (R Z4918 u12 12) u76 76)⟩,⟨⟨(R u18 Z1297 18),(R Z6311 u85 85),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2316,Z7133,Z2316,Z2316⟩,(R u127 Z3296 127),(R (R Z5053 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5168,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1356,(R Z6423 u104 104),Z1356,Z1356⟩,⟨(R u42 Z2355 42),Z7166,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3378⟩,⟨⟨(R u79 Z328 79),Z5578,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6628,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u52 Z2653 52),(R Z7614 u104 104),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3691⟩,⟨⟨Z671,Z5982,Z671,Z671⟩,⟨(R u102 Z1907 102),(R Z6789 u85 85),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2992,(R Z7829 u104 104),Z2992,Z2992⟩,Z4754⟩,⟨⟨Z1037,Z6130,Z1037,Z1037⟩,⟨(R u42 Z2151 42),(R Z7004 u70 70),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3194,(R (R Z4969 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5230 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1415 u12 12) u20 20),Z6476,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R Z2397 u106 106),(R Z7370 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3493⟩,⟨⟨Z406,Z5763,Z406,Z406⟩,⟨Z1798,(R Z6652 u104 104),Z1798,Z1798⟩,⟨(R (R Z2774 u38 38) u50 50),Z7662,(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,Z3756⟩,⟨⟨(R u15 Z741 15),Z6016,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2025 u104 104),(R Z6849 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3025 63),Z4823⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z6162 u118 118),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2236,(R (R Z7036 u70 70) u118 118),Z2236,Z2236⟩,(R u127 Z3249 127),(R (R Z5006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5271 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1470 u30 30),Z6555,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2493,(R Z7430 u85 85),Z2493,Z2493⟩,Z3589⟩,⟨⟨Z459,Z5834,Z459,Z459⟩,⟨(R u52 Z1826 52),(R Z6684 u118 118),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u127 Z2850 127),(R Z7741 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩,⟨⟨Z758,(R Z6062 u70 70),Z758,Z758⟩,⟨(R Z2054 u38 38),(R Z6889 u70 70),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u52 Z3091 52),Z4897⟩,⟨⟨Z1273,(R Z6265 u104 104),Z1273,Z1273⟩,⟨(R Z2267 u12 12),Z7102,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u63 Z3266 63),(R (R Z5034 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5522,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1549 94),Z6587,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7473 u85 85) u104 104),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3644⟩,⟨⟨(R u79 Z557 79),Z5915,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6729 u70 70) u118 118),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2947 113),(R Z7777 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3864⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50),(R Z6083 u70 70),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z6964 u70 70) u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u63 Z3125 63),(R (R (R (R Z4924 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1304,(R Z6318 u85 85),Z1304,Z1304⟩,⟨Z2329,Z7139,Z2329,Z2329⟩,(R u127 Z3300 127),(R (R Z5063 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23083 ok23083)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s36588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 6936804515414115024916) (lf 57349)) (node (lf 100616656707719) (lf 954842293356625936) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 136351925076026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 860290894329774122) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11342520453) (lf 136352529055768) (lf 7748542328248197529636) (lf 11342520453)) (node (lf 1433647) (lf 117653516058648) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 1008919572671742016) (lf 134155184283796) (lf 134155184283796)) (node (lf 114852675792889672658419804) (lf 1004418178912763974) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3422724115) (lf 100066497790006) (lf 1098989367538040880) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 963883575726948380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218709) (lf 1117015860944175200) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050873) (lf 7674593206973476683784) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280084) (lf 79166716444688) (lf 9002956978249003581520) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 9298113868637915480104) (lf 1630279) (lf 1630279)) (node (lf 2023655) (lf 860285395295158292) (lf 2023655) (lf 2023655)) (node (lf 3424567) (lf 7674611223571009454092) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3506557) (lf 9002902902068126203924) (lf 1335435)) (node (lf 31339370061861) (lf 117653515763736) (lf 31339370061861) (lf 31339370061861)) (node (lf 123159329751184) (lf 138552290541646) (lf 123159329751184) (lf 123159329751184)) (node (lf 9298276040563618513108) (lf 115461539381296) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1140957195) (lf 10939662364) (lf 1098969576328527910) (lf 1140957195)) (node (lf 35737416622121) (lf 1117009263874179096) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272537) (lf 1117015860944044096) (lf 6510272537) (lf 6510272537)) (node (lf 141304224653501) (lf 945870283775557712) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182981046451145187346) (lf 10939662400) (lf 8707755013380910923826) (lf 10182981046451145187346)) (node (lf 16644513974) (lf 123152819290140) (lf 16644513974) (lf 16644513974)) (node (lf 106390194929471084095471648) (lf 828737104602660872) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326217) (lf 9002812823478508863496) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 963849490866077712) (lf 1269911) (lf 1269911)) (node (lf 1630345) (lf 116559910174766) (lf 1630345) (lf 1630345)) (node (lf 7315742763) (lf 990896931314827284) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 7674674273965792755724) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 927848735286345744) (lf 747687701318516772) (lf 9463472261)) (node (lf 12416524425) (lf 1134999473395925016) (lf 12416524425) (lf 12416524425)) (node (lf 133605361344659) (lf 136354475212896) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 990896933328093234) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 963877534318641198) (lf 936842186350526506) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 981877083783626780) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 8265123242996786741326) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 1062970465587028060) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 963886879429279828) (lf 7674755362948341383224) (lf 12282159239)) (node (lf 102816351084699) (lf 117659019165736) (lf 102816351084699) (lf 102816351084699)) (node (lf 942115) (lf 860268902083624972) (lf 942115) (lf 942115)) (node (lf 3473693) (lf 8117477194329896861704) (lf 3473693) (lf 3473693))) (node (node (lf 4362346521) (lf 7895990169053459496976) (lf 4362346521) (lf 4362346521)) (node (lf 663627) (lf 1116988373153087534) (lf 663627) (lf 663627)) (node (lf 16980484325) (lf 860290893927120932) (lf 16980484325) (lf 16980484325)) (node (lf 3539279) (lf 9002920912068589207564) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 100066497314840) (lf 9002812838871671652388) (lf 11208417415)) (node (lf 12684976293) (lf 15033171992) (lf 12684976293) (lf 12684976293)) (node (lf 6241820693) (lf 954865381221597242) (lf 6241820693) (lf 6241820693)) (node (lf 8255135803) (lf 1098983324787834936) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907429036952849072140) (lf 14631329882) (lf 846777889042399280) (lf 82209907429036952849072140)) (node (lf 93696104730989123407757334) (lf 14227767324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 9150593983432754987092) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 666607514862911496) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 1117010368419266646) (lf 8707773033276978577468) (lf 6107144219)) (node (lf 516155) (lf 981877083783823400) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 1004417075508805644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 8707529812508821061644) (lf 3227943) (lf 3227943))) (node (node (lf 1315073083908046852) (lf 7822239221555506102288) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100949364644900102929465414) (lf 9150593962542034059310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991998988336) (lf 1098983323445657636) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408225) (lf 6789149498030877360148) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 7748461254658811691028) (lf 155659)) (node (lf 6715398561535624495238) (lf 963849492611383312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465169) (lf 14362001472) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681444) (lf 990896932791222314) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885787659) (lf 100066497314844) (lf 7748569349845961801764) (lf 2885787659)) (node (lf 61026049810471) (lf 136347495432216) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839052823) (lf 963886874261880896) (lf 5839052823) (lf 5839052823)) (node (lf 114852565098911132447113276) (lf 1098987168514957382) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403094675) (lf 102265520652346) (lf 1098992666072973360) (lf 10403094675)) (node (lf 66524816023607) (lf 1117005965339246620) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944788) (lf 134153237332063) (lf 138553297944788) (lf 138553297944788)) (node (lf 3162371) (lf 7674611221371986198536) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 79169132363792) (lf 9003002015344788996178) (lf 270363)) (node (lf 1468229559387742214) (lf 9298122875837170237480) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040911015) (lf 860290892853379092) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 936825693676109836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 8707773011286746021908) (lf 7158066364012550996100)) (node (lf 10920724719606218145828) (lf 783718697226534936) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12470404365078758055954) (lf 14227996756) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1135041812513980628) (lf 122610311200816) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731940491) (lf 783718705078321192) (lf 7674674288259443916838) (lf 9731940491)) (node (lf 62126769446959) (lf 117655261069336) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120868889) (lf 1135043453861691456) (lf 8120868889) (lf 8120868889)) (node (lf 139104664395965) (lf 1004423677142073424) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10000416900) (lf 954876381639639118) (lf 8117504239017405317170) (lf 10000416900)) (node (lf 1531963) (lf 1135043453861691420) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 909801897895477256) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375377) (lf 7674674271766769500168) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 756683906530738192) (lf 1237135) (lf 1237135)) (node (lf 6107553867) (lf 136351119769646) (lf 6107553867) (lf 6107553867)) (node (lf 15906726091) (lf 1062972117538930708) (lf 15906726091) (lf 15906726091)) (node (lf 3227975) (lf 9002839847275296391180) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 981891930814890000) (lf 765702099828031524) (lf 11074117765)) (node (lf 10994736881380318601250) (lf 954858784151683096) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206032956583854226) (lf 138555109113976) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2039929) (lf 891817741928415288) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 107214061568046) (lf 9002812842170206535722) (lf 13892706443)) (node (lf 133603213598867) (lf 1134999473395925020) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 1008919573745631310) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 1099008059235991647) (lf 909407) (lf 909407))) (node (node (lf 1677910037) (lf 1008922877850550356) (lf 8117504242315940200504) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 138549740404776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 747674510333100044) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 8707800026287440527368) (lf 3408159) (lf 3408159))) (node (node (lf 6510092321) (lf 100065222246416) (lf 6510092321) (lf 6510092321)) (node (lf 893003) (lf 9150512897748741242926) (lf 893003) (lf 893003)) (node (lf 7584210991) (lf 909832139095752740) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 9002947933666353479692) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1122313) (lf 13086752792) (lf 7674674287159932289060) (lf 1122313)) (node (lf 15906349227) (lf 100059853537304) (lf 15906349227) (lf 15906349227)) (node (lf 7852499029) (lf 1116994970222854202) (lf 7852499029) (lf 7852499029)) (node (lf 16980598971) (lf 936852082962071612) (lf 16980598971) (lf 16980598971))) (node (node (lf 114908697059469) (lf 917539) (lf 990893079265738800) (lf 114908697059469)) (node (lf 135802102669491) (lf 917532) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 8265123247394833252438) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 8117233999950018412552) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627467) (lf 119857707090010) (lf 8707854098070271393852) (lf 12550627467)) (node (lf 1564855) (lf 1134999473396121640) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 1004423672578670604) (lf 7315693605) (lf 7315693605)) (node (lf 3506473) (lf 6936714439023520940044) (lf 3506473) (lf 3506473))) (node (node (lf 15369314469) (lf 963849490866372624) (lf 15369314469) (lf 15369314469)) (node (lf 114912858300615) (lf 12214337590) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 860288695038050342) (lf 7852679251) (lf 7852679251)) (node (lf 3514795) (lf 9002758786880050085908) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 7305757411287486660628) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1008885488885170192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7584096337) (lf 16643981376) (lf 7584096337) (lf 7584096337)) (node (lf 13724936103172250566740) (lf 105015306240048) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11476770955) (lf 113260637044764) (lf 8707854084876131860516) (lf 11476770955)) (node (lf 131403384971431) (lf 981897974504865816) (lf 131403384971431) (lf 131403384971431)) (node (lf 999917328870719638) (lf 1117009263874179136) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245757) (lf 1004418179181199434) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161207443) (lf 1008908582051905594) (lf 1098999263142838320) (lf 14161207443)) (node (lf 35737953443865) (lf 116555749425180) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 1004384089891045384) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 936823494652854280) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 1008885487810838544) (lf 778267) (lf 778267)) (node (lf 13893165191) (lf 1008898683024703528) (lf 13893165191) (lf 13893165191)) (node (lf 16711999657) (lf 909832138022010900) (lf 16711999657) (lf 16711999657)) (node (lf 3440961) (lf 7305712370893166362636) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 107212047581200) (lf 8707800032884510294036) (lf 2483101701)) (node (lf 92919941079177) (lf 92363272028184) (lf 92919941079177) (lf 92919941079177)) (node (lf 133605092925651) (lf 123159664394326) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 134148203995184) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 1008898686447255592) (lf 9002857875967457067046) (lf 1140973579)) (node (lf 62125695639569) (lf 1117015860944044056) (lf 62125695639569) (lf 62125695639569)) (node (lf 1549304248285167640) (lf 954876378217087054) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9445872513900345000124) (lf 1099000918584492112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 116558232961156) (lf 981897979403911246) (lf 8707854092572713254962) (lf 116558232961156)) (node (lf 94902964506261946789871642) (lf 7822203205952626606120) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9445746397716005126304) (lf 945830694914506760) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178773) (lf 9002839845076273135624) (lf 3178773) (lf 3178773))) (node (node (lf 1826959) (lf 8264898028930557345808) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 819750797209681966) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 1004393987374891044) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 7748479264659274694668) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 107212048302096) (lf 891802890870849572) (lf 2617319431)) (node (lf 11745452171) (lf 1116988373152940056) (lf 11745452171) (lf 11745452171)) (node (lf 7852433491) (lf 981884780365217846) (lf 7852433491) (lf 7852433491)) (node (lf 16712130745) (lf 936853738202202168) (lf 16712130745) (lf 16712130745))) (node (node (lf 7600842263877932630150) (lf 12215148598) (lf 9002857878166480322602) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 954858784151683100) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191345281055680184474) (lf 9298276019115222040654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 6936606350433440595976) (lf 2105583) (lf 2105583))) (node (node (lf 3825410069) (lf 1117009268907638868) (lf 9002956965054864048184) (lf 3825410069)) (node (lf 1548349) (lf 9150404808059149271080) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 860288693293219852) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 9003001974662858768392) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 893009) (lf 954858786031042606) (lf 893009) (lf 893009)) (node (lf 16040911055) (lf 936838888822538276) (lf 16040911055) (lf 16040911055)) (node (lf 3277145) (lf 6125057704176870785044) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740061028098481635332) (lf 117658683621400) (lf 9002839860469435924516) (lf 9740061028098481635332)) (node (lf 15906152589) (lf 981884780365135896) (lf 15906152589) (lf 15906152589)) (node (lf 121510330785941) (lf 954865383100809274) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250171) (lf 1098983325056270396) (lf 16846250171) (lf 16846250171))) (node (node (lf 720655664502898824) (lf 16913031292) (lf 936852081955274800) (lf 720655664502898824)) (node (lf 100617327796375) (lf 954865381221548060) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 9150593984532266614870) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 738665108900970504) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537051025429) (lf 123156241973344) (lf 7748569370736682729546) (lf 33537051025429)) (node (lf 96718788228421268288241712) (lf 927833889731887144) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941733) (lf 1098983321835044876) (lf 1941733) (lf 1941733)) (node (lf 3359023) (lf 7748371178268217606156) (lf 3359023) (lf 3359023))) (node (node (lf 56628003282983) (lf 7822347307946563190800) (lf 56628003282983) (lf 56628003282983)) (node (lf 131405532717255) (lf 123157516910646) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1004418176765280294) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 828743699055116308) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 8117414150532183326740) (lf 1204359)) (node (lf 22542605918217) (lf 229400) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206735) (lf 119860592590926) (lf 15101206735) (lf 15101206735)) (node (lf 139104933028069) (lf 111063492804656) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 119859854393372) (lf 846767993437683750) (lf 13624500363)) (node (lf 1071961176664260774) (lf 1135020364117164056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510272597) (lf 117655261069376) (lf 6510272597) (lf 6510272597)) (node (lf 141304224719085) (lf 1062960569982378058) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7748434236364146507923) (lf 1135014320964337722) (lf 7674692309255023198258) (lf 7748434236364146507923)) (node (lf 11511308769138242404376) (lf 1008923970718318620) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1827035) (lf 105012487651336) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 6789203534629336137736) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 9663905808) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 1134999473396514856) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876137) (lf 1004417076045676564) (lf 1876137) (lf 1876137)) (node (lf 3547567) (lf 9002812825677532119052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 13087408144) (lf 9002956945263654748180) (lf 106501)) (node (lf 11342766217) (lf 981877083783626776) (lf 11342766217) (lf 11342766217)) (node (lf 133604958691475) (lf 14630649946) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130775) (lf 860290894866645042) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723147) (lf 95668450885678) (lf 9002947947960004640806) (lf 5301723147)) (node (lf 11216124835161333628944) (lf 11274616860) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 51133398212635) (lf 8265105228598277226574) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056891) (lf 1062972121699680338) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 113262784806990) (lf 7674692312553558081592) (lf 5838675991)) (node (lf 103916399648923) (lf 102265856147496) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 1062954524547579912) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 8707709954294892953608) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 95667175669776) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 954858784151830574) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 860285396368900132) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 7674755338759085572108) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 92369915805720) (lf 990882084149395492) (lf 10134560903)) (node (lf 15771984011) (lf 13825064984) (lf 15771984011) (lf 15771984011)) (node (lf 5704933397) (lf 8043708257722201391158) (lf 5704933397) (lf 5704933397)) (node (lf 17249018041) (lf 990893079467360312) (lf 17249018041) (lf 17249018041))) (node (node (lf 44533509398541) (lf 13826023502) (lf 846774590507466800) (lf 44533509398541)) (node (lf 30239992635415) (lf 12214255644) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 9150548947436481200212) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 7748263089678137262088) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 1008923977362178134) (lf 7674737350748855124028) (lf 1269787)) (node (lf 68723839311901) (lf 8264979106917989695528) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 909832137485139980) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 6936642381429482881036) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 9664593936) (lf 1368227) (lf 1368227)) (node (lf 892941) (lf 963865985285799982) (lf 892941) (lf 892941)) (node (lf 62129722499121) (lf 1004423674189283364) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490139) (lf 7305649324896429572116) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9731907719) (lf 123158389325848) (lf 9002857874867945439268) (lf 9731907719)) (node (lf 129753781928076) (lf 102262098051096) (lf 129753781928076) (lf 129753781928076)) (node (lf 120960574963860) (lf 1116994970223247418) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727329366109) (lf 936857586962661446) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 936836693155233928) (lf 954870335600754742) (lf 1062958370958917680) (lf 936836693155233928)) (node (lf 7010591510958326464662) (lf 7516717084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 9298276023513268551766) (lf 8389369885) (lf 8389369885)) (node (lf 8658034753) (lf 8117306057544056471560) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 1135030264486920288) (lf 8707854105766852788298) (lf 51131384569877)) (node (lf 1630403) (lf 8043735271623384268840) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1004393986301149204) (lf 15906676901) (lf 15906676901)) (node (lf 3162419) (lf 6789149493632830849036) (lf 3162419) (lf 3162419))) (node (node (lf 88859811120682653817520134) (lf 9150512881256066826256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 12482773050) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 105014769352746) (lf 16577880243) (lf 16577880243)) (node (lf 3457393) (lf 990873288056373268) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 7305739396888977145876) (lf 155653)) (node (lf 127005875314855) (lf 9150539902853831098384) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 138550948364346) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 936842187357421610) (lf 2007157) (lf 2007157))) (node (node (lf 11342585993) (lf 138551552344088) (lf 8117477209723059650596) (lf 11342585993)) (node (lf 26941189349415) (lf 119852807749656) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 113257214492736) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 990900776048754758) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570207763) (lf 107214598438966) (lf 945870276460675120) (lf 5570207763)) (node (lf 1515577) (lf 981897974504865820) (lf 1515577) (lf 1515577)) (node (lf 123160135155924) (lf 1135030259722092640) (lf 123160135155924) (lf 123160135155924)) (node (lf 17249050849) (lf 8117315064743311228936) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280076) (lf 756683904919994384) (lf 8707854109065387671632) (lf 85837127663781805736280076)) (node (lf 1468229559387799623) (lf 8043744278822639026216) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1892551) (lf 860288693830090772) (lf 1892551) (lf 1892551)) (node (lf 3506487) (lf 828739301008605196) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3539325) (lf 7674755343157132083220) (lf 1597579)) (node (lf 26940786647049) (lf 123151744991256) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 117661971955796) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 122609640030256) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946263563) (lf 13087146012) (lf 6936777503711955402790) (lf 1946263563)) (node (lf 26941189333009) (lf 1135023662652096536) (lf 26941189333009) (lf 26941189333009)) (node (lf 8120885273) (lf 1135030259721961536) (lf 8120885273) (lf 8120885273)) (node (lf 141304224522429) (lf 945870277333106768) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182981044251920580612) (lf 13087146048) (lf 9002902918560800620594) (lf 10182981044251920580612)) (node (lf 136351858475176) (lf 1135030259721961500) (lf 136351858475176) (lf 136351858475176)) (node (lf 141302345474257) (lf 1004403881100640264) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178765) (lf 6936804508817045258248) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 1008885487810871312) (lf 1269903) (lf 1269903)) (node (lf 1712265) (lf 119858445107246) (lf 1712265) (lf 1712265)) (node (lf 7181262891) (lf 990873288258060308) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 7748461250260765179916) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 954852740864573456) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 828755251310133384) (lf 11677319192) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929206034056162730178) (lf 138553498501216) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781943) (lf 1062954527366152242) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 981891932828155950) (lf 1062942977795948586) (lf 11745239183)) (node (lf 102816619585683) (lf 1008898681950502940) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 981897975981359182) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 1062972122370768988) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 963886881576763476) (lf 8117477220718175928376) (lf 14429642887)) (node (lf 138001260109995) (lf 123156577386536) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976162) (lf 666609717040283660) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3490077) (lf 8707773004689676255240) (lf 3490077) (lf 3490077))) (node (node (lf 6509830169) (lf 8264925050528321617936) (lf 6509830169) (lf 6509830169)) (node (lf 7315529803) (lf 1135002771931004974) (lf 7315529803) (lf 7315529803)) (node (lf 138554371817700) (lf 891817740586237988) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162451) (lf 7748569336651822268428) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355901063) (lf 107214597963800) (lf 6936804524210208047140) (lf 13355901063)) (node (lf 11476967565) (lf 917528) (lf 11476967565) (lf 11476967565)) (node (lf 958549) (lf 981886979388473402) (lf 958549) (lf 958549)) (node (lf 16980599027) (lf 1098979471933562936) (lf 16980599027) (lf 16980599027))) (node (node (lf 82209907429036952849072136) (lf 15033172003) (lf 909828284765110320) (lf 82209907429036952849072136)) (node (lf 93696104730988573316399126) (lf 14362001436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241869853) (lf 9298167936022699835476) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 6789068426640514777096) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 8117504244514963456060) (lf 6107389979)) (node (lf 516151) (lf 1008898681950699560) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 945860934504169484) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 9002677717688710758412) (lf 3309863) (lf 3309863))) (node (node (lf 10773348921001831055364) (lf 819734304535265296) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100948774286038799349235726) (lf 9298167915131978907694) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161132323012656) (lf 1098968476817285156) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3440993) (lf 6936723450620822208532) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 9518673074317735018500) (lf 3375481) (lf 8117396136133673811988) (lf 9518673074317735018500)) (node (lf 8486322024707362447522) (lf 9150548910053085855760) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192783) (lf 14630469696) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250681428) (lf 1062954526829281322) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5033517067) (lf 107214597963804) (lf 8117504231320823922724) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 138546787123224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164807) (lf 981901273039798336) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 936859779543466058) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013707411) (lf 927843788759089210) (lf 1062964968028782640) (lf 12013707411)) (node (lf 31339772715033) (lf 963886874261880860) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553499295956) (lf 630578720997998600) (lf 138553499295956) (lf 138553499295956)) (node (lf 3187075) (lf 8707628889501600137224) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 927820693310210064) (lf 270351) (lf 270351)) (node (lf 12027736550504854511622) (lf 8265123222106065813544) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16577781927) (lf 891817739512496148) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 990868890009862156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3473791) (lf 9002920916466635718676) (lf 1089541)) (node (lf 10920724719606218145800) (lf 11274616856) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12470512451469814947858) (lf 136353669906516) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1135043461982748884) (lf 129755190755376) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9731940485) (lf 11275624488) (lf 8707691956389057855526) (lf 9731940485)) (node (lf 62125695688721) (lf 1117010363385823256) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120967193) (lf 7896161339924160348238) (lf 8120967193) (lf 8120967193)) (node (lf 139104127525053) (lf 1062963868517261392) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 116558232961156) (lf 954876383787122766) (lf 8707800049377184710706) (lf 116558232961156)) (node (lf 33539064487979) (lf 95668786282536) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564942032) (lf 1004413776705437704) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457297) (lf 7748461248061741924360) (lf 3457297) (lf 3457297))) (node (node (lf 1564823) (lf 7600815242275805528080) (lf 1564823) (lf 1564823)) (node (lf 6107521035) (lf 138550143057966) (lf 6107521035) (lf 6107521035)) (node (lf 15906726059) (lf 1098983322371915796) (lf 15906726059) (lf 15906726059)) (node (lf 3260743) (lf 7305757406889440149516) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 1008895936393117712) (lf 801730896981262372) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 963865983540641816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 9297996782744185028662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131065) (lf 1004411580903374904) (lf 8121131065) (lf 8121131065))) (node (node (lf 11745222791) (lf 1116988376039227438) (lf 6936804527508742930474) (lf 11745222791)) (node (lf 837769598262853778) (lf 11677319196) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855819) (lf 9150593980134220103758) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 630578717843881992) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759301641) (lf 116559172206676) (lf 8707800052675719594040) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 819747495453573160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 860280996711710732) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 9002947931467330224136) (lf 3440927) (lf 3440927))) (node (node (lf 15100813457) (lf 102264245534736) (lf 15100813457) (lf 15100813457)) (node (lf 614413) (lf 9298086850338686091310) (lf 614413) (lf 614413)) (node (lf 7449731119) (lf 909817291058266148) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 8707809035685718540300) (lf 3342675) (lf 3342675)))) (node (node (node (lf 22541666230281) (lf 113260637044760) (lf 7748461263454904713252) (lf 22541666230281)) (node (lf 15906201741) (lf 927841584031383576) (lf 15906201741) (lf 15906201741)) (node (lf 6241820693) (lf 7896134307331279798330) (lf 6241820693) (lf 6241820693)) (node (lf 16846315739) (lf 945860937725395004) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520417976457) (lf 1335408) (lf 1062950674377408560) (lf 88520417976457)) (node (lf 101717107859607) (lf 16643981340) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 981902374027870294) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 8707529810309797806088) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 119859854573658) (lf 9003002003250161090620) (lf 14698111115)) (node (lf 1564847) (lf 7822347321140702724136) (lf 1564847) (lf 1564847)) (node (lf 958565) (lf 1062954524816015372) (lf 958565) (lf 958565)) (node (lf 3162411) (lf 7305649320498383061004) (lf 3162411) (lf 3162411))) (node (node (lf 1026913085091496068) (lf 1008885487811166224) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967755) (lf 116560447045686) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 828753597277077542) (lf 7852679219) (lf 7852679219)) (node (lf 3539297) (lf 6789167512429386874900) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 7453331363877431509012) (lf 1335429)) (node (lf 1384489) (lf 9150593946049359642640) (lf 1384489) (lf 1384489)) (node (lf 6510223377) (lf 16912449600) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028083) (lf 122607492284464) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624254603) (lf 113262784528412) (lf 9003074047650059616292) (lf 13624254603)) (node (lf 131403384971407) (lf 1008919572671741976) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951382) (lf 1135023662652096576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180253) (lf 990902975072010314) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013756563) (lf 1008913531397734458) (lf 1099008059235991600) (lf 12013756563)) (node (lf 66524816023593) (lf 1117009263874179100) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 860277697908342792) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 990866690986606600) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 79172353589264) (lf 188431) (lf 188431)) (node (lf 15503909063) (lf 9150593959243499175976) (lf 15503909063) (lf 15503909063)) (node (lf 1892521) (lf 909808494965243924) (lf 1892521) (lf 1892521)) (node (lf 3473729) (lf 7674647252368028483596) (lf 3473729) (lf 3473729)))) (node (node (node (lf 73733) (lf 107212047613968) (lf 9002947938064399990804) (lf 73733)) (node (lf 11342766245) (lf 927833887449874456) (lf 11342766245) (lf 11342766245)) (node (lf 118211795902611) (lf 14362214486) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 134155384815664) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 92369916395560) (lf 8707755006783841157158) (lf 1140973575)) (node (lf 62126769446929) (lf 136347495825432) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549304248956256280) (lf 9150539936938691559502) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 9445872513899808129212) (lf 990907379560972370) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14228299908) (lf 1008919577168183374) (lf 9003001997752602951730) (lf 14228299908)) (node (lf 94905178124558541550665754) (lf 8264925063722461151272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564843680) (lf 1004418174752014344) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195157) (lf 7305757404690416893960) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140627507527822) (lf 756683909751963664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509461643) (lf 9297978763947629002798) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 860280998322323492) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 8707709956493916209164) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 1116999919636250640) (lf 909817289648767012) (lf 4764803079)) (node (lf 15772016811) (lf 12214255640) (lf 15772016811) (lf 15772016811)) (node (lf 5704933397) (lf 100063074844726) (lf 5704933397) (lf 5704933397)) (node (lf 17249018101) (lf 936849883938816056) (lf 17249018101) (lf 17249018101))) (node (node (lf 1187857) (lf 12483584058) (lf 8117504234619358806058) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1008901980485435420) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 8043744303011894837332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 7305541231908302716936) (lf 2105567) (lf 2105567))) (node (node (lf 31338296188937) (lf 1135023667417153620) (lf 8707854095871248138296) (lf 31338296188937)) (node (lf 35738222026781) (lf 9297978760649094119464) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 860290892316508172) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 9003074032256896827400) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 117657408552976) (lf 352291) (lf 352291)) (node (lf 663565) (lf 9150539919346505515054) (lf 663565) (lf 663565)) (node (lf 16040911023) (lf 945860936114782244) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 738671705970737172) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061028098951421958) (lf 117660831105048) (lf 7453331372673524531236) (lf 9740061028098951421958)) (node (lf 15906349197) (lf 1008906378532012056) (lf 15906349197) (lf 15906349197)) (node (lf 134704470319253) (lf 9150539925943575281722) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846119099) (lf 1098981670956818492) (lf 16846119099) (lf 16846119099))) (node (node (lf 7674566190327676371080) (lf 100066497396790) (lf 990895278289027120) (lf 7674566190327676371080)) (node (lf 135801968418983) (lf 113254932676636) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 9298167937122211463254) (lf 8389369941) (lf 8389369941)) (node (lf 8658067521) (lf 6789140484234552836104) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569883) (lf 123158389456992) (lf 8117504252211544850506) (lf 51131384569883)) (node (lf 96718788228421268288241696) (lf 9150512894450206359592) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 1098955282677751820) (lf 2007269) (lf 2007269)) (node (lf 3506479) (lf 8117306059743079727116) (lf 3506479) (lf 3506479))) (node (node (lf 30239724199943) (lf 7896134284241535614992) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813078204559) (lf 12214730806) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 990883183862710310) (lf 16443662547) (lf 16443662547)) (node (lf 3244397) (lf 846758097833033748) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 8707709960891962720276) (lf 1335431)) (node (lf 31339370061863) (lf 102258473926680) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027448465) (lf 123159127523406) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 111057050353712) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7453250302387237781643) (lf 123151745048604) (lf 936839987327270950) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 963886874261880856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120885333) (lf 1117010363385823296) (lf 8120885333) (lf 8120885333)) (node (lf 141304224719069) (lf 1062972121162809418) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 113260637044800) (lf 8707709977384637136946) (lf 1220629)) (node (lf 136901614297257) (lf 117655261069340) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827031) (lf 74773166424072) (lf 1827031) (lf 1827031)) (node (lf 3227913) (lf 6936777487219280986120) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 79169132396560) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 100067235512366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2039977) (lf 945860935041040404) (lf 2039977) (lf 2039977)) (node (lf 3178821) (lf 6936804511016068513804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 878301992559493136) (lf 8707854076080038838292) (lf 2483200005)) (node (lf 101716168319113) (lf 1008898681950502936) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605361377491) (lf 136354072559706) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 936853737799548978) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723143) (lf 107214061174830) (lf 9002956955159259398182) (lf 5301723143)) (node (lf 1466419) (lf 92363272028188) (lf 1466419) (lf 1466419)) (node (lf 104575551798932480008470554) (lf 963883577471844430) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 1098993770618060882) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 1117005970372755534) (lf 8117414170323392626744) (lf 5838921751)) (node (lf 138001394393267) (lf 11274813480) (lf 138001394393267) (lf 138001394393267)) (node (lf 827427) (lf 1062924286098661384) (lf 827427) (lf 827427)) (node (lf 3424537) (lf 9002857859474782650376) (lf 3424537) (lf 3424537))) (node (node (lf 4362346525) (lf 6715398548333900709904) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 963865983540789294) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 1004400584444756004) (lf 8389533805) (lf 8389533805)) (node (lf 3408207) (lf 7748542315054057996300) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208302727) (lf 107214061027352) (lf 1062939679261065252) (lf 11208302727)) (node (lf 102816082649227) (lf 14227767320) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 9150512902146787754038) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284664) (lf 1062954527768805432) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 44533509398537) (lf 14228414548) (lf 936846584397054000) (lf 44533509398537)) (node (lf 65424633258023) (lf 12482723868) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321755) (lf 9298122900026426048596) (lf 6510321755) (lf 6510321755)) (node (lf 2056415) (lf 8117197971152999383048) (lf 2056415) (lf 2056415))) (node (node (lf 1946378259) (lf 117658683834454) (lf 7748524327043827548220) (lf 1946378259)) (node (lf 16980091067) (lf 927833887450071080) (lf 16980091067) (lf 16980091067)) (node (lf 1925283) (lf 909804096918732812) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 7453151215494289850380) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 136349106503696) (lf 1400995) (lf 1400995)) (node (lf 7315628045) (lf 9150548926545760272430) (lf 7315628045) (lf 7315628045)) (node (lf 13577380161132323242064) (lf 1062954526426628132) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3539291) (lf 7674584206371291693076) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11342520455) (lf 10939662360) (lf 7453376408669798318116) (lf 11342520455)) (node (lf 129754989936780) (lf 1135009369000722456) (lf 129754989936780) (lf 129754989936780)) (node (lf 1098999269653364884) (lf 954876376337989696) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329366077) (lf 936857580520210502) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 936836693155217544) (lf 963870386754863158) (lf 936859778536783920) (lf 936836693155217544)) (node (lf 9076653869361651925158) (lf 136347495432220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890978005) (lf 1008926170815397978) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657969249) (lf 747672308155727880) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 136350381572208) (lf 9003074068540780544074) (lf 51131384569869)) (node (lf 1663171) (lf 8265096200508301541416) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 860280997248581652) (lf 16443547813) (lf 16443547813)) (node (lf 3227955) (lf 7674593209172499939340) (lf 3227955) (lf 3227955))) (node (node (lf 100617059377319) (lf 9298086833846011674640) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 116560715481146) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 93464864096298) (lf 16846315731) (lf 16846315731)) (node (lf 3482023) (lf 1062930883168043028) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 7453313349478921994260) (lf 90119)) (node (lf 100617059360903) (lf 8043744265628499492880) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223439) (lf 13825065024) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 945860936517435434) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 756683911430455428) (lf 92369915805724) (lf 8707773020082839044132) (lf 756683911430455428)) (node (lf 26941189349391) (lf 123151745286168) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839151175) (lf 1117005965339246656) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672658288700) (lf 1004423676470984774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 1116999922186387510) (lf 990906273405468720) (lf 5570453523)) (node (lf 35737953558569) (lf 1008919572671741980) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520916) (lf 1135043453861691504) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249018081) (lf 8707610875103090622472) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663780156267462668) (lf 783705503086870544) (lf 9003002014245277368400) (lf 85837127663780156267462668)) (node (lf 1468220762757849094) (lf 8265105207707556298792) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1892519) (lf 828743701672427540) (lf 1892519) (lf 1892519)) (node (lf 3326265) (lf 846753699786522636) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335443) (lf 3383707) (lf 7748542319452104507412) (lf 1335443)) (node (lf 31338833158153) (lf 7516422168) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 119860995244116) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 120959097602096) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1946296333) (lf 136352529055772) (lf 9002812839971183280166) (lf 1946296333)) (node (lf 62125695688745) (lf 981902372551442456) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967253) (lf 136347495825472) (lf 8120967253) (lf 8120967253)) (node (lf 139104664527069) (lf 1004418179583852624) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182981046450943836164) (lf 136350381572160) (lf 7748542335944778924082) (lf 10182981046450943836164)) (node (lf 136351858475176) (lf 136347495825436) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890896033) (lf 860290892048072712) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244301) (lf 7305739390291907379208) (lf 3244301) (lf 3244301))) (node (node (lf 1564827) (lf 6420223621556246741008) (lf 1564827) (lf 1564827)) (node (lf 13960265864) (lf 123156980039726) (lf 13960265864) (lf 13960265864)) (node (lf 16040960235) (lf 1062954525352886292) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 8117396131735627300876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 954870333050617872) (lf 7674593222366639472676) (lf 11074084997)) (node (lf 1400875) (lf 95661806960664) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 16643981424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 1098976173398679602) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 1008901984982138926) (lf 6936777505910978658346) (lf 13892722831)) (node (lf 133603213631667) (lf 92366493253660) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 9150566958536455831630) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 1098999263142862940) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 981901280086278228) (lf 8707773031077955321912) (lf 14429905047)) (node (lf 138001260109979) (lf 11275206696) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 860277698176778252) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 7748569334452799012872) (lf 3522845) (lf 3522845))) (node (node (lf 4362346513) (lf 783705507516235792) (lf 4362346513) (lf 4362346513)) (node (lf 5436432397) (lf 7822347324439237607470) (lf 5436432397) (lf 5436432397)) (node (lf 1957999) (lf 891802892548751396) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 8117504218126684389388) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13356032135) (lf 107214866432024) (lf 7305739405685070168100) (lf 13356032135)) (node (lf 15906201765) (lf 16643981336) (lf 15906201765) (lf 15906201765)) (node (lf 696341) (lf 1008908577555349562) (lf 696341) (lf 696341)) (node (lf 16980599019) (lf 1099000916973879352) (lf 16980599019) (lf 16980599019))) (node (node (lf 82209907429036952849055752) (lf 15033720928) (lf 936849882931986480) (lf 82209907429036952849055752)) (node (lf 101717107957927) (lf 14630469660) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 1117009263874408532) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 6936642379230459625480) (lf 1958111) (lf 1958111))) (node (node (lf 12550627475) (lf 1008926174237950042) (lf 8707800054874742849596) (lf 12550627475)) (node (lf 516143) (lf 92366493450280) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 945832893937762316) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 738667307924226060) (lf 3326247) (lf 3326247))) (node (node (lf 1315106069256880132) (lf 7822257235954015617040) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929465358) (lf 1116988373153480750) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132188794928) (lf 1099000915631702052) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3473761) (lf 7748380189865518874644) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 8707691946493453205524) (lf 1106053)) (node (lf 8486285992611741450374) (lf 9298122862643030704144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412305) (lf 15033172032) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 1098983323848310826) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9597722763) (lf 102265520603164) (lf 8707800041680603316260) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 954876376337989656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 1008922871206674496) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 1004417079669555274) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161191059) (lf 954870335869190202) (lf 1098993765584617520) (lf 14161191059)) (node (lf 66524279136297) (lf 981901273039798300) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 860268901815189512) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 828737101985349640) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 954842291477086224) (lf 778273) (lf 778273)) (node (lf 14430101703) (lf 981877085260431400) (lf 14430101703) (lf 14430101703)) (node (lf 15503777959) (lf 891794096455729172) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 1062926485121531916) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3506559) (lf 7748569341049868779540) (lf 872488965)) (node (lf 10920724719606218129416) (lf 819747494782369816) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12470512453668838203410) (lf 138552693194836) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 2023543) (lf 129749620613168) (lf 2023543) (lf 2023543))) (node (node (lf 79174300680324) (lf 92369916002344) (lf 7674692302657953431590) (lf 79174300680324)) (node (lf 35737416572945) (lf 1135024762163740696) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248956272724) (lf 8043735292514105196622) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9445872513900345131228) (lf 1062972121565462608) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14228299922) (lf 963883580894396494) (lf 9002947954557074407474) (lf 14228299922)) (node (lf 32439015923739) (lf 6715398561528040243240) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714698912) (lf 936823495659749384) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490065) (lf 8117396129536604045320) (lf 3490065) (lf 3490065))) (node (node (lf 1826967) (lf 7822176171160722800656) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694858) (lf 819750793988456494) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943819) (lf 1098959680724262932) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 7453331359479384997900) (lf 3293511) (lf 3293511)))) (node (node (node (lf 738671712145571973) (lf 1008913528579162128) (lf 828752495148138532) (lf 738671712145571973)) (node (lf 10994736881380117200906) (lf 1008901980485435416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1744981) (lf 927841584031465526) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 909828286174543928) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706439) (lf 1116999921649516590) (lf 7674674290458467172394) (lf 13892706439)) (node (lf 1089973376620322978) (lf 95661806960668) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410684874907) (lf 1117005965339525198) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 6567671468958578475016) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 116561319690324) (lf 9002947957855609290808) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 7822239234749645635624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 105012756086796) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 8707809033486695284744) (lf 3473695) (lf 3473695))) (node (node (lf 15033704592) (lf 9664200720) (lf 15033704592) (lf 15033704592)) (node (lf 7315480589) (lf 7896161322331974303790) (lf 7315480589) (lf 7315480589)) (node (lf 16040943823) (lf 1004413778584485924) (lf 16040943823) (lf 16040943823)) (node (lf 3178841) (lf 8707854071681992327180) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9739988966106397196292) (lf 113262784528408) (lf 8117396144929766834212) (lf 9739988966106397196292)) (node (lf 12684927117) (lf 954863182198259736) (lf 12684927117) (lf 12684927117)) (node (lf 7852433429) (lf 8265069188806141919290) (lf 7852433429) (lf 7852433429)) (node (lf 16846315707) (lf 990896933999181884) (lf 16846315707) (lf 16846315707))) (node (node (lf 114908697043081) (lf 16644333688) (lf 1098979471933243440) (lf 114908697043081)) (node (lf 135802102669479) (lf 16912449564) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 9298140915524447191126) (lf 8389402717) (lf 8389402717)) (node (lf 8658067577) (lf 9002677715489687502856) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 1117012567442522202) (lf 9003074060844199149628) (lf 14698373275)) (node (lf 35738222010417) (lf 8043708250025619996712) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 1062926485121916940) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 7453223273088327909388) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 79172353916944) (lf 1368103) (lf 1368103)) (node (lf 114912858300559) (lf 117659958689846) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 1004403883113906214) (lf 7718199347) (lf 7718199347)) (node (lf 3162467) (lf 8707628896098669903892) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 7674692292762348781588) (lf 1597573)) (node (lf 26940786663461) (lf 1116971880479064080) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965201) (lf 116562057658446) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320661) (lf 105015708942384) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624270987) (lf 116561319460892) (lf 765703199339659302) (lf 13624270987)) (node (lf 131403384938639) (lf 113257214492696) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553853078) (lf 981902372551442496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067180221) (lf 1004423676739420234) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161240211) (lf 102265521045562) (lf 7674674294856513683506) (lf 14161240211)) (node (lf 66524816023577) (lf 1135023662652096540) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 1004392885984198664) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 1062924286098276360) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 1116971880478343184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430036103) (lf 9298167911833444024360) (lf 14430036103) (lf 14430036103)) (node (lf 2040037) (lf 1004413777510744084) (lf 2040037) (lf 2040037)) (node (lf 3506497) (lf 7748434228663000907788) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 878297594512916496) (lf 8117513229723985657876) (lf 1409392645)) (node (lf 101716168335497) (lf 954855485616750616) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361361107) (lf 138552827412566) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 860288695843356722) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 11678277678) (lf 7674755353052736733222) (lf 3154255887)) (node (lf 11215908654132681310224) (lf 138546787516440) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794139) (lf 9298113889528636407886) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 990907373118521426) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237015) (lf 1008919579315667022) (lf 9003074055346641010738) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 783718701655769128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 990866691188293640) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 7674692286165279014920) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 9150341744470226436112) (lf 1318945) (lf 1318945)) (node (lf 129207314768011) (lf 9297996778346138517550) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 105014366699556) (lf 15772246187) (lf 15772246187)) (node (lf 3391821) (lf 7453376395475658784780) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 1135014318145765392) (lf 936838887815643172) (lf 4765048839)) (node (lf 12550758539) (lf 12482723864) (lf 12550758539) (lf 12550758539)) (node (lf 6241820755) (lf 1116992771199598646) (lf 6241820755) (lf 6241820755)) (node (lf 141303956283577) (lf 945860937456959544) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 26939175837705) (lf 1335360) (lf 9003074050948594499626) (lf 26939175837705)) (node (lf 1499191) (lf 95665028186140) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 8265105231896812109908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 7453115184498247565320) (lf 2105535) (lf 2105535))) (node (node (lf 3825410057) (lf 981902379597906006) (lf 9003002001051137835064) (lf 3825410057)) (node (lf 68723839311931) (lf 837761893963087912) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 891789698409218060) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 666609713886167052) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 119856431841296) (lf 417827) (lf 417827)) (node (lf 893021) (lf 9298113871936450363438) (lf 893021) (lf 893021)) (node (lf 16040714415) (lf 945846088077295652) (lf 16040714415) (lf 16040714415)) (node (lf 3391835) (lf 6789140490831622602772) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740061028098951421956) (lf 119859854393368) (lf 7674692301558441803812) (lf 9740061028098951421956)) (node (lf 103365502861452) (lf 1116992771199516696) (lf 103365502861452) (lf 103365502861452)) (node (lf 134705007206549) (lf 9298113878533520130106) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298289549712696230074) (lf 909835982755938374) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 936828446616682632) (lf 107214598045750) (lf 1062952873400696880) (lf 936828446616682632)) (node (lf 135801968418967) (lf 116553870213148) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820701) (lf 1117010363386036310) (lf 6241820701) (lf 6241820701)) (node (lf 8658034801) (lf 6936714436824497684488) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 1117015863829921888) (lf 8707800062571324244042) (lf 33537050976269)) (node (lf 96718788228421268288176160) (lf 9298086847040151207976) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876133) (lf 860277698713649172) (lf 1876133) (lf 1876133)) (node (lf 3178801) (lf 8707601870102859120652) (lf 3178801) (lf 3178801))) (node (node (lf 56628540203047) (lf 8043708236831480463376) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717199) (lf 136351656640566) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 1004423674323501094) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 909808493555744788) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 9002857866071852417044) (lf 1597575)) (node (lf 26940786663433) (lf 4295196696) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573265) (lf 13825343566) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641205973) (lf 114362027737136) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1155085) (lf 123156241842204) (lf 990883183661023270) (lf 1155085)) (node (lf 1071961176664227982) (lf 1008922871206674456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167513) (lf 1008926169741606976) (lf 5839167513) (lf 5839167513)) (node (lf 141304224719037) (lf 1098989372571549770) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 46731190542357) (lf 117658683621440) (lf 9002857882564526833714) (lf 46731190542357)) (node (lf 12416630952) (lf 1008926169741606940) (lf 12416630952) (lf 12416630952)) (node (lf 1827023) (lf 860285394489851912) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 7674647250169005228040) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 927820693310242832) (lf 1564833) (lf 1564833)) (node (lf 1712327) (lf 102266258800686) (lf 1712327) (lf 1712327)) (node (lf 136354878750888) (lf 945837291984273428) (lf 136354878750888) (lf 136354878750888)) (node (lf 3195205) (lf 7305739392490930634764) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 107212047908880) (lf 9003001981259928535060) (lf 172037)) (node (lf 12416524453) (lf 92366493253656) (lf 12416524453) (lf 12416524453)) (node (lf 120410953375891) (lf 138553095848026) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 1004417078058942514) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 927848737299611694) (lf 9003074048749571244070) (lf 5301985295)) (node (lf 63225878470707) (lf 954855485616750620) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961242) (lf 9150548944137946316878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 1098993765584724050) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 1135020366734786638) (lf 8707709980683172020280) (lf 12282159251)) (node (lf 138001394393259) (lf 113260972589096) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 1098983321566609416) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 8707754990291166740488) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 783705504295010320) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 1008901980485582894) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314408036) (lf 860288694903832612) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457359) (lf 8117477196528920117260) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 1335320) (lf 1098968476816900132) (lf 11208351879)) (node (lf 129204361715851) (lf 14362001432) (lf 129204361715851) (lf 129204361715851)) (node (lf 761941) (lf 8265096208204882935862) (lf 761941) (lf 761941)) (node (lf 8389615707) (lf 1062950674377728056) (lf 8389615707) (lf 8389615707))) (node (node (lf 82209907356971112272592904) (lf 14228676692) (lf 1062947375842476080) (lf 82209907356971112272592904)) (node (lf 93694038668630720082395158) (lf 524316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 8265123246295321624660) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 8707493781512778776584) (lf 2056383) (lf 2056383))) (node (node (lf 1946378251) (lf 117660831318102) (lf 7748542341442337062972) (lf 1946378251)) (node (lf 16912982202) (lf 954855485616947240) (lf 16912982202) (lf 16912982202)) (node (lf 1990851) (lf 1004413776973873164) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 7674512144379207122956) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 138548129792016) (lf 1466531) (lf 1466531)) (node (lf 12249124504285802479628) (lf 8265123225404600696878) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13577380161132323242032) (lf 1062939679261450276) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3318163) (lf 9002749779680795328532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454789) (lf 13087146008) (lf 7748524313849688014884) (lf 92918464454789)) (node (lf 1062952877562298508) (lf 113254932676632) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 134154714497172) (lf 963883575726948416) (lf 134154714497172) (lf 134154714497172)) (node (lf 68727329235005) (lf 1004417079401119814) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 990902974870536240) (lf 1204243)) (node (lf 9076653869361651925142) (lf 138546787123228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 9150593986731289870426) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969217) (lf 6789149491433807593480) (lf 8657969217) (lf 8657969217))) (node (node (lf 85835946946058649289785356) (lf 136352529055856) (lf 8117513262709334491216) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 954855487496159272) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 105013292957716) (lf 6912794663) (lf 6912794663)) (node (lf 3309875) (lf 8707610877302113878028) (lf 3309875) (lf 3309875))) (node (node (lf 96218610196615) (lf 7896161305839299887120) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 123157785346106) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 860285396771553322) (lf 16846315699) (lf 16846315699)) (node (lf 3506545) (lf 1098959680723877908) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 155655) (lf 3309941) (lf 7674674278363839266836) (lf 155655)) (node (lf 127005875364007) (lf 8265105194513416765456) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965263) (lf 14227767360) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187077582389332) (lf 945849386612178986) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1138699) (lf 1335324) (lf 9002920925262728740900) (lf 1138699)) (node (lf 25841409253391) (lf 7516717080) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151127) (lf 1135020364117164096) (lf 5839151127) (lf 5839151127)) (node (lf 114852675792889672121417788) (lf 1062958370959122502) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 1135014320695902262) (lf 1062963868517138480) (lf 10134659219)) (node (lf 35737953558553) (lf 113257214492700) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553499295962) (lf 129755190755423) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304157634784) (lf 9002758780282980319240) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 85837127663781805736230924) (lf 9663873040) (lf 9003074071839315427408) (lf 85837127663781805736230924)) (node (lf 1468229558850871302) (lf 9150548923247225389096) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040911047) (lf 1004403881905946644) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 909804095509233676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3408255) (lf 8117477200926966628372) (lf 1597587)) (node (lf 31339370061833) (lf 138546786828312) (lf 31339370061833) (lf 31339370061833)) (node (lf 12470512453668972429395) (lf 123159530176596) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1117027414004498644) (lf 120952655151152) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9887580933094851559428) (lf 138551552344092) (lf 6936804525309719674918) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 1008923970718318616) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510256153) (lf 138546787516480) (lf 6510256153) (lf 6510256153)) (node (lf 139104664527037) (lf 990906273606893648) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182981046451145187332) (lf 136352529055808) (lf 9002920932959310135346) (lf 10182981046451145187332)) (node (lf 16644513960) (lf 138546787516444) (lf 16644513960) (lf 16644513960)) (node (lf 141302345474209) (lf 891787499385962504) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260685) (lf 7453313342881852227592) (lf 3260685) (lf 3260685))) (node (node (lf 1826971) (lf 92368640737296) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 11677859886) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1062930883168428052) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 8707691942095406694412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 963877532305375248) (lf 8117315080136474017828) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 927837185984806936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929188018558074372242) (lf 16912449648) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150697582724241866934) (lf 860290895269298232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 8707664936990316838954) (lf 11745222795)) (node (lf 133602945163411) (lf 1116985074618007580) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 9298140911126400680014) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 1099008064269221996) (lf 974943) (lf 974943))) (node (node (lf 963870385950048390) (lf 1008922875703066708) (lf 7748569360841078079544) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 136350717116456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 738667311078342668) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 8117504215927661133832) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 9150368766067990708240) (lf 6509830161) (lf 6509830161)) (node (lf 761931) (lf 927837188266770478) (lf 761931) (lf 761931)) (node (lf 7584211023) (lf 1004411579561197604) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 8707800028486463782924) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7305658333200028598407) (lf 10939269144) (lf 7453313358275015016484) (lf 7305658333200028598407)) (node (lf 12684976269) (lf 16912449560) (lf 12684976269) (lf 12684976269)) (node (lf 7852433429) (lf 102262098100282) (lf 7852433429) (lf 7852433429)) (node (lf 16980599003) (lf 909830485197799484) (lf 16980599003) (lf 16980599003))) (node (node (lf 79724190736521) (lf 15033983072) (lf 945857082320945200) (lf 79724190736521)) (node (lf 101717107957911) (lf 15033171996) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 1135023662652325972) (lf 6510321749) (lf 6510321749)) (node (lf 1958079) (lf 7674512142180183867400) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 1008926176385433690) (lf 9002947960054632546364) (lf 14698111123)) (node (lf 1564859) (lf 1116985074618204200) (lf 1564859) (lf 1564859)) (node (lf 893029) (lf 990868890211549196) (lf 893029) (lf 893029)) (node (lf 3424553) (lf 6789140486433576091660) (lf 3424553) (lf 3424553))) (node (node (lf 11342749829) (lf 954842291477413904) (lf 11342749829) (lf 11342749829)) (node (lf 100949364644900102929432590) (lf 102266795671606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 105014500917286) (lf 1990771) (lf 1990771)) (node (lf 3490145) (lf 8707610881700160389140) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 9002839851673342902292) (lf 1138821)) (node (lf 8486322021408760414342) (lf 8265123208911926280208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434513) (lf 917568) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 1098971775352168490) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403029131) (lf 10939269148) (lf 9002947946860493013028) (lf 10403029131)) (node (lf 96218744414351) (lf 963883575726948376) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951430) (lf 116555749425216) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245789) (lf 945866978798223434) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013723795) (lf 963877535123947578) (lf 1062970465587003440) (lf 12013723795)) (node (lf 66524279136281) (lf 1008922871206674460) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 666607518017028104) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 846751500763267080) (lf 3260675) (lf 3260675))) (node (node (lf 221199) (lf 963849490866044944) (lf 221199) (lf 221199)) (node (lf 15503843527) (lf 9298140890235679752232) (lf 15503843527) (lf 15503843527)) (node (lf 2040039) (lf 1004411578487455764) (lf 2040039) (lf 2040039)) (node (lf 3408193) (lf 1098955282677366796) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 8117504222524730900500) (lf 1409359877)) (node (lf 101716168335525) (lf 837761893560287256) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410953392339) (lf 119861129461846) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 134153237332016) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 963862690173468712) (lf 8707709970787567370278) (lf 1171471)) (node (lf 62126769446953) (lf 123152819290136) (lf 62126769446953) (lf 62126769446953)) (node (lf 1549291054145634328) (lf 8265096221399022469198) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445872513900345131196) (lf 1098992666073096272) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 116558232961156) (lf 963883583041880142) (lf 8707809056576439468082) (lf 116558232961156)) (node (lf 67623924949035) (lf 783718698434543656) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 945860934235734024) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522833) (lf 8707691939896383438856) (lf 3522833) (lf 3522833))) (node (node (lf 1564815) (lf 8043537100045640073232) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 8264961095818015064110) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1099000914557960212) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 7674692288364302270476) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 89619862257680) (lf 846766893926055972) (lf 1105927)) (node (lf 12550791339) (lf 95665028186136) (lf 12550791339) (lf 12550791339)) (node (lf 696403) (lf 954863182198341686) (lf 696403) (lf 696403)) (node (lf 16712130805) (lf 1004413779926663224) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892968591) (lf 1135014320159031342) (lf 8117414162626811232298) (lf 13892968591)) (node (lf 1089971177395601554) (lf 927837185984806940) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675210) (lf 1135020364117442638) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 6789032397843495747592) (lf 2105591) (lf 2105591))) (node (node (lf 1677893641) (lf 1117009266760155220) (lf 8117513249515194957880) (lf 1677893641)) (node (lf 9224227823600260169882) (lf 819747498674798632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 860285394758287372) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 8707854069482969071624) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 113259361976336) (lf 303139) (lf 303139)) (node (lf 761937) (lf 8265096203806836424750) (lf 761937) (lf 761937)) (node (lf 16040943791) (lf 936853736860024868) (lf 16040943791) (lf 16040943791)) (node (lf 3211609) (lf 9003074034455920082956) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740061023700435124228) (lf 116561319460888) (lf 8707691955289546227748) (lf 9740061023700435124228)) (node (lf 15906349221) (lf 963870381587218456) (lf 15906349221) (lf 15906349221)) (node (lf 134705007206611) (lf 8265096210403906191418) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250203) (lf 1062954528037240892) (lf 16846250203) (lf 16846250203))) (node (node (lf 114909770817677) (lf 16644595832) (lf 909830483788398640) (lf 114909770817677)) (node (lf 135802102669463) (lf 1135007169977434140) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 1008923971792142422) (lf 6510321693) (lf 6510321693)) (node (lf 8658067569) (lf 6125057697579801018376) (lf 8658067569) (lf 8658067569))) (node (node (lf 981886983751221386) (lf 1135026965952036954) (lf 8707773038774536716358) (lf 981886983751221386)) (node (lf 96716463925156082222497824) (lf 8265069178910537269288) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 827429) (lf 1062972117002059788) (lf 827429) (lf 827429)) (node (lf 3309867) (lf 7674584201973245181964) (lf 3309867) (lf 3309867))) (node (node (lf 30239724216359) (lf 1116971880478670864) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967751) (lf 119858981978166) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 909818390569893926) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 9002776801278559600660) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 7748479269057321205780) (lf 1138823)) (node (lf 31338833174565) (lf 92361661317144) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192721) (lf 117661569302606) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576213) (lf 105015977410608) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624369291) (lf 117660831105052) (lf 828753594659766310) (lf 13624369291)) (node (lf 855780147877691534) (lf 1117005965339246616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 1008923970718318656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 1062960575552520266) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14161436819) (lf 1116999922454822970) (lf 9002839868166017318962) (lf 14161436819)) (node (lf 66524279021593) (lf 981902372551442460) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 747672311309844488) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1098953083654111240) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 1134986279256260624) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 1116985074618597416) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711983273) (lf 936830092729516052) (lf 16711983273) (lf 16711983273)) (node (lf 3522881) (lf 8707664920497642422284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 8707809040083765051412) (lf 2483134469)) (node (lf 12416524455) (lf 963862685005709336) (lf 12416524455) (lf 12416524455)) (node (lf 120410819158163) (lf 123159932829786) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 1004403883919212594) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 13087653934) (lf 8707800042780114944038) (lf 5301739535)) (node (lf 11216124826914795094032) (lf 783718697226534940) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 67626206978123) (lf 8043744299713359953998) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872510601273245884) (lf 1062964968028889170) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3691192343) (lf 113260637323342) (lf 7453331383668640809016) (lf 3691192343)) (node (lf 103916399648939) (lf 100066832859176) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 1004423672310235144) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 8117414143935113560072) (lf 3293461) (lf 3293461))) (node (node (lf 2214830105) (lf 9297915697060171284496) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 927837185984954414) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 90166329212964) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490125) (lf 8707754992490189996044) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 13086457880) (lf 945846087204601892) (lf 9597689991)) (node (lf 15772115115) (lf 524312) (lf 15772115115) (lf 15772115115)) (node (lf 7852433491) (lf 1135007169977516086) (lf 7852433491) (lf 7852433491)) (node (lf 16712114361) (lf 1004418177973239864) (lf 16712114361) (lf 16712114361))) (node (node (lf 44531361882121) (lf 1597504) (lf 828760191729549360) (lf 44531361882121)) (node (lf 31339772796967) (lf 1135002771930857500) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 963886876006727764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 7674476113383164837896) (lf 2056439) (lf 2056439))) (node (node (lf 84626873552489231146975240) (lf 1008923975214694486) (lf 7453376421863937851452) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 7822257249148155150376) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 909804095509356556) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 6789068428839538032652) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 123154966773776) (lf 1351843) (lf 1351843)) (node (lf 761869) (lf 8265105211006091182126) (lf 761869) (lf 761869)) (node (lf 1076488969238724782) (lf 1004418176631062564) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3473755) (lf 6936714443421567451156) (lf 3473755) (lf 3473755)))) (node (node (node (lf 92918464454791) (lf 123156241842200) (lf 8707709969688055742500) (lf 92918464454791)) (node (lf 129754989936804) (lf 102258876825624) (lf 129754989936804) (lf 129754989936804)) (node (lf 134155184283858) (lf 963872582355566650) (lf 134155184283858) (lf 134155184283858)) (node (lf 2072701) (lf 1004413780866187334) (lf 2072701) (lf 2072701))) (node (node (lf 936836693155233932) (lf 927841589735833654) (lf 1098981670956531760) (lf 936836693155233932)) (node (lf 135801968320663) (lf 123151745286172) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556701) (lf 1135024762163953750) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 7674584199774221926408) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 1117015865977405536) (lf 8707809069770579001418) (lf 51129237020685)) (node (lf 96718788228421268019740704) (lf 7896161319033439420456) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443613413) (lf 1004392886789505044) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 9002749775282748817420) (lf 3244337) (lf 3244337))) (node (node (lf 88859811084653856798556166) (lf 8265069165716397735952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532684431) (lf 138550679928886) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 1098969576328912934) (lf 16577880275) (lf 16577880275)) (node (lf 3375473) (lf 936830091722620948) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 8707754996888236507156) (lf 1204363)) (node (lf 31338833174537) (lf 116553869918232) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101206673) (lf 136353267253326) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461525) (lf 114355585286192) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944059559947) (lf 123158389325852) (lf 1062940778772693030) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 116555749425176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120967255) (lf 123152819290176) (lf 8120967255) (lf 8120967255)) (node (lf 141304224653533) (lf 1098989367538212938) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980732527781374738436) (lf 123156241842240) (lf 7453376416366379712562) (lf 83418980732527781374738436)) (node (lf 136351858475176) (lf 1135026961187029020) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 860288693024784392) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 8707664918298619166728) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 954842291477118992) (lf 1826977) (lf 1826977)) (node (lf 14027382921) (lf 11677466670) (lf 14027382921) (lf 14027382921)) (node (lf 1925227) (lf 1004418175557320724) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 7453313345080875483148) (lf 3260741) (lf 3260741)))) (node (node (node (lf 303109) (lf 927831143100301328) (lf 9003074038853966594068) (lf 303109)) (node (lf 11342749833) (lf 1116985074618007576) (lf 11342749833) (lf 11342749833)) (node (lf 133605092909203) (lf 15033303136) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 945860937054306354) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 954870335063883822) (lf 846770192460939306) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 963862685005709340) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 9298122896727891165262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 1099000918718709842) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 1135020368882270286) (lf 8707755016679445807160) (lf 14429642899)) (node (lf 138001394393243) (lf 116559507521576) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 1098953083654496264) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 7674755336560062316552) (lf 3391773) (lf 3391773))) (node (node (lf 2214797329) (lf 7822203192758487072784) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 95665028333614) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 1004403882979688484) (lf 16980484331) (lf 16980484331)) (node (lf 3490127) (lf 8707773006888699510796) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 1597464) (lf 7674647265562168016932) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 14630469656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852499029) (lf 927843783054721082) (lf 7852499029) (lf 7852499029)) (node (lf 8389615675) (lf 1062972119954849848) (lf 8389615675) (lf 8389615675))) (node (node (lf 82209907429028706310520840) (lf 14362894422) (lf 1098976173398310960) (lf 82209907429028706310520840)) (node (lf 93696104730989123407855638) (lf 13825064988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869909) (lf 1008922872280514644) (lf 6241869909) (lf 6241869909)) (node (lf 2023663) (lf 6051198663690790535176) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 1117010366271782998) (lf 8117477222917199183932) (lf 3959660571)) (node (lf 532543) (lf 963862685005905960) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 936825694683004940) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 8117234002149041668108) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 819734301314039824) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 1008901981559586862) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 1062972118612672548) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375457) (lf 747678905225494548) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9731907717) (lf 136350381572120) (lf 7674755351953225105444) (lf 9731907717)) (node (lf 129754989887628) (lf 116553870213144) (lf 129754989887628) (lf 129754989887628)) (node (lf 1098999269653364884) (lf 981897974504865856) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68726792364093) (lf 945864779774967878) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1543675923) (lf 1008913531129298998) (lf 1062960569982206000) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 954876376337989660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 9298167939321234718810) (lf 139103053766869) (lf 139103053766869)) (node (lf 8657838145) (lf 6936723444023752441864) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127537679366701088780) (lf 1135043458626453624) (lf 8707809073069113884752) (lf 85837127537679366701088780)) (node (lf 178127595274244) (lf 9150539916047970631720) (lf 178127595274244) (lf 178127595274244)) (node (lf 1958119) (lf 122605479002132) (lf 1958119) (lf 1958119)) (node (lf 3359031) (lf 6789167508031340363788) (lf 3359031) (lf 3359031))) (node (node (lf 127005338443943) (lf 8265096187314162008080) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 12483166266) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 860288695306485802) (lf 16309182643) (lf 16309182643)) (node (lf 3539313) (lf 9002812830075578630164) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p36588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14741ff42fb86d20bea17fc36905fd0c061b4830088870df4221434f86ce0d3a1a4c36706910d1e1b38346841f0764107420b83b2082a108c1d904210b2e0ee82ca859f0774167444b86fa112a222c37d088908260ec8208892f146c24b44958a361252249c51b09250be61b482f885fb0da417e462b818e18aa169c1dd05a50b360ee82cc85a30774168425f83b6097a1cdc37907350eee1bd83ba877b0dec1de444986fa1122247c51b091d124628d84908a5f145c29744d78a32135a269c51909a5134628c84d089ab146426a452d8a2e14b2295c5170a5514c628b8530a5030de4940526186fa498294ec57b03d546f628d91bca3af07748eb51c186d247028d9c1d92365203e2b986228e77203c39d529b8b0a083a94cc10d02614a5e14b80cb018602123a4c74903294a562c2820ca52700f41bf52918ae616742a886228ecf203c3b34781901e1e02947c24f068d4a360ba8edca5171834944c37f250f1e8440350bb820249b27f2cfe521754a1639b8806a50705ac099528180ca16341cd527f8196031c014527d8a0214ba93dcff921e605d47c548bb82d222ea223c37d088d3f9622b846d1fc949e60dd835302be060293bc1bd0fd606043a2c7990e892d2e3348348954f12a4252849b154d2036407880c94d329a45a58a31061228b25a5c315061e2d2a534c317061a0c4c53452758b0a1672939c05b008602127e0c3c907b23f02938d03d08b24622937c6cf0dae1ab2936c03d02462d4691a837e888f17fc2234a7596a229d2935c37d08f9245e48b88a4a4d3146c3208393092942ee7f48459217544367fe84592219111e08b8446922f249c1a9891698ab0dec2da856086970d9c1a54b5198aa0c441838b5098ab2d9c1858c5494eb29d451f83051511499e0868448803b005400e8084a4cb0064042526380b6083a930c5190a36110a92fc58b0b121ba292ec24f06910afe0ea82bea4b70aac5e04c73962631cc1a98c90a4b30df40868446a4af19a41a5525586fa111a38fc7dd0e3d1ec60ec858504151dc63d88770a4a702d4146434d86ce0d32928c3670cd20d3214ec36b0539493e14c924d8ba6173c2b0524b890a12c2924c1d301120932923d24724920f247e65249878e491e7df83d51f7949169228f0d01ae3e0a922c0d901b63b3a921cff1029e3c325fad243248a2fa418a8bf4a48b0c1c1878c10a4872994529830914ad49060258128a47f0d9c2f885f5069d48f61b385f10bea0d2291dc1d3011609323d0c7dd0f4148e62bd8622a46f46e409147378fba1cda91ac7a30e731e2c39c523387aa0f5c76e51998b1a4662918c5710b0a48021fec517083a03141fe522f882e1bec2e4922d8fca48ae3fd87f90bc548a62e48365055602d41455227818603da912c6f306e5488e28786fb082e1482910c76b0ea5487e07d8730a43b480438086e8a437072c8ff52198ca219643745217853e025406783baa353022c12547798bd6119c080860f23520b0207dc8170ef103d607d819b01e907ae0eb804b03d526f615282af1379461e2b3856b230d48562b086130b85484e08b844a85bf0d8c16f52118e321e728efc35f23bd483e1bc805f019e0e6a906c029233a0b1c17e520b81260ee2904c8250ee13f7e7e982191fbd481e287852102fe48163f0873f903e1cfa901c7b10f71480633286630ac147fe06180f8a3fb415484d82191e2147ee2d685d6841b076410651f981260eea8ccc1d9233147de88383c921f547d68fa83cb07923f1a8fad17507b23ee28f9c5b107760edc010866b0ac13cfe7a483c91e7d47c62b986570b3947be0c780e0a3db058425f51a78a3a033c8d351eb81260ef28f4c66b086a134a8f3c3d507ae3f1a8f2cfc507b2460a8f1c50f0392477c29091e18f2a1f9e3f487e6a3bf07241bb51dd8a320d9c33986e8a3b707ac0258480a3b3186c35851d78bfe045c16751d588da040409251d38afa01541c451d18432473e0f191cd80de1d563aa871990321c628e5c0ed0159472608591c7808e04a28e2c70b0f3507960e781e48fe720243f951c38cf6183a388c711100a183a8e0c645028a0bf28dfc56d03c946f63228145092546ee09291b98eb21cd63fa8734a36f193c32986e8a36b066c0cc829d0dbe0bfa099c66709a504b60998011025914ce28b8532a35f0dec8d751b38b0a08dc1758061041d46c68d58128a35f16d404c83baa35b19c41a451ab8212041c0d951a98ef2205c40051a78baa0ff214dc36b05351ade28e85d508011ad635a86cd0d6d46560ee91948ecb14741fe47158e2a1d923d6c7dd0f591ec641287f68f4b205c3d8470b8e161e923e3c1d703d51dae40b876a8f0b1c543c247a78e221f1a386c70d0f4d46967c2826f1f190a5e1b582968ebf205c3af51a38ef61db6404876ca3431f94395c7fb0e55467e09f8143005146760a0813d0051466e05a82a701c54666032820e86eb0d7c1ba519782160b3a03bc07700fa00a2315c6d50da2094414d46258c5615243124aab894e129424c8aaa9e8f0f547a35195821617d4167519387ae0f2c8a1492387960f648a241e3839e078a464c1d90aa20b1410848bb8daa1b3412a834c907b2324491883d055622ea464d19311920a9c428519385520acc41a519180ba01840d949c785520acc4e3518f808e04c28c6c44f08ba40d28c5c1c906e5) (ReplayFast.packedGroup 6 0x4bdc993c6d906994c9632f8334a6471bcc990c375263f1a1c98ec8050f1d4bc633492f0a6374c4462052f58dfa4bd2978c3e5074e0ea461d84fd25e14c660c792fea62f1d743d1531589fa14ba967c661075212fa950c2530b6d0cc6967833118824a84988c703256901f603e80ab01e94c16061830317ea4c140fd807d03ce090a982c30317ea07ec14b829d04a21b7c8f9d19d05fd0cc66228411259e3114950835b18022bac2778c110dfa057c0dd91f306a2148496187df0fd60aa43c3879717521e64061830317ea07ec14b829d048a1b7c19882bb05f54b3e6228aeb25420d6c600815f182206ec1a889db05664b443ca8743259e1c0c98293112627100c295531195d64c3c295530589b24c12987c2b30dfa06ec05292ff016e106460f52cf988a2bac60889db0566310420b92cea61b19cc26b52a1a5423112985c27301e94c2605580a900514c160528182a5432bac62492a1260a3102983c41705664b0a982c4f10de206f48f98351082216ec29087e10fca1fac40287f90f2e1a1c360865f0bc2300460892fb104a0acc5d489db049e030c14b81fb17e94b062e392c0a6070a9c05a92fea603011c05652ff86ea4b2407052ed8cda4bb297ec0c101f14bb60b282c9069d4a869768c4915d60d4462286ef0b764a843688c1106ba4bec5d4824f25f20a6c4ed80cf0566307c2e392f4a5f7172415492f4a5f3030c97bc24f05354a866228c490b764bb457592a118224acc4ed80a505663e241399106a54331242dd86ef15d613e497683511822107c4ed82b325a24bd43c786c125414bd696892f38ffe178296fc5bb0dde13e40b0865d07521a1c96f84bea5e305b426a52ef8e7e1d22411c6870e8b1d1441152eda3e64ba462252eb810603d2974c403082a101c4ed8c1f0106072c06280f8a3cb47940c152e782c612fa972c38f0ac14b8e02d820ca54b4a9429051efa3de060a96ccc1125b22d1a970c5c707c94b760b084e5256f197425f51f3988a2d1c95b91f30dd631145a3870325b94b7e3c58820a5bb30441578c490b760d4457584f925a21e3c3c988050ff21a1c36085dca5b71a9c24052d994ca0c9c18890e4a5af05b433984d4a5ab04740c046bb871a0ffc2f2c6df0929177e2f286bb0bbd4b4e0de8520a5a306ec96651f3988a2d1c8f992b79882104495b8aeb259f0d440de84ef25863042965c1c314c947ce6228b4725962bac1a892b513b606e4052841523e61cac3c98c11259b1bf41ba51f3a3e60392965cb4705624ad44ed52c98e5a1e52963c0c305354b1637f8374808b01143e352c38dfe0dd48f0d1e10a414b0605b83e4a57f0f4c7c552bd8306481429052bb8cce13523ffc7970ffd4ae60e5852ea56f0abc60852b5883e4ace0e58532a563171c2f152af8a421f9c3fe52ad8f721ca2955c5d505354436231910ca55349f42f147418e561d02953c7a70f3d4a9634388050fc14a8e91191a101c54a864028686a53f012c9064059a1d60f647c1405780ae01640d9529b8ae21672947c1950fdd4a2e07085e124fb1cbc3ff525d802e0212929c56b2515493e2b89274a4630e3424a52258cba207290bc56b20b94856022920d8aea1f1a903c1170bfe0b428f9c06b14c947b600680190261479604e80f4a3c70da490651db8aee48528ecc1d9253547561b5924e8ef307543bc51d1837a481a8dfc37b242d46d601891d0a353075c8ed519b86be478a8c5d1e723c929d61b3928e94d3145c93e49bd86ca494a417c36b24b920b65348a7490570ac44de482983b248c2412c35f2449207e2d191a8903b14448f64819833a46d240bc03b237d20262b681e48ff70dec8f947e9807a47523eec70123b107860e781e086ef0d7c1bb428b86ca0a2a124c1d3049109360e9824c8497074c12547d9838a466a290c50f0a410b861b182e083f307440fc41f783a207da146c36505190b8e1b182e285bb0d8c16e424783a6091a160c1d505811e661af918a86e70d7c1b9437186be0dc21b7c35f06dd12ee28884ba897f144425f43e58a2a0f923a5c7990e951e5e3cc87968e5f1e6439741958fd206523a1c7e90e851ede3f487b68f7f1fa43df478b8fd21f62396c7e90e59002e3c5800a8ebb1e2c3ae47218f161c823e4c7dd0f911fe63fd87f88f7b1fec3de4805903e20723eac81f0fa91ed640f87b48e27209438947d3904a1f4a3dcc8250f711e1e41287868eff20943bf47f58fea20123e8c7f50fa11ece40487b28eef20243bb472590121c923e7c8190f9d150e40b85428e13205c38447c3902e1f0a365c82b0d95209e41786ca8fe3209c36547ef905a1b2a3f6c8290d95150e3f685428ea31fc42a1474f8fde150a0cac74f03291d363a681948e971d440ca47478e960652389c7470329002e389800a8e1f1c3c00547098e12002a198c36106610cce1b08332866b0d8419a44bd8a2212f21f1c51507c50f8628a83e087cf14541f3518d88ca4632941c51925052d2e1b38b4a82671464099526383b2498a62ac1db18a9495e1b39256a4cf0df49335223838e488a8efc6ff23bd48ee2d1923aa4170dec90552138bfe484a8f5c37b23d547e61bd91f8a3d314648f451ad86ce46b214cc36b05310a7e1b5829e8803147420044cf8a32133a1dfc37b077d0ee61bd83b8876f0dec1db519783ba465a1fdc51d07f50fe628e83f887ff)) (q (ReplayFast.packedGroup 6 0x2fa459b8de717354f4e1b4831d27a54f562f99266a7a737a49e8d3d1060a0c2c52b53d194560c1c59d53cf86d20c726f3c2a11bcd4f362bd87c6a6fb17249be53cb8efe1e3297fc6fd038a0acc97f53c983b6076414c45fd887e125a2fcc5fd0bf14f1e32f8686988b00a493f8c44a78b00ec0f053c3814a06e40c153c18c2e187c92653bf85360a7412981ff0ac14ef6299819b0ec94eee384873102454d1e05e9346a77301c43aac75503c54ede0b6867309a54ed6380861b0cb54ece382865aa76302fc060802882bb4b241bb40a3814605740c1433382be197c19953af86b649429d6c4f910454eae2b7837e90470d5c41153a9a33e12529d3c631061e19323c4c1bd0f114e9618781370c620b829d1c4a3095233529d0c145092d45e692383cb07b245e29cfc115022206ca58fc4ed09de136c58f539d885e123a9cdc4ed09de289a9ccc4ed09de139c58a474d91921d329cbc1fb053d4e562ea80cf07fd4e4e9438606a58b072496253918cc24b9a9c7c5f50c4d48a60e292290dfa48243c683768f13057c33084dd066a1e240c1538d83721bbc0529338a3df06e4396874323dd46868d080e0a6c71bec0e39362a717032c102829c8e571cac0705389885e124a9bbd37702ce0b2a9c3c05103f14d0e2ea9342a70b0a5c9c1c1a906014dde8eb937705994e063fc85daa6ff1974343537d855617829bdc78903014de62dd92a4a6ef17f42695375827a0be29b9c7bd0fc94dc608582caa6c3051424a52a58de24a929add27f05394d161be837b09a14d0e067829ca6831d2c3e0531b8d9a1b44978c4d503461d92974c12d20654b6636786d118754b2e3a281828f131d0c3c452c38b9207b44de482382be197c4118182a557083417f4c498e8a1a12622c251053531060d184d4982307ec14c82970dbe304261dc1fb053a30460d482fe975310bc8de4b47849e0cc606792aa84633114198823118220abc5a38ba925d23102615c0790051307e36e86b2975310441184aeb8ce2095c1a64a6586ce4d1202bc04300ae00a24edc05701090cc6118840306622bac60889db14ca2ea462081cb0a621c0c6248359258529965328c449803068c07c4a6594ca276c1188411263529966228aeb182206ec624930f0f221cec379835909b2276c11884030822101c2dd8c41183e4c8428b81cb018a197c32e8c0118760d9c0b684fb036630ac09a80f9037601a40418b4714ca0c4408e8156a58713e487952a99e7242bc10c9076975308c42088c4493b7276c6228415046123b60e492c28463311495488ed18224b2c15782a9168e2ea41188c41244f020c90d423191da4aa460882a917520abc5a386fd04622bac9b984ef0a4248149b04231a55223b46088aeb26e64b2c07a8c450dfa0aa45d4922703963104277852118220cc415782a926e22d1c5d4835301864d0c11848ed91da4aa496592f126b631040e587030a6213f49a080c501f2020c96c534198764b2c9a0535ba5964b649548c110dfe2bac9b984ef0a421f943fc87e10e7e4bc49b08ba926b63112995c1cb260b1c0c29952f1a5524b2c07a92d901064aa28b2c5470aae189a476caeb18924dd45758c4911da3112477c25525e123b660886f326ee4dcc95492cb066223bc47685bb055e0aa48b28b471752030c9b8932b1882072c90d922704d64c1414b823522714dc660893730fd61e5c9b88372a6ef4b2c19890f126eb0d646085373837630429b8cc1111de23b415782a9168e4c145d4532f8a424684997536f8faa1f829b6c37526d7060c9b4c7430f294d9e05b80e0a62f4c5c1bf53638b8e02dc9455341983e482c1d490faa55330444ed92a905663112998c19b0a654aa65758c1113b64d04965833121e20d641a98c4918024d8c04e93311752093c92881a3053617142ea8c45183e1bf405b92a8a663276c5759363013a4cc462253658db24bda9b1d2cb15d602947c4535d840a4bc6161802884630a5c1188274a5974bc420f8aeb2596311460882a917520abc5a38c4103921bec978833111de23b427785210fc21fac39f879726c24c149ae8799032e0d4c1ac8c011892093c928536181860cc447788ed013a4ccc60092f9049e1b6414b834d03fa0594984535d8186020c0785325848a057c99252cb98824b2c6228c4126ba2baa9afc5c9245b1bec9168520a6bb304437d84ef0a424b0c3f283530ff2300437d92f126ba2ea497c85c50bc54d7637d935b8b92178a992c35726491d3617882ce8e571cac3a653598faa1eea9abc6cf05fd4d5636786d70d654d4e38186690d654d467c583c71f0d4d3e1d490e2a69b08cc94e534b8c7a1ba29a4c3a9268f172c1f253458cda0d2c2fcc5f90dd10a2e2e5828a8bbf488c3f287f90bbd4d0e1278c00a6830714608533f87ae0f2c87e533d8b66097a99dc67106994aa695480e0a67316ec99a53378cce13f43595335816a1724945532d8bde189a978c9db15d64cb49788c44a667057c1a98182a61f0d643798374a5e34c3c052933117520cc460882b303720d4c1ac8c011892093c92881a325ee17142ea8c1f016e4bc495680e0a61f4c3c608533198220acc37e81b90b924aa4997c0b5054e0382996caeb188213bc4ed80a50372311421092230fca1cac60882b3260e03841a980af016a30045d485d525ed4cae27886f10a4148be155922ea653) (q (ReplayFast.packedGroup 6 0x15bc01f93fe9aeb35d42328d809aeb35d42328d7b283e511c6c883c91b4935d6195836706d22f9c68e836b173a0b5c1418e1506ce0da45f38d1d06d62e740f793ed167120563cb88149a8b1be41bb4c038a86300c6de836927da0c7269ec3e9012613041dc4c039a8a36e46018dc11a3a0b5c1b48be906da36d2601cdb91a3a0b5c1b4836b04ce2e6c6018db29a1b0d9c1b48be717d20d4c56c4807820200f4091921f057d150e6868d3d0a86201c6a24d718e121cc26b1c21b2899201e9fc8dd306ce0da41b582cb26e20b3407e801f1aea179c2ab825f1b66201c1398ddb0b42358c68e81d10e9e15f41e88dc3073a373a6b1c4590f9210b425a83c923d63722403c3670aae0dac12f8db31a3a37044038c03850636d2403c36706d62e745cf83531595150e68e836706d20daca0b82cb059a4f4c00f855704be150c6b88e0d04da39c471782830c1208f4730460986d6358a2a1c36706d20b2c166855706d6007c12f85e701fa3784a0b944f1a7a34746018d7d0a8609b46a58d4d050618222a1d44f282e37841b48367059a155c1b582cb003e097c6018d7d0bce03f42dc8d3d27f21b7436a86af0a8638144038e008a8734742d085430cf618241418e168c1311b401e836906d62e6c9428b9e8a8734740e8836906d62eac6098bf703ea0c242a188010c1135f62dc8d1d0dba1b541b58d411af609b43578d8927e635f2601d3d3289e300c11e8d8298070d9c1b482cb059a155c1b5801f04be03f49e98de1282e34f49fc85b91a3a1b7436a836b262e09b43578c031c4239ac70293f3850619ec5d55317847a3542601c5b90dba1b543578807047a391a403c46d007a0d9c33d91c31806304c40383532835378698b8d6b27e6396c68e836706d20dac1668557289209b47058e6f1bc238aa98bc271262e35449f9c23d27a54c5e13782651a9634741b58d531a9a37861418d6386da2e7a69ec56b1a1a0d9c1b4856727e637846b882711d8d34362b78d0d262e34f4a278d0d262e35049fc8d63007e514c68e82151a994c5e1b383690596366e008801f0159343601f944f27f234746868217262e366ca0b8dab08ae17a40f187590fea506298bcd0d08ca347401f8217262d50663068649286d343601f944f27f2515c6868d631a82514c69ed4171ae1343601f8d0d283234f423693169a7b505c06993f91a3a3aec69e845928b15066686803f27f20d9c1b480ed28323954a2993f31cc150669fc941703561b540ce86e30482124c23e85332831514ea2981e2a83311945bb8b7b094228d2686d3f903561b8c6cd8d83282e36ac22b945b1a1a0904249847d16ee0e84a0c545ba7f2366ca0b8dab08ae034c68e945980a250faa2bcd1d042a084c1b49455863a3852a29c5e908b6040c3a9875b0eb21f0c39b87f50856048c251860ca387116c2f491c2a8a3128c215544f86ce0da49b8544d85060db415a544b83c6085410b8e14a8930d9c1b59420a51716ec945544786ce0dac2d59420a8870544091543985560acc522540d8be649529eec1030245379e1b3836b285134766f38d1d06d20dac2c282111b17006400681289a3b50e4724836906d61ec411c8585042200640278213281a4f742b7803f1a3a34346c581e30eb61c7c0aa942a9a3b00fc2b781e30eb61cdc38f846502a2048c0808103288601c468e544386ce0da49fc82d30bea3aea9eec36906d61ec411c8213046650346e18d131aea00cc0a6942b0e3a1cd49ee8101020636e49fc8dd2a87339241b4836b0b0a084402787b1042608e4119940d287215aca218dc31a2635d4019814d08da50aca22d21106fd510ea21815502a23432a21c56b007e078c3ad87a10e3e01c4686846d06fd510613986b0a87315ac1b4836b0b0a084400c8017009e00343d88213047208cca1c9441015a034ca1f943b1a2550fe019943ea88315aca1e8db51a26351401980d5287f0dfc908806ea87b15aca1dc03f262d50e6226812ea85309fc13a85ab04bd39261b4836b0b0a084400b804f001a1ec41098237047208cca068dbd1a3e15bc01f81e30eb61c7c0378e4901a602b2724ce491c2a35440299428a86f0da45fa47478f021d1aa1ac54f0b8550ce2bb86210aae170aa18c2ab26fa1dc44de542f85660aac5dc542d8b5247e29e8c5770d4a188259bd3d1166d42ee23690baa857014c038542981aa01baa13c5570c454c5e98b81e2a84b014c0a68070a8470b34165855100320842a10c09104bd507e1b3836b283b16d404c825ea8371cdc09254199b3612146c5541786ce0da49f954158f4e1eaaa09c56d03c5504625184ab140d284e50589950942284aa07c14f00e150361b4836b281716340328210a813005c10854078b5247aaa02c0170159500e0aa8070a8030fa48d753ffa62e07929fec4c123d54fee2f98620a7f30d9c1b481170bfe0b4a3f9c5a90b8516f63f985bca50b0c241838123250a18329fbc14d14ad4fd660782a7174d4fce2fa82cca7e30d4c60153ef88ea04b26f4c01f025d379e6f48de706d24fb62cd8320a7d717cc9f4c5730c4d2b6e56e8adb06aa2bb29f3c03b024646e40f153e58c9608c29f1c5ed020a10aa6f4cde91bce0da49f0c59b17e94f7e2399298a7bb119409153db8daa1b8c32d53d983ca18349ebc7f50eb14f4e1b38369059a0b2c2a480110f8d379e9e9836906d6) (ReplayFast.packedGroup 6 0x6240c3520fa502483c14b55279a022acca92c4a119e9548e60e89d9081a30faa90c16500ed547e1188987061e2722a8ec23117e60c3c531551b96e210145c8551980c2083a5a7ca3d16ca0c1c5a74eef844e086c7775517a40e0c02a8ad50b19c93dd67ba83cb2109544e1e883d31ee95446a858ab319ca129c6804c83993e1014641550f951232842538c90a9d705b41a75091a9d642141e39090aa1b019410654fb818e53ea9e5c6f903824f2aa85d50b155e129454f550b895612a466f550986720b42a83c3a91f7d541696f89d4aa07261c4eb9501895608c2a7fc9ef131212ac4f547ad94d204b23b1c7630f5a474aa7ec053287d4f2e9d293cb06e553e637e94f8a437107c90d54fb81220a5aa7cc5db0ffe0dcaa7bc1a901e153d62ea8420a9e7106c07c54f1a73e112aa77c1fb05fd53b61f591aea9d70f241ea9082a703030c14b47e5a7021f92a74cc0f0462539e18a8a62a9cb0a442eb4fad87923eb2a71c3d907923db26b8c3cb1f6504966b88124a9c3106c2eb54df832e068c078517ba2f60f2c7e754dd87d647e2a6dc03d08da17ac92942bf82020afaa65c5490a8a0b946ed801905a535062f68d40988b4f2462253bfa49a4efa9aec1dd26b94cd61559334a3c715748f151bb8c7a532a01bc037237550c62e494308e9b01843a65363881e4d8a9c6c41527194bee37e92faa607071498151bf86d646faa6cc46329a152ee2bf94ba95572a9c55554a5838e5292a4fc4dd293d535e01d81e2a4530acc9145349817a4d22967c163259d4c1e0e39306a9730504a5c45fd8c7a17f2199c35706654c3e0dd930e94d31c0c534481f83a6207a3ccc6ff0f314f5623993d4a9ab065c0d180f6a9a711941bf54d18ad60dfaa67c4c107795336025812aa997157c2ae919f00520e5424a54c9a35604c2a63c0c907f54d863229360a98b15fc2c086e8a98718c416f54c1849e5062a5fc52126e60f9aa5ec01f002203bc05654bb8b4a15c42b0405f80be06caa5cc20105fd52de11f9214a96b347410c82151a3152ce2fc82d0a963147406281b290e707641bc858d240121c643888730ac126060dd81c5038226024afc95f094225d2a57c3d50792457a678c50f0a2633c2a56cadd180e52ae08e8a5695630d4c5734aab95562ac4555849d19e152a62e68560a94f1b643b254a5855602d420b91a12445466e37f919aa94702dc20785c707cd528636886d90d59527e0b0949d837a060a999c1bb26650afe2f582bea937145c28d8519162e136c58c54998f8610aaa4bc48527c552562f9844aa9270ac407154918bea188a910ccb119be1034500481780020dfa0e7c1cf102e488440f548f849e4eba5b7c40716dd50963d6875aa37300bca124db18a3614746d84e81a3723a028e5c0410122472aa21c10308a6510a306c45b0c194f5e9eb81e28e67309c2508c228e331c643994e818076048a725c61b0a0d37c628d851d1be24a047404ded8a36147472592811bd952363af8716a9171c843d7548980a24ee2a43c5170a365136a42944d14c1521624f84ab14b951262399448a9070b94166548184da1abaa3fc45119b1498623792609b870a0c6e151b580a246d2a3ec10b025107fe0ff829ca89f010c932812e9b8f11c4a244db19b624a046e353418d5218a225cd34107c912de25c84b7251d3a1628d8519289d37d66fa92811d0951ee2fa947982160b42a3bc23b008951d6007801f025151ce28c851d24154e8e25593a2870f01542be8386a8e312ac65e546f9966128c655470f8f4e1c3aa36c5170a32140a388c7110f3d51ae2ab844aa8d3324c67382a917a9519e3548504a8cb17d4168546388222a52a2cc2b328b11a0e98e8682a8c3146c28c9212a8bf0c04190545d85fa2fd2145c0bd0515516e91a811e8f3b12bc3e7879ca8b31bf42e381c5081e515e9158376a8a71bf41b8522ba4561e4aa28d31d0d091d563aa807483ef0a0c0fb544f821a112aa26c4a31861512628d85192891512e0859240a4c317cc9305449821a1112909c37d242550de2bc8044a837146428e936d8b520eda98cc4f9082a02940dc86ef06b20acc98c936ca83319cc0b6834ca8230d641ab8a76a6a314d41bf53218de61974990533fa67e4d429ffd41114254fe639b87c928a2048a9f9c05503ed4f4e2c28dda8e4f1cd43935317a62e04929d0c5d5019e0b9414e5317885a1f0c39852858cce133a8ddc1752376079290fc5a9077538160e788169bcf153c1064de18b6a0ef26edc2e5041d2d5e5ab835316b9374e17282ce9b9f19149d04dc984aa05a41a34d41820a0b046a081e49b8707dc15b87770ec136e62b7803f03c536ce10a81e29b4313049334d91807e4eaa6c4c56f007e512c68e41f3980607cc6c1c44d1af536062b685eb03c60afc6a0c0fb0ea507ce0f98d41180535ae1e48d6a9a8335ec22e8d7b08ca36846a084631b5535d60dd936c9a97195c18f4d4186ce07d6354835c83e7300c0f9803f0ade07d43ad87a106fe11946c447518d4a0af62bb862883eb34740f182151c2d07ce60185431aea353c6a0803f0ade07943a9875d020234346c081f3065607d46a541f39a3a07441b3836b173a07cc38480871bcd07d668e81d106ce0dac15e8353173e07d40f987510e12167c043825e9b0311945704d759806150c6ba4d7d80120b026bacd751af7)))) (q (q (ReplayFast.packedGroup 6 0x1d063a080dca7eb366c8e3525b871a4d82680c4a31381314e08b844897cb13f43564bad8462273418a898693c72eb462949dfa6d2478a1c5c055071526ee4ef89bb13c52eb61558bac97b327741ac899897630a9c5d849bb855226ea1ccc39900cd2eee5dd93f49427284c9fa8a1317770aac1598b9e94273404508c9d9139a0aa44dc49ebaa4e28441558bdb13d656a4a1c4a11a7fe284c4f5849f131d270e4e389c3095626124e0ca1124b627024e1cbbb1385284650882ab054e32625ddcbe50566583a508cbbb05662f624e1c9c31421496e4f482a914112f9664f82a717bd271eb0589c7194a0a9c5f249c7938e496ab05d60b142950e65598a51055626524c2d60d287226241548984ac1f0aac5de560d950e264c1538a4e93d7293455782ab1321270e4e182a913d5582e4e389eeaacf1b7cab394a8ac130e74b03d36106412f6eb028be109422f6ab02c4ab09462f5ab01c10d08ed57fe903947b08f157f60098021015957e61c88066a80b0034a0255f19b360b42aa5c5152a95552636c86df2a9157a6434830910c5249e4938307120957762bb85c2ab6f1b9c372810f2a5534060418d00aa4305a4a9055af8396031420e80f692f71bf41b9423585fa08d418048cb92f6249415488caa3c71be41b94c6595ee31941ab8ca29a0334042d2857f0bae56dc68083a506f20e4407a8271015255e403e86df2bba090c0ec95af23c652eaaeec5990dbe08dc19095f12bd156de68085a5083655c62bf85d6aa1704dc16e4d01aae203d460095790da24ad436c86df2a4a558c934849509260e341ca95812b8e175c2ad85af2612045c21e8433069e140ca858d012bba08f413682fd0d662fd4aff95b72bf2577e2558a56abbb140c36c86d104ee0d74a8ac6270d593406a858d012bba129caef550baa2a542c68084a72bb9563e1548bceaae31b4495a86df083655c42bf95250bae156cac794f72b9b0e7424a558f8dce1b9436f80ab015203a4077919f275206cc2498395022a4c22a93d5272b9a563c55755cd8956128c67755b3a89a08c2a92d5cd2a4a56ccac795d8aa4b573468095252bb95736ae695b32bb2127c54082a9149556ce25584a32b65573668095dd09425732af8c5d10b9a0314af880672bfa57525f1c2a917c556deadb8c0cabe757cc26b56018bea0b3aaffd5c9227157f61bd95712bf703141fd55bdab7a303aafcc2a92b7d57de2038b04abeb15bc8da55f389aa10dc285559b8182019a21cc6d90dbe10e4acd55f18b0e0de42e683912ba957be02995ed8062473a8e6c031239a0782633d5bd18cd57ae0e481bd03862872af4c23728bd579e2d7825e95a72b4c57b55e588fa140aa7bc19929ed578e060814100cd5776aee8ab2ab8f1514ae355e18036005c0068201233a019aaefcc9105522f4a633cca715f20d5c63355dd95120aa45285023a0460f2481855db8db21b4430b86aeabb32abc54282a91499575ea5c91e2a753558c9d455d583ba15841639308aaf30664abc4ab195622ff2ae9ca85036e2bdaacfc5f52b3d57460ed81d704f1573e13880f4ab9b2f6c1548c9aab6756cc5eb55cb84f60d2c12f55c98bb244f2641cc830822101c6404ad395a62c82ae3c5470bad5716623835915d12b4e1548ad2ab8718bc5f655c18db21b7c2ae8601087200a2adfcacb06b22eaaadecae906a62ffaab8c5532ae156be37386d90dca1b44ad755bb869e0d72adcc5ad077534066808ca105522f82adbcc3f2b6b0aa45d255b399de0aa464b55b1811e02340d955afa4be0842ad6c49f153556ae24f8870ab53127c5254c01832e3002ad3c5ad23f1569623c84810be6188aad1c37d08ed56860868128ab3f557c23e559d83460d3aac9c4ab2b2555de0cc9576ab37185c30054f3818a020ca795599a40e0bf2acbc30f173556562058bb6ab2712a46465591823a2cfaac7c49f1551474627791d091eb0c0c121486990d20c3c47a558d90760c3c418538583b607640ee9384ab17077418055898d4e18a2ac3c7bf0f29561678082232089560e0ec81d7048556062a885570bad1fc628a92cf0cc21fc2abfc199092555f627f91e8aaf70bf417d8141041955e60d480f8aaef06a407b55758862124aab9c1a1026555c62ac85d6aadf0e34247556d83b2077417d556ba40e46f23f8c7d50fe155a62bf859ca6f70ccc1ab815f26f5559e1c69552a9531744a544d719ae2458281bc44f206d489e20f9226aacb07ec18d8756a6d74dac1b9556386fa0de42475561828a0c048de955f83ba0df42ff8560aabb06642f2481983f62062aadc42308fd55660ed81d92701555e2f98626aaab1aa431255538862123aaa8c5612a9f10c48de554d8c0a1a12783c21504463c1aaa5c3a9097154d624a9535091d4d6696793592691552626b81a1092d551e08e8aca8e8b1d140c054bf880a52faaa2d20708f9550e08e8184aa83007c00c80d0aa7f0514180553d95d204746145277a4ee14825c3c4a1170d54ee3b193f2aa73065c26955378a021202a9ac13f089154ce0d08300aa6304dca6151e18dfe47843cc552f8942335aa96c34103651d560188754aa57044c0d9492392463e9c1e48f9eaa530f2476791f91e4d0e2e2be838aaa1305b40b284488eaf051417f45bd8b7a1d5a9f9c57d27e520960899508831306ec1ac8824830f1f543c74185830a) (ReplayFast.packedGroup 6 0x31407591ab238d5b4e1e98d7307a209c476456d19c6215bc06d91b49b6715bc6d956cf805a01bab66c031015a034c8e756cb89e20d6498356c98df61482b4ac0bd2d2947860e491e0ad8f184c30c94a8ad8b0da431d86e89bc302646f05191a3220842b61c64109295b062fc82cca7b315b49ec56bfa0760f1c81440cb8196083ab5ec60504615aee27c84e1162d5ae62fd85f70dd15ade31e86e90bf6125ab5ad21f235e5ace063829aad6317c42f786e8ad5f195caaa56ad8af618a231bc6370c6a15825d8c5bf176117862e3840f0bc105760e2815caa2f1914a8b56ab8a0214aab54c38d24625a9e0d483fead4b071403582ad02bb057407156a3856658d25ddc58f177556a61d88400977716549004b978e021ab25b2c419071a4e52220c639092901d622084d680e701d40008072966b1c144d2c4190a550a9e4d28b3513660a9c5b24b2fa85e56a21b8c5c706e128462a38557172d26a65dd8a10934b26a415982a9134926a659782ab13515456382852e972f1994a8a4b67a79200a493f805b053926d65b389b505662e5a14fc1d9053d5a860e292cca92b1204a4a84788ee307141ba428d8b9217843b8828cad2b172c9a3969505195a7e0ae80e0ace359c4888846d1ff15a7620792fead3716c41db5699aad64702a8bc14526c246f4a869516ad2f43a41ea90eaad2b1efc3b952f38e0a14ca1b8c6fd25e60dc2093c56f08b2040c9f34121824e000c09056939852301c4e8945918292dce2b8854f0b4e48642ce4ac596de101c4d5968d16e5176e1d485c70dde16ec270865d0bb61ff43c587bf097e2aee0c783e4956f2adc56282a91575317e0bb817b1fe529ce188830514e52bce5798c5f06ae321a5aacabb16d20d5c5aa4c6595623192b48c2912cf1329e37d86f1194d5656152959496672ef4599568f88da35eaa69c02f29a5470e2b291c28e9b043c3a6538d85564e32a72c5af29c958ee381963a933706fc4cd55758c7a55d2ab2c63b2ac954c61879530aaa718f4aa954d980665362b46c70525691d5e3228756aa1b1634a8654dd8b5a53722fec13f0bf912de28884b68973145425c53f982064fe299cc41526715a2e8fa8fbf87a23efab44d68907a20f647d05689a2960f4c7d34531839614c2550c3d7079e3e824afcaa119c121feb44895f10fd5a26ad588770946255aad5c4ab2b555a1e23184651ff95a16076827e845708ac3b38790ad0716b41db4fbf87a60f047df568188b235eab3fcb93170a128c51d567d9af64152b3dc46308ca113c81c4a9f953e337ab3cc05b2ca959de36c86df092e59d60d084d29f730f1c7dc567389c613bc66e551b812e13340b750739ede0f047b64f69a0e63da2944c56b007a11b4944861096df546c2088b6eace311ac2348ffcacdf0a841578bd0978f0a845e35667883e03d2af4c0c301e12f7eb339634953f2f7c54f952f89322aa25efc4a72a5d2ef65de82a1055e2f7a650d5e919414abe37d92af0bc12d6e597934716b52cce5998b62acdb28f451882a914512e1e5c38a3f093e28da5c3c4ab170d5996b329634acd712745c247e58df61f9429054e58b125392b34c5752ad10fbe2c383ef0bad599e3ff85dca59b4b34b32c7ff2b59598e1958d40a0e70f2c8395661a506487ab2fc1db03ae09dab2ecb3116ba0aa45be51cd8446473245cc87b12b612844b848af854a0abc45c485990b222bc25088b0acb7403c22b90089df7089477d56598206116493656578ada444a79fcf3f07820f447a156558b120832b29d08d079241fab28c3c920a5593e0199252a42f15bc90b564d88da11648a8564b8bd6183ab24c00724d9591e023964588e24a62b21c5e90c1d327e1528a44977b327c1528bbc96672e441548b32ac830f04829559386a6564ab1ed6412c8658f477b5643843e08948225641a15241a410c8f28ac7f17348f595faac7b085c780563b8a0214c2535c30914d5253e1f891fa9283253c4a3849f128142ce0298051216558e601e846d24a5314e2ff8c52ac670d4c48955eb8b5e175aae9d6332ba548ae37e922b25a1564e0af8d74989b0c3c626550f880e4d2253fd50f2b2629faae9d5eb2ba558de9cf8444924f07240e0887690d321a4493503588ae40d2b1ac6fd06ed57a664b84a3150929fe53f8a8490d357a418a88689b0304046c055ad8dfa178253fc4a514fd177637e85dc99b3053c8004aa199b2128455053a38dfa177435fc7ff25990cd635f8334954f4e8c55395ad153903ce0cc81a901e558ceaf581c10376288ab18c11708f958be127835b04ed56de04e8274897b19740b084e509791d1636c81652b6e0d3a343c7450d0d58b61be962b802a009cb14c12908f1589e0868600ac4b4e2428355f382ce57ca493c9271101588e21a850aac430f2c8a0561f8b5a0fac1db52bd89fe1ab2923c1c7257945e692383d722f1587692b8027059d4af605284ef2579586e7d080d51e5158660ed81d704e9015602a81f8a5ab13dc96a53258f0e4c929e3c5bb278d585e0cc852eac2b140435849e38ae252024ddc9e31375584e2518c08ac2344f41e49136ac1f010405655c7ab02571c313560d8a021acab05d2692462175aa17d42f2c16323a4cdc1c1036e266ab05c2a717a156a64f38a01055226faa40c5a50b8550e636c86d104e252025d8c5c10ac1278e4f182b31761)) (q (ReplayFast.packedGroup 6 0x277cb6a8d090a2a144c20189a114121b443828703197a33e467a84150b76282c0e583fd0a5a13043f984fb28fe3ada504c05713be100c29584fb2566144cb7b96f0886f10dc50649a19a12118c201805713be145428989a1195613ec29681cb197610544f949a197ae015c4ef96d508062a6c27d96ab2b4614ac296931b032e066c0e583af0fe647a41ff8513134210544ad92e49343144c5068a09134216ec27c8ec09537277c02b8bd708065b5468486c30322063435e851319122a6c3818cd719b610542dd89fd018a072c1fe83ff0a5a13043f984d916160e841ac8d3b0d0e53641e98dd49537144c6448191031a1af429592b309b213f44fe8b0b19b6029454d8359062a4daa5ebc05713be342428984030da214ac95984fd09f65bc432486052dd210de20a8cf68763113409640579a12118c64a85130a1e015c1c68c3080af015c64a89df0a26143c2018aa519aa10dc1d894c6886f277c20196d5192a0e942878513154a25644ab847d086e19ac23b8b1909fe33cc021939517ae4c7c1ff86df19de180420a810b1856281a98fc5130a1e0314ab38a06886f010ca5483f907fe0ebc06280cd0ac2164c0424057992a277cb6a850d0a26143c201837d263e0e94a53895719aa10dc21a94a907f20ffc1d884cd0982066c0d7805709014c7e1be8c9513be5b54289850f08060e341c7895719aa5bb421a94a90ac20ebc8d3876517ae068c06284d5263e13fc6798b192acf4e3467754a7887610bc4a38c18a6d3144c2878c30a63f144c287884b140e0e3421d8c189c4f059c0144ceb891e18e46758a9299db0abc5ef4ceb8952332a64ac50f0a2a306a62cc42f2aa64e7424886d70c8206848cf8561076a135a60cd4a907f20ffc1d781a92d861582502c1a10352529c26b43f383460fcc26b49df8a2a1444289850f0806277c5028ce919825b7c552c491091e06a436f83fe940b2a9462c85278a2614446768c1919d6100c64a8415140a072cb5d85270a5930662018c18995b4bcc31c957e98b32a9420189df0d861454288818d0d7a316424981990a5a4bcc26c8cad18fe2c0c5488cc5198e330c18a83590b76334e98f8372995b31644ef956e98b3277c20186cf0a660664248852b09b24acc31c8aa5071a14542888191031a1af463f8b0313ea2a446628cc7062a0d649e18b17a6d20dca552c40313be3424b558703256614cc0cc8aa52d4e124c31c838d0a2a14446564aa58a22144c502841519d5277e28885130806559c4ef8c5919da5aac3818cd3088a2c5c9598011003e04345028aa5015a04740528d4298b3100cab385130a22277c64a8d090d9206346758b1706b2316426c86790a5a4e8c0e582b31409316628989df0a22559c2018c1919d63254293852d039628141598e268a4f144c2888b1706b233ac28a8cb70d86063429384150b76281499182af29e62e0a60cc5130a22325429592b309b2281458b835918321cfc3c7930f056633aa60cc1912785277e20196d52ace316468485150a22277c1c68c18ad571c0cb5549df8a2a1444b5389df25e614cc53486cf0da20e9424a859d0352020c1ff8c7f160627d46619319198d277e28a8511032206340cc819b0396125422086cf0dbe14acb5583ff09b2331c63f8cc515222c0c4fa8359062a277c9e156a78a2a1444b5381990336125422086df07fe32b66568cc509522a42b53d2f30a661b3c3688703092a5a9cb724c598aa25be429986cf18b2110c1c9953498b35be429986d125e6153c28a851114d2170cb7d9269072606a40a283ff18b2164c63f8cc71522330c18383250b763972b7dc5510a9e14542888513196e112c1c7801f077a0fe2b7cc5150a22144c0cc819b24d232dc1c785d107fd5b9628a85112dca32b2ab3c50f0a22259428a8cc10a2633a41be96d508065b7cb7b8cdd2ace0ffc0628a0f082a33eab7bc4631a115bd61fc83fb0dbe06a424b56f38346135a620c3f907f61b64620530d82da4c32b78c9fd082a335ab72c5150a225b92b77d6471d1d5526aa483f8addb19ac3378560add703141ff56d98ad65b62b74ca0d0c0a282a702c6df07e2125a6eac7a30eba1e6c3e1846d2dae3adc6b282711c0a37526f4c00f1bd15b9e2c0863d0ac15b966628605198d5b8e02487c6adc31454289850f197a32e42d1c7050a550eb62d4856081171454288808b0b460eb2b6fc5150a22144c2878ce9071a3302004c009014d5b76381852aadb73adcb238da6ada71e7c3e896d2adab5b54684526788e2499a6d0c4711b415b6622b96daadab118c2b183d3079e0f441e096d52db25b6e1bf92a72dad5b662a385711d8235b474c93fd1d6d5b5e28885130bd2109ab6ac03f0ae215d46ee4dad812600a2684cd091b5a1444289803d07a60f3c1e883c11ae63b147648e9f0b524ff475e810308b210a43d3879f06fe15bc1388de28f9b144c287814f08a612bcb6687c30f995b4e0a784aeada31f4425756cd8a22144c0818428acc704340144e4580a60e12684d6d31bc615bc6848d3f1c8a3a2402983d3078235cc74f8e31008e024c11196cc9c8b5b4c6f18d091a7e5b446fb806506f2076401f856f07a60f3c1e883c11ae63b147648e9f008e024ca038029098209cc135810b1d7a39cc70796631c89342668483d31ae534260218d090a1a0f441e08ec91d3e16a404991f9015a) (q (ReplayFast.packedGroup 6 0xfcc02b86030d8614540c8818d0d7a144c54d850d125a24f4448886b123610bc1fe89288a1b100c28986bd031a064428a86c300ae0fcc4f88a9b06fa29c40cb899d2dda158428684fb0d8e28124cec70309fa14aa286c4030a261af40c681910a2a1b0c02b83f313e22a6c538819d0c06143431087050a5613044ce88770b4a1ba431c8cab18fa32fc552c3fd151d26764f881cb07e614544ce8415160d2a6e53881970c062a6c55284fb0c4232b46558c7d197e2a3c1fe8b00954b134c366852a953713f40994a718a6614b4979869b09f618824f8c3f3192926861e88ac482d705ac71348b1808236b2421c5570c511b260a78d3a8d8f5bb41d684d48a4f4b2c34243f387e6283429393688ba31a0434191e28a4f149c1f9870300ae100c2e884fb170a4c6a2e8c3f30e061c1465943f786b20fda293c3f30a22144c28784030a4e282467445278ba20fcc38185268d03015c30186c7031a1af42ec8b648ba328341f94497839614b2187c30f062a0c24538430f95060c3c62843f78d0a4c748f143f589a6065c29643f380ae100c34083f30be60fd41c696f487e7015c2b983f287eb100c24b83f5196a1a021f9c4030d02125c2e88ccd07ee143428783f3128e10bc4f845d186fa0dec1bc954887e752a44d08c192dda15841d78765035e0fcc374449787ea1a0466683f700ae14442878403197a33721fac681071a1a0402b840307ea17cc55243f588061444666850f07ea259c4b28681144252a41ff81a9092e015cb618a9a892f3334287851107ea25944b3868100ae100c45884972dea0fe42f994a8892f0e3434043f58d02100c1fa838d18810fd63408ccd07ee015c286850f0ba2068c0d783f52d62125c36b864109a610bc4a38b088ba31a0420185d10db21b222e8c4030d02174466683f700ae14342878843071a0ffcb3b842f128e2a6a421c5f309a606840d28e052d611a0666683f700ae1444289850f080633a44ac895719aa1a044218cf30c2e199c30f94a925e20ebc2b08ccf071e0ffa667c50f0a2633344ac895707ee335402b884319e6187c30b851119d2100c340866729524bc41d785610a1a06bca624843999a144c2878cef0cee105450380c51086333428785130d0219dc2888ce900ae2e161d795dd140927eeb768561075e13524efd3c50076040491b4681999a144c28783f719aa14446748b1909fe33cc02b84d912ae256430186c30d7a100c67785bb082a1a045038821018a1d0c42183af199e2e144fd8cf10c2a187431b94a90fe6277a4fdc5130a1e27ec64b4ccf83220634289850f0106325c1ac91e4999b100c9898ccd199e13ecb558526999f33341fb851319ae105495a89fc999b100c299819903361aea65ec46f13e132d626089f09967189402b4c498a164eda5c8c16d0ce60d2a21bc4591d6d0fde1fb843726d128862b98056918b51441b9443787ee144428984030a564acc61784d907ee015c30186c303221af428984fd086e23145108a81131e0d6462493c2918b0fdc02b86c30322063435e8513118a2b8a21bc513086d231630188c506b230221fec35911890fde20183fd033606a41fb8b910a6614442878cfd185718e49184b9187fa06a422680570c9215cc9969230958b0f4c6b643f787fa0fdc24b8ac508060fcc1fc84c10c8218e40d7850d00ae5ac42268057161215343134b6586ee205640a864c96132a6c02b4ac587ee100c1fe8497154a0fce36b848b07e5125e0d781a90a1a100c374838d092e132c1fc43f787fa06a436f83f709292a6e1d68a05879e28124d8c9b1082a2e424efc50d079e277c37484c7140b0f4476049df87a2341a421c4030eca0f4445894811085231627b8c4925a917462e8839707fd0ff602b840307fa23144ef85f313e30e3455249df8dbe11341c69534918b100c36443ad86f615dc1d643fd88060ff4364c38d07fd0ff602b857300ae100c36485f30dbe558c2e685d107fa1582458c0570aee21de1e8884387823a62364c6df154a124c1f88a0487fb17342e886df08060764ab083fd0a564acc29984fd2bfa0664a40849507e25a2a1fec1d90baa174402b850f080625c446288fd082a0e3442583a510ee020c8f888b1061607bc6f540579a12118c4f8805708061b24299819d033606644ef852b09f64acc1fe96d50a1a2a6c422884313422b1436f94a90876124a562d6ed0dd21d9431e83af0ac12a6e4f8805708061b244ef852b09f613f426c83fd082a2c446478ce703221af41ac80a51aea2d94a1749f180ae277c20186c90a5613ec95985152dee27c420a8cb093f310544f846c98806277c02b83fd0d9e2f5c54d87030e0a1b2428a818d13f231ec65a8cb319622bfc2dd89fb082a0d645b589f12746489c1548bc493f3015c54d87030e0a342428a8cbd13f216ec61049f98a2a342402b87050e062a6c65e89f9190e33444fd8c2b16e927ee364818d062633b24fcc5151a12015c3828703153632f420a89f90d92063430289fb190a2c249138359158a0abc9d14cbd999e18146664c2b9536015c38187051a121b2428a818d082a27e491389fb190e33445e58c2b05522f7a615c315153127ee3648515031a18142dd8c8517922c241548359274527e64fd860513f12f5e27d9389033214b254dc3fd141b100c504c6d10d9e5aa24d0c5510aaa0e5c60c43fd80ae) (ReplayFast.packedGroup 6 0x16cc19e825e8ceb130c33a5561aac22ceaab7c1cb25e522a645988a9055222b2ab0cb4505522caaa5fc5a50b4e1ba22e5c0bd0b9652faa1ac545286926ae20a840713550e4e1c995518c8a558250ad55114294eee9dd82b1055e262250acc0f142a2762ab3cb3f05622742aa8d551139a0ac459d5551855e0acc4d35549a49a15842d5829aaa5b0bc4a96547f894a51faa9ed53d14c50ab61568a3caa7f1b34300552b8d1a1a4c24054c78d321a7c24054a78b4a16ac9634b9394762e4c2548b7aa8ff28d42558b7ea8c712ac57d5451a34e24a2a1dc29104f150ce2088415080e27da842c3d1078242129fcd3432b724fe2a13c547284d097612e85cf258d50be77d942b822e46f2a01c3c922814fe68d7829899af128c66b53d784a609da9e3cbf314c60c1c6074cef894e33ba4c9c465248d0ab64c982ad150d4eee4c18a31056628f29c3c5f308914df6b45809904f14dbe30986190ac14dae61f841313b14da60e580f6a697271c6808984a66b271c4c284a9165d28561568b44936b26d450a82b1055e27ba50aca15055a329298fca01263e2df2996c46508c64072992d343235d4c7e1568c8e958f2b0c56384ab142d4c76219847c970f2e1cb3f531b8d525ab298bc46508c640fa989c63b06014bc62608506a5cb59bc5dc82a5191d4b5628585071c53130423e4bbfabe6141a4f6c5571c5127160d4829c90570de41c99550854720ac4e282a3054227b24e2c9c5055a2efa965c0c5017e0eea21fc379072604fc249843f0ac14b2613f809104ed4a2e22993f89afb0cac6be824ca48f15bca1d52378d4a1fca901c6a52bb947ee2319108a3cb030c14e51cf837a13742905097882213bc95745db880e176a83fd5df046140de20a937c96a32d440904efb8c8a54fa761c38d1d53106cb754e9584ae19c41a74e2984a64752702c0511c0924a649492808a7f114c29f4e2787d647ea702c21f280534de2378d369bcf0ef46f58de69beb16c426383bc9bd7378419883b89bb35b443d54095812a0fb41dc4dd5a91650aa6d6c4c72d3535a610787b100ba0a6a2a0c3df096a0eda29fc14f020600d402984851ad2150429f83890f5e1ce4390800b023e027c0364d69829e040c01a8053090a10ac6b487ca9aeb014c242800b0f9610aa6b4c7390e42047c052806c9a6f17cc26084489a1311b48b54d07a592037a3a3c1370e8e54c267ec1b9014a4cd2678c4f91046336c2dc873d264a09da676c35325a1339e18382a92cc9336e0af83570305210e2a3884299a30acc4e84ccf8ae2170a666c4c127a9331e13181f2998b146c9a542d38bf20b4a661c44d025a59c265ec6ef251519862a485c283170acc20792cc82c70ea43308163259e12fc3eb818b0f7a0f9265dc481299e11f265bc1450c8a470418081fb064d32d6029821d0afa01bca469386806f040c01b8539262d0396021966281bf037c0c580e4996732cc5578407152532ce2029462995b3474689821d1b6932ae379816109ca35d263fc0b72d3931f626d83a9097f14849b784be98bf104c9234c518dde4f1a620c5450aa218a22efc4170bbd3066901934897af085c10c8f0c973b3bec84b4b9b8db21b9436894c523e12e16b26965a96cb153c2ab82d12af52c267c783d322112c0e1e983cb20fd2b1636f967905fd2a962d483bc83df0a840f74a9b8b22165c2b04a9195223e841e08f9e95230f4cb1046bd87a21af2538c93d2ba128861e983d9211928162b885c313eb153c2a3859c93e3154c2a5859c934315542a6859c927b156c2a685c2925b15642a585c2853f076c14f4929a37a466248dd3612a1a1d5a43bc369027a54ac435c63b05f907460e88051029a4eea38cc2d717351b0e1958b9c8d7b462c1e983cf1f991a0e021812e8d03119481b461d838207144c841ef860a07bc84b453d98be3d540bc8f848a4f14f46ec85271d2a18747618271079635a230ec52707923a52293d4732836149c6b445d182461c64038453d8c3a34dc2e8856f007e14f428b851d0d023aa421080d31c52088c8e746818a3214741e086808c3b0e8c28e853d0a321874340d20b1d2918761e08ea88a7b35a429e83cb1d29174628d851d00a2014c6fa453da836149e1ec8ec28a1b15b49eb964288b71044b6443fd8206116c1fbc5e908590fd629e876b04950fce05a872a861f18e424741918c3a18542b0418d86d6174c3744057880627c41f980570c061b0c28a85110322063435e851307ea32dc63f83fd0a4e331c28692f3198a0c3c02b94330ba221da187c4d918fe180c23791bd16060c3c1fb45d187e60edc90585a91341149e1f980570d4a21dc90589a08a1b2c0c0e589f509b20d64052852687fb14541f98511080627c463f80570c061b0c0c686bd0a5a14ac0e58a9116061c1438189f5198a330c66382b3062a0d64286837687eb288420189f107e6015c28a851307ea1544538819907fa49a458043fda4d2100c4f8899d07e6015c30186c30a2a06440c686bd0a2631f465f8a8f06b20ff465584fb2dc20c542e88cba8a1b1a0434143f5880627c44ce83f300ae1b0c28a8191031a1af4289850d0be217cc4358c7d1602246c27d83f490d7015c2f789f108062f5c435491b997e32ac3018aa490d7015c2f785f30be2155c20189f1133a0fcc65684930342135c8fc94331341143620189f1133a))))) (q (q (q (ReplayFast.packedGroup 6 0x237409888f12cf61a9413f42e386660b8c280883b11ad0cce46283c485c702f4171833310731a144a4881bacfe21ba342c499093a21e2199c55d0a9615642a9894312b2129c43842e3817a13641bd837d05c620e44ac8955037a4c3427f890f12c6197c19986f106ae4dec3c3811b103649ac30186849073113441c837d107a12146bd8f70907b0de46bd8f6a907311341e587ed9af60de41bd837d20f612148404487ae1e11f21e2c7ed0796121a171c0bd0a22058417183c512ee256449a96d1118e0d9443c8139036e5bec426801d016a100c38989730e52029415580e08913105467e43c585c602f446284d9037a235c1e28961125e5b44460848906b20d4c4b1890f0c361c0433486af12ba16e43a4c5c9055210449574489ada223041bc837b0912211cafd895d08065a72244d30712b90f1646282e311ae22f445b84d90502230c1e2883b11b21224062883889130de41bd83fb0802100c36f93b50606466cb7d883c878b12841e280af0dfe06f40b084d906f20dec244927708060fec4364489896a046c725926a890f0de41be8fab090a3ec21e2c4870fda1bfc1af81bd02c214443a487130e7e1f7ca4f83c5239d121e1bc837d090e12248ad48c3896a02d4283835f037a0584288844d09b20df430d847d0236230c3a4873f02ff02940bf48c3890e12247ca48bd8dfe06f426c893b2df65b4442988cd014a104c997488b814a529200ec379074a166c00e483b86b223c2171c4b5017a1364013801506fa141c17182df12ed1fb61bc837b06fa455c242915c85c705840de82e30fc715742a585590aa621c41d4840511ae1bfc29084bf0fbe1b043dc87d307c2121425d42e3804e00541be84a112c20b7e30d970c817b13641bc837b06fa373cab184912d7618b436b86df026a06840d484d7080221a43a382df0f061dfc3c680bd12da24ec45288d7031225fc41d89770752101417140bd8fc6136405e47e3aac618b41bc837d1b9e5aec2488869026a1d1c16f878106c606a41bd86df0802068436b84d710761f8c44c8893114e144432e86ed0fda171c451483b8a02468a3f1d5630d9e0de41be8491033214cc201862d1b9e5aec43481350e8e0b7c3bf878d0f061efc3c581a906f61b7c20081a10dae135c26c883b10ea220c3f1886c90770de41bd840106fa135c0db88631076222c0c488d6911724fc9a4896e90c7235c0c491e306a64bdc48c483b919e22f446187e3875248923a3c37906fa558c36796bb1b9e218c48284a9095623e447f92b50a02240c41d888b120e0c3698c88d685c71f9c3c596fc817b0b8c1bc837d092206a41bd95630dbe10040d086d709ae373c255889f11fe259c49a81b702c20d8ca9885110e8e1e0c05b80bd0f16213446392cf25f2244a171c37906fa12440d4837b2ac61b7c20081a10dae135c09a862d2d76373c241887510c62204436885710f210140de81610dee0ea42908c7d0fc61f7c36087810f72530c171934907c20c34a9d51a386f20df424881a906f6558c36f840103421b5c26b8199026a1b3cb5d8dcf234648ec43a8863110221b41b184a510f214cc95a887d10ae100c41885c702c20ea40dc80b7097148ee1bc837d092206a41bd95630dbe10040d086d709ae1b3cb5d8027002a12a4253896d127625dc95a812b114a214c08e80a507523d6a8d1c37906fa12440d0837b2ac61b5c26b81a90d9e5aec6e788f912a221bc4a283632cfe14444a492b5112a21140db8161117e1d1a892c63b0cb506060dd81610301447e32b8622a0fb21d42508966918b5c3c4624fd98c764eca7cac37906fa35ec83e4f91844a491a462c8c5268248ea470c4a312a123169a0835109b21574013854b06f60df430186a92346188c4788f9105a24c34470865d1f2a0c0c42f88d70de607044624f95ad76237c1bc8f95090a35ec8328fd902a2217a7cac37b06fa35ec7b883cb21013e462ae854b06f60df431196bb11be3e442428f95079644927c8c37906f6447c1e58f90a6831134013801506fa4d04b2dc12b2cf54d06226855d0a964d020d3c1a70dd148ee93588dca34711d4b8547418c760bea160c10506560b048d1923a830b06140dc8740916f2364b6888b6a7e3596c9f8570f804e0054094570d825211f2b85c027002a04aab84c233041d5c1e23e86a908f15c162b5943ea38b47141bf57038dae1b3432d40558afa0152b80c6d70d5d5bfe26d9358adf70de41bd96faadfb207435c91ceadf7106cafd56f98b8e1f92b6ac4fd2da9524e0df806b29255bde176820eadeb128c11856f18956128449d96bb125d5ba628a886cadcb5b944bb86fb12f95b9637a86f712e55b861e49172adbf128442b56d586f60df49424cdb814a336ab68c5d506f20dec0678400ad7718e4ab156a9832e14bab53c37906f617142e3840112555a7615488ec917f0de41bd80b5016e22fab3fc4ab094259fc4a88639128559e61bc837d026e04e4b3c567f8942558c4a146b7819e1adab3cc8f91b9e250a45fc92b0d6e22fab3bd465240e044c099566f8bf6110ab31c4110b764abaa71d19926853dd6a718f74acb70d6456d53f1a7e22b6ab21d2a70859589634f86930dd15886b12850aabe75ae422455df837a137493b5181a06611648c055a389b613bc2738b0c9d2f0f641e58e96a54b13c40de92a4aaff00fc01c8f6c867b) (ReplayFast.packedGroup 6 0x21ba00ec00b06fa58ac24e88e080170c341e288df0016008c2508333003a5bec25d88d7078a237c250887d081613640e496c90fc21cfc186800b013a0dec1be883d26662194986907d02c21f8a00ec87d013a136400e8831294a1084b68885a8047002c0118015015a0c341e288df10f2128c4bb89731072009c00a837d2df612ec17185bb05be25e2171c30d10f20f1446f800b107a06dc41c809d09b20dec1be82e3261a13fc48989790dde208a171c30d078a237c005868520fa0ea417182710fd90cce24f8332897724d4b78886c861b0c340058023002a02b41bc841f09760e9225cc37b06fa10941d484652049121e87183c921d50f1624395630dae0dec1be83790922068426b8dcf0016008c00a80ad078a141c2a984b90a95154e2ae961c89735aec1e2800b2dca100cae988d706f20df46e78869013a136425c879506e6245c2a9852109561f8442b88650ab31cfc9994553ac66227a25cc7e70e86148425c454bad760de41be84912af212ee04189f08973227c9998912878b002cab186cf004600541e24487aac61b3c0058023002a02b495a95630dae0dec1be83790922068426b80270a0e140c35491c708f90f1695a80ac861b002c01180152d1a02b2160c463089e454205dc5ed0581002e2ae854b0ab2154c05d830d2b560c3405d83c50016152c00a859b0f8d0f164b0833389422202186c0bb2d76540442f41d5894e229205dc0bb11ce0c34280800b0aba009c00a812924d648e4b5d88de81770f1418680bb2d765a34423801d12ba1064199889681770de41bd837d0176250c437956309221d1cb3c86cf0dae1b7c0d0819903520d8c29992b509ae10042018845128a253449581bf117e5a9c1d4874b097205840ea40bb8176258491d8880817715742a585590aa60de41bd837d095221c4ab184910e8e18b436786d70dbe06840cc81a906c621f429992b509ae100437a8403106221d443696e9075202dc2e392e10f7a1b2c32e88832346075415d80ba878b252441c89592d7625dc25488788017002c25d883906fa121c00583c50d4a24b2340c6fd0552178a05ec1bd017912ee186800a878b0f141bc837d05c60f2c7e584851f6d0f161ec83c90fb50c363eb86f72d1a007420184190d020f1428084fb125a0c344498939097624fa186c30d1092214442a83a90b760b8a186c30d07520b8c3ed80a5114616ec45347db86f20dec1be8fb5090a3eea186c89912de0c344b543c58272127428984d906f60df44a683c5108a24ac0dc80a5016e171c3ed8945261a5b54486895306c2057c9778cda8fb705841d48d5709711a063eb86f72d1a007420c837b06fa20c443687db10de1a04b6a885710ea029421283a91f751a064378015004e21f41be8883125a16ec09586808fb721f41bd850109f6215c441892d10ea02942dd95068faf0dec24d84a310de140427d888310ea24b443e968b0b76106417183a910d91bde440849d12a2140427d896d12fe0dec496897d2d1616ec20c82e3075224ea05ec40b2df102e6b3f894880170de446f95630dbe0dec1be8491035210040d086d709ae1d1c1b181352d7602f426c80b92dca1f5c42686f7036e1f6c4bb896d127625f420891cf07521f7cabf87d300151f6e25588e68faf5aec45b40b991be02e40ea95630d9e0de41be8491033214cc20186df06f606a420081a10dae135c3a383630c5a4ad444c88931146229c419851107521bbc2e3865d016e1fbc3df92e08e970de4ab186df06f60df424881a90802068436b84d7128a24ac4a685db12a50756280885703aa225205cc8df2ac61b3c1bc837d0922066429984030dbe0dec0d4840103421b5c26b874706c604d405e82bb017606dc0ea80b90a022514495894d02c20ea4b5384b9256a02dc42240b991be02f415d80bb03aa558c367837906fa12440cc853303420dec36b84d7035204d436f87472d76373c26c874b017225bc4b592b5061a21223a5c3792ac61b7c1bd837d092206a420086cf127224fc95a84bb861a210205cc1b708060d8c20f80b883ab113491d40bb86f2558c36f837b06fa12440d4840103421b5c26b874706c618b4b5d84d9004e0054440887510da21f437a85c70fe221941a5835125be220c28086a92cb621ba05cc37b075255fc0b0851100161f5c3ed87bd0f2e1d2c9a380b7106a214cac68862801705840ea881d09761b0408293e309721f2c05c80bb00151bde0ea837b10f2220443a886d2dd21bdc0de8161080a0ea48e7957f0fbe1f4c38984bb017202ec082870f27c522de226923b10f222962528880909b215c42684ab113d2136b5d88a4866724bc207884d03720294199484d8566235a199c5c7016e32f407089630e525b543dc895507524b82098d30d0a0d02f605e8131112e04c4199883dadbe227a41dc5c9255d0cce19983c510ad0b8e1bc837b06fa0b8a1e2c49d11290cce1bc837b06fa140427d8899114e215c25188a52d1a007420c88a3125a224c2dd83a905c745dc242916e826304c419982e282630f1409882e30946126c437850111060d6446b43c582620b8c24f84a310f10b8e09880bd0aba152c2ac855305c62564255887085c715742a585590aa60b8c4b18501128612a443842e386f619dc1718847125a107cb4542e3861a2572098c0bd11be2314013801506fa0ccc17188d706b2)) (q (ReplayFast.packedGroup 6 0x235444381dd03b60b6c5a5819506a6234a0cac195050a0a1c44488f3015e0a244804287850a07740ed82db16960a1c446890903ba076c16d8b4b015e2454144c2a910650a1e0ee81d9050e428c1f3832d050a0a243179619013a223c20689210306481422d4289850e20c405782a911d50a1e1f382850c5e20fc05782870512143c1b2832d065e0b62317c1c90c650cbe37d88ea850b06541f381dd03b60b6c5a580af06ca075c0ec8911113a23f40af883f04ee16e448f897125f606ec37e85c90552015c84c828705b106561f381dd03b60b6c5a580af03ae065448f8911113a25c42e482a90dfa33b43cb95b703ba076477d89570a26076c16d8b4b122202bc1b2959309b213d4271894712ca199c3ee89750c5e209c197883e832b06541f38285065a20fa142c1dd03b60b6c5a58748832b0f9c05781d9032a0a1414390988e931d24446419583ba076477d81952cbe16e4426884103ba076477d8789109602bc14088cb0552127c4ad484b908207740ec8efb1066549a3c4c1c9015e22842e482a910951036277888e832b103428781dd03b202bc1b2965f0b721e2415081c9258a1e540ca813505f20c0431d8326909710449664789815e223c49081bd0b920a9484b440d815e0a0445688a9110a20cc45943e787ce02bc14081d703b609dc2dc840d111e22b448f8921037a22bc2e49096881b075c0ed82770b72586404e83e7109602bc0ec884f0f1207241a988a1081a22142e484112092425410b9664909f0f9c42580af0502076c44e8b3306a642fa1f3c84b015e076c1f3891f113a0d4c85f82a912e10f9e42582a703ae076cb0c827711aa16e404e80af03ae07640e4878906a622842e482a908220f9cb3280ed11e91e2616d80af03b642fc15488a10f1213bc4b490cf0d4a13fc86884631295212e0ee81db05b62d2c446891103ba076c16d8b4b0e9324240de81dd03b60b6c5a580af03ae09dc2dc891509de1d221b7c79506dd21060ee81d906361d0241fc0af03ba07640ed90c521b20a0c851483980ae39a2411c927123e18ce0e18866896f4684290440d815e0a844424363854a248216dc1d703b6208a057c8b503b2076c9c080ae827716e4b3240af815e22d44208839084102be45a8363015e556441f8857081a213a057c8b5015e04ea14fc4dd11d904eeaac8836815f212c4558363015e219c255859b124902be1b1850f116a21040ec81db0dfe0a7c09d82b3096e4b1442a93c9052e1b7c2e280af270a0b6c47b44b7916a0d8c14f813b05660f9e0ee81db21b60cac860413b90ae04ec1a988a0827702dc0e381d903b64f2414b86df0b8a1b640d181a9270a240409d830710f504ee37f835f0f3247843ca84d90f7e0f9c1f28381074e125426a895b12d218cc09d84b6853f22d41b1829f03ba07640ed93c9052e1b64ace891490af210449b429f8dfe2104159829f11da4b1442a890b0d0a24c426e889090ab1e4c3fc82b325610a7e42081d703b60d4414f890b2c3209dc04e85b926c50d8e41c88e485b70d8c0ee81d903b60acc37e81c521b6430484d832d05b30cbc16c82db251d212e45a88412ab2212c42a883f109e103449b4855916a076c0ec95590426075c009929723fa23ac1588836909722d4aac82131072075c0ec81db002625c442582b1107e4a5c8fe485382be317a428c91f109b219c250891c82bb02dc0ae483f907222d4420884d107e212a426c839116a210420b840f126520fe205883e8fff13c447645dd8bba1ffca294849862612ea14fc1dd03b60d1c1a481a30db20a7a423c65f09c20ea49734023838a008a422c3112d49210606785d5053d20e60ed81d9116a0a5c9e4819b0da25564afe852f10721404538483d882a32f241cc8b52ab207640ed93c90da20a5c0cd852f2bfa20e427e8a70907322d4aac81d903b64f243688297033614bcafe85092ba2075c0ed86ab04e920d60ee81db06b62d2a419c41109de23b2418c1d92131208e49e827682af06fc03581569037086479d468582da1a1235cc44f08ca4022345c2af0fad1a2634586b90d111fc699293808fdf0b0c1a747ed8baa56e23f1c5850472498a3edc00b17751f5e0e4840b0b8e12ea3dec09326011d2e029857d043a370a37bc03d0ded1d1e613841713a11c4e01e81030def516c1bf453d8a7a49ea365c35718251a160ee81db0ce60d3a153d5fd2c310a8e15182a68bdb135c26886670a151576616835915c100de0ba80368aa73e1c1ec90fe8a97559c98f44bb8dfa515a156d3bb055912e620a840713150f1697b81a314e90df62e48c192b590dee5eb8b9c86f31b6435843338c760bfa0bec7130e7a05f2186d1931f490b8e88783c921f90b7e36b86b083ab3f048bd418ba95e45841e3916882c71014b7f40b989b610140b1402788ae40ca00ec7bf0f16101c1d48abb256d005618a81888017009c00a837d001602e400e96291035007605c801d2d76075205cc37906fa007424881990016558c367852f2d76009c00a887912ee12a4b1480b88047171c0c5401d8016009c00a837d2c5200740058027002a0df44a1812b231900760058027002a0074b16883902561c14b468b3511ae14bc295898106be065c0cd8403268a008c24e8139112a25344a2884512565a9c45f81612a95008e43a886f097221b200ec00b06fa0074440849b2c56) (q (ReplayFast.packedGroup 6 0x864a44498b8db6149c6e38e57024636fc2278d7a92cb15ac85d4123a90e048a4a4c56b24d9067e1138a2a82471b840cf86d30246196c11841238246145c28d8063085625242cd929c91e70554215c5170a360eae52d8a6109322972091c6db0a4e49840cf847512ca048c6918d111a6605444c541238db6149c23a8965089a49840cf85190a3a264472b8d87128a040c091926d0e6214ec29c85670f8610ac4798e5f090a4db46f68e4f00a20eac38449918db6149c23a896524c226446cf89ed1c0a37c48dc82271c4527b636d852724c2145c28c87210f46534c2b385070d4a3ae24c8c6db0a4e11d44b2844d1322276e28c851d1c0a1c5c38e87210e161cd43d1895128860dfc6c78567073a36a46cc936d078236524c8c19f0db6149c23a89650db6149c23a851b0a3a05544c58d792502363c2428a5c9317113428b851b0dc21474081944324da1cc429c87c311e62964a268231276a299c2ed8a6292ff1c8446f419f847a067a372c5170a3656ca0d8c5510c4d06b69298e32833f067c47a86db0a4e06b428b851b0dc21464193831d0cae25fc180419f833e06c42ba87c7009203c400688f503ae1b942c292950536094c2b085e7064e195c3248a151c6658e46bf497fa42657924bcc031275648444bc497d889e491a4bcc03100a208640384977846e4f4a4bac657064d25ce11987c692e300343e3496fa422237a4b6c991131e127c4ca496b8446491a4b4cdd7090a36c24b3c575046607aa4b2c03d006634424b1cdd727ba35da4b0c5852e11257e0a8926c92bb160c1cd495b890a25664a8941527c5255e13f827904ae0d724aac0430251254e01e8b5092a312148e9494d8ada592a4a5c5e90bd6375ca308dba927f24fc70949498a2e146c0318657128a361c0aa8d10928b053c0a88d2292870aa4966493fa426388a36dc5170a3a250c1e383d51d360f3c1eb8e8d1aba10841ce83a301a639dc69580530066117436d8d95029e01b439087a32756251236dc943078e0f5c6ae83d51d36136436d86d3127e512474285572882333a49fc3c712860f3c746839d1cee3a44242893f078e250c28b83cf1d1a0e7473b8e91090a146c28c8ce909c6526a4a1d41b1285251e0a78cb2928b09c46e649438a32147490583d507ae35ba49fc4ef293524ee276919a8a6313f42984939a822286c1aa8a1c86e3101c1b84937801e497249ac04113b524ce4998a4909562f4a499c4a5094e294248acb9328fe2dfc2538a3e91f723ec54b849f151d23ee250947091eb15d447d460f8bd6159433d85a10c1e20043b580fb1af910ae0818459085523ae47a813f092123562b986572921221e2768ae709ca30da41bc83711d6235448a888692631bbc2dd9036922b1bf40ca8351015e105448a492f8c72196a496c1c701c124ae37d85e2924f16ecb3249258e0a4ef2490c65727d1247e0dc84f919b52476277888a923310bc248491785524b143c987f90d0124560529302922715dcac449118ae618a2031caa71556257a02fc06300bd243e2ca858f0ac1243637d92d2921702948f749098c2e10d423b4907838a0acc25d4905a80e0ef42d886b292071c048924901819a00a247fc42f271213fcab944bf82c206f425f48fd882e071c95148fb847a07aa47cc57308e617cc32b862691ef11cc9f548f5891e4d8431e82ce91e7040c216433f867e0d72478c6670d5d23be50e946315ed007627085c70039239e37785bb26fd239627d852f03324e223b1c4ed2cc501563b1805491c316140ec85730ca646dcb5885b30ac1237e017940e8017002caa448dd80164dba46cc00b1761235e005935a91a7002c4f640e580160392468c00b1535064600581908d8f002c36348b1801622c2467c00b13f5233600596ec9197002c62c48c780165b9a0b5c00b02d523160058b668c6f002c31b48c3801647ca460c00b2d8d22fe00588ee917b002ca9048b78016578245ac00b2ba922ce00594a8915f002ca5d48ad80164f02454c00b1889229e00593b0914b002c9df48a380164932450c00b26b9227e0059308913b002c8ea4829801620a244cc00b2439225e00591da912b002c900489380164672448c00b233d01de00580768053002c014456180161582447d1af1bd65a0cb59488da9aa026a444c00b236e16cc0c8487f8abe15342ad855510fd221601d85eb27b1220e2328d7a90c30c14430485d91a20c2c42e486190c223ec25088fc834f06940d3488183ba076498948278a92209a3eec6ef0fb91a2e189868a8d03172434042d985b222a243ec35919551af620186bc90f708545eb48798dce2e6a43ac667257921c601f8db28e93157c3a447ef82ca1fba437d4b5195918760e4861c82cf0714b51407582ce01d237fc6ff194d015e02b8d9690db015c70f486980ae34b2433c0571d4d219602b8e5290c7015c701485f80ae374242dc0571abd215e02b8eaa90ab015c745484f80ae3a8a426c0571d5d212e02b8e7a9083002c14080af24fd20fe0de92769063157cae048278aa2567a3eec2ab26711e26b1f96ea8e9318fcaeb463389ea59ca317c0cd2bf1103618393ca87cf0cc4907436386f64104826821f1de10cbe2af854d223d0b6e0628764854f23ac20888e4832b0a9c16d931103290cb62aa968d25350b66057828985420d8a143c703266d0a160cc8300832b) (ReplayFast.packedGroup 6 0x1aba8aec8f313da11f28adc8930649455e4488893217d45561ca8028a16b0f2485a515187765a2a88fc195005143662f5908e9f5b0f647d650d191e2142a867d13d07b23e6a862c4ef233542fe2c08646a17724e45134f8787a60f047c350a3807a3f4a84bc5692cad3b860a881551dc1425671e82fca12706a48d9829ca1031204031446b829a11ac7a8507d9c7a0c02823cfc1048517f6111821d208d10fe8dd843f0bf92d7e51884a116bd41eeb118506a08b19c4336890ea07327ec8f84be180f24bf2526ca4d2c0a2f8281bd547148540d62b5856f0ace424a734c34f0cda39a2814c57314ea188a812c4652079402604984009f9724cc5e78a4d09522f827e0c58514c9318e0b08c629f7b29d4547847c9f7704348e34127829a049a653cca70dd13ede14882429f6b1b7c368865a9f6319b433888d09f5f50ac8e04fab8dc606ac24a4f958b6e231a7b8c66d069d3d6e36b8f5a9ed70f047de4f5b8b6e38f27a0c67329d53b7e0b281b3021e0d3a75fca8f24a93ae60ce81af01e13ac653a92389d5f3aac54d816e86771b5c19d83009d5b2e4c8bc4e5f8d2e397a755c0ef01d206ca753c41f092d3a9671e86e89d470dac14c829b00ba3a2a74dc701146d3a465158b4309422d02746ca2b2a022d0a5a9c30716a53a2e4b1820e85db0bb437448eba3ae23aa22ac46b08a93a1622a846d24e13a062d3866d0ac1331666286410ac139f64e68987060e272273dc51b192f322464684a114b5146e28d84a7093a325a73bc60113da10c40a34e698ce21582732c9ed24a9397e35186e89caf0f2c8144e539ec20f247ad4e4f88d611b48aa4e4b88d2402a71ec6430c7e15824b6d3ff12d938de2d886e89c67331462a4e238462296c2558c269c3f16ac2b04e138822275a701c6950d421ba26e8c1551ba137c60ce81af01f122f60ca88bd069937b68d7968a9bbf377c7d74de5812e487a6efc0d901aa3cd26ebc58b2ded37460a88ee499b333647914dcf83da34742fc82f316e615826e6c5ed0a05371e0f68d1d0366224c5324dc38e021aba6dfc23724e925fe232814f29a61bdc3d1800712fd1d1e3a38c289b7715c432c92749b6711b492342c9859215826d8c637113136be380865a9b531a6453a4d9f880210826ccc94b2535365e53a85609b2b56044574d8f8bf215826c3c10b005119fe33c867f21ed360e4e88987023a26626bfc7011afb22543564d798462565c5214d779d024f126b7c16b09a535863a48bf49abf06740d780f69abb095c2db44cf919a133a6abc10328861214a4c87309a67043c0a34c5b990a0c1c62d4d2d8ada535a695d3b72839348e44884909a2b064428b4d11a3d20efa67ed06921ca08548544cdb843608848224cbd8bf20b3a115c22b06ed32b61b68c569957233426a4ca7919a147263ec6e90d5a0d9c1ae4c5f82d205940144c598ae21fca622d1f718630f441e090fe985f0c6c6084c19918e4ea2337c3af0cde5bcc200425b84b605a49944c17866e481a376c70326291a2627b86ec8c0b181427b868897af018402e81b29777045c2ff8dd2976315ac94947e988da1fa491a94d0973b11d48c7412f892604fc0974b9b808608d222acb9b08aa11a481c4b9ba06a40f25c9c3bb077216c426948299052333a5bdc2912bcd048e0918155029e3f52091cef302a23b7a02fc12300bd24d6091893491c3048c4704889824622225bbc1232d812dce09194be96cf048caf94b51824658925a5c1232a590b4e09182d2831b048c0c64877824621da58bc1232c6d2bde09196b69577048ca594a9b824656c2547c1232d7129d609196b094cb048c8c84a3f82462dca51bc1232d89286e09194c893f7048ca6245f9824617e24f6c123273d276e0918a6492c7048c92f494b8246486244cc1231131251609191b691e7048c8d546e982461ba20d9c12303651bb6376954c8db706ec1a98b1724f1149e7a083d71da9147609196b929e1146e54284991501146628c851b16f612845bb451b894e59aa28cca35146e126451d45178c6e196a11ac123236106b62a885f7060208d4971412382461b6c29385190a2e113428141239af6048c0d683c107a2146428e8ddf26da3732091d4b7024506b609183a30a3606b42428ea5035a1b6c29392611b8e51847588e3d1b3217ac4b284a32c71146e09183a11cfa0e8c09141ad82460e8c28d81ad1d1a506ca398ead07b23582370c05b04724a5228dc51b0a3a305a369c35923c110ae2538c30835b146c28c83a9185d048e4a281ad02460894215844d248d10ae47981ac824706b409186db0a4e34540aa89631aee1b4c23a842a8da7048c68a81ad06061b4c28b851b0dc2196c6f28aab129625a6325964e92c7048c68a86db0a4e046c4b1926128c227b46f24963824634540d6815508ca00bc08d8dd712c6040cb2c89db0e6214e44b49498835b06b44a2c9450db651b429349458246360c68a46e582c2577a0d6c945035a1b924f8c3a50b0616724f6cdbb1aee262e0a78964927f15242ce41ad8c92195c49f898b006206b24c5c6db0a4e11942318daf089e371c75f493f82461b6c2938de5129624fc6bb8dc71bae1144b27493f8246252cb1c41ada48e088c28d85191c6606b42f585e9127d25164c581231b7e251436d85270ade596472b926128c239944b28e369317262c6c349918062)))) (q (q (ReplayFast.packedGroup 6 0x20c69dd85710b0a01fc72d8f8705b2158402d9577278a0e842208a7303222144b488fb5111a25dc41848518ae2161472d82d91abe36c42e14823815e208c42c8851117217245ef4d8f8ae20ccc1808659147e363a9e0c6d10db21694a4085d726664e04451825104d2225c62b80290d62140c9e08438a79722647018194a79304344aa53c5a7763e1c1d093c5127e2684abb968b253622bcb6191e52a494f1693a85712d154f0608596308857127421553bfa0f611f29ded39505454eee50a8f86a7634a8c18052e3a4fe0b4239dc95b20ad055e39d815695ef0da431d8b728bcb179457b4e5b8a9e529c9714d519aa20f6472d53abacf6313a9cfc6c126454e1638086b0a6ff3eac6624ea586d23a929bdc2a304f24dbe9ca8dec969f007c92a4a2994522d3a9a0d04d268235ea98fc7010a2d2be69fc8af899070f241e58f8c8ff71fec3744bc788320ee256acd7b1fa6412ca6d905c959b538c9ca4ab795aa2b341578ab696df2ccc5b78c83263e10145e35363a4aa59ea9aec6f509114d6e284921308f92d8eadc8df50dd12d4e5a98b62a52f00fc94b5349813209ea24cc49914d929ce28d934894df32cc641831116dd126673d851914e60c44182849914dd146e226851b0a320abc677ccef2a5e2aba677c49d19dd4d2654f8c97055e1462627d2e52cb922167fb90552212436c233888495f337845c8941c95ab2b5457c4b2d892a123c09f8d36927f154449f4a2985522cb41838a28969b10d42674a6d969a29b4627830b14b521867f8845921cd0b6699982d890b32144440886110b14d1635b8420a683118c87648c5926e468446282a2962b09d4578c5ab199d0d565788b1506aa2bd299cc40b11f54cde45983fea583228c14e529780723d9256acab705422b52566cab7054a2b32932ce3d118519862ab8660a34300449325101890211f427d844a8b1b54342c683e6a10752141184f8f889a46827b9d10107963e3a7b6cf6d078e0f2c7b94f6d9eda0f5c84144dda1c60f2c7c144bf89ba12fa389c4590e25223605f888c86fb101c1be400ba666002a673c1c119cd1fa601e87e89053169c41441ad8bfe06b2473c4e111cd242627f8908865b0cb441b48d7a792235a469c54711a5209e2ab8826914b4ccc452489da666227291ac04b252d087e10f92348cdf17343374dbb846e36ea12dc0c704b514c638185308cd7103c96040758cd601d2999d559106d4cbe040807b010620dc014496383da258a0e8c02f03a10df6154837ca65316a465d4ce78b92339a98fc2af2b294c5615996a096970da45a5439387264d8201bc03b006d28fe2d28a3e917f077445f53139fe24134b4790eca613128c65c4ce3a732338c5874f879f0e43ee87d83cb1f112dfe18b8b7ea6074c0c1e89402a60745141e0914aa4f300a4164c1650591409622e9024a49b49e492652fda832484a977d09f21f22544885502588c64092973c04125c3501404252dfa00e11b48a641198bea0462908ca912422336a969cc43181a0d6457352cf981a4b16530831116854af61ea9104a56f0bf4ab68892a12b42540ec82f8a5631c243cd837e9f8b3dac8b983cb1f893dae1e78f6aa54709e493f825ea52f51e42a487c6a5274a4c7c683d11f114a4e1e983d9220d49de93b90e4a51f3ca41119068a4f30f3c93c527f84f20cdc13f4b7f96fe2d7418a8a34a31b161417f4a77a48e41a2522d18d0a15230eab688c282c72a0c53b8a85148a058c53e527b86b6481cb835279a2960f548a4527787a243aa938ca8f092549b613095baa4d73034530830717e1498e6718b2309e62c3a930c35b04bd497e83190e104463c8a8a1c3c92285497689e83d122710b260ca82c9069949368a983d1229148ee08981b2843f347410f821b1a3142d685a90b6a46b347470a821d1a3d489604b85b6969b2d3451a521d9c5648661ec8d4c94db0c441828a6ca4232c0c1108f86a41f01e444f52058bea5ab2900c3d91e5d47de87283d31f052d8e5b18a8a96a72d4c5204ab195623032671c4f509f2338a8f9c165113d47be8d5834899a71bcc66951db8d6a23c428151d5919a1802164c25705920d2a365c6cb17f1473e85f86e8a13b22442494f43815602a44488eab2b36124408a889e9dab3d0c76a83c91db93d0e1ec83cb1e8517f62fe8f13213a086482c517788f227b4a4a4b55a7e22d52821c9ed16cd3dae1e98f6a9e070c541184cc5998a1ba277cc1ed1a3a016c6008bd699fb0dec8268ef3043a410a43dd0ad20ea086479a41198be604621bdc37b10f6088c1108efc812f025c1dc4cdb99fa336c8bb4d119a2215822fec5fd1e06085477c51bb94ea4fa28dcc6d90d653e562fa83009b7b1b5c7ca4d259a3a349410c8dc09a2734746de821f042e344a6decd1d1a3e08646de51b783da082c4b1cd1d12c546c610c9098a3570b1418e51a38342026c4494ac189b613bc560507389da41ca8d0c4472cf5467e1a68165197a0d228cec369112600a40d981130601315e014921f00e92d8e5b4830b18ad2d365ae830716992d7e5af8b62a32312048c6c47d098a141a8bdc4ef09ce2af25c5cb8b09c62b0a310ca750c4141ce27c8ac295ef2bdcb618560862f08c418b831314ad2c0e581907295432a848a483d31f4945de82a909b042e43928b7c36703653c6e79d8ee529b63c6a8b0c19511ba) (q (ReplayFast.packedGroup 6 0x10490689b49997104463249b5acf6357c54f84111af63354828848520ad23168f38037126e010449a88c511e6483ca028028918b00dc49a83a3127e27d449b83a10082464c66589b50a6614b436786cd0da21c0c9d483ff118a39948fc807902d614224dad193006e24d449b83a1008226d490789ed1a46018a4dacccb232626d2665c037008248346654937815224da665c037126a464c1d189f50742010466585330a5a1b34368870307fe47e47fc8079241e14244f6816b82d6135a7fcd2e7006d332e01b893523260e840208063199602a47fc920e999700dc1d183a1008224dc44886bb1995464e8c991e7806e01048d0c0eb25c1464e01b8041126a457490792e09997357c6659361064620b49a048dbad0e236a49ac1a301ce24d25cdc0e701d62e6a8b7c8cd09a51cee82890410e76412a88fd0f12212436c860860f220d42e6a28950c9997549c6599339080e4c246654ff993da348a7adc3691d0a4dd264fc6df1eb5293e923904c854359b464f8a4f05422a1a7cfc0291d0b043c91d4037874600da22ac4551d093e2e38287030c49327e1578c9e9caf2f3c2508bcc856b1ddc15a45db95ca2bb456f85db15d101fe03f9560861b464c18683c71f3d26d615689b50952152a729ce5319df0f6472b4a9f99de2a7a745c9d7130e12844e94e51987e298c2508c3290a309e4428827e99b708c45a084a3145505a6180816928c9320e71b83b696c711f42408cbb098251aa5a9d36100c52c2621f8062958b58042fa8a218226043c8b782cc92ab28a470a4823904615dc23c95a513da1a9c88f44c5898a112a446c50729290ef671b83bc9063414482b94972095208e90186a5284d1a0e24085010cc24402303c60707aa0f5c7c64607a21e0f647c545539906154a216d247209d0fde22e84651ff10a962d685b1129627d207bca211edd01fe74582af054a2e7a013c027205900de90a8037074201fc41883f7060610b48f3937b2aee255413c827f259637b49b7936901ee5bac3708b33283a2b140da85c519b60d6c9e38b530a6316ec3f2442d87ee28a441880370b520c0c16c858f0ae206b466743f787ee5a241fb83a110620c9c18e86590ca20da471b842d2aee09e404c936f276110b69ff83f7906216a42b8803705b201fc1fb86370742333c21695772ade14c422093b514e514c64188037085a16a4ab78ccf0cee0b6432483a100fe0c7432b836926c2243c2f3851b0a623dbc847856b0072181c94394d08a6301fc38086770c9215bc9238d91042a1e7c3fa86071f9242e41eb888d230910b649b93bd243d0fde2b88327253655a4728858115422d446674037a52601fc1fb80372aee3e2401c88310b7216a41d08a290c920c0cab784411046163c48785e7085a06442fa886b093110b688491fb24a50fde90a807f21ca0c9c82a865723f635ea01bc831006e0c0c51492930b521654a018cce806f468449b807f1f1220c4872832725260f5c55294370b52441425a9055299e440c994844f0d0636447fb879b020600dc3e1842d21e20fdc2f38913161101fe03f8831296e0e849ec853125262d8cabb82791bda4dbcad793aa96c714c494994b727d514c6418807f296e4f641d085a90ae2333c514853128065bac5b18fb4a8071c0441b8637121e184c32d453194de487c9b68531126d4f661d08aa12d1247dc62c85710d4a1aac13a91af277a5bac9e9cfb52ad14eaeb758b33158a4e8e20893c6992f301c52d8311167d2d8e3538613032a243a4aac5b504f10ece2328ff0835b18dc44b8dae80ff0c741938b632aee220431d883127b201fc00f8099076625541988c97296e195c2ca890f0dc209e413a85c3035a0c0493d93aa992f4f64418807f01320cc45b1831d064e55dc1b480c5003e25541d994d5296206d492d956f0c764a4c2dc94370742195c3708ccf07fe5a1c13a830124f6171464b8a9f06a24e8a03fcb6327b2031418e83272aee220403f80790c7620c401483a1272a0ffc37085ad27a6243a9ecc31d064e2d8cab78831235e4f6400f8955281e0e845b793610fe2223c96394b72876500c539540faade4a4c9b694030cae5a1c20554038b524f8c714ce2909014f668d795b9243e4b1c5b7929296c70c9c18e863b06d220c449b93d90e0a14ac71b8b63077a4ef44ce8ccf25254f6690a8937063a0c9c41893d92652513ca0193bd87424ef2a01d25b0c760da418192930b7216a473d861d0cae16542c78ccf2d0e4f2c54f85c517bd4ca690a883126524ffe94993eb87424dea994d1a1126e16a49f1895526514f8e30d95dca7bb560453a4e378b5a38da9ecd1af243e09e29e2d3c52ce14ec637093b0a7a70b1c18047fbab721fea9e2c4c122193d5601e80391ea94f06a1395dc936326c420a8407139d26c64ec84091839104e4d88413082226ca908d4332a45223634986ab111a09d2745cc0f05422e9a72dcc3f080a3072205cc15184e102c6144d8f908657726afd05522125a3c7fb4b3d929a435a514c31714563c0c59d4831ad1620c49dd92b30e0655bc50248b99d360c72446c05b2d22216651b8e8a90a3093c1ae483190625a2a05ecab9167a2d1405e8b42906320c42b893bb074257ec9e2807900fe163c9e093c50b1e4eec7c395770742110441882d9296e357c8f28851066648445488a2916bd21463288d8f0639) (ReplayFast.packedGroup 6 0x322c5dc8c6126b231ea4dfc9e71402278467389be86e313642dc837109fa4db46bd8b0286e3574c1b89221255e466c64747cf8f9e200e6bd8f688f9f267c4f280a516ae1f3c25684b3090601ac58b8ed3090a3b623e7c7d10f9e1e7c401860b1b223dda4f2cb1115ea0714b32499f93ce267c1a989e49b83491c6e05463a8320d52a30c4631ce1516e231844f1d75421e8438f76a8af27ec94d541593a2301c5d08c29038a505252ec49b095229728b5c45d22d551560ca85c1112a1ac2a29cc0d17e22e945308ce7187d51469239074868b06cc1a28b0ea89f224c180544d95c2138c61254498cce59ba586cb11143e2bd4411899b2cc92bfe1a483470d9a5aa2568c0191bb50df65688af516222bfc1be8b0c89e713d42798ac8a31311748c45441984e50ee2778ae08c67568c319540f8d9e503aa19d1bd00c5506ea0c8c5328354626231844f231145ae231916aa857139c27a8ae6a8370d241a385fb2a1134266849018a82b1724b3244df89be13d458e5411a82232321b8cc8d136a337c1b88caea823337c5e78cdd06fa32baa07c6d70dbe33129ffd3ff18a5500e92d8420a7ff50649034115822a546a1f9c36507e5037e05280de907b171c41e53eb9eb20f2c8094d9f9b3e0b34ac08b769b3f0d348cf81a32b02367a585cb0b1625421e1e59086947f28fc66753d98dae1b7c3718cc49443288416753bd97422b846148c27123a27429b5cc2d17422b84614938d13a129ce539936aa44324d4910434381320d0c12f53b58462296418a8c0496732ce455c835316754ec646684d6a757115c8a353839b36463a907c231180e0c245f549db93b6483c7b5537b807a00cc7724ddf912a1aba06ccddf01b2036c76853699f0a43c406b8f0ea67320b470a4f6b93b63daa991c98126454ca68a683d31f514c26a0e827aa5cf113492a8b848cf343dc87a867921e50e660a18398a013023480452e19e0a0a0c7854e4f84e233f257cc09915f10e66066839897b32f644e64e4b9c9e392c80751a3a4023b3a7d3c1a923453e967d283d707b2454a7d2cfa707aa3e9296dd2512832025a8a2c231181a0c545305143a28a0f548a15145a2a60f1c8a24e33a83e38ca965c6ab25b54a1e028896e9e27185c30f8560891b11f42468f12a4e32a6c05652458e820c12921c333060948ee9348561118e49c2912ca8f088548567b882670695483e12b8560a3f7024c12c85b6a3e308841138ef6a3cf012490650bb9e82141a308d3610c213afe218847c966f3ca410e90a8860b0c1459b45ed8a063afc2f64a7b8462129625284a914c116f62de81e2927324e485d8a8b06a629ea73cc0191cf14686217848b1905464e794814f200d462e9f281d4a2fb3b8492150ff878e43fa8b9c6ab0a55436623e91012a821472585c4a31615367e74282ce9113076c4444899873a367a444c88911313bbe37489fb0bad0dee82a8f11044a43921b1c36319fa0dec7775051a48a586c8724ff993f615827e2c82d1f7338f417f4f6ba6761582789c47d0902122cb104d698b0a35a2750d059044a3c4a73cc01702de2f5a71dce3d05f53876abd87b09c2700cc0364cf5806600f47714ce588c611948074cd78ae61672652c90f193316bc2d9894498df4d846374c93aa1a0e92308d5190929182e30885390c1532460e096349237014cb82430b923656ca182c30b14ae0c14529430b86220c2c5f44c8988360b6a63acbd7252931be8cc951908812266329864f113229d44884b9b8be21a3c4884b6fa37a466424784910b165462104c91b0412543410581432d852c3e74282d0959f1b7c9c14a73882a384a4dacb0f191a0d4c637455d8aba301a1aac9b506aa324c1ab8c6093f31af48c549b586aa0d641a98c7492b327f44c684a314050a267b582891f8924de66b8ce4926b101c4fc48f396e6333a46dc49d19e918ce3198b0e918b231446d849b0946296a46dca89093a3242462cc9b150212a464448ab993232942518a8690ef10442038c1a90bb436482f482ba112115c84748238b92171c56740bba2fa434c8b980bb22511556ade8ab108221f9228dc2e7067206ca0b4c01f02d206ca07bd51301ed13161c692251055126634c868d1d490a261eb8fb881cb2a0424f8a8880f31204262847c806f00dc04e83a3074224dc144836b0dc6067436a81af0dce06ac68e85430a660ffc24a84991ff201e42aa82d905422ccc28d8b6f01ca128471d8e7912b23a822aac3691c3a29bca2a4499851200dc04e8041241a07ca144c037093220dc5cd8499006e0e8c0ca8273015e24dc2aa8289115515564d081dd03b2155441191f10e8249dc42e88aa9047156c46d8cbb1889126601b84991ff203ac07388f3241d12664628573006e24dc1d080411ff203ac073920f13da348c24c88230cae5a3443b87e3126a18545394935a58201fa411c499006e01041d089371ff203ac073920f13da348c4628573074624fc93a86230c4e4b04b559524893300dc02083a1126e3fe407580e7241e27b46918079118a0e8c411858f0ca6195c327968d10ee26d449a8897093249da411c57313ea24fc3138823266e0eec62249b58c9e194c0c8893596e638dc62248c5806e01048d088c5006e0e8449a8ff9241e27b48ae830f136a0e8c9798a72936b00dc49a8ff9241e23cc4f688c507420c3c8ae83a325e6))) (q (ReplayFast.packedGroup 6 0x18ce5af91e116850b1e0958555088616fc07a841b0b1e3ae432885712796175c999890f0bce53dc18e95d30b8a0e7422086570c92100c33b85b909b21aaca5f947310f6566c31987f10602099412882c7005200ac40d8f6890f70c742e2830305ca539413a88f5241a003c3f692af27d621ec78d8e51029e0abc52b487baba62d14a7c8b5e888703d420d94df29ee3ae42b8924f253655a449f858124d247947018b5110f623d45848443243e2d3c76c4443a576110a584c481298e54ac81c444388862784313845493c3313c99f487ba85209d404c91ee8aab15541ad8835046e21ea4a0d603090115562aa8593128209cc0ca88d9046e04ac2cd85bf0ae22784abc8b091e2611dc16f85ff28bd2c266f88273032a23641359381015602a42df8c570bae36a416f8b0898af55e406286bb00c527862aa8593128209cc0ca8571025602ac054859b0b7e03bc074839d1832018c789848128aa1b5411a45eda48e300a03ac50300ea315cacd81a1035617b22aac69f0d4a13642c9894104e606542b88895046e04ac13593810b3608f410985bf0b7246642e28a1328e2574c2aa49418b26166c11e8237042604ac2df83031d7203d4a7b94df0806106c1ce8f7706a209a435386ab0d2a1a849c085d713c2008490f84d5128211349238f6c928300945b38491231225024f0c5bf0bae16e446c8a8f09a611dc8c484df282247844f04f77825603d41ce841b29ee3ae42c9859b047a08dc0ca827511b24c947bb8f951b2a36a416f849523df549499f4f95a3ca1b7c1bc8f9506413dde11b823d0b2606542b88895025603d420d859b042616fc2dc869f1eee36548cccea506413dde26c8275264a0654a7b94df23ca574c36f85c506420c04aaf93b10a0611347b4c555248e3da243dc5bf0ae2166c43d4c6fa52a0034906461d8c3a5992545c3a5087e0f9a095d199025619a41ad88370b7e4a5c4878a8b04ca47ba545c12b23324a5c41b85bf121e3a2c1ad857104ea2a2c12783a52a1a31ba745c66906b609ac8f74a8b825619a41b39297129610842ea839d0806171441b85bf121e179c1ad8571233216e413a8245151631be401831c95170a8c2c786570c920c0c94a8c6f1b165a1c5958a8b1d1639440358f7714ad4a5e19391998b36466243dc59310f5466611b812b106e15c42c985bf06b621ee46c8321100738f4162953324ad04ae9f688370b7e19dc2dc83270c92195c3ed890f0bce04ac139938509b2285418e8e9b2ba64fd42e285552d0e43dc9bd8c60825720dc2df93ed064e243c2f387db0cae192433b85b9025623d4137920d270a00ac26c8a15100504ae9f6832702560e9441b85bf121e179c3ed86570ae216e443d82690d562ad415183310b1a0a2476c843b26d921ee1d286490cee4e1413a84d923323a6cae985c510f61554a3990f7252e318243dc5c52ba60a8c2ea82910aaa4844a39887aa333466499293ba825720dc2df93ed064e243c2f387db0cae192433b85b9084204ac47a826504de4834198938500560a8c26c8803ad0e0c7474d95d30b8a155463090f68257108441b93ed064e1f6c32b85b929863a6c1f585d5054604ac355933e82573a6c2e295d3270a50a426c800f003e15540958802a9874fb418e4db590de491c6da5325a64a5072a5dca13267d4fb641b859311b2166c9f694bb0b7e15c42c9859b046e554403154bfab7a1f9455854bbaa9e56caa5ad3bd296726a4b4354b1891e018aa57c99913ba2764a8289cea88328642558ae6a85750aca2054a990820a5aa53ca5509562ff2a4fd1af04e9526e9239048a933110cb3d5489801e1f1a525c49f0956292a9aec231174a2b9c61f935d13ad521e00c9100a6d70d740968f41088644349b549c7930a12a44e34f859f0a0f2c8775485890211dca3fc10d248134064c28321138e19146805473889a04b4996412b889a04ac9965471a1ee118c216546d839657a27cfc26b009a3e7aa35d55d0a651ade1988de10d6d126624c8324a45330341598c3e96572d1459d89a724522caa598cb3116ba2df491489aca8a3261c1598a5699a330a46688c06819b03341084f9f83da34740ed828f03fa09447cf541b808e471ca3e8109068d50568e393ffa7ea041c0848eaa9a071a649ee86268c670cc49c0842089bf568c26f863297c72f8c681539387f60fe406696548b1b16349c953f18cc60de462b8502a72722742a883e6a6b31574365941b08a94afe18e858d06014abe87b92891fe5494e46c88950c013d969238f649d9748845584ab5956a4afc8824ab587ae0f3c7c44a999df6018a545cecb1e2e00e49294997a84e41f419040239532265c545802315693f2e53f951105523f2a858c1a106720c026e0c299113a0a5c36f86d91082042cb134d2590820a6a1a2c2e705d20d140d381b297970d9c3654af38b8e1724579882306b22f2a56dcd251b8121ee43d94508d974fc43658ada9997332c63346758cea1ba2480c0c9120141e602e83fe9037206c63090789037318440d90b087e30fc49b65221882256f21bcc6d106f10b4e74282d297172b045c542df8d9e0b7a7bbc9812cc93b66b30936c9da74f642494c7ba24e0f2c7cc4c61a9a215ac9c94bb996ba2dac4d6945916f92d5e9ff91bc93cb27446148415282919d64b185d68bf71a4c2fd8674937f02944df898c93c3) (q (ReplayFast.packedGroup 6 0x4d642ee429380ea0a145028237106e333c46985a70512366c2b894810fe609cc135809d047a084c9fa81f329660c944d482931abd0c96a59839d0a4626a42ee855d0d961a0c9b0919e8527491cb20428985260a145028237106e15c466786610fe6234c192828909024094597933e85130d7496b832d073a0a22196c12d128211dcb03844a864b01d41428a05046e20dc66788d30ae21fcc11e8213065a148c1be8325089a491c5814325864a0fc21bec12d08e20c848de934b1f0d0cb603a8285140a08dc41b8ccf11a615c4a4087f30cc2164c196837d074a14cc0cd819d0eca2dcc1c983f108fa122ca43839a87e32cbc7c343939b160c84322895c86fb01d4142829304d2281411b8837199e234c19685712902198411e840308320e74292837d09f60e4c1ae832106ce4d8486c4393999e169c2cf823d042611c41ae836716e60ca419082e90fde04a40158d01242e526c7b292490ede1dac3e4875303c620c21bec661042616e41818b2f1eca36d45b98b0d137e4d84174936a865b11340968325938e5a1a149c28512122812142c0750e064ad403a85bf07260a1419685710cae21e424c4285850a50146cd827304d609c404e807507260cb438185bf100619442c7890f0fb63a2cb0a829305464a542ee918f03e65a1c374899f0bae10645848d5e85270cc4149832486e3417485082191e2d0c961819692852728548c79686850b0e4c4ba828504de099447a807507260cb438185bf0cee0a4c3248651121e1f6c9c285e709fa0c9415196871eaa0dc46ca894b18c238ba1b8c4190a660e940ce86e907e23e1a192c07507260a14132833111ea54dc181969311ea2854b43429391ea54dc19687030ae216e4b34929b249e0a642c182a3074a5a1c20c829306fa14f43498ea506490a4e38186ed0cce06744fd428580ea0e4c19687030b7e19dc40186490cae243c2f382850d5614bc59a819705260dc42269537128255f4094936d0056206c29387f086e30c0c09690252d250a4e38186ab0a5e065c149957d26da285499f4293860604b48128bb8850b01d41c9832d10061f6c2c786510cae1c0c2df830304ea4e14b0a824509fa378443d86e9050a0a8c2eb84191f0d0a16401865100ea1c0c1c9832d0fb60c0c32b961504ea091443d86e90b8a4e142df85710baa093c1488293025a0c74142854b06e10a4e401865100ea1c0c1c9832d0fb60c0c32b961504ea091443d86e90522093c14985c5270a13f46f086490cee16e41ce8525087e100c28f844308c6152c3e7443f80ea0e4c19688030fb6195c9c2852504ea194438183032c2a091443d86e9052609442ea84fd0b7e243c2b88bb9025a0134b3d843f162d21ee1b5886f054621ec5984803864e0e4e03a8703256a164c54f8273032a23642cd823700ea1c0c1c986a50bea17bc56d832087272a7c11e82730ae2164c0ca889500ea1c0c35885bf11b2366cb0a918f09fa166c11b85b906060c8475288030b8a0e4a49ac935161628021c9c393088a59ec5454b0b881232c2584c415162231c41a98c8e951723145288981126e17745ef8a8a926f256452d82b3126d2a7e03a96670b2620dc46c859b047a08dc03a87030b7e15c41908e3d153e1a942fa8adbac2e0c0254fc8370e062a7c8b98837153e5aac09687030b7e15c42c98e3d11b209d44019325050a2b6a45bc8b723390a161c985331f1e0a1256dccd11f0d2a7e38185bf0ae2164c44a8ea51c7a10641ce8d95153e09a43558297033614ba54fc70304ea1ac4b0a82510526149409688b7009a4672545c35318e129465858a1e91b712a446d498f8936263a526cbcb28c22b6a03ac075149a1964328859b063a0da44794a4d86420da438388f30c8a56ca525c4e319fd27865268bdb1496294206cc0d926d1276e10e82151ded242611e8b14916b36d443dc4631c5d20d609696868c6741141a545dda09e3c3c8d894708aab0dac51f4519a2d6152a221cf731e0e421a163c49300c504ae0ca941d013249e203ac075058e09cc0ca85550256110c32b87db2709110e1398195015602a4927929b22b6160c2c0959b074a03bc074919d063d01d634f8693058e09cc0ca812b04d6155403a8367069227ec8d588d880eb09cc0ca80ab015209ac2df8571088601d436f857f0bae22bc20d843f063a55e41d28391116a4afa03ac69f0d2609cc0ca85bf0ae23a943d880751be227ec6cc407584e60654349869f0ae216fc75286a5015602a4138809d08360e74a168c19063e19444a5890f03e6150c03a84710c01110e34f86930d4a09cc0ca80ab015209ac2df857106d6030c9638331270227ec00586df23662a2c077844312124574757444384e606549f8820506390b1e2aa812b0b7e15c475c80f529ee537c163883506b619a49d79257049e110c36786590d3e1a6494d8583083646bc24a92bb242611dc8c489e0888727eca7089da858f04ac07a840329be53dc75c85550b7e15c42dc830308360e7422186570cb219442c793cb0882171436c85d72666243c18e82c728aa0d44137826927020b943008633001e007c09484810a322a7c73d82af0bb918ce2f385c50cee1fb495d86331716149e40d83c70a4d18ce1a895d30c9218cc2408519153e39ec15792cc8c670d44181812d021a04a4226802b0c661fc440dd33f04463db23f8cc611ea1) (ReplayFast.packedGroup 6 0xb0c45d4aa59bd24a640998aa498b704b49ac4bb99772316a5efc1a517bd110ea028442949713bc5254cfd8cda4852658d1af25b5323e99992c08bf7169c2fd43438b6a0d0a643c4752aa9234e99988d298e307746c34c5783b6387a626c0ef1d5d30d636f8dbc88d711b42354c1983b2371a229c4531aad2fbe0ee8dce97bf065c11a495f88ca257a482c09312091b1e2bb86c697b71c048b04bc38ae20f12033c39d00cd2d3e2548b4e97730c546264ba3872221ea5c5d4ef03524e5a5b8cd792a3a0aaca8f4899906e22bc44c4b5f82a205547734b57a48e3d9a5a8c1fb0ead2cc653d8e22962b07ec14b4b118aa218fcabd48419082228c14d4a5d94ee4eac8a649e5a716081436f88c293c32c4411845df846245145d685df1615155651481cf17e90cb687483d71f050c2e1ce8400821335ec84740d981b216e403a81090aaa15e4138826511de0c2c19648efa4ea24fc44e47cfa4ea0d8a2aac555021201d450a93408aab042451444899af6418a1e2c5930ac10e4e740834c821320dc06c80750212073c2dc839307f229ec1e2439381b201d408482330eae56ca0e7ca5d18224b6436b86df0b561664752410981b201d42dc81cf04e209940f38109065b2fd453989a926ba0e4c7c184ef014a466c4e6410997ea0cc421092111f422fd489c90e504620424803817511de26641598ae88213433489c947d24824454084832b068e529a0e7cbf5065a113403a81cf078b084c4d48a4e839f03645fa81cd065a01d42448a73039e0944ad99503078a4c7499743c584d6090c58a81fd1f3e0f120e7c28104ea0cc4a1684212282401c83490cd039e4532244cbf501b20734196807527ea09d458a85c1049e4dc412885ab1b164fd441b95b32a060f1404093c9213a22443e743c58b8216ac1b58837048641442c988c710520a3c21088d91cee48c2196c0d900ea2fd4096832d04ca0f1419894b4878b108490892df19a24392196cbf500ea04b498982c996a208c20ffc9e12a4e50c44b640d983fe2814196807503fe1984a1a8837078a07a4138826503ce170ca4087f30b4e0b247d38c1106d208fc119875705fe1b3c06c88732966155206cc533032e4cec36580d9175a26a487042c983d22fd416491ad0d9643845a7823f19b1117e17d82f90d9e585a1e2c1ff199e16ac1e28075065a16e460883f913524c4a1fcc48917590f1603a832d03fe2fd41e28661106e0e8c4578c5907422c241fc89b0878b01d43309435106e333c45785ab07890b2616782c905990f1612182751b3650141678211078a1b2c9a08cd9169d0cb60ff8a0503fe333c2d58c59106e4fd403a832d04ea079ca25823306933e9c17c432d999e16ac2d38c590cc2465c5fa83490d9644dc1e58f9a83ff2cc403a85c10e0616e40ff8037142a255487090ed24ea55a4a2b86930cd214bc29590e91672066c201841908be33f4727829d290a0cb20ffc231166201d42e085bf106e07fc9a08593046609c413281e7138e27941988dc12d0e5a4a0ffc83713522d4453489c70336174c0ff4b51969e12a46684b4fa8a2298a598c0750b8216fc2dc883717ea2eb45148e3d0912297660881fb04a2099412182ff0102224a4f2c837046227942c989c693cb1c0c2dc8837025a279452e8b3127b22d3c201839316a20294254898696a33ea42338f56969f1c0c29585330d2606640ce960b0dd12cc65ab91c0962f080c17f448984622c2c37a8b0d09122c465cf831514852c3656e831514312c2ea738c0e9613401c8a6968f20d1292e27c8a4a960730d42518a669323405479a814f1321055e37e8377108a1e440c9815695b70da41748b72932341d479a9167132242b254fc4db09de2b92545cc3918162fbc52f8ce71745249620c8924950f277462382b3182504c6098835c94ff129c52b49b38b360a8a4d5c29125292216324888508264bcc0cd876513562dc420489b28197170ca1a866111a6032c0054a79858a227251fc99909de275a480d1a72a1a4e4a25cc90111661d92011c023097229e451284f9150e197c9914a01aaa656ca45dc8bb005100be0178d80938f1c0c44a9614932315b44c8463d83fa22a2097c63d025d270616f925280eb01d44dfc241006d261600889379ba615446ed490997864d1c6434185814a061245ac36b035e2f2c151833f1c2d21ee48083fe90e7120420c85230a4a13ec86c483195f209d240dca5d04610b2e1b382ca9007020499787f184a252a23e7c6cf1da51a0e6bd905c8c3b491c84745d7926e231219fc35d06ce0cfa1c9c39315d115562ae8b2f1f09149e4c289c1093a2cba1fdc90111620fea24cd5110c3a29fa221c8371b3622c2041c083006d10fea0d86ca87e30aa45d043ef8e064ae21c9cacb15ba28646738ad886fb18c4ae1433f83660cfc374432d825a14f4586432588ee2504225428987de502c4398ea4850b227497694a880eb01d4144828504e6599a142c28900ea06540e582850ae24ad4b46841f286a1fcca408dbb140a01f416d80f917c20e94453839b285e0c82149c46f27f50a2614282890cae4f02144c2850512166c149826f064a28fc15188b4864b166c1428554852701d4144859b0ca21c1414982a3050a23cc5e58e1685270a14144859b0aa90a26144827304d60a14502823d046e20dc66788d305264fd424094b3165e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d0417491dc8197032c2cd802304e603443558075019a2a841bd8ab4819b008c06880750d2a1a842e086ab0b7e1a9c065827304d209bc41b8a6d12c623640668331039e10842978bf5032e06640cd829b0dbe5734186888f243e55f46f49313204a175a066ca6d12c6033471381ed1a3a258c41b8ea5151e084423b918923da483c5979312819b20dc536828903da347406684192b024dfc7528a8f17ea11dc29384dc819b29b441b84212976258c75280cd08010346065859b01a112664c08a1c859311947fb40d1a78203420ffca6b14f903460ff80d10592008a0ffc07501a2008c1398269093229cc1bd8aa115224ca44d481ff066213ec447449980ea03440658213004609cc137849927ca1874232844d25d112665848a5d15420fe6238812c83ff26a40ff833112690dee41b8555135107feb5e8a8681a30dec09681ff0832198401180cb04de0dec03a8a6d03da347441b94751b160fe44129197039e0bcc17880d111e614a40d943f983fe1064011807506ba11341348f4107f107fe2268707004609a42108331286a032c137837b00ea29b40f68d1d0806084c13985b91b1607fc10882f311e507fe0f68d8b042247044f5896d2a4e07fc7b280a516510dee03a93c106f6008c1378231093233446038a5b062a4c4a24ccb4f10690dee011826f00ea4f0413485b9089a120426c837b083213ec1fcc0cb0426008c139826f06a216e441b94af093215541fc449996ae02942ed437b88420cc44e185df26250af685d835c839b143c28985151971032e0118269106e01d42b880cb0d4e16fc35086950a2e15c441b88ef2ad2515c1518ea52671032e01b8023039a281413480cb25e6066c38282bd052e0a8c164c5710fe609cc7c342bd8ae2333ca408af71ad107362b880230196073413987f30826285487d41cd819615c403a802304de0d8c0df87f3120248420dfc37b23e24a3a065c57100ea008c1398837140a06fc3828ccf0fe62bdc06582a3039906fe502857100ea008c13786610fe6355c21088990346066c0d481af18ea30ac3a3412fa47e0d72011c837004606fc15e8675025a20dc03a80230aee06fc2df868d0d3204bc24c82bd0aaa1a9433a86270aa217cc1b58da90baa3b6426782c921d22184a2648b5878e401233ac5bf15910af641b80230aee06fc2df868d0d3204bc15e849991ba18dc0c642bd837e04bc1b580230d321a34a2b412f804606fc2df8837116a20dc01181bf00ea0af434c85bf0d4a15dc0978bc30c2e17cc2fa91bd212a0664105c52f00c504be41b8023037e04bc03a82bd0d3216fc3528bf51786185c2f985ef04160e8c1d0852b2961082e41b868d0d322f0c2f785f30c2e16e4121820b1c92502c33a84031b52123c20c89eb0b8a126215ec1bf00ea008c34c868d05460af2564c5931e2504be564859b037e2c3456481e704e2008c34c85bf0d4a15dc41b8bc30466185c2f985f51c762fd4550812f0a5e067420c8d02825f2fd4588812f00c52c4635c93bc961b08f4564c1bf0b7e008c03a82a30d321a3441b82bd116b163c46e42bd92aa515a105c24328160e920dfc1bf0046166c9e041bf8046363c45a8837004615dc0df861511460dac56485c2837f06fc03a8023006e2c3415e8c410bea2c44151820b060a0d8c8708b551656091491e4b0d806e06fc0118577106e11349e08615286a0a8c2b08db5161922d69e08022837f008c6c7802304ca15dc0df93c10f8e003445a836b106e0644586c5a51593169c4a248b58aa2227410391d8837f008c13880750aee52043f985c32782169c15181bf0e0a2bdc0e6c30509b906fe0e689450ca6193c0d588b481bb06fc06e4a6d8746090a525c2fb17e922164398e6c897341cc25c8ac890e7292c58f8b2309c22c722eed1f9293d16369df850a8a3313b427c8ae6897313bc5ca448d961a08c2199c50720f64752011c0d9106e008c19985bf0b821c0403a8d808667163c2cd85710cc2333ca4087f318ae169c1998075091a4ecc38292f30c763a8c0cb8d6905464cec25c82711f0d12e6151803727b609d41b193f516ee2212246c59b097250dc2cd84b9066615c42c7866118ae333c01183a50a32120403a8271106e1f1c008848d01960c1415191f6891b18ec24685070b1a50645b245198b364a7a25cc59b066615c42c7866118ae1fcca40802304ea146422680471b3620dc69284b905464844b3e4333999e169c2b8858f0cc2315ca40859b00460e8c03a93db06664ecc38286390c763a8c4398d6905464a7c13a85dd06c64c045aa808f26750cce9ed83a30ae2163c3308c570fe6333c2cd88990842355c0d1819b035230ac1518c7526760ccc3a3929f22fa24e418290e08e8f0d8c748402380ea20dc01185bf0b824c7a28cca73142a357a011c0231b2a166c2b88d990b461d1c132804514da316c28c4747942a1d1a6ccc3a314da40942a547479abe59c43a34a6dad0e24968be8a5a804716e441b8661286a142c9d987050b363ed4b81863b0ae2316449280cb236e315c1518d9514da00dc284917d283224e401190f094db0e8cb43917d14da28d472784dc9b2b166c6ca495d92ba0e926cac5710cc250d462b929f270609d2594c6f50dde2ca26c3c5bf1b6136062c78d14871f0e3c99b4d57873a4d12680c6a51b1d33fe9cd8a228e3f1c7c00380709177) (ReplayFast.packedGroup 6 0x99486f90c901aa089c1b68089167639dc15ac36d044e01446b18283056a0fd43ba4e778466429272dc23318dd393e03a8e1f1c930124713c23d2419387e89a83d91f31384e2608de092a7053c2328952847708ec01b4e038106032a6f8cab906b22cea6edc65f06ae4a925f7ce8118ae2fbc1a74dd3877a007c5b34d078566341c0b34dcf97f24e446054dc78cca4a826deca5b04620c546034dbb9146579a6dac1950e0216442cb8dde9b330e7424a806286170c2c3b24d97a75210cc8aa40bb8176458a6cac27703e632626c7c2d717cd35f636797009ad706544c04d59819609fa682c69b0d1e29d47fc4cf7aa6a5262678d067079241ba65fc62107920f5487e45bd8ad216f20d8c1b10af6365a65ec54f0a8e45946be45298a525afa011c41f0045328e75c858c9793171c2e48bc885eb05b47a0874d03650b4e17a82d2990b0edc1864345868a2882568c5490a8a2b446e941cf8d4a073a63cd1d7276e4dda5bbd137078e44ea1ffcb7707fd31deab58efa93b7276c8fe472987521ca43dc866a98d70ea43354c3b8c7630ea62dc2af06220dda5efc6ef0b7617821ffc419071a282499883fe924f171c203892696ef10641c686d128d52d669758b53806e03d2592c03701f12c6e0748bdf1d550efe71b8eee8043156c01083be849b16841264a99a48a28a235fc2a90d7e1a02545ce971ad6356212ac279259209541ae4a4787aa5b824c8c45d089e453a479c6d1237106b62b885a9199e4a6c03a81ac91cb27b469b48b789f610bc472852f0dae54e2455c6e905d22dda41dc03127711fbea05907904211d863af81f6872f0e5c24a45fb890217ec23e417f837205fa176d3430baa0bb2317c83b28a6136c545458d8b360332095c6cf2a7d033603a80cd025a113409580f511ea084c13c841b235e10b69238f748677072cb1d42c78a021ad2095c12b046e0334023947d2af20c841808efb0d9e4accad9412ba82a03362cd80750256033411e827e825701d42c98599019a065411b823d015202ac13b82c706762e546ef88950642479436788930b1a31148d7862f02550cee163823d019a09dc3b085930b3208dc10987ef18020c8438388ab18b6113421686cb188a0cec1628c54915709dc661842d0d961574622861d08fe557c57c47ef832a1fba163c0cd0ec2164c2cc8195046e0b1c5ca8ddf06424794367858d0642065411b83a511e654922c6c0ab015203a4077839d116d0b1e0668761115655e411e8277015608dc19082c715f246bc992862f117d0b1e1909579047a09dc0ca8237074a23cc840858d058e5492479c395285e227a455c0cd0ec2065411b87ef873a3d0cad94761819a489c2c98599046e08f4109832100ea02ac20f8c0103962f840698277115650842d98b590d961d8484c8f0f209e43dc02888f28ec309dca1085b316b21b2c20e8195083e072c5f0889f013a4ad4a1789910dd61d843f78a62915709dc0ca861d117e33f42b047ef880e29f41548a468ec31d842518a9911562c9468287ef18f12a662038bc9055232123b0c761080e22ac58d8cf718ee1fbe0e08cf08ec32c046358cbf036e33c219dd2571722141a163d1e5049e1b7c36c8b9506022efc16840cd819a03d41ce841f0b361fba15ac1f705060ad43b040cd9b1e166c11b8321019a0d6c19d957916a62a6417482c696a749ec77d95b2867703a4077839d26c2578c031915d10fe227a066c59b1b1e08dc1338273015202ac1ae8707019a2d4c60095790676006c651806296a70c841ce8b52819b0c8411b93810156120428392d50d0a033465e8a131889363e0e5841f17c255e4600859b046e4cac19d47ef86424d84ad9433b84ce0c841ae833b069e1fbc0ee889e9ae310f428444c3890211f47de8507098610bc8e7441d8396031420e80f89abf45fc1e4917099470e54651494fa5ae161e2c3894e907720ec44c4d5785ca288241dd4532336295c5cf81c31075340e60791e1187d337e20d94e499472244acd4be397c6328a65ec0a90642224c5228eaa8cff19f433f91128cf7443c33d9110997338a46f04c939daa053c7294c8d9d9a0f6478f4b219642337a163d207058d316e8688502986f24fc9f44c1fa1662a825cac6d10db21aba4edc9db2b090c7e1b4831e96cb19a45acc7030d5d2d5e7ba82231da92d3e2c795eb12952cbe0288aa09657014c4794b298cd2370a1f8cc0707e230a2590d58f1919069e34d868f034d2c7e0ec806500512c36acd8b0c872706541c941b18a8a06c2588c195112a4e12393c727023d2c36ac5919c956f2ccc8e88ab6961357dc5904ac98ace53f2475c6d5183d146628c88ea9543384c0199444953f0abc56e4a87a316248a04bc4c9012d29ae365896c943b01d413c49818fb6370a4b6cfad1ae11c462b5871091e715b4af648ef9756311c1548c1291d72bb42778c4290ef21dc72d4899981e466c61f46db8db62d623a3ca9f0e8d20d644f94f68fd30d4c582474795ce138c61b4733913e03c233ad11321ba1fa47fd4621a48e416a30ec25704ed177e59d88ed1685176e3708c928baf4d842254555a2c646148c191290c1e434a294c3d50792409a219c01f08664272293d36111d513763998a5a899f07ec9a14401980e466c61342cb859632f21bdd6b50b5250241dd4289972613420c6c6430319073e2bb8620819b)) (q (ReplayFast.packedGroup 6 0x36243ad87a1042a1b540ce852f2c8e516c6c841ab833a1b5410a81ab0dce06bc37187ad067d085604e81a503561b9c0d786d5033a1b8c21f846904da300c01f82152c8e516c19f86771c5e0c7c2868e20842b0274234826d1806347410a843f034a591ca2d924688d310fc0d281ab0dc60dac234867d2c8e124ca9288f527b519f621f9647013a300c2b7803f063e150c0d2867d0dba08647388d4106563834a23941f1d8e0f2474e46dd88ae491a33ecd1d08d2027460188710eb61e842a181a51d7619f4a6c89bf1a5d19f67358e3f1a3a39542f6c2d71a1911a60d28e2f08c602742a184691806098c2f68e111c2e37e430782711c5517b60d28e2e88d30694717809d0a86384401f81df06ce0c7c70b94130eb21fd44a686770d9510fe04e8543034a10fc2f68c03007e1b747178e111c4a11a4a09875907aa1fd4715894d04e619f470b46dd90de069436e86e70daa1b8c1398c7c90df06944378e6d0daa1b743588bca90df1b540d286dd0d620dac4378be309f22b4a437c3d5079e0dac36a81a50dba1ac41b484ed09de33fc5778ad715fa339c59345ed8bda098c04e8543034a347436e83670daa0dac47a826d0d6221bc70a8e611c8e37fc71a867d05060cac5da486f84c634741b3836910de38bc7088df91c2e0b5c195867d189521be1318d1d06d2221416b886f05063834700867d195922161b582191c7219f4477486f86d20dac5d984ed175d17b6131809d0a8634741b3836b1c123904712828304da1b0c736443f84264a7c18fc213006e21ba0d2c31f04e2098c13686dd0daa06740d28047025a4f7c23a852f11d6134c21f8884863f17b41b48d4b063e020c06985ed1a3a027460195f51a3e0da4182431f8bda0da48ca8d1d06d60c7c32b89551a260a8c70a8e111a320b5c0aa8a2c92ab17b401b431f8bda0c7c1b582a312a92b2604182428bdb02741098ac90bda1174227804727de4a647594ac9889a17b255bc25105221b7c7db81e71185246ea278301015653da446c527088d1fee0618b2487133d9c76782231f05002e1c4844d0016106c2a391f911190e2604180d3073a11341c487fb1a2603bc1b181d9042603a48ae889f17ae31ec005841b083e1f3c9e997031236099c9638d691d3618ecabd91c92321246e13b91af111b35ec678400b871203a4077809d089a0e7420f84030106034c2b883e7286a198400593410ff6084c6898363177a31d48ae82090dfe056403c811b156d1fee9238ef320ca246c8384389810603a41ce841b01a60e24226839d0106034c3fd92471de64194564906e8ff715cc07480ef013a0e7420d841f0106084c3e78d1318f60d8c30d86150c9e194c0ec8611015202ac6c087fb046a32646ca835d208a16dc76f88a305ea22321c4c573285a0e2410987cf18f60d8c30a93e30ca62bdc00587b0871311349238ef320ca419c0198053287e01bc29a87170e160e2424283c720d611bc8364bc38b1a0c9a1f3c21f07ce09cc0ca89410902362c44f4a01921e0c9a1f3c075043e020c1f38a0105be0de45e187010e0603d4a7b94df073a106c24a8eaf2afa4db41864eaf832a23642c291e52a4a0cb25e1c21f14020de40ca85bf0ae2515435885510dba199c04194f724760c92500c3e7043e020c07a841b259651d490f830c87cf16fc2b8821f01060f9c350835b29ee4b2c4a084770252481c009909512c736045fa43e78b7e15c410f8083032a258ca2a8d810b2653dc1f34963843e0b7c0ca85bf0ae2020c38094f708ee0f9c2c9955f28b90f9e2b8924f1f89087e10f807507ce0e74355869f0ae21a4c4b181950a0216fc46c8d8114010f9e355869f0ae2087c3498963032a140404185bf11b2360493a807d01ea55e413580a90e922804a05957507cd18be5fa8a291d4a07ecac0421f8d56065434f8693089a16fc2e0862f00ea36040419457043e3ae404e82710bd918be03a85c10b7e3abc35581950d3e13fc28085b9010636041218bc304e2573c132955329ee100c9c08fb917ea54943174eaf80ea3abc0418243073a573a766ced303563312757c0750d5606542b8858327a64a6c9ed8d869d47053c5974e97832a3a14168834518be4c9a1a2c5f906893a46249839a85a706cc1a682d30dd13a2e62f92509d03564455c4e7b800a013c1258281041939de36782e9059520be9b2882e8c1b17a43064e4f8e02476a6e0d40f091d31ee2c28362976311b45d848838b3608c2093c225024d20c6069889f009e57b23bac40714650fd62b68031044a078a10cc8831e4220c48968775214a01441fa9061043215bc63d90de9107220c0418831225a0f041e991270f7a3e6263dc0db2bd920c686f883107463c82418c8311b8244d2418c775214a20c463d828304d6432263dc775214a0fd483088710ea61d7c10a93f31c9d20c67cc877507ea31ec1eb91330b52333c35588309c9f0e748914e1f80a65b3a6e0c3f520c2088c018856903c61d6c3d092471b8211340968ffe8eeb1dd4441c8831ffd37061fa90610ade534a441c3f5110641823bac7751e42358e11c80368eeb0fd483090df04460ec61d8924687eb0fd4137826d1c3d0fd688e8e4f222e0fd47cc804904c6437c864836d296e15d48f38233214a0a0c5cf8f211c9e445c86f836d1b824fdc7ff43f587ea52dc79043f5a23a393c88b83d9226a) (q (ReplayFast.packedGroup 6 0x40c41ef83eb2802252c80f832324ea3f9a191c21d070e522c70f4247847a479c0ea824504f5075611e91e711ea03ec7b094b71dd63694713800f001a09847fd8fed19de0f4c1eb903120760e746fa901f03aa3f9c4bb8dd7252a379c3f684c91cbe49b20eac0d5043a15f4a468e1e82ef035406d8fc681f708f40bb81d50bd62ec4b1c879b0c9203ec5d7832283ab08f48f381d5048e31ea2e8d29110f227d46824247847a389c32b802b02ee52dc8f385d10aea09ec3b09275048d1d8687a81751f1917469468f38848f0aec123817515f225b2123c14f02023df42328051043a17420eac23d23ce07544ba8fce83ab098411e94b7279e389c015800f001a479c10c8f530ec24a5419881d5054a0eea10cc23d12e905de713802b047a479c2ba94b7048e24dc10c8f1f1f2e300c32b846502ee098489890c70d525abc0e980890c4611bc2f3912f020635d4890839d07a644aa49bc23d296e4f3c713802b002200348f389371896098463e8fcf0ec23d4a63ed46506b623523b0c14f217a444c86a846500a2035410e8b2f00da14d43b087169897312c60f8c7ba2da05d47e74c1f91aa1a6c3479038848f08f47138011001a479ca5b824706a205d46018edd29b224dc3d18f7d0e42014446f8be5843a3e32123c23d1c4e004400691e7296e091c2338c031e723ecc2b58937029e42bc59780d521e9091e11e91e7296e091c2338f1f1f2e43740a7856b01aa0f4c550912b00a60e74890424784c208f4a5b8e27002200348f3893717ca3b7478a8f0b1e0a4b840448bb107a61e6c7a4876b0e160e741238f3d065225449038f4c97cb389c0068011047a24dc8f394b7183e02945f24c1fa34a3df4a6c8051043a25ba5f2c14f08ce2f947be856b165d2f960a784670ad6307c233856b07a60e745f24c6f80a64ac262dc3e923f11c4601e846d0e2115f6029857d043a07da62bc0492416024c20e80ac9897312c0bc81751f99312e7d9817722d1300e88d81751f2d2f967a48ea3216d2f8e0dd8d44810b020c04247118e2253425e5c4c12c3e374a5dec61b13012ed60ca85070a061f6c30d821f1b852c4e2778b1297671bd42f147cb8ac222545b986b283cb15a43e5875d03c92ebe16a82be973b4ffc5ce471f807634b49f3871f0eb52e8e9ff918e972f4b240564b878a461a6c2854713829e1c4a5a6c36d14ad18363ac87f50eb600ec2f4928b0c192d260ca8e8a843f1a9410f4b2783b636ea584c0331c092c1e0e08c5a95af0d9c76f4a4787a2291a219c0110865006e00d8ad695a71544569473d8e061cf2320c6df1ced0e5e320839681930324ad44997a922265a57bc35126b1055e157815682d30da40b447cf84261f3a1fdc04107f52bc60ca8f6a95df0d9c8cf45e59f56179256bc00d1745210699988408c6706543194ad38a922d32526c19d282928b60ca8dde911315cc44449c788ca159cb248aa081a3107c06846ed91ba2e5a372c1cb0dd91a1e27886fb02c2197437285d90d0d255630d8b96929b13eca8a491584fe09a413a481d8d4e1a9480c473d8cce2f92360c283214d0f96a5c802882ff02dc0b083a902fe1cf43dc87d307ca1b0440e4405961210442028b06878b16641e24829836e06e40dd898884d3020c134841f105123ae2c6831c84d3020c134882984d603d2134c5ab04d2333a358c44d122909a613288eb0b8209a437380830836539435895690b1a29b2358c0751f6909a604181db0b5623ac13585c1129a255413482651d721634a7b94df048620a42c28c5708360f9c8d786b10d9e3662358c6b1151e37324aac7010c6e196c0418ca2929b170413585ab03b600dc75c894d0b1e36c24a6c0370b8209944a683270f9d25362e0826b006e53dc5c3891524d255d462b492b9be22d22475c08300ea16ac0ed8af10d1a1a64132826b01ea3ae44fd88d911ba24fc6d48cdf048523460618c8e910b030c4524871a8ea31c233fd27d125519ee2269362856b09fc9308278835b06b481f82b507b23d8a15ac67b1dda21c47ee82b5035a40fc2b38dab07a20f241ea9033205640f4442837f0f461c844688233047a19fa468c67b1dda21c48f38fdc919f08f46374885889a1b8cb3d48719ffa06b481f8dab07a2088c81983d9248e3d8c1e4844d2cf6409481586e3a7fa13042ab8095089252f44f6467f9fd2381480742b5806619fa0d6c075201e0ad40d68fdd0ade032c06980831dda05543aa42b5835a3f747fe82230cfd06b603a86e3201e19ec776857903ae36ac1e583d7205640f43f986930d3e0ad44fd81ac90df47a446744b180e612c43e8871c9077084c90646e384e23d8a36ec155044a20ea33fc67b1dd919f610980368cf719eca5b8fdc8cf700dc7fe82391fd221c43a9875f042619ec81f867d1ec609ac7f7828327e60e84810467d87460f4c819467b87460f4481942b584e20994119826f1ffa3d8c7f78fe9203a035404482b48cf316a426094cf2c3e007c2248b670a921a7c3f9455586ba2fd4365913888d321cc2aa443f8cf219fc33d433f87aa43fa18fd0e9078e438a10acc35086506be2e78dc6835749d44fa8e3a834b3ed4b8185b70c6e1804468419d813a067460181a50f7a0dac13889a91c560f2470c41a5842a1b5495a419d833a06ac0ca81df042a06941b493cf064209042cb8591025a271c526419d834a) (ReplayFast.packedGroup 6 0xe8c16e4045847e011215dcff305963f5c15d802d20360f241ec90131eb2024c8f3823327f226a2165cff304460224016901b12fa491c1ec83d507920f4480b844d1eb2406480986e320290aee7f982bb005a406c1658ee52d0a0b761e8901485970aec01682771fae406c2b380d307a2088c80a95ef202250041e49012857700b480d82bb05ba0b2c016901b01520f541e49019202637d46e1968d25a90b7604480831dca15d416581ad005a406c2b380d305ae3f8c0288ff3043a0f441ec943f202a0f541e48f59089a115c80c90130dc6405a165cff30af60b2c0418ee505ae3f8c028821d05ba08f48008bf505aa020c77280d3005a406c1e8901526f632d41ce901085bb020c77280d3005a406c1e890150ace107c358943e85af08cc93a42cb8b3615ec016901b2dc60aee1ec8f588517020cae742898fda4b1a016c0cb01063b940168ff3044e01d4800402d8196020c772828b2022014c1448f59005a034c03787210f46032c14489150af23d640418ee527d60f5ca6c87f3103a06b2145c0cb0512020c1ce80f48513032c0418ee501a609c47f98fd7044615bc03a875502aa400209bc1fd026e0c44123c92b062a220a0feca6706b2286209bd5c50d960d4409b8359143207f4adf80c32982093c417825b05360a5c572833105761b640f68adf069a007414287832a16091a142c0c3049e0a5c45081fb015600dca6f41fd86b228640e095c505521724493876315be0b2c9694137ab8a1b2c1a88aed026e06ec0fe96350f2a1e343f387bf24120a1414495bf05ba5064122828b05ad0b7661e950f05af3084165c08308390a2606194c1049e20bc12d8297187a37ac19882e5269e30820fed5c50d960abc477892b0186093c58a4137ab8a1b2c1a88195026e0abc477892b018607be127829b052e07f436c816523e60d3209bc24714ce04dc57681bb2b8a1b2c1a896350f221e543c087e7050a07bc061824f105e0a5c15d81ed05b907be57681bb2b8a58d43c692090f2a1efc36583512b7e07bc1448c210516543c122941918790a260e594f2850b4b4c28c845a83df091c495831d0f6207ba123cad917d20d645fb4215849e0a120ffc2b3261d06961ad8b648347093c1a381a3105d05960ca824f04b60d3413a816503ce00a40fe94a880cf0e8c033410ba592583c13f40bb84da075c02488a70216068c0618263068e392405d80e7018a03a405f812d034a55bc959833b0d9e1b2c95b855517ea432c89e90e10bb2259c3608ba6834b11340858263068e043402481d710ee447c03f81e903fe01fc43b844d034a482c27f86cb1e6a44648b391390bd625a20d2c1a5042a54920ffc6b5051211a205dc1d70092229c086810b018a03a405f819b034609b4131812d08ea14b45c982890e8e21dc05d41f99f5e2c7a0f9c2ab016a24b20e8ce81145506762b6871e82f72ee40ff8a96823f20a44cd8498811307e468e836706d2022408f809d033a07442a181f31bf23844191832b1b1e385208fc08902f64872044c08906ce0dac08f824726122a2a123c11f02f705ec065411f83f202740ce81d10a8607cc1918d1d023e37f42f68dfe83f3022468e836906d6385c0fc809d033a07442a181f31c0238e419182830e32391a0fcc08902f6354c1ec80cb1cdd074604e819d198d047e68e828306ce0dac30486c31c6902260fc808903e602740bd80cb06ce0dac1234089823e07e468e86e70daa0da4136817b070e0b5c13782610a6e150ca0b83d9059652dc6d28ec71a72382c07e846d0112074229bcd4f07b2390a1c3c32304de354216bcd1d06d20dac16b89ba823f07e408f809d070e4872191c23d279d047e08f8d4c83f306740fc8d4d064638ac1c3c3d70796389470c86ab18b10c8e0fc819d2431091e13c941d151507e60ce817b06d626a20bdc0831d71047e13681f281f7161470e40d7829a2522053cf8d01ae441a036d3cd00225192004d6e304f50016a5b80051e2a08f407d8ab9153e2ba2002c17b01f6389c01588f5001201b410c800501aa19d2036c009047a4f3c0bd80fb1c4e00ac8f3806d014e444c60f860680db389c0088009047a05ec07d802b23ce01b4053c0d5000901b62b5871307a6442c88385530c0e13048eb85ff073a175a004c009047a05ec07d8e27005600448f38f7d17ca0144232814f11be25fc38b871d0a6a15ac3af87351f9e07e408f82d5020258047cb400982f603ec713800d047a479c4b0897705aa00247cb814f08ca040437b8539100d0026713802b01f605ec1238005829e1194004806d000a001c39380a680131c7438d87350e4a002408f4247847a389c006802b01f605ec1e989770b0a479c06a80a1029e119412386f7023e14dc29d87310e121dac0298e7b218643e488394010aa5091e08090dc82f708f4713800f23ce23d42ba94b71dd63d841238e27001a08f447a817b1fce4a5414091e71ec252dc77580fb0056003c7f680891ff60cc406a80a70e4633bc3b583bb0b3e092a0bdc8f502f608640d642479ff603541eb8323207505ee47a823d0ad6180ca5b8eeb00a2479c7b08ffb262e035410e943e81f708f48f388f5296e03ec7758f6102f603547fd41d58aea08f40eb86570ba105ee47a80fb047a479c7b081d5203605ec81d94b71dd6389c0078575048e3fb47fd83239b4a33bc1e991af1bea)))) (q (q (ReplayFast.packedGroup 6 0x32bc48c8cc08f4b216c1eb88668ea7118c03746dd80de09ac13886dd10da37ec6db80cb01da346c01888090ea61e940458e1b0e2b2a74a1646dd8dba032a387c705125d1b7636e85150a22143c54e870f083e3302387c26b0dba2a741398571015602a4a0c841f032a145428781cd19922c146408c6d073a224424882a906a6232c94c932d03191b76139827104d6143c431885f1072020c4348223006207843a987a501162154a169407083a5064558439bad9a040c387406f8736378c0378ec9109a0e8c1ce8d3f1d1201d42b780530dba398a1cdc06f1d92213428a85110a1e0994065826f153a107c7398cc1283231b43f48c8080df0e6c6f181d707b235cc1e4806f1d3d0e6e467839b1c6115a628a85131c890e6e42683c91d3e1c542b4822307363a241f4920b07aa3b14260897d1d792a8e11181e28e2b34fc38a88cf87b235ca38ac84d01da0f242218e9e873700fc28a85130446014c0f19425070901be131806f296e34fa037c84d1c620f547628e0f0092024ca6e80ad01a64b1c077806f1d120fa462d80970a9e20a402f8891073501be01985150a26014c1c287af0e2a1c842be806f1bee089c4678e62953b106c0654a49860a21ac5144a1fad1224ce1ce80d580b2248c7d280d51ece491c4be846308ca3e8c7d48ccd1ead0356900891b01aa15bc1ec95ef227d246e1ec906e8faf16ec61946ed82ce561ca51454b838a5a7a1cccc4f0a960a0409d4209884612f20e4c07504fd063609d81c9031a5a345e785ed180e0c7448d8a490622313c5e880af09422f3410483990fae2f121ccc083083630ac1cc80f307c304fc44f418d827624cc0c68bce839304ec0e483e117a507262f6813b03925434524968d26c2395a1f0c5ed02760724a868a4909464d845e641c98bda04ec52481c917a60c9c25187571799072660385ed0276313c48d8a4906222f4464887950f7e5a345e781c92336128426c8bcd24b63bec9b09517237a2f141c08c530b8e0f841d392d6839304ecb468bcf08222f420c6c13b031a5a345e9418d9236301c09d8a49062207042f68c4f17a2128c5e6931107fe2f544938bc48277287c2f6891b0276063420d83310baa00dc5a991a7159a098c6f081bf0cce3a6c193418d8186175497b8331006e10742018b53234e2b3413382631bc2199c74d8b7f064e497c91089b4827717b401b921b081617b401b921b184e30a448d8c070bda00dc90d8a5b062207240968a1f015e0abc54e84d909be199c8be8327063a1c0451b818d0b8a173c09d86ec943f17b401b921b1852309c671891b180e0abc54e8aa3143e0d644194a9d9236301c15783110822466a48dc5ed167d10f6014843d1add07260e481c115391f9e3f38a5a8bdb2e8460385ed06a207bc570835317f51f9e1838bea8bdb166c6038ba10bda07ec0f692270fcd17b60578ba123ca14ec36f85ed0642020c48d858d0b324e3a2f6cba101860a5c1348dbd0bda098413190ce8bdb030c8f285ed052d103652d8231081a2faa3f3d20f2ba654444bd87950fce2e745898c5d081a3382589c4ab1626116a5ceca9d143e13bc22d49498dd2199c4a44b7d8dde4eb25b9d6f518452cf6041921a8eb31be440a8be28a1b3c3482690ed006215b428681e321ce1d648eb87f516792d764e88c29180e31fc60a417d96d62df45ae8c7f1359052e0a5814d02f92d9e5b383d307b242da5b3cf7d07a23dea044c08917952d3e0448b9c8dc7022437148eb811223aa3e5c0890f95075604481d49637022474b42d381120b4a33cc0890cf1286e0448a1a962b02245e141b1811206c2587c0891a09073e04481ce95cb022458d4ad1811237021dfc089077d0bd604482f489870224261458d81121632066c089019922ae04488aa868b02241a2451b8112146a472c08911c90bb604482ec957702248234ab781122d3a54fc0891b0d2a6e0449270952f02246cf4a8f811240e2545c089244929d604491ba94cb022463a4a47811246824fdc089161d27b60448e789113022444449c7811232621dec089077926ee044915c9337022474242a581120a924b4c0891cc9252e0448e3692930224641494581124f7242cc08910b124de0449042925b02248bb48ef81123312470c0891cbd235e0448c4c91430224814488381123ac243cc0891f8120be0448ca690530224755481d811236c23f8c08917ad1476044851c80bf022402f4787811223823c1c08916e51d860448b668e6b022455d473181122a6a393c08914e91c960448a648bf302242fc4723811227b238fc08912951c760448944846b022411a46e981121ba20d9c08903651c6604192728e274e2421796748e13086c78046f783961c1a373c08903b6329236ad2550da70224ac08a8e8d87228c96346c19e5e087485546b181122e8a33ac14f138d18f6954924720ed14ee007853a8c130c548f145ed81063eda19ac7910f1a1e043c3833505c1175e11781e903ce08520f7c0c3266607ba2e8c0c3266630440fd8f5b04a2479403b8ab68aab165c68a45438c7e0f1229dc01f0fe114de31e88d689e313c43694499886611a66b88492870f004416192b686d702244fd4369ab7e2e7a1b3c46308ca06b2195c22f15a21f1a191c0890ae61a9490194810b4e25149e042dda81646f494042cb948e45d41e3918285770aec772802d2036) (q (ReplayFast.packedGroup 6 0x42118def11f22c2472641cd8ad21c2c3cd80030072000475a94d3169e3672076cda31be623e458481cc81d700e46988d350dc634a2050c6e32c8e108a03bc2710071000e28a85110a26113c03b8429084e000c07640778a2a144c3e287a70e1a1e7c1c183850a6a205a01cc0a107160e6c03b80390a2a1444289844f01d610a421380ed800e14e48e2838481d70e2c1cd80a1089e01dc01c85150a261f143d3870d0f3e4d441c140a187160e6c00086dd01d60c3c0508525078e03b46ce846500de0e7a1e3c4c1012a23921cdc6dd014201dc20f80cb07b23a1a187c0a10dba107c26540eb87d201dc1e583d91d321b7405080010d4a0342050c5110a1e028458e851519821b7403b841b08c1028603b80a1014a0f641e380ed0002144c28780eb106e15dc50380cb071a0c3c6d384c1075e10dc4ff8573101103ae03b80a107b20f1c07685150a1e11445498083073603ac3648da681d703ac000445188361b721cdc07707b20f2c0768d931d3205d408e8e671af609bc6e540a18dba14542878b050142106c4d140a180ee143c1ec8515160a226c2898b19078e03b436e803901a6028418780cb071a13046d38eb71d0e10dc1cd805308a115de28a850f160a02944fb43c78dba132c20d80ed00ee14542878b0515260f1c1eb811d1b45132e06587a4878f03b428a850f10c611e465740ed80ee000407683c709960f2c1ec83e91d321a9428544cb81da000423a83e980ee0f2c1eb8e92878f03b436e841f061f01dc1e583d901963a620e6c45d1cb103b607681cd0f4909f645b86cf078d0736076800104fa11cc00081cd0db909f600086dd0b52073c2bb80ed04fa17cc92c93d50e26132c266819511de0facadc9481001e2a9213ec0010dba03b40e6ca9d0399073e2bb86990b8507362d485771db2170a076c6dd01da10640768001199a11d403b85110a26143c0e68ce919aa0f641d792030f55073636e80ed07d20fac0008ccd08ea01dc596830f0d9e1b5c64381cf032a0f6436e83eb000214442878eb70ae6113c76683af19b903b60008ccd08ea07341c580ed0a1e14546758cae81db000423a8ccd07161b740e691af165a0c3c24885ef27a2321c0d480ed04f90e2e1ce86dc839b1b7403b838b03991eae2278eb68f4b01dc1ec83d71d811d46329891117360dac46e471388e617cc48946dd80ee00041ec88570aee1e9435283cb0fe62152230c0a5141d0f1e366871287171454289841f08322c0405289f281db012c23a8525143503ae2bb923680ef01dc6aa839d10b501de03b8d43000203b4226845d089e359c6b285f31b42356c1e480ea81db03b4385879b0f561e9c03b8d43000214442898d911a8e012c9ef8d65084e10a429c800306fd03b603b8d43071615a46a48d0b04721c6203bc077007a03b4226800108de3594b6687a70f3e0c8c6b6856706fd03b607680779ace118442d83a3073a01da076c46510b603b41d18d0a83cb36b429186e881db0004289850f0f9a053c6b284af0be61f443cf94d30ace03ae3a88d6c80ef342c6aa806f8a26143c0a78dd90ad1000607680010dba232c037807707aa1ef41e38e9880ef000446580ed00de1b7476083c90f7a3a4a037c00100ee01bc0f286dd1b460f546d34077800201dc0758d3480ef01dc36e83d508a30e8c69d40ed8002114440080770dba03b2400c84d0106342a228c00108a201dc03794d90f361c2c2b483d5073a3a0a228c6dd00de38b4a6c84510f4605543ae8e5d000a37741118db881db03b440048cb909a1b746b683d51acd200669a83d51a7512b60c682811641108e6d383c91b250006075800100ee108c526880100de231c2568d2903ca364a463c033007a343a256c06f08c6144c28796d929a21e7c3e884ad0c96231c0f28d9d1b0a4ff42c682a4884703ac0008801084634a43de88c79a1e01bc231803d00ee144c2878bb12db21e6c3cf8d310e161f4426093fd095a482c32583e91a42349c1c58d17046e0a92211c07700de00cca6c81e50f365b6438585690846231c6c98d3d1b39231e3de96ee900301bc36e8801006607941e496d92db5200636e83c91a75114623185130a1e1e74a6c44239cea1ef46c64001909a01bc0008d4303ca03ac68541e588da144c28796d329b10006426800107f23592075c3a300ed0006426807700de108c00040e788e2224203bc06f00ee119c02b884d10b601dc463806f08a2591c4274077918e01bc36e8857109a216c03b885f01ce213c1e4885509824ff42ab92672d1e015a073c03f03ca5b5a03bc8c7109a216c36e885700de01dc434803301ce5b6442740e78092144428783c904c6215404984c127fa02b462b85ad258e2f7467d886d0552327203bc84d10b601bc36e88571196015c400884f03ae0f2442a80930886039c07580370e4601da400d6d70f8620048e1826d1071232e426885b00921b749fa80bb01d608d2463c6dd10ae0f54433484d909a1b741ec885691230434a6648638a2a143c0e6842f195d0e2e28a85130715213636e83d900720e7474386dd00de118ca68879b07461c2c2b48d3a8ea70e7473f439f874634c2000c5150a26359422b96d92dae000401987c51a161c341cf83851aa91b7636e87530fd32d6406547538ea61b743f44809918e4e723f4c5150a22143c065808308360e7420f94f7039a) (ReplayFast.packedGroup 6 0x32c06886f7127a15dc041841d01ea55e45f0889f093225722bbc0cb01a2125a245d2b501950b76940848b05b90f0e66591690786457a288c93f24ea2342287c64b0d05132e4f6820e891f298c2dd8a6687af29042dd8a3c879f0e7424743cb96c649520d6c3590ffd008e7f880231faa143c8068e0309963b8a011c3cf200e143c80685710a223d5c7018cf507ae075c1e590050b523164901826f0cee1a7c34981ad0aee0dac46c839d0196008c2f394f7043e31842f28aa68aef0f3c80383d70a1e4034226867917091446287900d0a223f547018ee31fe2132e265850f201a0f5c923844d1a023392288c5770a1f17e467a8ee3079e401c1ec8f57099a3fc44b58fd50a1e1e6c3af839d2006479c1198fe10afa14421ebc5b11eae0f5c80545f9879e0e8c80345b1a01616c480583cf200e2a74a1688b48b630f5480644c584e21fa21e9ccd70ca613121e7c5b11faa0f4c7ab8ff107a240347018ee30996491c1e083cf200a402c2d493fd0d7116c61e98f5707a215de138900c8ad31a6437445158a764fe2289d55f212914461318fea8a1f159c1bf84cd889a0f641e483d507a23d5c802900b200e1b8c35c44cb8446089c7ea44c58c9e252c00144358aae0434238843502de34448bc44af8d82086c1138f04893f0f247934461ad322fd2228c68f0d361ba221ec7010c361f6c1f386ac886f111c3ab91d6885309a496344239e5e4804a9443f389a604cc62088cc87d3163412143e1889a25a4b3d43c7a9ee050c1f0434585364a521a0c8d324c90776a0e917883ab49fc1ae41a78dd223341de417787aa0f4484540a782ee029a0cbc5f925c505a61188ae7093e2b8a060c223043a3f4205fc24f135101b62b9814b017e01b42fa866929062344168801f267a09dc03685f50cd20b440088e2680db052c060870100da065c19385f50c4e1a6c0ee83c515d657fa060c0bf02961acc0ea808304ee17d40ee8657151e4fa41b5832105b63c4c2d786e8817f01b40cb814b0bea077434c868d04d20d3445788aa80db052c2fa83c700da1a643468269068a2a5c1748adb2ae21ba2036c5f5029607740368ac5133627ec6ab82e905ce19a40d98169068205b406094df017e471c02496e3161a0c6c313839f07d2069c262892c87d317d418d8627029623cc23791bd2b65030645e8036817f052c2fa806d13f62b1417381b3068209da036c5f5078e052c0ee80c1017e03140368e4901d202ac44f8277235e51f407e865706420c9c31382e90586084c226833b164e4cf4374869b212214a40c58ab1046212ac6bb406d8182052c48a827b00da195c190832703ce22fa036c14b122a08f403643c791a2030c6ab434583ba22cc0628344873f1c0cb06438b803e0b0c12f42db85d20bcc121414b8716052a166d2331dd1052e2fa835b05a2043c00f86a92cee0b34412869d0d4e1a440ee83c7146e07343138cbd05e615ec1f4814b10520e7c8f582da87d30ad49a1888f22f10f1e2b985f506b60b4400f86a9240e209435381dd11663ab41cfc5f505a2043c00c82cd240e46f4412814b1052020c4ae439b822e481c446894f08910e2e1ad947b24f50e0e2cd93e882970d6c2fa95f0824f45fc846914b2062049c7a440af850202bc45140e59942039425084ab19350006000814a861f00041f9426b80021caa0e6c69d0d221ba201fc03f214503b638e8a7481d703ac88383cf221d03ae1e892bc81433fd41e48ffa811731c495b40778662223a037cdaf1451015e903910c8073106c8fc40038ae61c9c2b0400180ae000c000839d10bd00060508001007a1194289850f029e12bc3e8879f06fe159c01c8003073a09c442b40578006015c037839d10d101be0008465029e022a02bc3a10007000c02b8d270746212a02bc0030002119401e85130a1e053c04584af1b8a1f443cf837f0ace01dc7434001800203ac02b40018002015e0018d8d073a015a000c00100de36443cd87c30072144428980ed109e10a407e91c681db00040018d910f361f0c3a985110a2610a407e91c700710286050800301da0e8442540ed874602860018869073a349a045c5130a1e1e746c840018072000c00085150a22022c425885f0ae6160c0eb826d074223d49fa883910d221b40508c01025a0db40aa8a8314fa11d443740a190ca022e526803880df0004227845d27de3ad2001c3810142000c42b8e030749000e00180a10746022c69d80eb1b4e119403740eb800200e402393de8117032c54e841f1929000e05080030072213c75b80eb1a6215a43d487b301da3a3c045826b1c0d03b638a803881d7000c1d1884e8143028407583c910aa00e4041844281d70e8c050c0eb0142159c1ea844d0006000407688c706fe1e6c38585691a6211bc69a40ed800211d42398eb481d7000c000884f10d2159c1e485f30ad22154385879b29a60f5402b8da110cd028600183c901420f5407540a18792159c2dc8003070200e400080330ad21c2c3cd837f07aa03b40ec80a11d1e3ad4a69809329ba37d46ce93010e3a011c20f8d2315550286076858503b215a4385879b000215cc01c85f30ac2534c05080010be6076401c8e931b46024c2d8804724b24f54980843d099a03bc3f840ed806615a4385879b06fe1ebc390803900020734a69830f0dc603b2187c5690e161e6ca6987af0e42))) (q (ReplayFast.packedGroup 6 0x4d40f681d9236601840148d63089a166c01781fb0462079431882e10efe202c3c68213004600ec0f0875b0e6e066407e813f14d217940a38121130e298c53381ff14ad051e09a863105c21dfc405878d0046051c37a968f274d051e6078c47002a2ba207ec03b03c2051c07e81111aee124c0fac6f5274e053c2b6860d1e5507965298bf303ca128c5f641e597d2066409f85e522fa0acc4e4402f8466084c6b180f1236600a40118061035206640d0858503b21c9416a8145027a0bc4399934b1e1a435c826802f21d9073e09e873281e315cc8d98029004601840d48199034207640788145027e47644b087e310f2084c45285e50bea17cc2d88cfd0bce163c2268617071103c62b98061035206640d0813503da03c48ec8879114a17c40e787270e3a1bac301823106fa1934405877f05c22fb42518a52839f0184078814723b215cc0d481a1033221e44528d3312c246cc1488745039e113421c8388839f46cc0cc806101e247640d08879028e0444140821312c200a435c81e5031a3342078c573005201848d981a10b0a076409e80f1068a07d41199295015e0b5c30a86b9039d07d68d980290d7207d40e7ca5b1ac645f41cc81fb039d07d62b985a50da246cc2c281d903ea34522d2c029236649d410981fb1426179a0fac2f1005206842d285af1d2a09dc0fa8478868b17cca06846f089615842d68caa81e30bdc09e857300c246cc0d48199034216140ec80f10be65034237882f0896113432986c71956315414d820d042608cc7d28a4f113e4d2a078c3450b4e04f4014806123660764078889f0ba2084c0fd89a90bcd17462b9865324e903c66b1802900c246cc0d481990b0a013407888a90b6208322d3c5730ca60b5a1a2c2f70dd216140ec80030b6606841788e950ae622542d3834506ba09da1c4c35d0d9612221a2c061035208cc1a241e5a09a0ecc92341ab88320792014d1b30ba21c640d481990052012c02380f101961c64083c27901ab01644919689280203541c492010446246a014c1d9020e018401491b30ba2161410782f1252a06a40cc8251035615c42ba85f904f118be6788223084506ae94a88a90b9e1b440ec8585041e06ac68a8a1a8bf7024c06593028ba3174408380610bf3076402394750051179e8268861248d179644f95e88ba3066411c81a901e208cc8d985b18426032c50f458f9b0652b4159953c8afb02bc14d4579a1de0f2487a45138a26140423c8a69033249a4a9b80d1262220dc30f8895073e052c30d870304fa0ffc226857926c219148e08301148e0c9c1178213248e42422bccbf5064215de7d2920b2285144eb55850104fa0ffc0688a4d28ea0ee48bc44d797ea0c84011427d89f609f2268ca6316a230cc2cd96f48927128c619443b903217421d6c70110e90e4e26984d10db2024cb758b9284eb22e4193413b861a01d4065813b286a24f41348083005a034413a82710af209bca6f87f3072632ac365887321e63cdc89d822702aa0c8e2cd8a2a84eb032c04182750aee0c3403a813b286a24f43308269005a0d742b8839d115e41143f98cab1cd2149c38e8323064a04b213ac02d0276032c3308075061a24f41348ccf115e169c38e8274861b04ec06593c1061a03443838075286a24f43308269010600b42b88a05115e1fcc442827504e2537c5788cab290a1b2c4398fcb21e509d613a8a4d06471204191430d8196020c2bb827304de034409d870700ea50d449e866104d200b42b88a05115e1fcc361830d04864cfc5fa8bef2d32549209dc07502750d3e09e8834827716fc06585c101062a74016813b04e61a5435086a729ee0d3c240847712820daca3a81290a26487c009896306190d3e09d86a7019600b40968323810640940c68281039f0fc4492413b953a00b419183ad02764094065808301a2073c2c983991249073e1bc8429204a0b7c0ca85bf0b8223645888dbd039e50b4a7b843b00c5073e1f8831e82770eb40ca85bf019617041348a9d005a073c346834f11b223742f9894505024e043178991027510ee24985130876483c64243ad864606542df802d09ae1202191c195019609a401683230afa0eb413a457d8b7e04b423b84d7869e3c4a1d6c6b108e60f9a191c0cb010609c4a7b85bf032a00b4068832311b249a41a7858f290a018a1a7c1cf0d1a0daa191c5bf032a15441918f1302590c8e2a8944b032a1704a3f89c0805b032c0168323043e04b2191c0cb010600b4068850b08e2141ca1a893d0ae231649d88a4d29bd026e1688a48805b0c8c016809b019601d40ca869f0d26087c1b580d10692166c598434991b217049e98a9f127d00b606885070a1615f40658269013650640ca8083083601d426c8403148a4b545df802d105202ac138889f00c20fa4a5486cb0bc900b6330819501a2574c13480830b7209d42bc94810d860d240168c6518ce2bcc3f2402d805a3e14150815119b10d2613a81950b36079c38382d109860b5c1a4409b81a209cc3558a710cc250d404d83ad25a9026e35580d10a0e142c2be80cb010609bc139804d14e215dc1a8807504d213642018bbf09ae229c237809b005216c41a791d713ca179416d94b88bcb01fc989917d259e23b452b45b18d560d722bec5a70ce657742fd457784e6537a24cc07f2625122e3ba8a3c81a3122c36787050e06) (q (ReplayFast.packedGroup 6 0x33408180132525010e2d785b30e3d004e023804b019a04b408182790026003c0cb85b51bea46bc6f094ed083213fc021871f0e0e1ba419385430641010e02380cd025a040c2388475089a012c021803b002604ac02c850f046104ae2ca890f0a2e07540954197808e0334081803b0aa5040e01687e8819b00ec023800f156a181c99f8a9d243d026e2cd8858808724546ac403b807601d40668047009609e413f803b04de026c18d8043001e214419e82a301ea106c55b40cd808e012c13c827f007609bc04d831b0086004c007800d06b61c04096844d0fb628dc4d595e727f22d5c216409b807609bc0258043008e004c00780cd020607ec26785930b32234c03a81c9143a158412781b310a2026c0968f13032e10d423b858d1d4a1404a7a41b3819a00ec0258047020609bc50e824f039207ec469859900261b44849907d039e305c1ae804b008e072435184770259065e33386971bd645e207ec29d05d606ca066c03b064e033401d8047009607240078a1d067a010c50986e901fa03d420f8b15039a1c1a07ec03b008e012c007807504de004407e82371df64d2a066c047009600ec03a8a1d04de010c009863f0c86040c0968599078a31544ab917908ea140406689c282070c9c01d40fda5c6155c951409b859227e41ae825f1bda1a5c35182ec8077011c0308047008600ec07e809b01ea285207ec047009609bc00885510c864b8c2c282fa8137003400780470086012c137803b0022040c10682b504f20a3c04d819901f9026e006800f008e010c025826f00760044081820d056a065c13c824f05fa21ac31f8295013624ca14ac317008e012c14a4197801a00ec023804b04f226ac127801128f2065c49f870110a10ad6023804b04f2093c01d826f0086004c008836312662a64a3294790a923ee49e989c4841b083495182f929ee0a8a081c2790aae094c971820d0e8227d201dc26f0096010c0238013001e090c0fd859b0b32284c081803b04fe09e415a85b522f2321c54342b584fe09e419e8ea5056a1c1a164c5b52d1500ee2cd803a820709bc021804b0b36090c0fd8213008e003c096803b04f2287c08185b512ae14048bc4103a546040a137c2c904de0c82164c04b0086011c1378bf50076041a137c59b063a0c14025826f008e0a5613c804301a909be0238060849b21bca4a421f9816304c25e8adc840b2e5497c41ff8aea0dac2ce41f98c76230a0fac61511661c720f2c75703f24ea20f0c6d3089105d633b81cb2576137c629817519661014205811d0782409a0bad02f230a44a42f5871082e34d543e540ff83c2536204fc09f03ca0b24b3e409fa96e05d404f87e92525027e78881e51fee012471390e5013e436c080827112be159c883409f8092389c87281e51fee027c884826d21e202742b9814f0bea098c13891e7220e084c11986750ace25fc44e81b912be05c452180ff061d05d60f28ff71e22053c164809f221241544bc909b02ea3e4487241758ae6195c6df409f83ca3fdc04f90550ada05d40fa82051e22276c0a781fe840b19f40fa41ff92ca596486d8bbb220507d60f28ff7013e36cc82a4175813e41540f28ff708ce50f40f28ff721ca027c82a84671f2219f4788409fa96e15ac0f28ff708ce3c440a794d912ca1e6c3d190db0ed61c840fa909b16122cbc8728e2700923e240f28ff7029e254cb2c8175013e440c8789207182e09bc19490c1049a441a0facf1129b21e7c3e887f50f461e142ba81e51fee053c4b290db0ad6119c11996e3241a03d4006897712c2439416a864b130e298c18c860b09665b2c4a941e583ea44240ff8f1103ca53643d1872111ea43945848967213507d60fa93ef01d507fea5b81e483eb13140f2c1e52206113cb3e41e583ca0fe407541e580ea0fe4882905508ba491c1098037037d07863d187211611073e0a588d4833b2d7c8c941478d1a15a20a2c221044a3c3a09ad497254e3642088c12d295a008a06cc1110d561a9406c80d10222087c59841118d3e1a4c1b586ab032a1a942cd834882070c0c5fa89e10462470458582a901e7584c52b40f1852a1b7c0ec820505fa06640e7406182761fa201dc30d0fd100be44f80f2805307640d081992366018401480f1007600bc8ec87e310f20a0408185e50bda04445c241238946308a081c061005e476410987e312c200ec08180f1236600a401181ed02462b84a568cd1081a0d6428641238046163c23390ec805f040c09181fb005d048e09e81450076040c0788029236624fc9738b7314b5040e0788061236616142cd820f05ee4ecc2c28061041e051401d83ab0856137207ec1d9142a358c399403b807603f408181218aea0b5a081c1d9033206a40308d630b0a083c09e873301e200a48d98a15262503f62c280610076083c17891b3005203c409e81d9033206a46b187330046192450a90d729b643b201dc59b005e07ec1198d6301e200a48d981a9033204d40f6803b1de603f40918a5281fb08c4011863105c21dfc3c6814f01fa56cc2cc8ebf114903f65348a5714ce062450c403b8b3608c4226802f03f6084c6b191b30052008c03081a9026a07b40ec803b03c2079431882e10efe202c07e8103095630fc0fa95b3086216644524103846218c41098a6113be35dc53186fb020619340ce85991e323cac2ff88a481fb) (ReplayFast.packedGroup 6 0x16143348bdb172a006c8fc8a2907cf0c9c98143a386b64d4a1d0c1c7096d04fe20d813e821304b4a9e802281af416c1ea9058810307341ae400781020d9c6bd8109074241a477b8fdb000e035a1d0c0811af604248348ef71fb615ac325895315424a24069867709f2032c84592d52ca50dee08b873486f30d9c92342e3a5060eea166c481204a063214bc12d1b06008a11fc217052e1cb43fe823e852f10540aa87d8847f10543404217882a172448341e18832027a0bdc57b2dc5042e7d2815102aa0b32048d1d7240e1d5c97e40859baa254203dc33f05c5012e04188370102380c1d183a101ee021401b82410b3601ecb078d9b08860fec2fd804b0a5a0b2c295819926ae05ea025c08307460e8407b8081010a00dc1208e03047e166cb0785fb106e01ec6cd83fb1006042c025870309fa14043548de903c259ec6de404b81060e8c07b8081010a00dc1208e03047e166c2cc960f088617ec048808f1b36200c085811f013a20dc10b8239052e35e4a8f951d0556012a14bc75705f647241c3867b220236f211ccc35193e42fa10bc35d17ea0b1467e40858082016c11c808481ef00dc04083a30742380c041823f0b364df4949827926de0a5c1ff934a8103358c10b80f707460204041960f082e027a10bc59b006d03de01b859b0106032c1d18081006e027c1208239047e020cb45937d27f25a244f5875716e102061d1808324220e849ca86e1137e0dec1bc80cb16ce02042098217296e03da040c083074648441d080cb06f64e5441b80810b36166411f859325260f9c509887a87cf007c90893951f7e1af49498df513d6284c13c8a091c650dee1d1808324220e8441b803700f6366c1fd437981965a221a0c5470f9d06462e78fb50ba606420c3c187261d0c360dc80a500950b7e31a86008593238423f429785924542145d4e908224512134c44d25324622128c061019505eea8f951d081e05ea0bacc1104a20d020a3c083162904ee14b8acf053102f627d841d077101d66e88cd880c301d409d8571010609a4069930b00c20a2c0a38429017a1b3c2c081752536228410983e91802170c3f9933b19121b2c16e82df256a21da16fd15922ce3cd4595907482eb051c05e86d70d9e10a409d828b00c2020c98581950ae209a42cd80d10c6e18ec2d483050f622bbc64488772c7a2d5489c414780c2278a05ec429028e16a43c18c890276020c14580610b720344383859b0bb6146443b963d0179051e6678061810604ec98580d90b7e018416f814680c3020c09d930b04d201846009251015202ac06c83ef0b7e06542b886d106f215fc4578f13112e335c2f98749025a0fcc26b8bf5120a2ddc26f953d229210445584147810604ec985826900c230049288271015202ac06c83ef0b7e0654214814707ce04b4a1584730b260f141f487490fde21e4a11837b02ea0c32239c07f21e64c4c7508b3885bf0654367858100060b7a116c22d00c511c62e4894288cf0b7c06c8d7c845b4c4431c8b3084571b4436682750e0228a43818a7b046208b4a20822b091108b652b84ab181908ae38086d10d9a09d4514870316621b3cad980251d1a574c1158023002604a2115c3530e061c04ad982310cee1bac0bc8467029e12ac61f82af2c6a1e4411587670f0220340f6822d0eae2fc4a9893a70ada1de2233c70104621c0c5308a630d160abc52c8a0d23350cae195800d130911266128ae1184e30b432e86f1097d10e69cc9262820706e4052810286ef40dc5d0435f862621241bb86c5102906de20e8b6a82fb13640b984b91d4e2ae40db817309f2138c0be8b8e836f05cc2798abd09f22e020becab902e612e426c84f9136e02944958a4116d212d421c89b7094608c459a8b7518fe2e620b9c44916862ae438184e309ea13640be8a3916f206dc28996ab256a2e345b08b83080610644d782b306be04e45b680a5016e31fc0b9826a82fb1b940be8a3513065aac0528a3d1462034420c828714660d4463f417d8cce1c0c29580d108320a1c1a8817d0a260fe411884a3168105f64d680a502f9117618a94588893136428f84ef158245ec333844912aa2b1a224ca170196199c2508abf085e23fc26992850dbe3b0c6f24439971e09f45c44187830e4b7221ac68f0a0910ce9218a28886308dc2cc907c885b34ac6f0440ba466102a20bd4fb1385103665b832088173b6c1ec8f4e880b1084908809e87f314040688954878319244c494ff0952128c4f3851313d1055e1888156859316ac16443ad8ce2357209ac44f026907ce20b81f287574ccc361417f881205fa1c7c19517790a762a2829c8713186c1d6403180622a8a1c3c14b29210df600f8386817702ec9fa4349838218221a2c6fd160d06be2df81ae804b0094219401b8032006a199c55f15a50ca6239889086331544199430d8b822702178c44d19ed0bb60de86868363075c0d842eb832a22ea0abc1c102ad05fe271817e85c315cc58742d786062a62060c0c11fbd0ad62ca8d80853b15441c74295808e2b92137caa905662a02106c4192d55073e9cf92cc839313b49bc41b389f216ec9cf92f48287362c0098870827f020c06286bb027e050c0174197828a3bd2095d1ab1ee1040e2dd8b7c819b071435f404b8b92105405a87dd01c21cb43fe86810bc61bd4654403b877a45e2009c0470076))))) (q (q (q (ReplayFast.packedGroup 6 0x263c4ca416f8066159ca22413d804611d492641398fda161a089d491284e044a09ac49d0952282a08ec5910ca600ac0ed89c70aa9035e530811d15cd0206485836e80db107c988841d2566125c0e583a52af21b3c1498be11d2100ae01581950cae15cc036938f0102035c09a81390aae0c9c190843128660664982413980da248209ac6570ae601b4aab40d78cae01b431240818cae01b406b80810832107c181881b2d25035e32b960881030e7403686572c0e018a036c657064200ac4ba80d7046e02040368af9137e065432b82510ae63bec09a95790602265c36f931123ca5494622413592ea08dc040806d1df6195c075c41f2b65020601581950cae09442b980d7010217d446a8327064208f42c983c505d2315444a85af073e1ba434d80eb27ae270a075c25100f5020632b83270ae6195c6df802b01ae2be40408593047a26fc226819504a20c8477d934b27ae093c78986cb0c7a08c424784a30fae2c0a040c23d04261134128807b188a11bc1ce808081af00ac128813512e900ae10c802a8103491c39d404d802608d2015c657064215cc1c38327046e0134133813b0b263bec4df802b060206840cc81a9028204f406b8e690e660d74040869d142603ac354820a81d729a478985cd0809035e2ad8837065e53ccab881cc805715cc32b8327046e0c841c38efb0d9e1b7c45086a9005620dc753887e8057195c36786df11420d6c35486d701da0c8417785ef0c5a15cc1938237009a05bc1c382670276164c77d82510606180c71e823923f600aa037c39300dd00ae1d3859f089a084c23c811501d6100c41480ad1b3600ac126934b0cee027409c80d70b7a188209cc11f0356083c64d8a89178227bc6348139061e057c57d420f8dea0f04326881310221efc3fc866b00aa2eda0d5c4bb17921d6441140eb8a5603aa0b7c321070e099c09d8efb04a24fbc9fa8a4d092e03aea9280ea809b15cc1288657064226fc193823702de09e41c381ab009a0d6c99291788357195c12888f728ea45e49fc842c809b5744026416faba20e1c3548c87009b013431182550bde513a09ac23d04ed044e71d8bf480db01b446a40fd898234dc00f83b880df1e2490540659e8e3d2202ac5c9176500a61288f2f00ca0e749008f2507aa0f247678f2d1e4e024ca6e8df50e3a01bc7958029090a01540d586e90d36549c2dd8cf9155a12ac679405584a201941ce8f2524023b3c79783d51e5a0f24793806f1e5600a4a6e80931bea1c742b985ef217e01541798f19026a3bcc07dc04912e50156128806524023b3c79783c91e4e53741ea8f2d012637d438e85ef005242fc16a8581073a3c940378f2b090a3bf402a821319ad00a6128806524023b3c79783d51e5a0f24793806f1e56113ca6e80931bea1c741ce8f250ae62cb436785811c6612440d08199035200a477e895b1e320e1c169406f88de1b8a032cf2907a23cba02ecf2f236a42aa02dc59b00fd005e2c2805b04a20064119801703b2225436f926f1afa01941088e3d05ee191407e8231022601748fd8267193e01bc07d841b075e366c9808b630a05044e04f92770c960f4488940fd8b0a0194108864504a249bca9293110a024cd207dc42101e3025c414406f8e7a2f1a032c251003208cc10980170dc208040328bf5143e50141d2800b083e08b202ec2790b6a154a00cc7b1002e016c4819274802f08dc94a800d1c4e1ec4172805d0032005ca8691b304a207642c2805b112a49d43248dc3088235fc38f8d8b0bb60d6c5bd8a1d280a106c46b80ef2b0213fc1f0806e80b7016c11b85490a8e0764500406f87322b5202dc59900b601bc6c5929480df016c00995a101fa152402d81d90a8e243c2b88b6f00de471c09695b30a022502037c22b00b1016e078858500b6083c0b781d90a92151c48780fd00de03ec2ba857104f24c4c1488113238208ae50a808328da56ca089c023240e0bccb2688e108fe0e62078c58500b6083c0b780fd00de15d41339313142a0cc4014857103b2020c963889f2b4e03c408988292605016e0b781d90a92151c48780fd00de15d42b8801700b60174115826726260cc414d8a150fda2cf43178e8c845715d40b7806500b603f42b8827926260a4450a8b531d5224cc8d78b5682df03f42ba849881fb15242a381d9121e0f14514406f8b320fbc2ba857104ee151c07d827f28420a3c9648d7d0a92161407e806f01de02ac4fd92b7099608ac478406f8ae235f42a48585280a366c10782d105fa01bc01440fd8ae215d413f86b504ee472c201854701f650841478281259235f45ca85490b0a076418191b307e6083c14a83fb1b3603f42928421073a0c2c308867b1972136450a840081fb2e5407e816f0cce09d21fdc5710aea09fc077889f0e4626ecb3d818c852b0a549fa43ef8aea15c413b83ef009615c41fd8a15013e311453982871bc10fee2ca8b1487e74e2c475940487df151c07d85710aea09fc13b942107de35f41f98acd0bba0c1498143f38a92151c0ec82fd0052243c51443ef8ae21ad407d85750a92532c13b920728f20fbc514931326062e146f084ff07310fbe2b88d7d1b5d03ee2c2854906b615c46be86690a8e2f6c2ba81d92c5e09fc13b86e1078a4a543d8805d07de50140778b4b162a03ea1f7c5750ae258bc0ec85470a920f1494a835b04fe) (ReplayFast.packedGroup 6 0x13bc48687df0f72106c1818a2908762784041958303d2098464f83a7268e23ea01dc41b012e00840418a290606560c02b82e9087600ec03094b905fe0bf405c835b196223245ca83ad078902e60a1954480af00849f0830480770084030805700762fd46da83048077018402b841f1c9e018402b8d7d032a00840968303010628a46de82e905fa59ec903844718a600ec4784057804204b4181806101060d6c04b8a2917ea36f4ac182e900ae49bcacc845480af008404b8bf5060628a421d80832b060ba46de835b025a107c02b86451555015e47082fd1426015a04bc02106061c0489280210b360c12010c41b004100eea5c91c106fa08b40f382ea8043025c01d8061080602e48d780210d6a2e5413b84d91b5a09d40b184c109fe04b40888b850732466a0b1c3b70772151ca444021817246bc01d8083040a05cc380802111d618ec4a494dd2b72003c7138a1c80430d441ad840323c246bc03081110712008412a816282e700ec10280b9012e020c58a835108064784088808302e608d427f83b70772151c00787c70f9d08d6030825d1f4908161a880b9012e00ec030808309b2528493789490d9a1c0413a81731f4a47e41368340817301840418205162a0b4432488eb012e00ec20180b9067e154c03d919b149a0b7ca5684ff071e49ec17740b980c2020c1028b15012e00ec16c898101721364273843d073102e61a8806105a21c0401d841f080647846818c0515ba2fe437d85c702be02e441f8c0b10ea52b20b9c40302e6478459d4205883e025c01d80610106100c8a1892309b2121c03f81af0846081416c83510d4609b48f08cf10222088c15a8e8c840b01842438923172a584497c92c71672098c1118cf0812f0184041858d012e450c04b80830b1a018426c8205046a09744914235812e136410280830b1a560c01d806108ce2604041858d00c2248c041858d2b0602ac0548d9721050816041858d007601842018109025a0444011892323360aa48f080e901de02ac1bb818d06a259345ca87230a6d025e8d780610076020c2c68205258e025a102c40329422e542d684d906a20edc8f084ff0221025e041858d0076100c10284d9012e4ebc0b184ff098204240968111170a466c154818c82c7107c03080830806482c1dc91a304f651d41a8802323c2053c0b142058106163403086b51f4a29341368e4b001608d201dc41f058200ec08d8c3f040a0a8c030841f01062c541688ab105a62e542e283890c9223ac2c6840324f60bbc649829314462a14157922a85df113404180e901de09b44dd8ad511ae0b64174c141069d0b4e04188eb00c22c5431d8389083e12044708bb485470814030892305820a8ca1c800a8547106c1028061124600ec160841f01060974b088ab125f20eb42118487083e053caec425d84da002a102c03b02360b0471480832c3e08142c682a304e90816102841b2415081620f8c3f00c2106c1db83b904ba0164ada8c0c80770b04030803b004651d452689231f4a13fc20d83b880770b04030841f010623ac58a863b0e020e2410282d115620b4c01d8a372c3e0b7c526855285bf0184050403b87121c0434b8481149a51d401d42d380c21ad46e182bb149a51d46fa896c85a30d6c594420580c2020c2c6841f16660b441ad820485a3107c16842c180c2107c04182ab01ae163458a870123b60d6c16082d1981a30fc37e82af158605cc36d42c180c2107c0968c271986035c28193c501410aae096802301af035c61342a388365a6a14ac03306fd0a4e6498a3a851f0e24225970684ff175497c425583224b1a126d4f704f2234483e838b25c508e60548254846b0424088818d055243a418f83d5285a43aa116c195113e2452115c223013d086601588ea842b2cdc11387088423010c319825e841f30048ff8aba8407020c0a9c02b0b1900060a9800083eb020c1f4802b048507ae33593732445070e204936682e31b2c10a89a8822714f421f8aec81a31f3c50f40cd945253a4ac1831717ea11342cc859301a2044c2808a692d561c0c98888950d6605c440c840308322eb41a881ed046607ac4f08ee1197e03341d3969514f9044e0688a290b3253a4ac18bf52b4a13ec24681c303d61d5c089935b05f64dd431f9100838728a45fa81c313c2133c44781fb1822154c131824283d72fd451481fb13c2080c10082ab175a10740e5841f00da257407c931d00fa229a0e1d4e9061a2eb420e841f188a482c07a4171ab4a117c24086170e06052c0b84107816a0aac47e40d9889a26cc99a40d592465a24064859b00b20e7410589a929ee107ca9292f109210326538802d819200b408340c9ad1201641ce8923041614542c280c907d60fb419886b725ee384c06a85b5098e15d409085610e3a0b7c1608399246a38a2064c9230a2a0164b44820b235e223c13c84c10242259c35c839909f606449638420805b15d40168a7100b25a241ce8923074e100c10584d912e24a5406491af04f60d4415180d3083e0a8459986ff038614848f087df0f722d6c48484af07b216ec7678f9d1ef21d2c7bf40c98aea0e741f5841b08324bc4283850b098e0324337880903d632ec0fa89ea805b082c06c802d1521036610580d918b1082e1288fa483b7093c7a04009801209da0d5cadd14320c1c56c41a98c4e45942f98ad08343)) (q (ReplayFast.packedGroup 6 0x184181858d0076098402b86cb0cda46ac1a54057825a000c20f840300ae0aea01dc27b02560d7201cc0250006107c01c803b12961964383403b80c245e201cc02500c245e401c802500c200ec12b827903ce020ca6f8e952ba2017c1da93b718f2045c1f2405f804a155c2a38039110a00ec12b808329be3a54575835100c209e4a258003083e252c38386490426034c02f8843089a11e490984830816042c258405f80c2181c24080598006107c6298455031a30a42569469055252b457a82ed191500ee0308025000600ec1ae827a8077155c2a38039110a000c20f85af04b24cf4374859b0e0d00e62a38025000601844ab87c700720d748bc85b504f500e6008800d0aae151c2a78083004a537ca7b82571d2a0eac95582ce804b000c20f80e901de00e41ae826700b2151c2ab855b0ce215f456b889f00be02e443980d101f60094182807f21d1009607d80590aae03bc0748003083e00e41ae82670a8e15f42ad867115ae227c02f80b9009a100c01281150b3600ea08ac3a709024094224402581f6000c01c835d04ce03a407780590aae151c2be855b0ce22b5c44f805f0172509c0128653129503ee07d80d1800600e41ae826701d203bc02c85570a8e15f42ad867115ae227c02f80a90156224c414833921624adc10082a501a1017e001835d083e020c28382bd02da0bd4510805f2bc5016601c826700060d7407480ef009a107c04180590a0e142c15e816d0d0a20a417488271441016601c826700060d740308083017247ac02c80fb01a201ec0a982d881f7020c10c40d1800600e41ae80e901de013405480ab1126146c414944f18be08040158017890240941cc80168173020c0b686851e8220a41748c7880b303a4077804d00c247ac012852922860544240902514b500ee07480ef009a120481282cd1b7a042408882a9002d0096001803904da03a4077804d00b21894ad2892d0a9a009401d8395113d0166030807b00c214a4848914304420544191403981d203bc026800300c2107c02c80b90072034428391eb00f614a4015914302a22d32068c0030d9603bc07480fb02da2e4441482e7158900e602c806101a200e42bc40d1817200ac02c80ab010603440a680e901de013402c80d1032a02a4055808300ea28ac1e2859b1ac1034603080392c2102e602c80e901de0134054800300c2107c20180b901a20aec08a812100ae32ecb0841218156020c0a68075024105361098227241a065a090c003083e100c5158a6114ae299c2478a1914c60aa46ed8a4303de295208ac2bb000601840418f0f21ea43840a6848e81a302e407480ef009a000c030841f08064b4c37f80fb0a0e47ac068852881f7000c365808302da53045c894191052098c3a6824306c624aa068d2d32ba6141c43991eb0a42450c03d87df06da1f4ca56955b043d02e60ca80a90156000c030841f010616344758893105202e4365816d0a0e47ac03d807f050a068a05cc0ab032a02a404188eb112620a418180e901de01340018061083e100c15d805701721364439847f02da04540c540b981d203bc02680ab032a02a404188eb112620a40ac858d0606107cae9809d0006018420180b9181e303437f85210fc21cfca4e8afd0b7629148b440b9883e574c04e800300c2100c8f08c3f12f61e543a1818316462b0c2dd82af21e9015e21c805680b303a4077804d0006107c04185470aae016428584390c5202e48798d09012e16341cc40b98a8e155c3148af704ae1b2a04bc08305763cdc684913b029a296a02cc195015202ac20f80591b2e56ca02cc5570a8e03a402c8c8f0b36151c0018061001216d412b86cb00fe15e202cc54f01d203bc02680a90156000c030841f00b2025c13b861d04a616d43658c19148a062a04bc54701f501662a380fb0006509c2a7806104ee16bc444401780c201ea001c0170056000a02bc0d723c252b2001c0170006015c5148059012e02e430f85810b39025e00180571452025c02b80031452034400b80610d5213fc0788de104ee106c0b140f180c2121a068c41f08060aac088919b09b2025a02cc00300ae28a400b841f0806016499980d109b2114445682ab022202e48cd40d18006015c514809700b2000c02b8a29002e02e430f8510817304b4084811100460abc0e840598006005c02c845100fe000c02b8a29012f0184b4b405980ae005c02c861f00ae000cab440598836571a02bc003083e574c00b84030c32186c30980570b8a02bc02c8109022201fc25d4059802e184c30c8057015e1b7c001806101060c1402c956d02962304174800929ca10ca02cc3050dbe55ec2c482d680af005c32780170c361864380800300c2107c0e686e9001219943338669086a015c3c391e480af50840ee40038b36000c0419583083e0e74ad9803b892a008604183c68007008400194e917ea10ec4f085c90c8a107c8a2848d09de574c20195252459000e00b85ef000616644424003802e008420d86cf01061b5c1b585ef0dbe560c030803b04860e7400181e700ae02a4136826322ae1acc07885b680af018420f808329ee248c7d2805901fa1244a92403b802e00842f7806101060e0c2b9812100160342010c64f002f02e401d805700420c0c04b8a290876020c00b82428173018401d8d7d00ae1914010809729d2100c20f9145091a) (q (ReplayFast.packedGroup 6 0x9c9ef803b0762000c846908902ee0554227847514b5009e10980210026000c019806101a6461c01380730eaa1c84846908f0f4605dca6896471055009e04181530042000c013815520d1009e0018061230e020c0a99583042600840098831021a055452e40078042004c05480ab004e001a016c00301a601cc3aa87211fb6423c3d18bb0800f020c0a9800303ea084c03083a5033a0d9c1bc8b1f000e296cb2980bd1281009e01081f50106054c2cc85930b36000c6009579013e004c05480ab00da0e9458f8119110a502c7d795248043004c131826d0006027c0419579004202a405580610aea389c01687c70466166c9c0804d091a2fd44f087490eae0be415481430122009c6de80cd2a49009e001844d2956189c013404d8006034c8a590cd2152159c1418051287e113481b812d099900b600980ab1075008600980ab0106000c0108b45005a48340df402d805a00845a280030026018404f8223009a3f6cb29908d054a00ac0bb91eb211e4ff425a8bb121121e6c3e183fc809b02ac713402d80422d140018033002602ac030802d013e088c71380032ca64234152802b0ace05dc8f59647096a4724844882b10ba417c082964306fd00b60108b450026020c0308003013e30040df8215044e09b4131944b253a15d493a8d6b068e319c92e4021802602ac03080210406166c016403ba28e25f4834402d8236084c00180d3025204b4a74810d089a452c09e8a5d0ace08cca1f8051215100861018003013e084c019808300c2034c2cd819d0b2616645598a2500e61c6c39087770f460ae415b81bb0df200848c3836706fd00860418003074a0e040368aaf2a4e13bc1c685cb1529005e0be800301862c940da8b45013a285c1eb8a311476523c22d8a2f0ab21f82009c083000603d2005c05d20dd000e001841f0806004c00b800b0c9e008452695d308fa59ec614818d0aba1afc60340218026002c328863b0b360162005c0eb0106004c36f80030d9e228458a800b2b06005c010839d0921002e00b89a1073a002c01084908017018404180130dbe000c36788a1162a28a436b81ff1342107c031800b005900e623e8398802f00e401d80e901de1c8c05480ab002617dc041801703ae479c119873322ae019a00bc003002617dc01c880f009e00ec07480ef009a02a420f8057145227d402f800b0a16005a02bc003002617dc01c880f009e00ec07480ef0e46013436f86cf083e020cac182430e6608042618b30809f00e400985f70006020c4078b148073004c32880130dbe00ec05580e901de1c8c02785370d9e18e428e85f712d2013436b80610106560c02b826303d218dc01c85b680af18e431d8abb0c9e01e2027c0130bee00ec07780e90c7225a436f86cf0a3a18ec02686d7063a0c14027807f007203c2027c03b01d203bc39180ab00261b7c001808301a64be414d88a906ba1b2c131804f1e4643848e690628077004c2fb86df00060184ae8803b0186214414d91e504a6162c2ba85608077004c01d863b0ca2015c02cc3050006018404180c880af166c01dc0610076020c58a805700265744a7b86df083e100c02c8bf5228a2784a748645012e24541a8891701c9025e119857505f23ee421b9213240e0eb4a258e2880b3018401d8083162a000c06a4057800601840418a29019100ee00985f70006193c40740398e3a38a2012c35d0d960aea009c02500c2015c2a98039083e000c285850700c2009402b803b085e41ec00995d10106324cad98595121e166c15080c304a615f202bc003004a018420d91af04f600e420f82bd04f236b4978850b0026209c23e92390af60eac32983be802700e4012800300c2107c0a18013083646bc15e827a802700e40099645083e018401280030077141c098930d14d500e6012806122f200e42ba8039004a000c030891504f2214411c833d0b2a000c20f870708360efa01cc039004a00ec02b8059012e026405c830500c23e9205cc083004a53dc8c64099800615443118de10132009404194f70caa0c7405c88d106020d0c1b540b98b12081c8ee825e812f15440018623023a18a202cc0571bc2026401d85510072000c20f8059110a097c2bf91dd0b221c1a02cc03b0b0a0184041803b00ae02646f08097162a23ac2a88039004a5744a7b824d11a20c0412f834300b24eda04bc02500c2025c1828fa4812f00e4041802529ee000c030909505fe050c103825f066e01fc0894059a3520e6c38f405780761544012806104f209ec001835d00ae3d04a2593b7022e31e401c808329ee0164311809706362c5a04bc7c7001e017e20d83ba80b34edc2a8808300b21f1c00783bb072e0f2a02cc58d162d015e01c841b076d00ee01c8061004a574404194df0006158401d85f322de3784097827a807700e403080252ba2158404194df000600ec8f48de104f60d74734955f028611fa01dc039010600940018061025a00ec48a81d510a2015c2c690250732181a02bc025010653dc17e902507e2301c52d8beb060e0cb201dc12d00c257441d3808329be000c20f8403007609ec1ae8e692abe312422a844880770184ae88561007604b404194df0006107c130811300b2507436582810576015c04b818d01ae13a4275846b144d01660968003083e19b4127834b2abe312422a855d00b100ee04194df0006) (ReplayFast.packedGroup 6 0x65431d80a90036001c0d182910e3e26042ca890f034e233418c887307850066005802b00320d74033800b063a000c0419579110218ec026950d00c9013600180832af2004c00d800706020b0c44f95e3072221da00cc0670006020cabc8c01009a002c18e863b00c2006c1ad80190602050c903806d026617f423d84de80db002c18e8003010655e403080190602050c4708251000601941b3927b0b0e4b9462240678026099c00d8007066221da031c02b001501860038b4508222d0c00dd68d001600ac0a3400b8016001c030801b002602ac0548067009a098c031806d181e04dc026806100064972036c41125a6572487040638016001c03193a324d5018e005806300da07e41988e5a80cf004c033800b00da001c2cd8a6f015202ac18281f903b2224c61592cf0822002c728406d8516001a033c0130036018400580070006019c036930300de09dc92e91af199609fc03f406f8152099c144807e80db0184001927680cf020c00195790016166c0018063018a1aecad940658106000c1d2406390ee001a017cb4508222d0a00dc01b0016001c145859b0e02002c0038003060a29bc31d956d005e031414e89010cb6252c46e401b8016001c00d82ab0822042200dc0610016001c0418003054e21dc09f95b31ca21c0430d838f1f6a5c0c2cd8411009a006c04d83631685002e041800301ea020c00183a500160124030968d03ae072c0418003092e4cac95986cf0b0615d4036957901f210745f088a70176257498e84688017002c03180830396000c8ff940b00260764abc841d0e624a0416e80ab03c9018e0098063001607640e580070106000c99592b30d9e1b44b75807d0152083c07c8ef9114e022c1be86cb06ba01d452c840714c5018e00581cb0106000c60087fb14c9002eb46806300162b24041841d0462001c254848a8017002c56480032ade20b495a86cf005f55b4017400b80ca000cab7833b00c6001c0418ac9168a28144f885630016176493b400b8106034c00540659852018c0038083080e090c0db406381060d8a017c08300060bec17f8141021e00ba02fc8c518525164a378a8c80bb23140018059056630a446d826f093608c202cc959026a06844c6403980b2000c01c8ef500ba017c791814513260aec06592c92601017e02e805900723bd4001802b1e765a3c9fa82ba80730164001803927ea017201cc05f00c601641ce8f3304a23ce415d8f0f04663bfc109800326f611942b3837f0f361c2c3af803880c7166c02fd1e700bb3b4412883d91e71016679a825107a23ce202bc1bb10fa061c1ac83cd2641013e27b9542809b000c041826d01e901163f38c06807b460422b846d20590036128800d042600f2006c00d1ede094401b8ed71f12088c01ec00d1ede491c4be846308ca47d44fc8fc31f9233347ae403ba2ca06c2006c00d1ef600f42ba94771dae08f401d804f1455003601e88f51eba00ac7e4846d1c4e003401d804d12c23e4c16a85eb100d00f6a5b803d04663b5c7d0803b033e027a01ec0571eba3e842ba8f7b013e086c01e80451dad00f6232809f007a014446f87170e421d7c3d1837f0a6a159c0fb8fc704ca3e0202bcfa1296e3b5c02b8fc9269a0ca47bd8fc304a22c24227816f1f8d015ea5b8ed701fe259c7bd404f843a027a026c22f065500ee01d8fc9009a00ac7d0403b80763e84026c15501ee3b5a01dc03b042600dc76b814f1eba08ac47a8f6e807700ec7b7804d04763b5a026c03b1ede053c47a8f5c8077118c9234039a3a64fcc2418281269500c605281c2805b06ec1a98374804f197c3444021814a123200bc1e703d207ec0ba4007800601840418013015602a40038f491802005c77b826d04c63cd478480211e8a3cfc0328df5069a1b2c33b80271e9600b49f78ee6805b3d242b3803d08b20dfc3d18e270e72510c7944027800617a422b860f1e3a512c3888ee68043020c00180070026005c77b826d0152075c001809f0106018479f806509820ee462b8deb027e2ed4a9240178026000c00380a9010601840ef80170042084c0df8f3f005a0192010c013000e020c00180170042077c03092471e7e01942268e13098203f413b841d28cd0086041806100063d2c032968f2c8e3b9a00bc083000e000c7a2801700063d2c22b8d7a802f077c0018083002e00ac0df40178106001c001897d1e89001e0018021000e005c013808300c2034c1d280312ca642e42b791b5216900c60018083074a160c0038017002600840138031015237d409c80390076020c0018327145206fc52e403b800e000c04183a50b06005c0098021004e00c40548df5027200e4abc80ab0e3e06fc52e803b125210ca01dc003010655e409c871f072231c452440398e3a335a018c0030106300404f8013015202ac03082cb1726031416c829d007204e41e980308073000c037403184d211dc1cc40279f76004a00bc0070042004c001809f006602a40308017004e00ac8c3836706fe1e8c3ae8031211a594c0bb802d854a533a013c017000e0084001808300c206fc01391870059009e001809f010615cc2f9819d13e21b9c1d582a0802f001c01080130006027c0418c0100c2009c0df8127033a0f5c150932b002d00b60ce802c804f001c001809f005659ec01c4007800e020c0a980210426004c00180ab00c2)))) (q (q (ReplayFast.packedGroup 6 0x1f04397840f016e295ca49859b1675040e0798c0d017a301c0378add037200341ef8c0f14ae52b4096849d1812149c0978001014a304c012812b017e3d02079c0bd14fe301a000c0bd180e01bc56e800d07be0944607840f016e04bc05284f509fa0a1c1d1835117f2295ca56812d030a0d840af8f5f0002005c08840bd817a13640378add037200341ef8c0f0b8e103c09784fb09fe30342988c12817b01bc56e81b9001a0f7c1288c0f081e04bc05280f30252304c27c938d0b76040c0958b9f23063f345fc80c30152025ca6081db25ae4edc12780bd007e09b48eb82db29ba2e2a079cadd00de029400683df025e0944607840f016e303400986fb123a13bc8c18b9f03d60e842dd83a70186304c19981af01fd003660280f302420ffc59a8c0914ae003427d849d180d0486607806f181a04845cf891d15b9048656e8c0f0242303c0378c13020604c2079c231180a049c1ff80f2824f41fc606400d80de2b740528127025e303c20a8c0b041a10641ff8c07025a52b40068c09012e1094222902c824f04bc0378c0f18262b749c68103024d04c65a38bf8825f01bc6078c0b04a2301463587bb0f721f5440287f7025e04c460986ef0b76211c47385e117f20d4405f827a826301bc6058c0f180a31ac3e0872f0f761f5439f83a904a22b740dc80a5026104be0378c0b181e301463587c10e5e1eec3ea87b50e7e0ea41288415013a04bc6098add037204c627181610062060c6e780c3015a0d44084412f8b7613841ee412b816e20f2094c66702520fe4118412994ae09f4b09412797f22d1c5cf4121981a1bec037802d06a20d6c4298bf8821319a4a47824f02ca023c05dc2770173012404140af8012026e38080bb0d5900b600482511ad50026004802d0b36030c05783f68013184c30d809b0c26186405c86a50d52186c2d78383001103ae03284fd14be00c4956950e81731a3c38e40af8c3604b2016c02d0c36184c30c870115c201e4603810906a20d4c5fd80b90132094460a8c2901d61acc26c80af050e30943948030817328dc3748aef04ae02e2057cc2700f202640578877174230a4917890c8213186c6038ae10212309c61480eb1065042630d80eb0c362b840908c2509fa01e40528b350211048630d8ae102c212d4603807918524b443ca87432786186ca26402d8c3619a43338ae100f22fec6038c2901d61bf401687950e8651341a9815f278500b6570802d17f5047e914806682170c6c61d405789c6015a018c1b90061009e1ab8026805300ac014400584a2001207aca1300fd036e0198c6e818310440e4409b82164fa2043c0ab022d017eb3d804480bb18e404d4059894601b2028d0852ca500f602f8058802f00f400b821301ca09b40158241046e01440158fd320ba3bc4820928717610146b439246807b005c072826d04ce025c01f82370b3600f4056813b064100f62cd8237048200ac1ad821304a21904903803d021e284c164403d86b6481c81a83310a764fe40288f3f007a036c8428877236a5aac7f280f480a30d6c90383cf24f6017201ed653007a491a01fc01704ce00fc1ae82370b36166419080f914f204ea01fc01704ce0d7411b859b06423bec16280ad0b32227200bc0c3002e0144128802b212e0394136803f03c61d6c3d096871b21014600b803701ca09b40548ef11fa600ac82e8051208225dc4c5904a80a33bc4028802b20ba25bc5d8401784da047c00b802b20b9005e1368037023e02a400b8267209203947e9808704a2416c0609651054a4ff2060c6031de20304820825120b615942d081d320ae17a4090876f0e9e07c440f90530a2a11f45d041219de21e8414a408784a2416c2d084d9060607b494a897723b208a4140904b05aa1da415f878b0efa1dec3e4876d103e092c12490532722021c6f383fd0982415a08fc0e50056047a060c0c108da0dc208fd6871af5005e072826d002e094408f812107aa416a090c3f71af5047e1fb8d7b20b1005e01580e5090240941cc4007800e005a08ec0070351000e0018b9681b3000c06c411b800605c208cc0070321045e0018296822b000ca014113800e3ec2087c00326690436001858e817f000c05f410b800e1d42084c00316b90416001811e81ff001c1e240fd800e0b8207dc00702d503e6001934a81ef000c51f40f5800624d2078c003153503be0018a7281d7000c66840e98006267a072c00327e9035e0018bd880b3000c02c40d5800626c2069c00711dd03460018e7c819b001c40e40cb8006360a064c0030f79031600182ac8187000c50a40bd800e22c205dc0070fb502e60038636815b000c4d440ab80062eb2054c0032809026e00393a88133001c45940978006366a045c0071159020e00180ac80fb000c4c640798006274203ac003139501ce00189dc80df000c4e6406d8006274a033c00313ad0196001898680c7000c4d34061800626e2026c0031405010e00189fc8073000c4e7401b8006276200cc0031331004e00184208017000c4ea4007906e000e005808302a6002c193800b063a004c05480ab00320654449863b0036094400380830006392413b804300c20c0402681431d964c94a1082bb0072469c4a340618016094400c80131c9209dc001808318020c7405482e504221614005831d05ca094400c80131c9209dc021865900c6) (q (ReplayFast.packedGroup 6 0x304410980f9149d013612885010e061ab433188750a260c92025c6ad2892115201bc48d1e0600da021cdbd1852041402188c514a210541598080806f0d4c52a40278e0614cc0cd96ab025a26741288037009a025c013804b005a005c133870f0cb63ed414d84450c76016c02f931280971c0c128804b2d56267401b804d025a0e942c1836700a101de1ff80d480a336f403f86af145a19942cc91eb07cd01360968367009a36f4b448327047a01ea026c59b01864a4a01bd6dd04a200dcb4596dd0d1e00dc35480092d561c0c096899d0096094404b8027270e014403b80ed005630dc13b8c311f6e03d2021c04d00fa128c021407f804e30a400b80871b7a10540df8a7680f75a2c6f0827880ef408cb408d5e80e34f1c20a80d080d30e04376404980e2311a01dc5bb000900de01b84ff0012459434d86a9099200ec34786a500964fa407685f500924d243f695ca8093024c09c83a4806f378435486a5006e09ea023cde100ed00de0498036807700ec01986a90d4a09dc2da80fc807702e401d86a90d4a09ea01dc0330d361aa46f084ff007500de05d827a80670facb0f84fd002500be12880048007009c019861f0012000c01b83270f9e144c66d4003800600cc00482310c3e030c0008351004e00bc189802b0f9e0106034806e805f00bc0be85de8067039400180c30066005c3808273125e025cb83865b0bee0a3a019c02714520c9c989400f804e09da001c003008e01040078033005a28a40148023029e03140778a19000243145304033805a0c9a001c2510005003e12885010e0600b414393550006003c1de83271452450a001c003004f479c03d826d0066009c1388049058e0e7c30b866501fd0126138826d0092009c019807f03d2026c041808d0116023c04f8877010a1d92047c049010600b4009808520120e340b4408b813a0394138826d0092098c019807f013602a45a48579000a022c1e48ff4811700b41188ab102f212ac5318a43294a0192042d5db013101fe0198097011601fc136804904c6009c1388084811700cc0138263009234940459438810b07a405688412bb614da019c03300f7479c1318049012e08cca544033815a00ca038c2b300e500ce138804904da029c0198271000a098c024826d013a026c03d80710092020c047808d015200cc8f3802704c609b407285250a461b2c0788dc904b60d343a6882716361b640488113110611f2038c4d90026141c02983312832319c2dd8073294a2eaa029cc430b7630fa019c04901360212013c02700a615ec131804904da09c40728083012e01c4050802d0192189c2f785f101a6114407a94a903f600ca069c6b30c5602b2064c17b00a502869028dc90d9501c6013826d01ca043415d40278092026c042807104e2014c2bd8263009201ec2858503170e1a3c0098097015203ec013940d0be60264069408584e23112038c05304da0214016920500e2098c024827101422bfc1aa80a7813615e2050c26d010a00b4038827104c6029a042c071185209b40298263009209c4072809d0c4a02a404d80a1169215e461880e914b605440a78d07180d01c6072826d00a6012471383b3279a3e2c01d82330706166c36f85f51495014e038827104da098c0298085019210fc61640c984e209b4131805300e20214053c04901361424a318578810b012407286b5172a00b4614809d012e026c0548d25169230c42bc80a11742296c1b2808509fa041463980e90dea02d40a881490a9609ac0798af4810b136461489b5294a03a2038c0e52d0e014e024826d01ca479c0f48053021a0aec119811a80a70394138826d04c6479c5ca802d021e0a64086822f03f62fd40114033821a135a002c00500963c52002c00520b615bc0298ffb29a61e8c3ae905b0ade00cc0f1968f044a444c01590ea80a7014c8898071019231145a7807a80e3014c88993ef0c0d014e002905b29b2118c3cd87a30e161f0c3ae83f521d6039494985530c0e01c488585e9073a43e49778053090a08dc1c28427054a1502038ce1304f1001603880e52526154c30380a7010a444ca6c879f0fa20014073910a800b00141ce90eb21f20554325924a810b00cc94e8213199a442c002839d269a43ac87c909f02aa0212053c463089e444c666910a80e301c4081929280e304447fd80a700e104467fd814f08ca01f4088807180e20e7487c41119ff6053c019856b22260e7487c81111f1a181c29f846f2215029e7fd814f0ad6444c0538033073a43e40888f8d0aa6181c29f910b0be6384c237931b04f504461ce90f9000a43ac2b591130a723fec232804908a6442c04d807b08de296a053c0a7020702e4622407180a6053c019846506fe1e8c390807104262a848f38f8d014a254a01dc727007600b4b5640f382be318a071d55522ca0b8a059c0b301c50036004800c8043008405540bd806e00a2037c04b005300a41288f2e805301bc01480c9093d02e604980b8805300a41ec8ecf00920f24793809b8126020a014c0231de600a4b478f3080df16e48d140278b9a16da006c2510135000600081110461000600683df025e02f46038add001a01bc60781030702528c3dd880501e630340008c13004e2fe409094c106a216ec3024121801a01bc60781030702528c3dc87f712622e7a088c00d00de303c08183812946) (ReplayFast.packedGroup 6 0x27c0178013019e0cc430384d90012001412882670d6a0084a1d400d8022001c26c800d005f1464003402b89de0012008c00100520acc014801f0002001411884ab1452431450c400784a200140148001260e0d4491187eb0f2e001c008800f000200a45aa83451271004600380050052488c3f5879700024c1c0b38351005a28a2003c0110052007c00280010566466c18180068043187c30b88a480230044002802924461fac3cb8ad904a20004159930719da0d440078be680230014014801f00020acc983919b060e0c240108011005100861a88231005a299a004c0050012129c50c4009800a008400284eb0012222c0144009800a06f4014801f09d65b243f5879704a2002400084f123be1e640b3802f00910086253806480130c0c2528231000a13ac0148001004200ac016870100120d4432d93070c760342010c029000a018498c930700422eaa015c001000a06f4014801f09d65b243f58797089a00ac98384a703f900ae0968001060601cc06580d1261e009401580c2801f093c007402f80460d4c03a402981de00a4000402386b6008a015c0bf182100a65318e51000a00a42538c28805300ac118800504a200a41c48ba9188e4f1c2788ae88053001461c84db005222649e38115013d00a60158231000a094406180ad2aca4f1c01491e0805712ac002402986a256f4011c0bf001d001608f8251000a047c0008067038a30fc37e802906ea1e54011801f04a22b9c48584d9015e4512014c02306a200a401691448053047c128800580a60012003c00703f629b404f4023804630fc00f80670002047c37e816700522e94015854b031e064c05b8c1b26860cc45a384cf03da09145fe8bf115620cd2015c067014a2b9a014c067187e009e10b8000804730fc0338b430562007c04f839d00ce30fc00f8b430002059c3ca872d0f261fe43408ba5038a1bf415880270046238c1288a61063a01ac0ab884526c2341c0ae80b3006a10ac058809d1836037c092810127423232013c9bf0047298401180410052019c530806b0b362d0a011c0012b66009c1908022804f30fc033925b26c201a460d40238462128cad98067187e00040b3878d2412047c011802717e22d443ab92c31749009e0338c3f023e007c00081670f261fe43ca87bf0f221e049d2805503da084c61f8067174a54ec9a194a31835008e0338b43258a01ac05e402186a200b200fc415003e08c4201802100f203bc00185a300e6000426c84fb0032041406b800b01aa16ec00b865d00ae334c03080c300e21754085402181de019406a83ff093a01b200fc415003e01b42518064803f01dc0774017850202b40018251002e105401d8072802f000c00b80d7050202b4128803b0002000c11f8a66802f000400185c9002e02d498a92ff0b760294576401780ca01cc0e085bb08e100462dd802e8007009c00f85250f5a007c00880170006180c00486a9006e0aea001c02b0022005c0118021003e009c12880030e0659ec32d80891ca6007c12884fd0006025c0d28461088900ae0108011003e009c12884fd0a4a000c38186d70dbe03b4b3d89370ec2025404b8e52802f008400f84fd00061c0c015967b002e1b7c3288a8b0c8a0c8200bc01f09fa009c010802b0022094438180170d5e198c1ce82f08043009c00f82510022000c010803309b20c8401e8351002e1914021403d8042009c00f82510022000c0198327046e0c840158b65057631dc52d812318e500ce0168651002f005c47080331ca500860088003004636f402280091fb100460088465007a009c20c8003019652b40258021276618ec022404b819652b46de8020807b11940088027073a007c26c80030c0600243548573006e0474021401180560c0c013839d0832000c065953d003e13f429284030e06041408694ad097651642e285c906ee0044b3d8c148023314c54589370ec21034063801100b900de1188003010e009c20c801f09fa00dc011848d276a05fc000831514bd00de0018087020a009c20c801f04a2100ca9e810d295a1bd41af81d1006e008424693b5062a03ac08489e080430084a9e4037806e0086020802928b2053c52c401f84a2007c38188f30d6a00b40018a74801f003c13d401f84a20034010801f046e0c9a00fc00d0042009c00b87030832000c0968303064214bc0cc801f24de1ab4a5083010cd20dec63b84550079007e508814b1df60c0436f9179076e46bc1dd80e3237e007c36a4021809a0144001870300420024387859b0096325a010c04d00a2000c381805b0042012c6de402180a2008402fc75717e9016e02880210296117c5fa4051804e1064057800300a21cf42bb4021815e009c20c80210006016c5fa805080b702bc013841900421cf402d882d0aed016e38186ad0cc6000c0578a1101fd008638196170e06008417e814b0d5a199433193b301fe009c20c873d145215da010d26f0c7600840018027083228a4028d165228647e410540218c7607b40018027080607ec0288087020a36f44f094e9016a03642e489bd0ee61cb401080e080a307ec0569696809b04b4001c001041a01340048003276a02ac05b802129d20944280802708064bfc1a89353006d000e026802b009a1c0c1288513041a185c0048501089a009c2bb91430416199ca6e80b9129246bc001836b0c8e))) (q (ReplayFast.packedGroup 5 0x5600287050f261fe400380090566007c0e280130b762f7c0e78adf09b22692009c0092632001a004c00b000e0714002800311d2311c574835900121e543a1872d0f7e1edc05284f92786028c48f804f031e05640b0815b17fe30a461c867309f609f426a8c33074e128c11885a3166a100c60e80dd07c60f742b380da801300140018c4715d20d64379800b000e07143b8834906e6030c056823100124f1a008cae307fe2b7a005c0050006002c533400d83c23082005ca63000e4c6450c400986361342003c0050002019400d800700c60c4406180090382007c001807304a216ec493914b083200e2003c009000a001c00080650382006c00f800300e609442dd801901ae13e497d81cf00220184006800b129a13ec40c80d122a5004600280ad0036000c03985bb000201940e0865d11ce334c41080d1003a133c01c400d800a001c0568009000604340968117004a034405f8c2e80130c0c0028001000601cc00c81890f1e201406b8009015a030c128801b09f2239c628800b00ea53042eb803f10a10026002800100ca070400d801f000601cc00c80d70365001e0328231000a001c0018073003213dc2728079001609f402c40078002001400180d7003208c403280ab000e0c840008019000a000c03980150f2a1e2c254807900b20014001807304fa46f4104800a800f00140018073002a1e543a184a900f201bc0a784a3030201b413e800a800b004c004800700f200a400f800504a2004400c800d005a0e241a8800b053e0002008c0070021004e0038013002301cc000801900220082009c0ad0186004c1818009000e01e412880ab0712046402385910b2e06bc0664021800e01cc0148005003206f403a865f06ae0302009c0070052007c0028001002601cc2788018802700040038029003e00141288023003201d41a980f723c100460038029003e00140d684f1018602b405f830318220342006c231000e00142558064800f0014014801f0002001c056800d0022008400980b50b92071c37d891d07b60a34b3281ed02d20c0c02f402189de2b2a009c5c90cfe07ca008c029000e001400682310956004405294a51485004600380ad0052007c00281c726be2b2a006c011001a0004014800504a200b41c483510e8e4c1a008c0070002001401480112d9624745d540118022004c01380288027001c05680010052007c002893b175500460068007000a00a45658aed143206ac0aa84a1020e2b8c5d48886801b001c0568005038e00240148ba10b9200343b18c2c801b00247118001001200a4002802d06a22b840159306800f001c26c8029003e094400082b3001a) (q (ReplayFast.packedGroup 2 0x1c159800b000a000c0b38771068a091a006c0090016001c0078231001a1174008400d8f2a1cb400980050006001c00482b3003e2bb4018800c8023002c118800509460042007c00500060944004801506a21b2c00b800f06d100563ca872d000e0024159801f000a000c00a8aed121600c426c8b351841) (ReplayFast.packedGroup 0 0x400680090dfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36588 : (runProg 6 (evenMask 217) (s36588,get4 s36588 0) p36588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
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
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h34 h38 h44 h76 h78 h86 h88 h90 h96 h98 h100 h102 h108 h116 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,Z7107,(R u1 Z3 1)⟩,⟨Z951,(R Z4886 u120 120),Z951,Z951⟩,⟨Z2029,(R (R Z5530 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2961,Z6306,Z2961,Z2961⟩⟩,⟨⟨(R u100 Z183 100),(R Z4116 u76 76),Z7266,(R u100 Z183 100)⟩,⟨Z1129,(R (R Z5006 u76 76) u96 96),Z1129,Z1129⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5728 u96 96),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3198,Z6580,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z414 1),(R Z4458 u120 120),(R Z7545 u88 88),(R u1 Z414 1)⟩,⟨Z1393,(R Z5166 u78 78),Z1393,Z1393⟩,⟨Z2386,(R Z5869 u120 120),Z2386,Z2386⟩,⟨(R u127 Z3291 127),Z6772,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z694,(R (R Z4733 u76 76) u78 78),Z7822,Z694⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6118,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3575,Z6939,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z7144,(R u65 Z29 65)⟩,⟨Z981,(R (R Z4915 u76 76) u78 78),Z981,Z981⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5565 u26 26) u90 90),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3012,(R Z6378 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4178 u78 78) u120 120),(R Z7319 u88 88),(R u38 Z251 38)⟩,⟨Z1187,(R Z5040 u76 76),Z1187,Z1187⟩,⟨(R u44 Z2249 44),(R Z5748 u96 96),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3218,Z6630,Z3218,Z3218⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4542 u96 96) u120 120),Z7603,(R Z482 u26 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5187 u78 78) u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2478,Z5983,Z2478,Z2478⟩,⟨Z3359,Z6817,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),(R Z4762 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5424 u26 26) u90 90),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2707 49),Z6154,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,Z6975,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R Z7174 u88 88),(R u65 Z62 65)⟩,⟨(R u116 Z1016 116),(R Z4936 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2128,(R (R Z5582 u26 26) u90 90),Z2128,Z2128⟩,⟨(R u127 Z3061 127),Z6434,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4348,(R Z7404 u88 88),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R Z5068 u78 78),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,Z5828,Z2326,Z2326⟩,⟨(R u63 Z3238 63),Z6695,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4650,Z7660,(R u79 Z555 79)⟩,⟨Z1490,(R (R Z5229 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2522 49),Z6030,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3455,Z6859,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z764 15),Z4807,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z5462 u96 96),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u86 Z2797 86),Z6190,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3688,Z7015,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4070 u76 76),Z7226,(R u65 Z128 65)⟩,⟨(R u86 Z1107 86),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u44 Z2149 44),(R Z5656 u96 96),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3140 63),Z6490,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z377,(R (R Z4404 u26 26) u90 90),(R Z7501 u88 88),Z377⟩,⟨Z1366,(R (R (R Z5108 u26 26) u78 78) u90 90),Z1366,Z1366⟩,⟨(R u38 Z2356 38),Z5848,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3258 127),(R Z6734 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4688,Z7710,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5263 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6076,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3501,Z6899,Z3501,Z3501⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4831,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1998,Z5504,Z1998,Z1998⟩,⟨Z2883,Z6230,Z2883,Z2883⟩,⟨Z3759,Z7056,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,Z7112,(R u1 Z12 1)⟩,⟨Z964,(R Z4891 u120 120),Z964,Z964⟩,⟨(R u38 Z2034 38),(R (R (R Z5536 u26 26) u90 90) u96 96),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2987 u26 26),Z6334,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4138 u78 78),Z7272,(R u1 Z200 1)⟩,⟨Z1142,(R (R Z5010 u76 76) u96 96),Z1142,Z1142⟩,⟨(R u44 Z2198 44),(R Z5732 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3202,Z6599,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z437 65),(R Z4470 u96 96),(R Z7551 u88 88),(R u65 Z437 65)⟩,⟨Z1401,(R Z5170 u78 78),Z1401,Z1401⟩,⟨(R (R Z2399 u78 78) u102 102),Z5951,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3317,Z6786,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4740 u76 76) u96 96),Z7839,(R u15 Z726 15)⟩,⟨(R (R Z1789 u33 33) u36 36),Z5302,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2633 113),Z6126,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z6952 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7150,(R u65 Z34 65)⟩,⟨(R Z992 u52 52),(R Z4922 u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z2105 u33 33),(R (R (R Z5569 u26 26) u90 90) u120 120),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z3016 u90 90),(R Z6388 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u86 Z276 86),Z4194,Z7336,(R u86 Z276 86)⟩,⟨Z1191,(R (R Z5044 u76 76) u120 120),Z1191,Z1191⟩,⟨(R u44 Z2258 44),(R Z5752 u96 96),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3222,Z6640,Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4622,Z7614,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1447,(R Z5192 u78 78),Z1447,Z1447⟩,⟨Z2500,Z5999,Z2500,Z2500⟩,⟨Z3392,Z6822,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),(R Z4773 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),(R (R Z5429 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2732 113),Z6164,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3645,Z6981,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R Z7188 u88 88),(R u65 Z67 65)⟩,⟨(R Z1045 u22 22),(R Z4959 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2134,(R (R Z5586 u26 26) u90 90),Z2134,Z2134⟩,⟨Z3071,Z6458,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R Z4360 u120 120),Z7422,(R u79 Z341 79)⟩,⟨Z1280,(R Z5072 u78 78),Z1280,Z1280⟩,⟨Z2330,(R Z5832 u120 120),Z2330,Z2330⟩,⟨(R u63 Z3244 63),Z6711,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4660,Z7669,(R u44 Z569 44)⟩,⟨Z1495,(R (R Z5234 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6039,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3462,Z6867,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4813 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5486,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u63 Z2815 63),Z6202,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,Z7021,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4080 u76 76) u96 96),Z7231,Z141⟩,⟨(R u86 Z1111 86),(R (R Z4980 u76 76) u96 96),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u34 Z2153 34),(R Z5661 u96 96),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3154 127),Z6507,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z383,(R (R (R Z4409 u26 26) u90 90) u120 120),(R Z7508 u88 88),Z383⟩,⟨Z1371,(R (R (R (R Z5112 u26 26) u78 78) u90 90) u120 120),Z1371,Z1371⟩,⟨Z2360,Z5853,Z2360,Z2360⟩,⟨(R u127 Z3263 127),Z6744,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4698 u120 120),Z7728,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5267 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z6088,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3514,Z6906,Z3514,Z3514⟩⟩,⟨⟨(R u86 Z903 86),(R Z4853 u96 96),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2004,(R (R (R Z5510 u26 26) u90 90) u96 96),Z2004,Z2004⟩,⟨(R u49 Z2920 49),Z6246,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3763,Z7067,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z7119,(R u65 Z21 65)⟩,⟨Z969,(R Z4898 u120 120),Z969,Z969⟩,⟨(R u38 Z2044 38),(R (R (R Z5540 u26 26) u90 90) u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2991 u26 26),(R Z6350 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4158 u78 78),Z7288,(R u65 Z226 65)⟩,⟨Z1168,(R Z5031 u76 76),Z1168,Z1168⟩,⟨(R Z2237 u108 108),(R Z5736 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3210,Z6608,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z447 65),Z4498,(R Z7563 u88 88),(R u65 Z447 65)⟩,⟨Z1411,(R (R Z5175 u78 78) u120 120),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5960,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z6799 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),(R Z4747 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1798 100),(R Z5307 u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u116 Z2682 116),Z6138,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3616,Z6962,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3976 u76 76),Z7156,(R u1 Z38 1)⟩,⟨Z999,(R (R Z4926 u76 76) u96 96),Z999,Z999⟩,⟨Z2112,(R (R Z5573 u26 26) u90 90),Z2112,Z2112⟩,⟨(R u63 Z3025 63),(R Z6399 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4238,Z7352,(R u15 Z302 15)⟩,⟨Z1201,(R Z5052 u76 76),Z1201,Z1201⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5820 u120 120),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3226,Z6652,Z3226,Z3226⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4630,Z7628,(R (R Z510 u78 78) u90 90)⟩,⟨Z1468,Z5215,Z1468,Z1468⟩,⟨Z2504,Z6007,Z2504,Z2504⟩,⟨Z3412,Z6828,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z755 79),Z4780,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R Z5440 u120 120),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6172,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,Z6986,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4040 u120 120),(R Z7206 u88 88),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R Z4964 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2139 44),(R Z5603 u96 96),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u116 Z3106 116),Z6466,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z349,(R (R Z4370 u26 26) u90 90),Z7443,Z349⟩,⟨(R Z1286 u90 90),(R Z5095 u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2343,Z5837,Z2343,Z2343⟩,⟨(R u127 Z3250 127),Z6720,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4668,Z7677,(R u44 Z581 44)⟩,⟨Z1500,Z5245,Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6054,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z6880,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4819 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z5491 u120 120),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u127 Z2849 127),Z6207,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3729,Z7037,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4098 u76 76),Z7237,(R Z165 u36 36)⟩,⟨(R u86 Z1121 86),(R Z4986 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2169,(R Z5690 u120 120),Z2169,Z2169⟩,⟨(R u127 Z3165 127),Z6530,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4420 u26 26) u90 90),(R Z7515 u88 88),(R Z400 u88 88)⟩,⟨Z1381,(R Z5131 u78 78),Z1381,Z1381⟩,⟨Z2364,Z5858,Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R Z6750 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z677,(R Z4710 u120 120),Z7797,Z677⟩,⟨Z1628,(R Z5289 u120 120),Z1628,Z1628⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6098,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3536,Z6911,Z3536,Z3536⟩⟩,⟨⟨Z924,Z4876,Z924,Z924⟩,⟨Z2015,(R (R Z5517 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6272,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,(R Z7083 u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7124,(R u65 Z25 65)⟩,⟨Z973,(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),Z973,Z973⟩,⟨(R u100 Z2061 100),(R (R Z5561 u26 26) u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3002,(R Z6370 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),(R Z4172 u78 78),(R Z7309 u88 88),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z5035 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2243 44),(R (R Z5740 u96 96) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3214,Z6623,Z3214,Z3214⟩⟩,⟨⟨Z455,Z4512,Z7581,Z455⟩,⟨(R Z1417 u26 26),(R Z5179 u78 78),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5974 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,Z6806,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4754 u26 26) u78 78) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,(R Z5311 u120 120),Z1809,Z1809⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6144,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3620,Z6970,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z3996 u26 26) u90 90),Z7162,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u116 Z1006 116),(R Z4932 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2119,(R (R (R Z5578 u26 26) u90 90) u120 120),Z2119,Z2119⟩,⟨(R u127 Z3050 127),Z6406,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4326 u96 96),Z7382,(R u15 Z315 15)⟩,⟨(R Z1208 u22 22),(R (R (R Z5059 u26 26) u78 78) u90 90),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2304,Z5824,Z2304,Z2304⟩,⟨(R u63 Z3232 63),Z6668,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4640 u120 120),Z7636,(R u15 Z519 15)⟩,⟨Z1479,(R (R Z5223 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z6022,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,Z6837,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4799 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),(R Z5457 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,Z6182,Z2753,Z2753⟩,⟨Z3680,Z7009,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4054 u76 76),(R Z7211 u88 88),(R u65 Z116 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u34 Z2145 34),Z5627,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u116 Z3115 116),Z6479,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z369,(R (R Z4392 u26 26) u90 90),(R Z7490 u88 88),Z369⟩,⟨Z1355,(R (R (R Z5102 u26 26) u78 78) u90 90),Z1355,Z1355⟩,⟨Z2348,Z5841,Z2348,Z2348⟩,⟨(R u127 Z3254 127),Z6725,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,Z4680,Z7698,Z618⟩,⟨Z1516,Z5254,Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6070,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,Z6890,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4823 u26 26) u90 90) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z5496 u120 120),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨Z2875,Z6220,Z2875,Z2875⟩,⟨Z3739,Z7044,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4108 u76 76),Z7247,(R u100 Z174 100)⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z4999 u76 76) u120 120),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5705 u120 120),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3194,Z6574,Z3194,Z3194⟩⟩,⟨⟨(R Z404 u88 88),Z4444,(R Z7537 u88 88),(R Z404 u88 88)⟩,⟨Z1388,(R (R (R Z5145 u78 78) u96 96) u120 120),Z1388,Z1388⟩,⟨(R u38 Z2368 38),Z5862,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3271 63),Z6760,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,Z4720,Z7813,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5293,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),Z6108,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3553,Z6920,Z3553,Z3553⟩⟩,⟨⟨Z941,Z4881,Z941,Z941⟩,⟨Z2024,(R (R (R Z5521 u26 26) u90 90) u96 96),Z2024,Z2024⟩,⟨(R u113 Z2953 113),(R Z6294 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3829,(R Z7091 u88 88),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,Z7109,(R u1 Z5 1)⟩,⟨Z952,Z4887,Z952,Z952⟩,⟨Z2030,(R (R Z5531 u26 26) u90 90),Z2030,Z2030⟩,⟨Z2965,Z6323,Z2965,Z2965⟩⟩,⟨⟨(R u100 Z186 100),(R Z4120 u76 76),Z7268,(R u100 Z186 100)⟩,⟨Z1130,(R (R Z5007 u76 76) u96 96),Z1130,Z1130⟩,⟨Z2189,(R (R Z5729 u96 96) u120 120),Z2189,Z2189⟩,⟨Z3199,Z6587,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z415 1),(R Z4460 u120 120),(R Z7546 u88 88),(R u1 Z415 1)⟩,⟨Z1394,(R Z5167 u78 78),Z1394,Z1394⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5870 u120 120),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3293 127),Z6775,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z695,(R Z4734 u76 76),Z7828,Z695⟩,⟨(R (R Z1786 u33 33) u36 36),Z5298,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6122,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3578,(R Z6947 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7145,(R u65 Z30 65)⟩,⟨Z982,(R (R Z4917 u76 76) u78 78),Z982,Z982⟩,⟨Z2083,(R (R Z5566 u26 26) u90 90),Z2083,Z2083⟩,⟨(R Z3013 u90 90),(R Z6380 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4180 u78 78) u120 120),Z7321,(R u38 Z256 38)⟩,⟨Z1188,(R Z5041 u76 76),Z1188,Z1188⟩,⟨(R u44 Z2252 44),(R Z5749 u96 96),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3219,Z6631,Z3219,Z3219⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4544 u96 96) u120 120),Z7604,(R Z483 u26 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5189 u78 78),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2494,Z5984,Z2494,Z2494⟩,⟨Z3372,Z6818,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),(R Z4764 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5426 u26 26) u90 90),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u49 Z2719 49),Z6155,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,Z6976,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4022,Z7176,(R u65 Z63 65)⟩,⟨(R Z1017 u88 88),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2130,(R (R Z5583 u26 26) u90 90),Z2130,Z2130⟩,⟨(R u127 Z3062 127),Z6442,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4352,(R Z7409 u88 88),(R u79 Z334 79)⟩,⟨Z1273,(R Z5069 u78 78),Z1273,Z1273⟩,⟨Z2327,(R Z5829 u120 120),Z2327,Z2327⟩,⟨(R u63 Z3239 63),Z6696,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4652,Z7663,(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5231 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6031,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3456,Z6861,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z765 15),Z4809,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1927 38),(R Z5463 u96 96),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6198,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3697,Z7016,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4072 u76 76),Z7227,(R u65 Z129 65)⟩,⟨(R u86 Z1108 86),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u44 (R u34 Z2150 34) 44),(R Z5658 u96 96),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨(R u127 Z3151 127),Z6491,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z378,(R (R Z4405 u26 26) u90 90),(R Z7504 u88 88),Z378⟩,⟨Z1367,(R (R (R Z5109 u26 26) u78 78) u90 90),Z1367,Z1367⟩,⟨(R u38 Z2357 38),Z5849,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3259 127),Z6736,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4692,Z7714,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5264 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6078,Z2541,Z2541⟩,⟨Z3505,Z6900,Z3505,Z3505⟩⟩,⟨⟨(R Z887 u22 22),(R Z4835 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1999,Z5505,Z1999,Z1999⟩,⟨(R Z2884 u52 52),Z6231,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3760,Z7057,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3858,Z7114,(R (R u1 Z18 1) u33 33)⟩,⟨Z965,Z4892,Z965,Z965⟩,⟨Z2038,(R (R (R Z5537 u26 26) u90 90) u96 96),Z2038,Z2038⟩,⟨(R Z2988 u26 26),Z6342,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4140 u78 78),Z7274,(R u1 Z213 1)⟩,⟨Z1153,(R (R Z5011 u76 76) u96 96),Z1153,Z1153⟩,⟨Z2229,(R Z5733 u96 96),Z2229,Z2229⟩,⟨Z3203,Z6603,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z440 65),Z4482,(R Z7555 u88 88),(R u65 Z440 65)⟩,⟨Z1402,(R Z5172 u78 78),Z1402,Z1402⟩,⟨(R (R Z2400 u78 78) u102 102),Z5955,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3318,Z6791,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),(R Z4743 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1791 u33 33),Z5303,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2635 113),Z6134,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R Z6955 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z7151,Z35⟩,⟨(R Z995 u52 52),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z2107 u33 33),(R (R Z5570 u26 26) u90 90),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z3017 u90 90),(R Z6394 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4198 u26 26) u90 90),Z7341,(R u86 Z285 86)⟩,⟨Z1192,(R Z5045 u76 76),Z1192,Z1192⟩,⟨(R u44 Z2261 44),Z5817,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3223,Z6647,Z3223,Z3223⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4624,Z7616,(R (R Z507 u76 76) u78 78)⟩,⟨Z1452,(R (R Z5208 u26 26) u90 90),Z1452,Z1452⟩,⟨(R Z2501 u108 108),Z6000,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3395,Z6823,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z752 79),Z4776,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1880 38),(R (R Z5430 u26 26) u90 90),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2733 113),Z6166,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3647,Z6983,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R Z7202 u88 88),(R u65 Z69 65)⟩,⟨(R Z1046 u22 22),(R Z4960 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,Z5597,Z2135,Z2135⟩,⟨(R u44 Z3087 44),Z6460,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z343 79),Z4362,Z7423,(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z5088 u26 26) u78 78) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2338,Z5833,Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R Z6717 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z573,(R Z4662 u120 120),Z7671,Z573⟩,⟨Z1496,(R Z5236 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6042,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z6868,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4814 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5487,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u63 Z2826 63),Z6203,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,Z7025,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z158,(R Z4090 u76 76),Z7232,Z158⟩,⟨(R u86 Z1112 86),(R Z4983 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u34 Z2154 34),Z5681,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3162 127),Z6510,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z390,(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z7510 u88 88),Z390⟩,⟨Z1375,(R (R (R Z5113 u26 26) u78 78) u90 90),Z1375,Z1375⟩,⟨Z2361,(R Z5854 u120 120),Z2361,Z2361⟩,⟨Z3264,Z6746,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),(R Z4700 u120 120),Z7729,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5285,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6094,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3517,Z6908,Z3517,Z3517⟩⟩,⟨⟨(R Z914 u90 90),(R Z4855 u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2006,(R (R Z5514 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u49 Z2921 49),Z6247,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3764,Z7070,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z7120,(R u65 Z22 65)⟩,⟨Z970,Z4899,Z970,Z970⟩,⟨(R u38 Z2045 38),(R (R (R Z5541 u26 26) u90 90) u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2992,(R Z6352 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z227 65),(R Z4160 u78 78),Z7292,(R u65 Z227 65)⟩,⟨Z1171,(R Z5032 u76 76),Z1171,Z1171⟩,⟨(R Z2238 u108 108),(R Z5737 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3211,Z6615,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z449 65),Z4500,(R Z7566 u88 88),(R u65 Z449 65)⟩,⟨Z1412,(R Z5176 u78 78),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5962,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,(R Z6802 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4748 u76 76) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1799 100),Z5308,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6139,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3617,Z6964,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z3980 u78 78),Z7157,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u116 Z1000 116),(R Z4929 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2113,(R (R (R Z5574 u26 26) u90 90) u120 120),Z2113,Z2113⟩,⟨(R u63 Z3037 63),(R Z6400 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4242 u120 120),Z7368,(R u15 Z305 15)⟩,⟨Z1202,(R (R Z5054 u76 76) u120 120),Z1202,Z1202⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5821,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3227,Z6658,Z3227,Z3227⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4634,Z7629,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1470,Z5218,Z1470,Z1470⟩,⟨(R Z2505 u108 108),Z6008,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3413,Z6830,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z757 79),(R Z4781 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1913,Z5442,Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z6174,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,Z6990,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R Z7207 u88 88),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2140 44),(R (R Z5605 u96 96) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u116 Z3108 116),Z6467,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z353,(R (R Z4374 u26 26) u90 90),Z7470,Z353⟩,⟨Z1287,(R Z5098 u78 78),Z1287,Z1287⟩,⟨Z2344,Z5838,Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z6722,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z582,Z4672,Z7683,Z582⟩,⟨Z1503,Z5246,Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z6058,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z6883,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4820 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z5492,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u127 Z2850 127),Z6210,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3733,(R Z7039 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4100 u76 76),Z7240,(R Z166 u36 36)⟩,⟨(R u86 Z1122 86),(R Z4987 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2172,Z5691,Z2172,Z2172⟩,⟨(R u127 Z3166 127),Z6531,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z401,(R Z4426 u96 96),(R Z7518 u88 88),Z401⟩,⟨Z1382,(R (R Z5140 u78 78) u96 96),Z1382,Z1382⟩,⟨(R u38 Z2365 38),Z5859,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3268 63),Z6752,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z681,(R Z4712 u120 120),Z7799,Z681⟩,⟨Z1629,Z5290,Z1629,Z1629⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6099,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3542,Z6913,Z3542,Z3542⟩⟩,⟨⟨Z934,Z4877,Z934,Z934⟩,⟨Z2016,(R (R (R Z5518 u26 26) u90 90) u120 120),Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6279,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3813,(R Z7084 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,Z7126,(R u65 Z26 65)⟩,⟨Z975,(R (R Z4909 u76 76) u78 78),Z975,Z975⟩,⟨(R u100 Z2063 100),(R (R Z5562 u26 26) u90 90),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3003,(R Z6371 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z244,(R Z4173 u78 78),(R Z7313 u88 88),Z244⟩,⟨(R Z1179 u88 88),(R Z5036 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2245 44),(R Z5741 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3215,Z6624,Z3215,Z3215⟩⟩,⟨⟨Z459,(R Z4522 u96 96),Z7586,Z459⟩,⟨Z1429,(R (R Z5180 u78 78) u120 120),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5975 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3353,Z6807,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4757 u78 78) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R (R Z5418 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6146,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3632,Z6971,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,Z7168,(R u1 Z43 1)⟩,⟨Z1010,(R Z4933 u76 76),Z1010,Z1010⟩,⟨Z2121,(R (R Z5579 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z6422,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4328 u96 96),Z7387,(R u15 Z318 15)⟩,⟨Z1235,(R (R Z5062 u78 78) u96 96),Z1235,Z1235⟩,⟨Z2317,(R Z5825 u120 120),Z2317,Z2317⟩,⟨(R u63 Z3234 63),Z6670,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4644,Z7639,(R u15 Z531 15)⟩,⟨Z1480,(R (R (R Z5224 u26 26) u90 90) u96 96),Z1480,Z1480⟩,⟨(R u49 Z2513 49),Z6023,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3434,Z6838,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z761 15),Z4800,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),(R Z5458 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2767 38),Z6184,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3682,Z7010,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4064 u76 76),(R Z7213 u88 88),(R u65 Z117 65)⟩,⟨Z1063,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1063,Z1063⟩,⟨Z2146,Z5630,Z2146,Z2146⟩,⟨(R Z3120 u108 108),Z6486,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z372,(R (R Z4394 u26 26) u90 90),(R Z7494 u88 88),Z372⟩,⟨Z1356,(R (R (R Z5103 u26 26) u78 78) u90 90),Z1356,Z1356⟩,⟨(R u38 Z2350 38),Z5842,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3255 127),Z6727,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4682 u120 120),Z7699,(R u15 Z619 15)⟩,⟨(R u86 Z1535 86),(R Z5260 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2536 113),Z6071,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,Z6893,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4824 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1944 38),Z5497,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2880 u52 52),Z6226,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3741,Z7046,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4110 u76 76) u120 120),Z7257,(R u100 Z177 100)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5001 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2185 u108 108),(R Z5725 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3195,Z6575,Z3195,Z3195⟩⟩,⟨⟨(R Z405 u88 88),Z4446,(R Z7539 u88 88),(R Z405 u88 88)⟩,⟨Z1389,(R (R Z5146 u78 78) u96 96),Z1389,Z1389⟩,⟨Z2375,(R Z5863 u120 120),Z2375,Z2375⟩,⟨(R u63 Z3272 63),(R Z6765 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,(R Z4722 u120 120),Z7817,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5294,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z6110,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3557,Z6925,Z3557,Z3557⟩⟩,⟨⟨Z948,Z4882,Z948,Z948⟩,⟨Z2025,(R (R Z5525 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u113 Z2955 113),(R Z6295 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3830,(R Z7093 u88 88),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,Z7110,(R u1 Z8 1)⟩,⟨Z960,Z4889,Z960,Z960⟩,⟨(R u38 Z2032 38),(R (R (R Z5534 u26 26) u90 90) u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2977,Z6326,Z2977,Z2977⟩⟩,⟨⟨(R Z188 u76 76),(R Z4122 u78 78),Z7270,(R Z188 u76 76)⟩,⟨Z1132,(R (R Z5008 u76 76) u96 96),Z1132,Z1132⟩,⟨(R u44 Z2191 44),(R Z5730 u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3200,Z6588,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),Z4464,(R Z7548 u88 88),(R u1 Z426 1)⟩,⟨Z1399,(R Z5168 u78 78),Z1399,Z1399⟩,⟨(R Z2397 u78 78),(R Z5872 u120 120),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3296 127),Z6777,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z696,(R Z4736 u76 76),Z7829,Z696⟩,⟨(R (R Z1787 u33 33) u36 36),Z5299,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6123,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3587,(R Z6948 u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7146,(R u65 Z31 65)⟩,⟨Z984,(R (R (R Z4918 u76 76) u78 78) u120 120),Z984,Z984⟩,⟨Z2084,(R (R Z5567 u26 26) u90 90),Z2084,Z2084⟩,⟨(R Z3014 u90 90),(R Z6386 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4184 u78 78),Z7331,(R u38 Z262 38)⟩,⟨Z1189,(R Z5042 u76 76),Z1189,Z1189⟩,⟨(R u44 Z2254 44),(R (R Z5750 u96 96) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3220,Z6632,Z3220,Z3220⟩⟩,⟨⟨(R Z484 u26 26),(R Z4546 u96 96),Z7606,(R Z484 u26 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5190 u78 78) u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2495,Z5986,Z2495,Z2495⟩,⟨Z3375,Z6820,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z749 79),Z4769,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R Z5427 u26 26) u90 90),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u113 Z2727 113),Z6162,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,Z6978,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,Z7181,(R u65 Z64 65)⟩,⟨Z1023,(R (R Z4955 u76 76) u96 96),Z1023,Z1023⟩,⟨Z2131,(R (R (R Z5584 u26 26) u90 90) u120 120),Z2131,Z2131⟩,⟨(R u127 Z3063 127),Z6447,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4354,Z7412,(R u79 Z335 79)⟩,⟨Z1274,(R (R Z5070 u78 78) u120 120),Z1274,Z1274⟩,⟨Z2328,Z5830,Z2328,Z2328⟩,⟨(R u63 Z3241 63),Z6699,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4656,Z7665,(R u79 Z557 79)⟩,⟨Z1492,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6034,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z6863,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z766 15),(R Z4810 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1928 38),Z5481,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2806,Z6199,Z2806,Z2806⟩,⟨Z3699,Z7018,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u76 76),Z7229,(R u65 Z130 65)⟩,⟨(R u86 Z1109 86),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R Z5659 u96 96),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨(R u127 Z3152 127),Z6492,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z379,(R (R Z4406 u26 26) u90 90),(R Z7505 u88 88),Z379⟩,⟨Z1369,(R (R (R Z5110 u26 26) u78 78) u90 90),Z1369,Z1369⟩,⟨Z2358,(R Z5850 u120 120),Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z6737,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4694,Z7716,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5265 u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6079,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3506,(R Z6903 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4842,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2001,(R Z5506 u120 120),Z2001,Z2001⟩,⟨(R Z2885 u52 52),Z6232,(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3761,Z7062,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7116,(R u65 Z19 65)⟩,⟨Z966,Z4893,Z966,Z966⟩,⟨Z2039,(R (R (R Z5538 u26 26) u90 90) u96 96),Z2039,Z2039⟩,⟨(R Z2989 u26 26),Z6346,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4142 u78 78),Z7276,(R u65 Z221 65)⟩,⟨Z1154,(R Z5029 u76 76),Z1154,Z1154⟩,⟨Z2230,(R Z5734 u96 96),Z2230,Z2230⟩,⟨Z3208,Z6604,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z441 65),Z4488,(R Z7556 u88 88),(R u65 Z441 65)⟩,⟨Z1403,(R Z5173 u78 78),Z1403,Z1403⟩,⟨Z2401,Z5958,Z2401,Z2401⟩,⟨Z3320,(R Z6794 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R Z4744 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1796 100),(R Z5304 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2636 113),Z6135,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R Z6957 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,Z7152,(R u1 Z36 1)⟩,⟨(R Z996 u52 52),(R Z4924 u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R Z2108 u33 33),(R (R Z5571 u26 26) u90 90),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z3018,(R Z6395 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4210 u96 96),Z7346,(R (R Z295 u78 78) u102 102)⟩,⟨Z1199,(R Z5046 u76 76),Z1199,Z1199⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5818,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3224,Z6648,Z3224,Z3224⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4626,Z7617,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1464,Z5209,Z1464,Z1464⟩,⟨(R Z2502 u108 108),Z6003,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3397,Z6825,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z753 79),Z4777,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1897 u33 33),(R Z5432 u96 96),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2738 113),Z6167,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,Z6984,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4036,(R Z7203 u88 88),(R Z87 u98 98)⟩,⟨(R Z1048 u22 22),(R Z4962 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2136,(R Z5600 u96 96),Z2136,Z2136⟩,⟨(R Z3093 u52 52),Z6463,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4364,Z7427,(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R (R Z5091 u78 78) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2339,(R Z5835 u120 120),Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z6718,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,(R Z4664 u120 120),Z7672,Z579⟩,⟨Z1497,Z5240,Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R Z6046 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,Z6872,Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z4815 u26 26) u90 90) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u38 Z1934 38),Z5488,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2846 127),Z6204,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3725,Z7032,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4092 u76 76),Z7234,(R Z163 u36 36)⟩,⟨(R u86 Z1119 86),(R Z4984 u76 76),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u34 Z2156 34),Z5683,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3163 127),Z6518,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z392,(R (R Z4414 u26 26) u90 90),(R Z7511 u88 88),Z392⟩,⟨Z1376,(R (R (R Z5114 u26 26) u78 78) u90 90),Z1376,Z1376⟩,⟨(R u38 Z2362 38),Z5856,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3265 63),Z6747,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4704,Z7732,(R u79 Z660 79)⟩,⟨Z1617,Z5287,Z1617,Z1617⟩,⟨(R u49 Z2550 49),Z6095,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3521,Z6909,Z3521,Z3521⟩⟩,⟨⟨Z917,(R (R Z4856 u96 96) u120 120),Z917,Z917⟩,⟨Z2007,(R (R Z5515 u26 26) u90 90),Z2007,Z2007⟩,⟨(R u49 Z2932 49),Z6248,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3765,Z7080,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,Z7121,(R u65 Z23 65)⟩,⟨Z971,(R Z4901 u120 120),Z971,Z971⟩,⟨(R u38 Z2046 38),(R (R Z5559 u26 26) u90 90),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2994,(R Z6354 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z233 65),(R Z4164 u78 78),(R Z7293 u88 88),(R u65 Z233 65)⟩,⟨Z1174,(R (R Z5033 u76 76) u120 120),Z1174,Z1174⟩,⟨(R Z2240 u108 108),(R Z5738 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3212,Z6616,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z450 65),(R Z4502 u120 120),Z7571,(R u65 Z450 65)⟩,⟨Z1413,(R Z5177 u78 78),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5964,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R Z6804 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),(R Z4749 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1800 100),Z5309,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6140,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3618,Z6965,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,Z7159,(R u1 Z40 1)⟩,⟨Z1004,(R Z4930 u76 76),Z1004,Z1004⟩,⟨Z2115,(R (R Z5576 u26 26) u90 90),Z2115,Z2115⟩,⟨(R u127 Z3045 127),Z6402,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4314 u26 26) u90 90),Z7370,(R u15 Z308 15)⟩,⟨(R Z1203 u22 22),(R (R Z5055 u76 76) u120 120),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2295,Z5822,Z2295,Z2295⟩,⟨Z3228,Z6659,Z3228,Z3228⟩⟩,⟨⟨Z512,Z4636,Z7632,Z512⟩,⟨Z1471,(R Z5219 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6015,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,Z6832,Z3417,Z3417⟩⟩,⟨⟨Z758,Z4782,Z758,Z758⟩,⟨Z1917,Z5453,Z1917,Z1917⟩,⟨(R u113 Z2745 113),(R Z6178 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3672,Z7001,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R Z7208 u88 88),(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u34 Z2141 34),(R Z5606 u96 96),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3110,Z6470,Z3110,Z3110⟩⟩,⟨⟨Z365,(R (R (R Z4378 u26 26) u90 90) u96 96),Z7488,Z365⟩,⟨Z1341,(R (R Z5099 u78 78) u120 120),Z1341,Z1341⟩,⟨Z2345,Z5839,Z2345,Z2345⟩,⟨(R u127 Z3252 127),Z6723,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4676,Z7684,(R u44 Z585 44)⟩,⟨Z1504,(R Z5247 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z6067,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,(R Z6887 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4821 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5493,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u127 Z2852 127),Z6211,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3735,Z7041,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4104 u76 76),Z7241,(R Z167 u36 36)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z4989 u76 76),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2181,Z5692,Z2181,Z2181⟩,⟨Z3175,Z6571,Z3175,Z3175⟩⟩,⟨⟨(R Z402 u88 88),(R Z4428 u96 96),(R Z7520 u88 88),(R Z402 u88 88)⟩,⟨Z1383,(R (R Z5141 u78 78) u96 96),Z1383,Z1383⟩,⟨(R u38 Z2366 38),(R Z5860 u120 120),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3269 63),Z6753,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,Z4714,Z7801,Z688⟩,⟨Z1630,Z5291,Z1630,Z1630⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6102,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3545,Z6915,Z3545,Z3545⟩⟩,⟨⟨Z935,Z4878,Z935,Z935⟩,⟨Z2019,(R (R Z5519 u26 26) u90 90),Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6280,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3823,(R Z7087 u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,Z7127,(R u65 Z27 65)⟩,⟨Z976,(R (R (R Z4910 u76 76) u78 78) u96 96),Z976,Z976⟩,⟨Z2065,(R (R (R Z5563 u26 26) u90 90) u120 120),Z2065,Z2065⟩,⟨Z3005,(R Z6374 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z247,(R Z4174 u78 78),(R Z7316 u88 88),Z247⟩,⟨(R Z1180 u88 88),(R Z5038 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2246 44),(R Z5743 u96 96),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3216,Z6626,Z3216,Z3216⟩⟩,⟨⟨Z472,(R Z4530 u96 96),Z7587,Z472⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5183 u78 78),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5978,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,Z6811,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R Z4760 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5419 u26 26) u90 90),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R u116 Z2695 116) u120 120),Z6147,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3633,Z6973,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4008 u96 96),Z7169,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u116 Z1011 116),(R (R Z4934 u76 76) u120 120),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2122,(R (R Z5580 u26 26) u90 90),Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6424,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4340,Z7397,(R u15 Z320 15)⟩,⟨Z1248,(R Z5066 u78 78),Z1248,Z1248⟩,⟨Z2318,Z5826,Z2318,Z2318⟩,⟨(R u63 Z3235 63),Z6671,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4646,Z7641,(R u79 Z550 79)⟩,⟨Z1482,(R (R Z5227 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z6026,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,Z6854,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z762 15),(R Z4802 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),(R Z5460 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2775 u22 22),Z6186,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3684,Z7012,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z7214 u88 88),(R u65 Z126 65)⟩,⟨Z1065,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1065,Z1065⟩,⟨(R u44 (R u34 Z2147 34) 44),Z5634,(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨(R u63 Z3127 63),Z6487,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z375,(R (R Z4396 u26 26) u90 90),(R Z7499 u88 88),Z375⟩,⟨Z1362,(R (R (R (R Z5104 u26 26) u78 78) u90 90) u96 96),Z1362,Z1362⟩,⟨Z2352,Z5843,Z2352,Z2352⟩,⟨(R u127 Z3256 127),Z6729,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4684 u120 120),Z7706,(R u15 Z620 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5261 u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6072,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,Z6894,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4825 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1948 38),Z5499,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2881 u52 52),Z6227,(R Z2881 u52 52),(R Z2881 u52 52)⟩,⟨Z3756,Z7052,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4112 u76 76) u120 120),Z7259,Z179⟩,⟨(R u86 Z1127 86),(R (R Z5004 u76 76) u96 96),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5726 u96 96),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3196,Z6576,Z3196,Z3196⟩⟩,⟨⟨Z406,Z4454,(R Z7542 u88 88),Z406⟩,⟨Z1390,(R (R Z5147 u78 78) u96 96),Z1390,Z1390⟩,⟨Z2377,Z5864,Z2377,Z2377⟩,⟨(R u63 Z3273 63),Z6767,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z692,(R Z4724 u120 120),Z7819,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5295 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6114 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3560,Z6930,Z3560,Z3560⟩⟩,⟨⟨Z949,Z4883,Z949,Z949⟩,⟨Z2027,(R (R Z5528 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u113 Z2956 113),Z6298,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3831,(R Z7094 u88 88),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3848,Z7111,(R u1 Z9 1)⟩,⟨Z961,Z4890,Z961,Z961⟩,⟨(R u38 Z2033 38),(R (R (R Z5535 u26 26) u90 90) u96 96),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2986,Z6327,Z2986,Z2986⟩⟩,⟨⟨Z194,(R (R (R Z4134 u26 26) u78 78) u90 90),Z7271,Z194⟩,⟨Z1141,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1141,Z1141⟩,⟨(R u44 Z2193 44),(R Z5731 u96 96),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3201,Z6595,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),Z4468,(R Z7550 u88 88),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z5169 u78 78) u120 120),Z1400,Z1400⟩,⟨(R (R Z2398 u78 78) u102 102),Z5947,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6778,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z697,(R (R (R Z4737 u26 26) u76 76) u90 90),Z7832,Z697⟩,⟨(R (R Z1788 u33 33) u36 36),Z5301,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2632 113),Z6124,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z6951 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,Z7148,(R u65 Z32 65)⟩,⟨Z987,(R (R Z4920 u76 76) u78 78),Z987,Z987⟩,⟨(R Z2104 u33 33),(R (R Z5568 u26 26) u90 90),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3015 u90 90),(R Z6387 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4188 u78 78),Z7332,(R Z268 u22 22)⟩,⟨Z1190,(R Z5043 u76 76),Z1190,Z1190⟩,⟨(R u44 Z2255 44),(R (R Z5751 u96 96) u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3221,Z6639,Z3221,Z3221⟩⟩,⟨⟨(R Z485 u26 26),(R Z4548 u96 96),Z7611,(R Z485 u26 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5191 u78 78) u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2496,Z5995,Z2496,Z2496⟩,⟨Z3376,Z6821,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4770 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6163,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3644,Z6980,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,Z7184,(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R Z4958 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2133,(R (R (R Z5585 u26 26) u90 90) u120 120),Z2133,Z2133⟩,⟨Z3068,Z6450,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4356,Z7421,(R u79 Z340 79)⟩,⟨Z1277,(R Z5071 u78 78),Z1277,Z1277⟩,⟨Z2329,Z5831,Z2329,Z2329⟩,⟨(R u63 Z3242 63),Z6710,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4658,Z7667,(R Z562 u76 76)⟩,⟨Z1494,(R (R Z5233 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6035,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,Z6865,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),Z4811,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5485 u120 120),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u63 Z2814 63),Z6200,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,Z7020,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4078 u76 76) u96 96),Z7230,Z139⟩,⟨(R u86 Z1110 86),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2152 44),(R (R Z5660 u96 96) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3153 127),Z6503,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z380,(R (R Z4408 u26 26) u90 90),(R Z7506 u88 88),Z380⟩,⟨Z1370,(R (R (R Z5111 u26 26) u78 78) u90 90),Z1370,Z1370⟩,⟨(R u38 Z2359 38),(R Z5851 u120 120),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3261 127),Z6741,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4696,Z7717,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5266 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6087,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3510,Z6905,Z3510,Z3510⟩⟩,⟨⟨(R u86 Z902 86),(R Z4852 u96 96),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2002,(R (R Z5509 u26 26) u90 90),Z2002,Z2002⟩,⟨Z2912,(R Z6238 u88 88),Z2912,Z2912⟩,⟨Z3762,Z7066,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7117,(R u65 Z20 65)⟩,⟨Z967,Z4894,Z967,Z967⟩,⟨Z2040,(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),Z2040,Z2040⟩,⟨(R Z2990 u26 26),Z6347,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4146 u78 78) u96 96),Z7277,(R u65 Z225 65)⟩,⟨Z1167,(R Z5030 u76 76),Z1167,Z1167⟩,⟨(R Z2236 u108 108),(R (R Z5735 u96 96) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3209,Z6607,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R Z7562 u88 88),(R u65 Z446 65)⟩,⟨Z1404,(R Z5174 u78 78),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5959,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3323,(R Z6795 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z732 15),(R Z4745 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1797 100),Z5306,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6136,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3615,(R Z6958 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,Z7154,(R u1 Z37 1)⟩,⟨Z998,(R Z4925 u76 76),Z998,Z998⟩,⟨Z2110,(R (R Z5572 u26 26) u90 90),Z2110,Z2110⟩,⟨(R u63 Z3024 63),(R Z6398 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,Z4230,Z7351,Z300⟩,⟨Z1200,(R (R Z5051 u76 76) u120 120),Z1200,Z1200⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5819,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3225,Z6651,Z3225,Z3225⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4628,Z7621,(R (R Z509 u76 76) u90 90)⟩,⟨Z1465,(R Z5211 u96 96),Z1465,Z1465⟩,⟨(R Z2503 u108 108),Z6006,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3399,Z6827,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z754 79),Z4779,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z5439,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6168,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,Z6985,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R Z4038 u120 120),(R Z7204 u88 88),Z88⟩,⟨(R u86 Z1051 86),(R (R Z4963 u76 76) u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 (R u34 Z2138 34) 44),(R Z5601 u96 96),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨(R u116 Z3099 116),Z6464,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4368,Z7440,(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R Z5094 u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2342,(R Z5836 u120 120),Z2342,Z2342⟩,⟨(R u127 Z3249 127),Z6719,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4666,Z7674,(R u44 Z580 44)⟩,⟨Z1499,(R Z5244 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6050,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,Z6879,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4818 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z5490,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u127 Z2847 127),Z6206,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3726,Z7036,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4096 u76 76),Z7236,(R Z164 u36 36)⟩,⟨(R u86 Z1120 86),(R Z4985 u76 76),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2168,Z5689,Z2168,Z2168⟩,⟨(R u127 Z3164 127),Z6526,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z394,(R (R Z4416 u26 26) u90 90),(R Z7514 u88 88),Z394⟩,⟨Z1377,(R Z5126 u78 78),Z1377,Z1377⟩,⟨(R u38 Z2363 38),(R Z5857 u120 120),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3266 63),Z6748,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4708,Z7774,(R Z669 u78 78)⟩,⟨Z1627,Z5288,Z1627,Z1627⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6096,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3524,Z6910,Z3524,Z3524⟩⟩,⟨⟨Z922,(R Z4857 u96 96),Z922,Z922⟩,⟨Z2009,(R (R Z5516 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u113 Z2940 113),Z6263,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,Z7081,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,Z7122,(R u65 Z24 65)⟩,⟨Z972,(R (R Z4904 u76 76) u78 78),Z972,Z972⟩,⟨Z2050,(R (R Z5560 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2997,(R Z6358 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z238 65),(R Z4168 u78 78),(R Z7308 u88 88),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),(R Z5034 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,(R Z5739 u96 96),Z2241,Z2241⟩,⟨Z3213,Z6622,Z3213,Z3213⟩⟩,⟨⟨(R u65 Z452 65),Z4508,Z7577,(R u65 Z452 65)⟩,⟨Z1414,(R Z5178 u78 78),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5967,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3351,(R Z6805 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),(R Z4750 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,(R Z5310 u120 120),Z1808,Z1808⟩,⟨(R u116 Z2688 116),Z6143,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3619,Z6969,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3994 u26 26) u90 90),Z7161,(R u1 Z41 1)⟩,⟨(R u116 Z1005 116),(R Z4931 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2116,(R (R Z5577 u26 26) u90 90),Z2116,Z2116⟩,⟨(R u127 Z3049 127),Z6404,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4316 u26 26) u90 90),Z7381,(R u15 Z309 15)⟩,⟨(R Z1205 u22 22),(R Z5058 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2303,Z5823,Z2303,Z2303⟩,⟨Z3229,Z6667,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z518 15),(R Z4638 u120 120),Z7635,(R u15 Z518 15)⟩,⟨Z1478,(R (R Z5222 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6016,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,Z6835,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z759 15),Z4783,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),(R Z5456 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,(R Z6179 u88 88),Z2750,Z2750⟩,⟨Z3677,Z7007,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4052 u76 76) u78 78),(R Z7209 u88 88),(R u65 Z115 65)⟩,⟨(R u86 Z1058 86),(R (R (R (R Z4968 u26 26) u76 76) u90 90) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u34 Z2144 34),(R Z5607 u96 96),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u116 Z3112 116),Z6472,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z366,(R (R (R Z4380 u26 26) u90 90) u96 96),(R Z7489 u88 88),Z366⟩,⟨Z1343,(R Z5101 u78 78),Z1343,Z1343⟩,⟨Z2347,(R Z5840 u120 120),Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z6724,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z586,Z4678,Z7697,Z586⟩,⟨Z1510,Z5251,Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6069,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z6889,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4822 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5495,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R Z2855 u120 120),Z6212,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3738,Z7042,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z173,(R Z4106 u76 76),Z7246,Z173⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z4991 u76 76) u96 96),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5695 u120 120),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3177,Z6572,Z3177,Z3177⟩⟩,⟨⟨(R Z403 u88 88),Z4438,(R Z7521 u88 88),(R Z403 u88 88)⟩,⟨Z1387,(R (R Z5144 u78 78) u96 96),Z1387,Z1387⟩,⟨Z2367,(R Z5861 u120 120),Z2367,Z2367⟩,⟨(R u63 Z3270 63),Z6757,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,Z4716,Z7806,Z689⟩,⟨Z1631,Z5292,Z1631,Z1631⟩,⟨(R u113 Z2572 113),Z6104,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3547,Z6916,Z3547,Z3547⟩⟩,⟨⟨Z940,Z4879,Z940,Z940⟩,⟨Z2022,(R (R Z5520 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u113 Z2952 113),Z6291,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3826,(R Z7088 u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,Z7143,(R u65 Z28 65)⟩,⟨Z978,(R (R Z4914 u76 76) u78 78),Z978,Z978⟩,⟨(R u100 Z2074 100),(R (R Z5564 u26 26) u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3008,(R Z6375 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z249,(R Z4176 u78 78),(R Z7318 u88 88),Z249⟩,⟨Z1181,(R (R Z5039 u76 76) u120 120),Z1181,Z1181⟩,⟨(R u44 Z2248 44),(R (R Z5747 u96 96) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3217,Z6627,Z3217,Z3217⟩⟩,⟨⟨Z481,(R Z4538 u96 96),Z7597,Z481⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5186 u78 78),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2454,Z5982,Z2454,Z2454⟩,⟨Z3357,Z6816,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),(R Z4761 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1851 100),(R (R (R Z5420 u26 26) u90 90) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2700,Z6148,Z2700,Z2700⟩,⟨Z3637,Z6974,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4018,Z7172,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u116 Z1012 116),(R Z4935 u76 76),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2125,(R (R (R Z5581 u26 26) u90 90) u120 120),Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z6426,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4344,(R Z7400 u88 88),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z5067 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,Z5827,Z2319,Z2319⟩,⟨(R u63 Z3237 63),Z6672,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4648,Z7658,(R u79 Z551 79)⟩,⟨Z1483,(R (R Z5228 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u49 Z2515 49),Z6027,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z6856,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z763 15),Z4806,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R (R Z5461 u96 96) u120 120),Z1923,Z1923⟩,⟨(R u86 Z2788 86),Z6188,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3686,Z7014,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7220,(R u65 Z127 65)⟩,⟨Z1075,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1075,Z1075⟩,⟨(R u44 Z2148 44),(R Z5655 u96 96),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3128 63),Z6488,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z376,(R (R Z4400 u26 26) u90 90),(R Z7500 u88 88),Z376⟩,⟨Z1364,(R (R (R Z5107 u26 26) u78 78) u90 90),Z1364,Z1364⟩,⟨(R u38 Z2353 38),(R Z5847 u120 120),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3257 127),Z6731,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4686,Z7708,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5262 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6075,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,Z6897,Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z4827 u96 96),Z864,Z864⟩,⟨Z1977,(R Z5503 u120 120),Z1977,Z1977⟩,⟨(R Z2882 u52 52),Z6228,(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3758,(R Z7054 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4114 u76 76),Z7265,(R u100 Z180 100)⟩,⟨(R (R u86 Z1128 86) u88 88),(R (R Z5005 u76 76) u96 96),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R Z2187 u98 98),(R Z5727 u96 96),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3197,Z6579,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z408 1),Z4456,(R Z7544 u88 88),(R u1 Z408 1)⟩,⟨Z1392,(R Z5165 u78 78),Z1392,Z1392⟩,⟨Z2380,Z5865,Z2380,Z2380⟩,⟨(R u63 Z3274 63),Z6768,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z693,Z4732,Z7821,Z693⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z5296,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6116 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3572,Z6934,Z3572,Z3572⟩⟩,⟨⟨Z950,Z4885,Z950,Z950⟩,⟨Z2028,(R (R (R Z5529 u26 26) u90 90) u120 120),Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z6302,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3832,Z7106,Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36588 ok36588)

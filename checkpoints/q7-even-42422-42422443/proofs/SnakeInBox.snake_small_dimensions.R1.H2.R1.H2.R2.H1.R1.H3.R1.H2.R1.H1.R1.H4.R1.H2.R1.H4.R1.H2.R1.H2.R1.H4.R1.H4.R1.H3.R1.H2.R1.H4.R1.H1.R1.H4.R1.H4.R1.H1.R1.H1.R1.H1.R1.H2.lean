import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s35905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 134148203511816) (lf 57349)) (node (lf 1319055) (lf 123156241842240) (lf 8560181066288524214332) (lf 1319055)) (node (lf 113812943986823) (lf 1135017067730141212) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943791) (lf 9298276025712291807322) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033287691) (lf 3211625) (lf 7231925394598193938444) (lf 5033287691)) (node (lf 32438747504683) (lf 9150269686876188377104) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668770955282) (lf 1008923970718318636) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130775) (lf 1044940126306500620) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422740499) (lf 878287699444989976) (lf 9002920916466635718676) (lf 3422740499)) (node (lf 103915996995733) (lf 9150593946049359642640) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126021967331803290) (lf 1080981570393604182) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975676) (lf 1004406082137194534) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268893333) (lf 131952334995500) (lf 6936804525309719674918) (lf 10268893333)) (node (lf 138001260109979) (lf 8855364980474223640600) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 123158724870208) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 107764958068804) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335431) (lf 3211591) (lf 101161244229640) (lf 1335431)) (node (lf 4362346525) (lf 123158725681248) (lf 4362346525) (lf 4362346525)) (node (lf 15638012101) (lf 9150666010240467468316) (lf 15638012101) (lf 15638012101)) (node (lf 7986896979) (lf 14965571592) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740152582149) (lf 3309941) (lf 8560172032700990390284) (lf 24740152582149)) (node (lf 33538124849165) (lf 79169132527632) (lf 33538124849165) (lf 33538124849165)) (node (lf 1613973) (lf 8043600166933097791534) (lf 1613973) (lf 1613973)) (node (lf 13872528070710259417144) (lf 1004410478975811604) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15944596496403) (lf 1080971123154092056) (lf 93464662720548) (lf 15944596496403)) (node (lf 31339772698647) (lf 98966247407640) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827035) (lf 963870381587300406) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 1004410480452206634) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 1080959579020197934) (lf 7231970447087142141994) (lf 14698127515)) (node (lf 68723570745373) (lf 109961632120860) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 1135026961187029056) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 111057050501194) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 134148203970568) (lf 2483200005)) (node (lf 303139) (lf 1135020368882270286) (lf 303139) (lf 303139)) (node (lf 1663173) (lf 136351522422828) (lf 1663173) (lf 1663173)) (node (lf 68727597867123) (lf 12818546696) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 3383707) (lf 81370034765844) (lf 3154255887)) (node (lf 16040452263) (lf 819734301314039824) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 9298167915131978907694) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615723) (lf 105015306240036) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268876933) (lf 109964250284060) (lf 945857082320945188) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 109963243618328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 9150566945342316298294) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 1004418177570586674) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569877) (lf 131954483036272) (lf 6936804531906789441586) (lf 51131384569877)) (node (lf 1564855) (lf 927840489754443804) (lf 1564855) (lf 1564855)) (node (lf 7449960523) (lf 1135024767264325718) (lf 7449960523) (lf 7449960523)) (node (lf 3211559) (lf 134155384815708) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 6272640659568023879692) (lf 11208351879)) (node (lf 10847144912193109418018) (lf 1117015865977405536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1071978770998018190) (lf 13422297132) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114405) (lf 1004400582834143244) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842263877932630150) (lf 98966986424336) (lf 7305739396888977145876) (lf 7600842263877932630150)) (node (lf 102816619602099) (lf 927851484065415184) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101141145) (lf 131953475846208) (lf 15101141145) (lf 15101141145)) (node (lf 2072701) (lf 115461539381284) (lf 2072701) (lf 2072701))) (node (node (lf 12282175639) (lf 12080144428) (lf 108857825738788) (lf 12282175639)) (node (lf 33539064487979) (lf 109961363849240) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 1117002671233892410) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1004410481660166204) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 963872585778118714) (lf 8560136028093227171896) (lf 720662262378037388)) (node (lf 1613893) (lf 9150422815860589019164) (lf 1613893) (lf 1613893)) (node (lf 1974501) (lf 9150593980134220103758) (lf 1974501) (lf 1974501)) (node (lf 3522863) (lf 891794094777597960) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 846770192460890120) (lf 90119)) (node (lf 1269903) (lf 131948912074816) (lf 1044938474623041596) (lf 1269903)) (node (lf 127008023109831) (lf 8855364982673246896156) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 9298276037806919712880) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 3342697) (lf 7305739392490930634764) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 810733704497561616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309248211) (lf 1080983764853276716) (lf 16309248211) (lf 16309248211)) (node (lf 16577781975) (lf 1098955282677751820) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 783715955561054232) (lf 801731996492808228) (lf 5570453523)) (node (lf 134702859493557) (lf 702645107706527768) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725718605853) (lf 1135026964945403994) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 1004413778718703654) (lf 1007735) (lf 1007735))) (node (node (lf 12416393365) (lf 138551552344108) (lf 846767995585265702) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 8855419023669752184856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798631) (lf 981897974504865856) (lf 7986798631) (lf 7986798631)) (node (lf 3195157) (lf 1044942872669577284) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1044938474622779400) (lf 1597579)) (node (lf 6509830169) (lf 131954818703472) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519692063694914) (lf 819750793317302316) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 105015708942344) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 9002956940865608237068) (lf 9887580933094851559428)) (node (lf 1351112876580175884) (lf 1080943082922672144) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1761367) (lf 1008901980485582894) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 945837291984273428) (lf 16712130793) (lf 16712130793))) (node (node (lf 1243006692703223812) (lf 89620667007004) (lf 846774590507466788) (lf 1243006692703223812)) (node (lf 93696104730989123407855638) (lf 109961363685400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8657838173) (lf 1116992771199598646) (lf 8657838173) (lf 8657838173)) (node (lf 2023615) (lf 1004418177033715754) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 102266662314042) (lf 8560136020396645777450) (lf 14698111115)) (node (lf 139100905971869) (lf 1008892084880769052) (lf 139100905971869) (lf 139100905971869)) (node (lf 1621361844068098150) (lf 1117024657037197376) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3408159) (lf 1044957722653294666) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 7231790286609372577804) (lf 13221601413)) (node (lf 1368227) (lf 1080981571400237142) (lf 1368227) (lf 1368227)) (node (lf 13557596300) (lf 109963377033260) (lf 13557596300) (lf 13557596300)) (node (lf 1675405039932162148) (lf 127550328922120) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3154239495) (lf 3539327) (lf 6936723450620822208532) (lf 3154239495)) (node (lf 1433745) (lf 8855256889685120040976) (lf 1433745) (lf 1433745)) (node (lf 2040023) (lf 109963378065462) (lf 2040023) (lf 2040023)) (node (lf 8255266875) (lf 122607894986788) (lf 8255266875) (lf 8255266875))) (node (node (lf 12147990677) (lf 981874339434151964) (lf 882808885621522468) (lf 12147990677)) (node (lf 66524279136281) (lf 1080962876816883736) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 9150666024534118629430) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 1099000916571226162) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280084) (lf 138551552802940) (lf 882803389674061874) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 1080962877085319196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2056427) (lf 1135026966287581274) (lf 2056427) (lf 2056427)) (node (lf 3326251) (lf 76968229961736) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 7231871351402665394188) (lf 13356032135)) (node (lf 11745419399) (lf 1117024662070427760) (lf 11745419399) (lf 11745419399)) (node (lf 7583948817) (lf 123151745286188) (lf 7583948817) (lf 7583948817)) (node (lf 139104664461493) (lf 882810539720867852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143082815497) (lf 107212047908880) (lf 9002839851673342902292) (lf 18143082815497)) (node (lf 133603213615283) (lf 1080973871396290576) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 117661167419478) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619388) (lf 14966030372) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429642887) (lf 102265520603180) (lf 1044950569250865188) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 1008889885857677336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852597349) (lf 8265105217603160948794) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 122608163717180) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 1080966176089964602) (lf 882806688208945208) (lf 846764701413179532)) (node (lf 1459221259480481796) (lf 963856087936139292) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 8265123247394833252438) (lf 1957999) (lf 1957999)) (node (lf 3309875) (lf 1044916484389896200) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 93464662720520) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 138549404860480) (lf 9003056050843736145988) (lf 1564823)) (node (lf 8486466157489772093634) (lf 9150548916650155622428) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723048) (lf 107764958093380) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 3441009) (lf 9002839847275296391180) (lf 11476787339)) (node (lf 837765199679471754) (lf 7600761199080276983824) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 1135030259721961516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 860278798225293332) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 107212584779800) (lf 891803990382395428) (lf 14161191059)) (node (lf 1098981675520925874) (lf 900805697581842456) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1567320846287716380) (lf 1117024661063794800) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 115457138689183988937637950) (lf 122606687322150) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 95668450885678) (lf 6936777505910978658346) (lf 3959660571)) (node (lf 35738222026781) (lf 9150593950447406153752) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257863) (lf 1135020364117164096) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 1099000917779185732) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3260747) (lf 108857825738760) (lf 1089541)) (node (lf 10805813401) (lf 138551888470140) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385788735498) (lf 100067638165548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 107758515421192) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652997286160605188) (lf 3187075) (lf 747678904554389524) (lf 9887652997286160605188)) (node (lf 11142328850567594852390) (lf 98965710700560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248573974) (lf 1008916279371497518) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283577) (lf 1098983322371915796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268876947) (lf 98966986522652) (lf 945853783786012708) (lf 10268876947)) (node (lf 135802102669491) (lf 1116976278525018136) (lf 135802102669491) (lf 135802102669491)) (node (lf 140752589668512) (lf 1008916279908368438) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 1044928579018416170) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 113261778591822) (lf 882798991627550762) (lf 15944730714125)) (node (lf 1135011022429913244) (lf 6715398554930970476572) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638257865) (lf 981897981886939214) (lf 15638257865) (lf 15638257865)) (node (lf 3522847) (lf 122609640112210) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 828739301008506892) (lf 1006706695)) (node (lf 1315106069726666786) (lf 1080983768276009050) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 7449731143) (lf 1116992771199516716) (lf 7449731143) (lf 7449731143)) (node (lf 16712114419) (lf 1004384090159480844) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956871) (lf 119857706909763) (lf 6936741465019331723284) (lf 9731956871)) (node (lf 16107552912) (lf 9297996761853464100880) (lf 16107552912) (lf 16107552912)) (node (lf 16711868569) (lf 102266661503034) (lf 16711868569) (lf 16711868569)) (node (lf 16980599003) (lf 107758515421220) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 1080953531236483100) (lf 1044938474622779428) (lf 1677910035)) (node (lf 136901614297269) (lf 900819991233216536) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876131) (lf 1008908577555349562) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 1004413779926663224) (lf 17248952545) (lf 17248952545))) (node (node (lf 86322065875085) (lf 1008913531129298998) (lf 7748542335944778924082) (lf 86322065875085)) (node (lf 565315) (lf 900819991501651996) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1117024662405972080) (lf 16040943787) (lf 16040943787)) (node (lf 3457325) (lf 882782497342062600) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188959098322862084) (lf 3514795) (lf 9002758782482003574796) (lf 1188959098322862084)) (node (lf 15503515783) (lf 5756068777307456864272) (lf 15503515783) (lf 15503515783)) (node (lf 184725470298128) (lf 113263120072748) (lf 184725470298128) (lf 184725470298128)) (node (lf 2023543) (lf 1004411577950584844) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 963877532305375248) (lf 846758099980615700) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 8043708236831480463376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626072694859) (lf 136352865091704) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025498824769596) (lf 134153237332004) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 13745439023113) (lf 13423108140) (lf 1099005860212703268) (lf 13745439023113)) (node (lf 103916399648939) (lf 927851484602286104) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 8855446063959214129210) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 891820484734795844) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 13423108160) (lf 909828285973217336) (lf 221207)) (node (lf 13490495621) (lf 1116978477548437532) (lf 13490495621) (lf 13490495621)) (node (lf 7449960495) (lf 9298167937122211463254) (lf 7449960495) (lf 7449960495)) (node (lf 3473719) (lf 97859890610184) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1098976173398310920) (lf 1335429)) (node (lf 8191210140627507527822) (lf 117661167542358) (lf 1044950569250947154) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 9150566931048665137180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105585) (lf 122604941836296) (lf 2105585) (lf 2105585))) (node (node (lf 13624500363) (lf 3539313) (lf 846753701934104588) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 9150287701274697891856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400389) (lf 837768498414829614) (lf 16443400389) (lf 16443400389)) (node (lf 70926621122665) (lf 1004403881905946644) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161240211) (lf 981874339165716504) (lf 828755793682972708) (lf 14161240211)) (node (lf 1098981675520925844) (lf 8264843990133075312664) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 778331) (lf 8855274924974350483510) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 860290894329774122) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 963865988708352046) (lf 7231952432688632627242) (lf 6107389979)) (node (lf 68723570860061) (lf 98966515843100) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 1135024762163740736) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 1044943978019749958) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 115454895603720) (lf 4630585349)) (node (lf 15100813465) (lf 1008919579315667022) (lf 15100813465) (lf 15100813465)) (node (lf 15772377291) (lf 117659824472108) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 111057050353672) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 3416479) (lf 846758097832935444) (lf 10537279629)) (node (lf 11745452199) (lf 1008905282241953808) (lf 11745452199) (lf 11745452199)) (node (lf 16577650887) (lf 8265105211006091182126) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 122606686879780) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321931657349) (lf 878304192388087836) (lf 846777889042399268) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 900815593186639896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827459) (lf 9150512902146787754038) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 1004403883919212594) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129505521685) (lf 119859855130714) (lf 8560199070791429079082) (lf 51129505521685)) (node (lf 516155) (lf 9150368772665060474908) (lf 516155) (lf 516155)) (node (lf 16175145161) (lf 1135020369217814606) (lf 16175145161) (lf 16175145161)) (node (lf 3260709) (lf 1099000918718709842) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 945832893064970252) (lf 2617368583)) (node (lf 1368103) (lf 1135026965952036954) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 1008908577555300396) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662517) (lf 860280996711710732) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706443) (lf 734172510832263184) (lf 7231925398996240449556) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 1008885487811166224) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2040009) (lf 1135009372759359546) (lf 2040009) (lf 2040009)) (node (lf 16846250203) (lf 122608834625572) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 1135014318951071772) (lf 945863679390810148) (lf 3691175955)) (node (lf 16711622837) (lf 8855256894083166552088) (lf 16711622837) (lf 16711622837)) (node (lf 1892515) (lf 927851486883987514) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 1044940129259290680) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638229) (lf 102265520652346) (lf 7305757431078695960632) (lf 103914654638229)) (node (lf 1614019) (lf 900822190524940316) (lf 1614019) (lf 1614019)) (node (lf 16980517099) (lf 8265105228598277226574) (lf 16980517099) (lf 16980517099)) (node (lf 3408175) (lf 81366276538376) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1138699) (lf 3260771) (lf 765688908641288204) (lf 1138699)) (node (lf 1908903) (lf 900803498021683216) (lf 1908903) (lf 1908903)) (node (lf 63228026216531) (lf 136352864600108) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798679) (lf 945832893937762316) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1080953530431176720) (lf 7453367392674450538516) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 8855401004873196158992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 1117005969366122574) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050869) (lf 860285396503117862) (lf 17249050869) (lf 17249050869))) (node (node (lf 31338296188937) (lf 119857706909740) (lf 7231889380094826070054) (lf 31338296188937)) (node (lf 138001394393259) (lf 1080973871933161496) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638241477) (lf 9298239979323086733370) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 1004413780731969604) (lf 3244301) (lf 3244301))) (node (node (lf 516111) (lf 117658683621440) (lf 882808887232200764) (lf 516111)) (node (lf 12027736550504854511682) (lf 981894680399265820) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194343) (lf 9150593986731289870426) (lf 16175194343) (lf 16175194343)) (node (lf 3391803) (lf 108856349065224) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 846767993437601800) (lf 90117)) (node (lf 1564833) (lf 123158389325888) (lf 909830484996472892) (lf 1564833)) (node (lf 127008023060679) (lf 7896134290838605381660) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911055) (lf 9150666047623862812768) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885902347) (lf 3228009) (lf 9002812825677532119052) (lf 2885902347)) (node (lf 25841543503883) (lf 9297843639466133225488) (lf 25841543503883) (lf 25841543503883)) (node (lf 14698602707) (lf 1080981565829988396) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 1044912086343999500) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 89620398571544) (lf 8560235087493820203028) (lf 5570224147)) (node (lf 134702859460787) (lf 9298167898639304491024) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956382669815962) (lf 1135024765922148438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 882810541465698342) (lf 1056891) (lf 1056891))) (node (node (lf 12416393367) (lf 136350381572140) (lf 7231952430489609371686) (lf 12416393367)) (node (lf 7010609527555859234970) (lf 9150512885654113337368) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 131954818023488) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 107758515617860) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597575) (lf 3227975) (lf 882808885621522440) (lf 1597575)) (node (lf 6509830173) (lf 131954818023459) (lf 6509830173) (lf 6509830173)) (node (lf 127556839325892) (lf 9298239962830412316700) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986896947) (lf 122606686879752) (lf 7986896947) (lf 7986896947))) (node (node (lf 24740957921293) (lf 3342709) (lf 9002893890470824935436) (lf 24740957921293)) (node (lf 1351112876580225060) (lf 109960826814480) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 2007189) (lf 8264961095818015064110) (lf 2007189) (lf 2007189)) (node (lf 136905775554793) (lf 1004411578487455764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944596496389) (lf 1116999920173121560) (lf 1044928579017981988) (lf 15944596496389)) (node (lf 30239992635415) (lf 819738698689380376) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 981884780365217846) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 891817740988891178) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 1116988376039227438) (lf 7453331375972059414570) (lf 12550627475)) (node (lf 103916399665309) (lf 927827290380140572) (lf 103916399665309) (lf 103916399665309)) (node (lf 66528037642341) (lf 1080987063388209216) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 122609103241290) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 666609713080860684) (lf 4630683653)) (node (lf 319523) (lf 1008923975214694486) (lf 319523) (lf 319523)) (node (lf 13624713357) (lf 138550545711148) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867109) (lf 6376095752) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301739535) (lf 3408255) (lf 1044916484390027284) (lf 5301739535)) (node (lf 96218744414351) (lf 900819990696345616) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 9150666020136072118318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 122607492284452) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147957909) (lf 927831143905607708) (lf 101161244229668) (lf 12147957909)) (node (lf 1515577) (lf 927840489486008344) (lf 1515577) (lf 1515577)) (node (lf 876579) (lf 8855446061760190873654) (lf 876579) (lf 876579)) (node (lf 8657969217) (lf 122607492628530) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569869) (lf 136351522775160) (lf 9002839868166017318962) (lf 51131384569869)) (node (lf 1564847) (lf 963869286773473308) (lf 1564847) (lf 1564847)) (node (lf 8255266891) (lf 1008926176720978010) (lf 8255266891) (lf 8255266891)) (node (lf 3309863) (lf 1099005865245966440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 6567788564747913576460) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 1135030262339436640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092016033906830) (lf 113254932676652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205941) (lf 860288693293219852) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 107214464483344) (lf 7453313349478921994260) (lf 1187857)) (node (lf 100617462112403) (lf 963880281084444688) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711753881) (lf 136351522422848) (lf 16711753881) (lf 16711753881)) (node (lf 68727732084829) (lf 115455096930340) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12282159251) (lf 13087703084) (lf 1044943972181000228) (lf 12282159251)) (node (lf 67624059232299) (lf 927825091357048856) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990819) (lf 1135017069743407162) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 1004413780195098684) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413228692) (lf 981886984287633466) (lf 9002857885863061717048) (lf 846764701413228692)) (node (lf 178127595151426) (lf 9297996768450533867548) (lf 178127595151426) (lf 178127595151426)) (node (lf 2072817) (lf 9298167932724164952142) (lf 2072817) (lf 2072817)) (node (lf 3162419) (lf 909808493555515400) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 882798990016725000) (lf 155655)) (node (lf 1564827) (lf 131954482479168) (lf 9003056046445689634876) (lf 1564827)) (node (lf 118211393151111) (lf 9298086840443081441308) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974385) (lf 122605479125012) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 3285391) (lf 7748461250260765179916) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 6862891436130552741904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698569875) (lf 1135026961187029036) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 1099000914021089292) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 107214464548888) (lf 828753594659684388) (lf 10134659219)) (node (lf 134702591025301) (lf 810733705034432536) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057693) (lf 1080987067951743072) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 945860936248999974) (lf 1007727) (lf 1007727))) (node (node (lf 12416458905) (lf 98967724777518) (lf 8560136018197622521894) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 9150566928849641881624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 1008919572671742016) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 1044957722250641476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1098981670956531720) (lf 1335443)) (node (lf 4362346513) (lf 136352864952440) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 837765192095219756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 122607894986760) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 1044912086343974924) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1116971880478507024) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 1080959575597252654) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130745) (lf 1004418175557320724) (lf 16712130745) (lf 16712130745))) (node (node (lf 1243008891726479364) (lf 107212853051420) (lf 882803388063301668) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 981868287690637336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321697) (lf 927851486615552054) (lf 6510321697) (lf 6510321697)) (node (lf 1958111) (lf 93464864456746) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 12080930880) (lf 9002857878166480322602) (lf 14698373275)) (node (lf 103916332548252) (lf 1080949679992438812) (lf 103916332548252) (lf 103916332548252)) (node (lf 1621361844068098148) (lf 1135039055815114816) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440927) (lf 1098989367538212938) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 9002677717688710758412) (lf 13221666949)) (node (lf 1400995) (lf 1135024766928781398) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 963870381587218476) (lf 1695823) (lf 1695823)) (node (lf 1675407238955417700) (lf 127558314950664) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5301723143) (lf 89620667195420) (lf 7231871355800711905300) (lf 5301723143)) (node (lf 1974447) (lf 9150404794865009737744) (lf 1974447) (lf 1974447)) (node (lf 1761433) (lf 1008906384169500726) (lf 1761433) (lf 1761433)) (node (lf 8255135803) (lf 105015977410596) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147925125) (lf 981891931620196380) (lf 891816085010481188) (lf 12147925125)) (node (lf 66524816023577) (lf 1116991673835913240) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 9298276005921082507318) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 882810542673657912) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 9002893911361545863218) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1116991674104348700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925323) (lf 1080987069293920352) (lf 1925323) (lf 1925323)) (node (lf 3375405) (lf 765688905285599240) (lf 3375405) (lf 3375405)))) (node (node (node (lf 891803995751956615) (lf 3408225) (lf 7453232280287582666764) (lf 891803995751956615)) (node (lf 15503581351) (lf 1135039060579942512) (lf 15503581351) (lf 15503581351)) (node (lf 7584096273) (lf 131948912050220) (lf 7584096273) (lf 7584096273)) (node (lf 16980549813) (lf 882782499154460684) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140957193) (lf 109962102702096) (lf 7231970434992514236436) (lf 1140957193)) (node (lf 102816619585683) (lf 1117002668415320080) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978131) (lf 119860190675034) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658288700) (lf 127556167467044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 102259078152236) (lf 1098993765584617508) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 1080947480969347096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258181) (lf 8855401027962940342330) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 1044957721713770556) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 1116994973108994106) (lf 8560172056890246201400) (lf 270363)) (node (lf 1459221259480481796) (lf 981870486714056732) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 8855419057754612645974) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 1098959680723648520) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 846774590507466760) (lf 1106053)) (node (lf 1826967) (lf 138551552344128) (lf 9002956972751445442630) (lf 1826967)) (node (lf 7896134315035445444742) (lf 9298122869240100470812) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194345) (lf 122608834625599) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624270987) (lf 3457393) (lf 7231970430594467725324) (lf 13624270987)) (node (lf 1053944579064422562) (lf 8043483056850111528976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728709) (lf 1117024657037197356) (lf 1728709) (lf 1728709)) (node (lf 66528440393833) (lf 1004393986301149204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 109962102767640) (lf 91265639432228) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 7600761203478323494936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1567320846489067548) (lf 1135039059573309552) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105595) (lf 1044957720237375526) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 107214061174830) (lf 7231925411090868355114) (lf 6107144219)) (node (lf 68723839311931) (lf 9298167903037351002136) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257831) (lf 1008923970718318656) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 1004413780866187334) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3342667) (lf 945866977925742600) (lf 872488965)) (node (lf 10805813393) (lf 963883583041880142) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 102266661453868) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 122608700391432) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 3219847) (lf 765693303332306964) (lf 9731940491)) (node (lf 11142328850567594852366) (lf 109963243552784) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134471) (lf 1117002670428586030) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 1098959680724262932) (lf 16712114409) (lf 16712114409))) (node (node (lf 99516339626131) (lf 107214464581660) (lf 97862709297188) (lf 99516339626131)) (node (lf 135802102669463) (lf 1134990677302935576) (lf 135802102669463) (lf 135802102669463)) (node (lf 843877) (lf 1080973873946427446) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 1044957720505810986) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237069845) (lf 113262785364046) (lf 9002893906963499352106) (lf 51129237069845)) (node (lf 138551150149788) (lf 783712101364776988) (lf 138551150149788) (lf 138551150149788)) (node (lf 136905372803301) (lf 1008919579651211342) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 1044950569250971730) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 846753699786424332) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 1117012565295038554) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405532717255) (lf 102258876825644) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641320629) (lf 105012755988492) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745239183) (lf 123156241842243) (lf 7231889370199221420052) (lf 11745239183)) (node (lf 1466419) (lf 109960826978320) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 109963646500922) (lf 1843401) (lf 1843401)) (node (lf 16980598971) (lf 122608700391460) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 1116982328255512604) (lf 1098981670956531748) (lf 1677910023)) (node (lf 12416639129) (lf 7600878297068635340824) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 1080966172667019322) (lf 1925351) (lf 1925351)) (node (lf 1157563659344281824) (lf 945857083193573432) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 103914386186389) (lf 1116999922186387510) (lf 9002920932959310135346) (lf 103914386186389)) (node (lf 581699) (lf 8855256896282189807644) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1135039060915486832) (lf 16846250187) (lf 16846250187)) (node (lf 3506477) (lf 945832893064773640) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188963496369373188) (lf 3539297) (lf 6936741460621285212172) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 810731505474273296) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890732048) (lf 119860189937708) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8121147479) (lf 909832137485139980) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 981874338628845584) (lf 8560136008302017871892) (lf 10805715085)) (node (lf 8929061901273753084066) (lf 9150512881256066826256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 138551888347260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 134148203995172) (lf 16980599029) (lf 16980599029))) (node (node (lf 31337759301653) (lf 13423370284) (lf 6567806593440074252326) (lf 31337759301653)) (node (lf 103916399648923) (lf 963880281621315608) (lf 103916399648923) (lf 103916399648923)) (node (lf 6778560549) (lf 9150593969139103825978) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 1004411581708681284) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 13423370304) (lf 945857082992246840) (lf 221199)) (node (lf 1876165) (lf 1134992876326354972) (lf 1876165) (lf 1876165)) (node (lf 7449927727) (lf 9150666042126304673878) (lf 7449927727) (lf 7449927727)) (node (lf 3506487) (lf 101158828146696) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 846777889042399240) (lf 1597573)) (node (lf 1318945) (lf 119860190535770) (lf 9003056058540317540434) (lf 1318945)) (node (lf 13490512069) (lf 8855446047466539712540) (lf 13490512069) (lf 13490512069)) (node (lf 1990771) (lf 105013292728328) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 8560136003903971360780) (lf 7453250302387237781643)) (node (lf 33538124898341) (lf 9297861653864642740240) (lf 33538124898341) (lf 33538124898341)) (node (lf 14161584277) (lf 109963243798574) (lf 14161584277) (lf 14161584277)) (node (lf 70926621122617) (lf 1004406080929234964) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161436819) (lf 981891931351760920) (lf 846770192460890148) (lf 14161436819)) (node (lf 1499191) (lf 8855139800492854706200) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 9150422830154240180278) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 1004406082405629994) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 981880387217866798) (lf 7453313361573549899818) (lf 10537361555)) (node (lf 35738221912093) (lf 819740897712635932) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781927) (lf 1008926169741606976) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 1044957722384859206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 1044950569250865160) (lf 1409392645)) (node (lf 15100813457) (lf 1080977171206242382) (lf 15100813457) (lf 15100813457)) (node (lf 14698504331) (lf 119858847760428) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 122609103093768) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246853) (lf 3506557) (lf 882786895388770324) (lf 10537246853)) (node (lf 11745452175) (lf 1080962876280012816) (lf 11745452175) (lf 11745452175)) (node (lf 14430036119) (lf 8265123225404600696878) (lf 14430036119) (lf 14430036119)) (node (lf 9445854497302812360888) (lf 105014769303588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516339658901) (lf 89620667170844) (lf 882806686598234148) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 819754098428919832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 8855401025763917086774) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 882810542271004722) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129505521677) (lf 123157383241824) (lf 9002920928561263624234) (lf 51129505521677)) (node (lf 516151) (lf 837768497206870044) (lf 516151) (lf 516151)) (node (lf 16712016073) (lf 981902379933450326) (lf 16712016073) (lf 16712016073)) (node (lf 3309861) (lf 127550328922204) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 76971988254732) (lf 4764852231)) (node (lf 30239724199943) (lf 1080987066810892384) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998051014) (lf 1080966172666970156) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028069) (lf 765688908842614796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 9002812830075578630164) (lf 11745222791)) (node (lf 11289920815357227327522) (lf 1080943082922835984) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1646745) (lf 13423247424) (lf 1646745) (lf 1646745)) (node (lf 16846250171) (lf 111063492804644) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 95668450738220) (lf 107758314094628) (lf 5838921751)) (node (lf 16711622809) (lf 9297978751853001097240) (lf 16711622809) (lf 16711622809)) (node (lf 1990891) (lf 981894682412531770) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 1044957721445335096) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638221) (lf 107214866481210) (lf 7453331383668640809016) (lf 103914654638221)) (node (lf 1630403) (lf 7600896313666168111132) (lf 1630403) (lf 1630403)) (node (lf 1974507) (lf 9298122896727891165262) (lf 1974507) (lf 1974507)) (node (lf 3440943) (lf 765693303332175880) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2885787659) (lf 3309923) (lf 8560054939110678544396) (lf 2885787659)) (node (lf 1908921) (lf 7600743184681767469072) (lf 1908921) (lf 1908921)) (node (lf 12470512453668972421186) (lf 138551887888428) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986667575) (lf 1004418175020449804) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 1116999919636250640) (lf 882786896999645204) (lf 1812111379)) (node (lf 103916265447603) (lf 9298122862643030704144) (lf 103916265447603) (lf 103916265447603)) (node (lf 1126021967331868874) (lf 1135020367875637326) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224719037) (lf 1004400584578973734) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330428900450345598996) (lf 119859854393388) (lf 7453250308979743342630) (lf 10330428900450345598996)) (node (lf 138001394393243) (lf 1117002668952191000) (lf 138001394393243) (lf 138001394393243)) (node (lf 2007269) (lf 113263120072768) (lf 2007269) (lf 2007269)) (node (lf 3260685) (lf 945863686705791044) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 117660831105088) (lf 8560172059089269456956) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 1008916278163537948) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 9298167939321234718810) (lf 16175194319) (lf 16175194319)) (node (lf 3440955) (lf 111055640756232) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 945847186716147720) (lf 155653)) (node (lf 1826977) (lf 131948912050211) (lf 8560199080687033729084) (lf 1826977)) (node (lf 118210990497927) (lf 8043708243428550230044) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 9298240000213807661152) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033385995) (lf 3260777) (lf 6936804511016068513804) (lf 5033385995)) (node (lf 58827026571307) (lf 702640709660016656) (lf 58827026571307) (lf 58827026571307)) (node (lf 16309215443) (lf 1135024762163740716) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 1044957718492545036) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422773267) (lf 83567380365336) (lf 9003056024455457079316) (lf 3422773267)) (node (lf 134702322573461) (lf 9150666003643397701648) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 1008926175378800730) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 1004410480183771174) (lf 1056879) (lf 1056879))) (node (node (lf 101715631349909) (lf 136347495456812) (lf 7231970444888118886438) (lf 101715631349909)) (node (lf 9224227824150620029098) (lf 9298086838244058185752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 136352864600128) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 122608700588100) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3260743) (lf 945859281344233480) (lf 1204363)) (node (lf 2214797329) (lf 131954818441328) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 9298275991627431346204) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 105014769303560) (lf 8255332435) (lf 8255332435))) (node (node (lf 24740957888517) (lf 3252619) (lf 9002920912068589207564) (lf 24740957888517)) (node (lf 1351104630041640972) (lf 927820693310373904) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16443285653) (lf 8855256906177794457646) (lf 16443285653) (lf 16443285653)) (node (lf 16712130805) (lf 909808494965243924) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182728842672787832836) (lf 1134996726496591896) (lf 1098971775351734308) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 837753097467297816) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827023) (lf 1008906378532094006) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 909832139498405930) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1135002774548742190) (lf 7748479281151949111338) (lf 14698111123)) (node (lf 139100906021045) (lf 963856087935975452) (lf 139100906021045) (lf 139100906021045)) (node (lf 1621357445551800420) (lf 1117015860944044096) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522845) (lf 1044946177043005514) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 6789068428839538032652) (lf 4630814725)) (node (lf 352291) (lf 1008923977362178134) (lf 352291) (lf 352291)) (node (lf 1663117) (lf 837769590141796396) (lf 1663117) (lf 1663117)) (node (lf 13724936103172250681444) (lf 14966030344) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154239499) (lf 3441023) (lf 1098959680723779604) (lf 3154239499)) (node (lf 131403384971407) (lf 7896026197850478526480) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843415) (lf 837769598329110582) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 101159298072612) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626117) (lf 927848736091652124) (lf 1044936275599491108) (lf 99516339626117)) (node (lf 35737953558553) (lf 981883685014552600) (lf 35737953558553) (lf 35737953558553)) (node (lf 942147) (lf 9150593966940080570422) (lf 942147) (lf 942147)) (node (lf 8657838145) (lf 1044957721042681906) (lf 8657838145) (lf 8657838145))) (node (node (lf 85835946946058649289785356) (lf 136352529547384) (lf 8560136024794692288562) (lf 85835946946058649289785356)) (node (lf 70922862534689) (lf 981883685282988060) (lf 70922862534689) (lf 70922862534689)) (node (lf 7181262891) (lf 1080983770759037018) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 1099005867393450088) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 6789149493632830849036) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 1135030264486920288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7584096335) (lf 117653516058668) (lf 7584096335) (lf 7584096335)) (node (lf 16712114357) (lf 1004403881369075724) (lf 16712114357) (lf 16712114357))) (node (node (lf 1140973581) (lf 837759150552727568) (lf 828743701471100948) (lf 1140973581)) (node (lf 133602945179827) (lf 981894679593959440) (lf 133602945179827) (lf 133602945179827)) (node (lf 1117015867253129368) (lf 138550545711168) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727329235005) (lf 122609640030244) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642899) (lf 100066497314860) (lf 1098989367538040868) (lf 14429642899)) (node (lf 32439015923739) (lf 963853888912883736) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 8265069188806141919290) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 945859282216828988) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 1008908582051905594) (lf 7305793459875714990136) (lf 846764701413228684)) (node (lf 178125514752004) (lf 109961632284700) (lf 178125514752004) (lf 178125514752004)) (node (lf 2072805) (lf 9150666037728258162766) (lf 2072805) (lf 2072805)) (node (lf 3227955) (lf 945837291111350280) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548871) (lf 3506497) (lf 909820588183601160) (lf 548871)) (node (lf 1826971) (lf 136350381572160) (lf 945863680062013508) (lf 1826971)) (node (lf 127007486173319) (lf 8043744272225569259548) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211049) (lf 122606687084582) (lf 7584211049) (lf 7584211049))) (node (node (lf 11476770955) (lf 3375473) (lf 828739303424589836) (lf 11476770955)) (node (lf 102816082649227) (lf 702640711002193936) (lf 102816082649227) (lf 102816082649227)) (node (lf 16309182611) (lf 1080987063388209196) (lf 16309182611) (lf 16309182611)) (node (lf 16577650871) (lf 105013292859412) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 878301993096364056) (lf 846767993437601828) (lf 10403094675)) (node (lf 134702859460757) (lf 6715317487938654404632) (lf 134702859460757) (lf 134702859460757)) (node (lf 1567320846489067610) (lf 1117015864970772576) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 974959) (lf 1004418176765280294) (lf 974959) (lf 974959))) (node (node (lf 828750302635278484) (lf 819750800632234030) (lf 9002902911963730853926) (lf 828750302635278484)) (node (lf 1548349) (lf 9298140881439586730008) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 1080977167783411776) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 1098986074036666436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3195211) (lf 107758314094600) (lf 1597587)) (node (lf 6509830161) (lf 136352865214584) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 95661806960684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 105015977410568) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652997286160605194) (lf 3506553) (lf 1098955282677727244) (lf 9887652997286160605194)) (node (lf 25841409253391) (lf 900815592649768976) (lf 25841409253391) (lf 25841409253391)) (node (lf 12617996332616565440534) (lf 1116988373153087534) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956283625) (lf 122605479362580) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243008891927830532) (lf 783715955829489692) (lf 891810587452260388) (lf 1243008891927830532)) (node (lf 101717107957927) (lf 1008889885857513496) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450695200) (lf 963880283634581558) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 122606955757610) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 13087703104) (lf 7453367404769078444074) (lf 8043618171440365453450)) (node (lf 138551150198964) (lf 1116978477548273692) (lf 138551150198964) (lf 138551150198964)) (node (lf 136905372803303) (lf 1135043453861691456) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 1099000918181838922) (lf 3473695) (lf 3473695)))) (node (node (node (lf 107762072780933) (lf 3424599) (lf 747674506507878412) (lf 107762072780933)) (node (lf 1466531) (lf 1008926174237950042) (lf 1466531) (lf 1466531)) (node (lf 5302214727) (lf 1008906378532012076) (lf 5302214727) (lf 5302214727)) (node (lf 1675407239156768868) (lf 134153237331976) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5301985295) (lf 102265520676922) (lf 9002758786880050085908) (lf 5301985295)) (node (lf 16174669969) (lf 837748699823554576) (lf 16174669969) (lf 16174669969)) (node (lf 15101255881) (lf 1080963978207559734) (lf 15101255881) (lf 15101255881)) (node (lf 16980599027) (lf 122608163455012) (lf 16980599027) (lf 16980599027))) (node (node (lf 6641530511650192507012) (lf 1008895937198424092) (lf 909830483788398628) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 1135006072345427992) (lf 12416639157) (lf 12416639157)) (node (lf 1990885) (lf 109963645550650) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 1004410481391730744) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663780156267462668) (lf 100066497396790) (lf 7748524321546269409330) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 1135006072613863452) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925291) (lf 1117015866312949856) (lf 1925291) (lf 1925291)) (node (lf 3391789) (lf 828739301008310280) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 7748380185467472363532) (lf 13745036271623)) (node (lf 12282290311) (lf 1135043456478969976) (lf 12282290311) (lf 12282290311)) (node (lf 184725470445646) (lf 136347495432236) (lf 184725470445646) (lf 184725470445646)) (node (lf 16443547829) (lf 1004410478438940684) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214731789) (lf 109964250185744) (lf 7305757411287486660628) (lf 2214731789)) (node (lf 133603213631667) (lf 1135017066924834832) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278171) (lf 123158725558368) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227422780) (lf 127550328922148) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7896026202252887867526) (lf 10939269164) (lf 127550328897572) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 1116976278525181976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 8265123232001670463546) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 1099000917242314812) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 1135009371618508858) (lf 9002893914660080746552) (lf 270351)) (node (lf 1646789) (lf 1008892084880932892) (lf 1646789) (lf 1646789)) (node (lf 7584210991) (lf 9298140915524447191126) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 91262015537160) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 882803388063301640) (lf 1138821)) (node (lf 1564815) (lf 113263120769102) (lf 1098989367538188362) (lf 1564815)) (node (lf 8486430125394151096454) (lf 8265123215508996046876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974511) (lf 127558314950719) (lf 1974511) (lf 1974511))) (node (node (lf 11476885643) (lf 3482023) (lf 7305757406889440149516) (lf 11476885643)) (node (lf 1053937981793255562) (lf 8264843985735028801552) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2007251) (lf 1135039055815114796) (lf 2007251) (lf 2007251)) (node (lf 66528440393785) (lf 1004396185324437524) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161207443) (lf 109964250251288) (lf 1098969576328445988) (lf 14161207443)) (node (lf 1098979476296319124) (lf 7895909108658213191704) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 1135043457619820664) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 1098983323579875366) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 109962841055278) (lf 9002812842170206535722) (lf 3959644179)) (node (lf 33539064438813) (lf 9150666008041444212760) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911047) (lf 1080981565829988416) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 1004418178912763974) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 111056849027080) (lf 1409359877)) (node (lf 15100813469) (lf 981897979403911246) (lf 15100813469) (lf 15100813469)) (node (lf 15772278987) (lf 12080119852) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 108864469516296) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 3375485) (lf 801722100888141844) (lf 10537246859)) (node (lf 11142328850567594819598) (lf 927840488949137424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16577650899) (lf 1135017068938100782) (lf 16577650899) (lf 16577650899)) (node (lf 16712114361) (lf 1099000914557960212) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537312403) (lf 878301993364799516) (lf 1044932977064558628) (lf 10537312403)) (node (lf 100617327796375) (lf 810743600639229976) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 1117002670965456950) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 1098983323848310826) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069837) (lf 117660831875158) (lf 7453376411968333201450) (lf 51129237069837)) (node (lf 1564735) (lf 8264925057125391384604) (lf 1564735) (lf 1564735)) (node (lf 16712016101) (lf 1080977173689270350) (lf 16712016101) (lf 16712016101)) (node (lf 3195173) (lf 1044957723190165586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 882782497342259212) (lf 2617319431)) (node (lf 1315106069256880132) (lf 1117012567442522202) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 109963645501484) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 122604942032908) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 734170311808974864) (lf 7453250299084138692628) (lf 13892722831)) (node (lf 32439284424723) (lf 927820693310537744) (lf 32439284424723) (lf 32439284424723)) (node (lf 2040033) (lf 963872586918969402) (lf 2040033) (lf 2040033)) (node (lf 16846315739) (lf 108864469516324) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 1116999920441557020) (lf 891820483057057828) (lf 3691192343)) (node (lf 16711622839) (lf 8043600154838469885976) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 1116994970222854202) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1004418177973239864) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 1135007172595253302) (lf 9003056040948131495986) (lf 103914386186381)) (node (lf 614467) (lf 9150404801462079504412) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 1135043458961997944) (lf 16846250155) (lf 16846250155)) (node (lf 3522861) (lf 76971988058120) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188963496839159814) (lf 3162467) (lf 7231889365801174908940) (lf 1188963496839159814)) (node (lf 8486322024707295297670) (lf 6715299469142098378768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 184725470445584) (lf 123158724870188) (lf 184725470445584) (lf 184725470445584)) (node (lf 8121147447) (lf 909804096918732812) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170764) (lf 1008895936393117712) (lf 9002857866071852417044) (lf 87970662170764)) (node (lf 8929043885775664726162) (lf 9298086833846011674640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 1008919578309034062) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 134155384815652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 18143619751945) (lf 113260637044780) (lf 6789167522324991524902) (lf 18143619751945)) (node (lf 138001394393267) (lf 981894680130830360) (lf 138001394393267) (lf 138001394393267)) (node (lf 1908965) (lf 9298167921729048674362) (lf 1908965) (lf 1908965)) (node (lf 3326217) (lf 909834889686761540) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 113260637044800) (lf 1098979471933538360) (lf 778267)) (node (lf 1613957) (lf 927851484870721564) (lf 1613957) (lf 1613957)) (node (lf 7449731119) (lf 9298276023513268551766) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 103358119837704) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 882806686598234120) (lf 1138823)) (node (lf 2214830105) (lf 119860190797914) (lf 1099005860212703324) (lf 2214830105)) (node (lf 128106595147973) (lf 9150593952646429409308) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679251) (lf 122605478772744) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 3195253) (lf 9002857861673805905932) (lf 1155085)) (node (lf 24741897609229) (lf 98965710536720) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443400341) (lf 1116991675312308270) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 882810540257738772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 1008895936929988632) (lf 882798990016725028) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 9150287705672744402968) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 109963377115190) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 882810541734133802) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 1008901984982138926) (lf 8560118005998136262698) (lf 10537361547)) (node (lf 68723839311917) (lf 837755296490553372) (lf 68723839311917) (lf 68723839311917)) (node (lf 15503777959) (lf 1080983764853276736) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 1099000917913403462) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 1098993765584617480) (lf 2483134469)) (node (lf 1008894837687255184) (lf 1117005970372755534) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129207314800843) (lf 123157382692908) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 122609640030216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 3539325) (lf 909808493555646484) (lf 702640716170477700)) (node (lf 16040452267) (lf 1116991673299042320) (lf 16040452267) (lf 16040452267)) (node (lf 16577650839) (lf 8855446057362144362542) (lf 16577650839) (lf 16577650839)) (node (lf 2056315) (lf 93464864047140) (lf 2056315) (lf 2056315))) (node (node (lf 10537345173) (lf 107212853215260) (lf 891813885987192868) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 837768496938434584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 9298122883533751631926) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 1004410480989077554) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 123158390014048) (lf 8560235099588448108586) (lf 33537050976269)) (node (lf 516143) (lf 98966516006940) (lf 516143) (lf 516143)) (node (lf 9150666052579048063176) (lf 1008923977697722454) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326245) (lf 127558314950748) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3178845) (lf 1044912086343516172) (lf 4764917767)) (node (lf 56628540203047) (lf 1080987068958376032) (lf 56628540203047) (lf 56628540203047)) (node (lf 999912930287337614) (lf 1116994970222805036) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582645) (lf 1004396184787566604) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 89619861700624) (lf 6936804515414115024916) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 1116971880478670864) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2039961) (lf 119858847760448) (lf 2039961) (lf 2039961)) (node (lf 16846119099) (lf 111057050353700) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 95662008287276) (lf 1044942872669356068) (lf 10268893331)) (node (lf 1116994424628740248) (lf 837753097870065688) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925315) (lf 1008916280176803898) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 1099000916973879352) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 109963646361658) (lf 7748479288848530505784) (lf 103914386137229)) (node (lf 1663171) (lf 8264979100320919928860) (lf 1663171) (lf 1663171)) (node (lf 2072811) (lf 8265123242996786741326) (lf 2072811) (lf 2072811)) (node (lf 3457327) (lf 828743699054886920) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033271307) (lf 3342691) (lf 9002776796880513089548) (lf 5033271307)) (node (lf 15570763942) (lf 8264825971336519286800) (lf 15570763942) (lf 15570763942)) (node (lf 12470404365078690807826) (lf 1008919572671741996) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130803) (lf 76972190040076) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 1134996725959720976) (lf 9002893894868871446548) (lf 3422724115)) (node (lf 101716973740181) (lf 8265123208911926280208) (lf 101716973740181) (lf 101716973740181)) (node (lf 999919527894007962) (lf 981902378591273046) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249050813) (lf 1004403883113906214) (lf 17249050813) (lf 17249050813))) (node (node (lf 10330428900450345598984) (lf 123156241842220) (lf 9002776811174164250662) (lf 10330428900450345598984)) (node (lf 102816351084699) (lf 1135017067461705752) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876165) (lf 117661166649408) (lf 1876165) (lf 1876165)) (node (lf 3293453) (lf 945863680263340100) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 119857706909760) (lf 9002893916859104002108) (lf 1319067)) (node (lf 118211393167559) (lf 1080973872201596956) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194287) (lf 9150666044325327929434) (lf 16175194287) (lf 16175194287)) (node (lf 3473723) (lf 115454224138248) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 828755793682972680) (lf 286725)) (node (lf 1269911) (lf 131952334995520) (lf 8560235109484052758588) (lf 1269911)) (node (lf 127007083520135) (lf 8265069172313467502620) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040714415) (lf 9298276029010826690656) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 3309929) (lf 7231952416195958210572) (lf 5033517067)) (node (lf 58827831894059) (lf 6420169578360718196752) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 1008926169741606956) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 1098983321835044876) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 107212584615960) (lf 765703198936973348) (lf 5570256915)) (node (lf 103916265447573) (lf 9298239956233342550032) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332555816989) (lf 1117012566435889242) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 1004411579695415334) (lf 1056863) (lf 1056863))) (node (node (lf 10805780629) (lf 138549404860460) (lf 7305757421183091310630) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 8265123213309972791320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 138551887888448) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 1044942878508122180) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3293511) (lf 103360267517960) (lf 1335435)) (node (lf 4362346521) (lf 131954818023491) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 98967723819052) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332403) (lf 122607492284424) (lf 8255332403) (lf 8255332403))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 8560235083095773691916) (lf 80999653353768227677749252)) (node (lf 1351112876580225036) (lf 1008885487811002384) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 134154513055892) (lf 109962840244270) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905775554745) (lf 1004413777510744084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1243008891927830546) (lf 1135014318682636312) (lf 828760191729549348) (lf 1243008891927830546)) (node (lf 65424633159703) (lf 83567179038744) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 1080963973643763766) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 1004413778987139114) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 1135014320159031342) (lf 846770194608521258) (lf 12550627467)) (node (lf 139100906021021) (lf 981870486713892892) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361843598311524) (lf 1135030259721961536) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359007) (lf 1044946171204460618) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 6936642381429482881036) (lf 10000375941)) (node (lf 417827) (lf 1080981569252753494) (lf 417827) (lf 417827)) (node (lf 1613965) (lf 100059853537324) (lf 1613965) (lf 1613965)) (node (lf 1675407239156768882) (lf 127556167467016) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5301723147) (lf 3506559) (lf 6789149498030877360148) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 8264961079325340647440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761481) (lf 100067638247478) (lf 1761481) (lf 1761481)) (node (lf 8255332411) (lf 105015708942372) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 1098979471933243428) (lf 10537312389)) (node (lf 66524816023607) (lf 1008905282778824728) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 9298167919530025418806) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 1098983324385181746) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127537679366701088780) (lf 138550546030716) (lf 9002857882564526833714) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 1008905283047260188) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1958123) (lf 1117012567778066522) (lf 1958123) (lf 1958123)) (node (lf 3162411) (lf 666609712007053320) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 6936723446222775697420) (lf 13355901063)) (node (lf 12282355879) (lf 1117024659922944112) (lf 12282355879) (lf 12282355879)) (node (lf 6510206993) (lf 119852807749676) (lf 6510206993) (lf 6510206993)) (node (lf 16980549861) (lf 860290892316508172) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973577) (lf 89619861864464) (lf 8560117993903508357140) (lf 1140973577)) (node (lf 102816485367955) (lf 1008916277358231568) (lf 102816485367955) (lf 102816485367955)) (node (lf 1794139) (lf 113263120908366) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 12818546724) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159239) (lf 100060054863916) (lf 115454895603748) (lf 12282159239)) (node (lf 67623924949035) (lf 981868287690801176) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 8855364999165921312826) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 1004418178241675324) (lf 3326211) (lf 3326211))) (node (node (lf 846763051944411276) (lf 1008913531397734458) (lf 7453367412465659838520) (lf 846763051944411276)) (node (lf 1459221259480481796) (lf 927827290380304412) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 138554573144292) (lf 9298239990318203011150) (lf 138554573144292) (lf 138554573144292)) (node (lf 3277107) (lf 81370034634760) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 945849385739436040) (lf 155659)) (node (lf 1237135) (lf 136352529055808) (lf 1044942872669552708) (lf 1237135)) (node (lf 127008023044231) (lf 8265105201110486532124) (lf 127008023044231) (lf 127008023044231)) (node (lf 8657969257) (lf 122607895044152) (lf 8657969257) (lf 8657969257))) (node (node (lf 13624254603) (lf 3408241) (lf 8560117989505461846028) (lf 13624254603)) (node (lf 129204361715851) (lf 900805697044971536) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 1117015860944044076) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 122605478903828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 89620398735384) (lf 882796790993436708) (lf 12013707411)) (node (lf 846777897163571348) (lf 702645109048705048) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1567305453124927516) (lf 1135030263480287328) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 909407) (lf 105014501277734) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 837765199141748782) (lf 6789203553321033809962) (lf 1269787)) (node (lf 35738222026797) (lf 8855446045267516456984) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577798375) (lf 1117005965339246656) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 1098986069003329604) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 945864778902454280) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 138551888207996) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 109962840096812) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 107764957872136) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997285959254020) (lf 3539321) (lf 9003056020057410568204) (lf 9887652997285959254020)) (node (lf 61026049810471) (lf 819754097892048912) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 927851486078681134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 1044957719029415956) (lf 17249018101) (lf 17249018101))) (node (node (lf 99516071190675) (lf 878297595318222876) (lf 909824986230177828) (lf 99516071190675)) (node (lf 101717107957911) (lf 1080947480969183256) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821409) (lf 981894682144096310) (lf 17248821409) (lf 17248821409)) (node (lf 9445859000902036996286) (lf 1044940128319766570) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 13423370420) (lf 7748515309948968140842) (lf 1286173)) (node (lf 138551150198940) (lf 1134992876326191132) (lf 138551150198940) (lf 138551150198940)) (node (lf 16712016103) (lf 963883583377424462) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 115455097012306) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3490135) (lf 801717702841630732) (lf 1105927)) (node (lf 1315075282931302404) (lf 1008926176385433690) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7449731147) (lf 1080963973643681836) (lf 7449731147) (lf 7449731147)) (node (lf 139104933028083) (lf 134155384815624) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 113260637044803) (lf 6789167512429386874900) (lf 9731956875)) (node (lf 1974417) (lf 900822189719633936) (lf 1974417) (lf 1974417)) (node (lf 16711950551) (lf 1116992775226589238) (lf 16711950551) (lf 16711950551)) (node (lf 16980599019) (lf 107764957872164) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 103360267517988) (lf 1237015)) (node (lf 101717107974297) (lf 819738699360550936) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876163) (lf 927843783054721082) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 1004411580903374904) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736230924) (lf 107214598045750) (lf 9002902918560800620594) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 819740898383806492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 1135030264822464608) (lf 16040943819) (lf 16040943819)) (node (lf 3440941) (lf 846753699786227720) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 747674510131773452) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 1135043458626453624) (lf 15503646887) (lf 15503646887)) (node (lf 184724396556304) (lf 138546787123244) (lf 184724396556304) (lf 184724396556304)) (node (lf 9298276040563618513076) (lf 891817738975625228) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035172900632860393480) (lf 927831143100301328) (lf 7453331363877431509012) (lf 10035172900632860393480)) (node (lf 133602945163411) (lf 7896134284241535614992) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978123) (lf 131954818580592) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020088513050675216444) (lf 127558314950692) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1253401) (lf 4496818220) (lf 134148203970596) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1134990677303099416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 9298140900131284402234) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 891820491177246788) (lf 3227913) (lf 3227913))) (node (node (lf 778273) (lf 1135014320964337722) (lf 891813887463702584) (lf 778273)) (node (lf 15369576645) (lf 1080949679992602652) (lf 15369576645) (lf 15369576645)) (node (lf 7449960527) (lf 8855446079352376918102) (lf 7449960527) (lf 7449960527)) (node (lf 3424567) (lf 93461307228168) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 945853783786012680) (lf 1204357)) (node (lf 1826959) (lf 113263121031246) (lf 9003056054142271029322) (lf 1826959)) (node (lf 8486466154191170060422) (lf 8855419025868775440412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974505) (lf 105012755791880) (lf 1974505) (lf 1974505))) (node (node (lf 13624369291) (lf 3506545) (lf 7748479264659274694668) (lf 13624369291)) (node (lf 1053944578863022218) (lf 8855139796094808195088) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728661) (lf 1135043453861691436) (lf 1728661) (lf 1728661)) (node (lf 66528440295481) (lf 1004400583371014164) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013756563) (lf 927848735823216664) (lf 801734195516096548) (lf 12013756563)) (node (lf 1098981675319574676) (lf 8043483061248158040088) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794719) (lf 837769590544482358) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 1099000915765919782) (lf 2105583) (lf 2105583))) (node (node (lf 3959644171) (lf 927837191689322542) (lf 6936804527508742930474) (lf 3959644171)) (node (lf 68723570860077) (lf 9298275989428408090648) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911015) (lf 1117010363385823296) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 122608834805830) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 1098989367538040840) (lf 2483101701)) (node (lf 10805780625) (lf 1008919577168183374) (lf 10805780625) (lf 10805780625)) (node (lf 13893197963) (lf 13423247404) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 122608834625544) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940485) (lf 3391869) (lf 828743699055018004) (lf 9731940485)) (node (lf 91277957943849737030778894) (lf 963869285968166928) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134423) (lf 8043744282121173909550) (lf 14430134423) (lf 14430134423)) (node (lf 17249018089) (lf 105014500835364) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147925139) (lf 837759151358033948) (lf 1098976173398310948) (lf 12147925139)) (node (lf 135801968418983) (lf 783709902341521432) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 1135017069474971702) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 1099000916034355242) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 119858848358490) (lf 9002902914162754109482) (lf 18143888187405)) (node (lf 532543) (lf 8855220867485170778140) (lf 532543) (lf 532543)) (node (lf 16712081641) (lf 1117005970708299854) (lf 16712081641) (lf 16712081641)) (node (lf 3227941) (lf 1098993770618060882) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 909804095509135372) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 1135026963804553306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405532717199) (lf 927843783054671916) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664576181) (lf 1004393985764278284) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222795) (lf 878285499884830736) (lf 9002776801278559600660) (lf 11745222795)) (node (lf 63225878470707) (lf 981863889644290064) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843353) (lf 1116994974249844794) (lf 1843353) (lf 1843353)) (node (lf 16846315707) (lf 108858027065380) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 909834881834975268) (lf 5838675991)) (node (lf 12416622745) (lf 8264961083723387158552) (lf 12416622745) (lf 12416622745)) (node (lf 1892547) (lf 1135009369000771642) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 122607895281720) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 1135014320695902262) (lf 7231970454783723536440) (lf 88521223348365)) (node (lf 680003) (lf 837755296893321244) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 8043744299713359953998) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 1098955282677071880) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188963496839159812) (lf 3195235) (lf 7453250294686092181516) (lf 1188963496839159812)) (node (lf 1515687) (lf 684626312492679184) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 131954818023468) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 1004413776973873164) (lf 7986896983) (lf 7986896983))) (node (node (lf 1204243) (lf 1008913528579162128) (lf 7305793440084505690132) (lf 1204243)) (node (lf 8929061900174174208146) (lf 8265105194513416765456) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 1080977172347093070) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598973) (lf 1004396186532397094) (lf 16980598973) (lf 16980598973))) (node (node (lf 31337759285257) (lf 117658683621420) (lf 6936741474914936373286) (lf 31337759285257)) (node (lf 103916399583387) (lf 1008916277895102488) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443580645) (lf 9150666026733141884986) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 909834883244310596) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 113262784528448) (lf 9003056044246666379320) (lf 188431)) (node (lf 1630279) (lf 963880281889751068) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 8855446081551400173658) (lf 16175194347) (lf 16175194347)) (node (lf 3359035) (lf 107756703219720) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 945857082320945160) (lf 1204359)) (node (lf 2214830097) (lf 123158725419104) (lf 2214830097) (lf 2214830097)) (node (lf 15638012103) (lf 9298167905236374257692) (lf 15638012103) (lf 15638012103)) (node (lf 7852679219) (lf 12818087944) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957888523) (lf 3277173) (lf 882782498953134092) (lf 24740957888523)) (node (lf 33538124898317) (lf 819734300642869264) (lf 33538124898317) (lf 33538124898317)) (node (lf 2007237) (lf 819750793988456494) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259515448) (lf 882786897200971796) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 909820588183601188) (lf 1220629)) (node (lf 31339772796951) (lf 9297861658262689251352) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843423) (lf 927841584031465526) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 882798991828877354) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 1008913530592428078) (lf 9002839863767970807850) (lf 12550643867)) (node (lf 68723839311901) (lf 85766202294300) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266164902) (lf 1117012562409111616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 945866978798223434) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3195219) (lf 127550328897544) (lf 4630618117)) (node (lf 1335331) (lf 1135020366734786638) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 131953475846188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 6174531592) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 3359103) (lf 945837291111481364) (lf 1140973575)) (node (lf 11745419407) (lf 1135006071808557072) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 9150593962542034059310) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615731) (lf 122606955348004) (lf 8389615731) (lf 8389615731))) (node (node (lf 99516071190661) (lf 109962102800412) (lf 909828284765110308) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 98966247571480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843843) (lf 8855419040162426601526) (lf 843843) (lf 843843)) (node (lf 8658034753) (lf 1004411580500721714) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237020685) (lf 131953476264048) (lf 1098971775352143914) (lf 51129237020685)) (node (lf 1564859) (lf 109963243651100) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 1080981571735781462) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 134148203995228) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 1098955282677268492) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 1117015863829921888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1071978770998050958) (lf 1135009369000722476) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028021) (lf 860285394758287372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 783715955024183312) (lf 7231952420594004721684) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 1134986279256588304) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950537) (lf 123157382692928) (lf 16711950537) (lf 16711950537)) (node (lf 9298289549712696230074) (lf 122609103093796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893319) (lf 12080930860) (lf 1098986069003108388) (lf 10268893319)) (node (lf 1531963) (lf 900822190256504856) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 1080973874214862906) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 882810542942093372) (lf 3260675) (lf 3260675))) (node (node (lf 6936696433977169445004) (lf 927843788759089210) (lf 846777891189915704) (lf 6936696433977169445004)) (node (lf 1728707) (lf 8855274910680699322396) (lf 1728707) (lf 1728707)) (node (lf 16980517093) (lf 9150566958536455831630) (lf 16980517093) (lf 16980517093)) (node (lf 3506479) (lf 846758097832804360) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2885804043) (lf 3178857) (lf 6936777489418304241676) (lf 2885804043)) (node (lf 1400875) (lf 8855121781696298680336) (lf 1400875) (lf 1400875)) (node (lf 12470512451469747699730) (lf 1080977167783411756) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130791) (lf 122604942491660) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 1135014318145765392) (lf 9002902902068126203924) (lf 5570207763)) (node (lf 134702591025331) (lf 9298140877041540218896) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126021967331868826) (lf 1008923976355545174) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980549821) (lf 860290894061338662) (lf 16980549821) (lf 16980549821))) (node (node (lf 101715094462613) (lf 123158389325868) (lf 9002812839971183280166) (lf 101715094462613)) (node (lf 138001260109995) (lf 8265069170114444247064) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 119860189937728) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 1004418178778546244) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 119859854393408) (lf 891816086486958140) (lf 1319063)) (node (lf 127007486189767) (lf 1117002669220626460) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943823) (lf 9298239996915272777818) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 6174310408) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p35905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23043fb47ed91821fb2445c88b113d2186445886090bf229442f4839914a20e2417c8a5105d1de64528778906f22cc41b4875916221d23aac8b10ea920f6458883c8e23232438848bf91861c4243ec8c70e2121ee462871090f322fc388454790f2151a43bc8770a8d21d643a85468f6321f42a347af90f6151a0fdc7af03f51eb63d681fa8f571ec40fd47a78f5607ea3b3c7a703f500463b380108ec71d8c008475f8ebe00423aec75d00211d663ac80108eab1d54008436987720da21b6c3b906d90dbe1dc836e89e7146427944ab8a3612aa257c51b095d12b628d84ac8963146c258442b87aa10aa217c3d5085d10a61ea842889030f5c240452d8a2e14b297ec24b25f94bce11792f2a5df0efc97752618a424982969c3bf25a54a3e3a2928e8517171414552a58c764a92939c3d124e549c61269270a51b0ee494652938a424a4a92cc3bf24b10b1e1e182c688c71494231429184960a4214ac24b05290a4e125829289f7148427d443f87ba10fa918c24d24611176292845c88b7149422d44618a4a118219dc3c106750cfe1e0833e86830f041a0438b877e0e2a1c2c3bf07090e0e1df838284eb092413a429784960a5a178c24d05e10bd612682f489230f7c248441787b6105a261c52309850ce61e08338867b0f0419e42f9849a0be2179c24d05e50bde12682f68533092c14c441987b6106220ac3db082910461ed841088270f6c20953138bf648da281c5210a0513fe29084fe89fb148427e45018a421402298c51f0a614bde1ed92f6999f092c66741e9849a07a293ac3c124e94c462bb866ea61f0b74958812aa61b05ec436879591561e523d4c7a903f54c2e02183eaa61304ac983d2bf07d5213e438884e8fdf22ac3f753058c924c0e1f593019036228297fc0fd07d14bf615d809105294bee3c688a0a5f3166c2c986baa5ef01a42ce8418a5eb036c06b802ea5e7145c3a2852c8f4b20443d252e5845e4b92978c23703194bbe36983848bef17e42fb8564a5db0f040b08338a5d721b4454c8ab11514ba697492eb0382070c7e352eb9fce06f47ea52e99fbe3f3c0df9026a5cf0ae414943e987a2010c09492bf07d14b5696a8bf117c20e3c5d652e58a2e1d14296929124654b5696a8c6d07223172971c04724bd0e1e1df8386a5c307f4103818c8f93200c3e452df840a084c0c652dda5ae08c410381e2a5b70be4017828d034e0e2296cc59b0b2e1cba16ec24705b94b5e118818ca5ab0e541cd8d54a5a71b4c1c352d1910e1dce4338772a59f4abc2e38564a59b030415a45898b12188c192854704ca1da443e52cb874e4b1a1c4c3bf07114b261df86d307114b1e0cf81e4999f175c04c8296998f15ac2d34b4b8c0a18042b24b3f8ad60fa259dcb3b167e331c1a58cce967f0d141a48ce296772d2c59d8347167d0a2e12280870515206e433881a8f1b219c3c652c58af61bfc33752c387a206fc93992c1a50a4afe40e878f90061e3a95ec2350e421c4c29852bb8aa6155436f52b98a96153436f52b78e3e1c841fe845a88bf147c06a845ea56b17b41de80c105650f3639b83b7045e0e741e652b38e720f2a958c7e30f0d4abe94c87470e5d4ab61ed85250a461062955c08705111f8e45887e2a55308dc953c0d501e94a9608d849086530eec19452a38eda2052947c3b7251d0f9e01c83e6a5430f6c03180df08310bbe017923b05de0cf294fc8050faf23043eb529d8406085407a529b90d61e7645c879ca5331b3c3668564a52f173c3045295832613d292ac52501be4952949c6d5091213fa948c80d10df21c4437528f845e0f3a946c6cb03320db2945c3bf0db617dc39752898a420efc36e872ea50f197438041e98c76046c17a41e783ce07f40f4528581fa04aa941c56d04a94a06129927f80e249f63da876d91661db293dc0eb01550f8e1e883e287d70f441f5476590361d9493cc7bb04a51d863b0889f0c9549de40983eaa4eb1a340b5833c905720ac4588812a4e715bc02183eaa4e318e436e82f6a4df03fc09542578ae2095a936c22303f614b43d388c110d149ae1eb861d01fe1202934c12b24cf1ee43c5c88b0f151dde41588b10eed499635186ad0e5d498e0ab867302fa1a843cb88711159498636884fea4bf023405e525d8d521adc397525b8c9214f42d352598db60e1292bc08d05720a52925c14d004a042c07980bc821704340858218800f161c00385a70f7f492c3df52558c0e117a929c5250c0e118a928c067005d48b6126830524591f16292845e8ed31da43e248278f86219c413524f9136207e458882a8eaf1d5c40f4007800e00042c38262a49b207c925c8b110fd1f1e45887c6a493208441648438ec2210a923c58507f522062d3875b8eb622023f3c7610fcd20863ad8820a48b20bc45288408f8322cc3e05243a17644ec1839148a48306240a6523f91621efa91ec5870b4d1e0e44a878282cb05940b4802ea477059c0b1802ea473057c0ae802ea46f1484219845e83f307e40f986c506de1bb491ac7f7118222d2919c3b7079948c617e810f05e948be05180eea45b043c31882f4a45707fc10381e4a453080410481e4a44f0cb41ae42538482094a912c2490aaa0bb413a522380c2019410c43e587a20f92910d221244600cc01b9042a44748847ec803d1f8d488601a803b00823f2290fc22f0795) (ReplayFast.packedGroup 6 0x19ba9e7c05504c94f162ea8296a7871b0c37653c182c60ce29dfc19b026a07829ddc10f05e14b3629692cd0dd54ede3fa8710a72f124425341f9850207e295ac3df07ba13f268ac281256a34541b7528185024ad20aec20702be05749a1937d25014dee33d8328a6f310ec0d48500a6cb007c0a6536388664d8a3c9c79303894d8e3898717264f1404955c2090f891e963d281caa50f1e8c3ff4d158ff21f62686c1910d8a4d8c0e54d078f2a1e9a67cc0470179338e1dc87f70ece0db40a782d3067932761048500988302ac5e5c77f10392af62d389c58eb620524e1c9c3138a2af24e1d3c51a2a270c620839d19c5270e4e189c5979608cc64e80b9245203d24e1cd111386178c68a49c3957a270c1008d0719c5270e5e58d112722343455e846719f232744e289c3255602ec05a8ce3250e341e5e58d1127223434116932d101a21bc2338cf92626341c28292f2a50f082406e928703c54aae6888bcb2722343464e92ab213203ac8134d119a224f0c55e932719f24dfc5e5532788ca4dea678d2cd0a592f2e9bd93bb1a2a4de46718bcb27824c9c620839b016602dc04e93bb1a2a1d14110846519e233e406a93652762141c68393b726894c9e6718bcb272e4eec68a9379179611946788cf9264e141c9df53cd8a164b929e5c39b27614f263ca8809079d4f1e2eb87c4a7834f0455e93c5a6f24f0e235937aa68b1b449a253c19a2a4eec9bd53bf9a0e10cc9dec3ed08914eee5e58ce3277308849aa880d10de142c97953b7938a270c2838d07088a069422e8401005d4ed63a58530a767100423053b1a466072c9d7c7a31019054e9b983ea82a3054c0a882dd0fce1d7a9c9c19127254eb60cd819d005d4e4e1cc9392a7570cd417a53a9833e4b229d3c4fd092e078a9d2c6850e5d4e8e31a872ea74317d4159539f8b4e4e763ad87b4a7371ecc30f8874a557327428292ab03c94e660c8839103954d561cf9354a72f0e6c620539583224e4e362836ea6971d4429853478b9a0a4a64ed34b059e4d2c9a38c9d1a1a4e463a89320a6b71ce49c64c9d957a0e34116846719f2338c99688050fee4d6c64e8d14a6b74d1c37083ad033e4d6c671838d271f1414972538da4661bb466bc89f100d32769a38c41074e335c9a5838d270a341c16586cb033232749c5c28106dd4e26989843301ba036427e848b005d4e0643d884d09614d2e9a59380a70f1d2c99053819a224e0468653858da24e0e0d09344a7034d1c2358465157a33e49bfc23301724a9a9bec0bb028e07829a3d34726f74d2c6865365832606446838cd70da24d929a3c3b3268e4de62f18d10a68f4d1c1d953778e964c8a9bac25526e71ef440e5371841e06329b7c3cb263e05f29b6d23b067d4dae36e8502a6d319ec0ad84b0a6cf058419e5365886606ac28047a98f3a1ea29b1c6ed0f4b1e9445e536183321b2c1b753358fae1fdc99a82b2a6bf058419f535d87fe15929adcd070dba4d129acc75126454d5e0ab817ca6ab1ce49195353834214029a8c59d082d4d3e0cf83aca69b082407a534b89a633c29a4c1930a121b0c27a53479796119467c93470a0e341c36884330a0206ac1d5534799c60e349725345886614029a1c231027a07829a0c43701354cfe2199254a63b22343eb87f7263a0aca0fcc6c50dda07e445a87d705654cf6219933b83561b74280533984424cde3a19232a66b1c2c1b753338f0a2032998d233265f0aa43e8880aa65b1d14919529ba536072a995c19303954ca606a9312a64f4b9467153258da2140244cc80f11314c8e11d85308f271e743c95321846a14c298fc79710194c760f9836ea637131420b5319831e086298bc5f505694c564218818a5cf1b0c27952db8a5a1bb4966c89f10d54b0e44f86ec8f931f243d852b390f221a2955c1a11a0d4a5604880990f894a1e09a802ea50b07ec43e52838ade4c122a3c88b0a8d4a0605a802ea4ef1cdc285852ca4db055c59f5257823618ec17b524b913e1bc2923c24d25b548be2b79276a43f011c92542ef87820bba59fc51724d916261218588919300dc94048c7843e48ba462c039167d230e12492e691830ef496648b9876e4aca1f3c3d107cd22de02192c29167171495548b18a324a52455c3d3248d095e0208256914b0904941489580864a12438c747250d219e125925685b3091c16c424f8482093a1e7c3b7079d0ace1de82b285130914144443187aa10c21fcc3d307f10cae1dd832a84cb090c132426184860982131c24304c5097e121825e856b0ef415a442d87aa10b21b5c3b906d50ade1de82b685630ef4158425584820952128c24104a10b7e12382de85b7091c16d4859876e487a1e5c3b707950f261db83c8878f0edc1e3481180860f9223fc3d708fd0fee1e983fa88f70f5c23d447d87ae11f227ac51909e91eae40887aa901f20444074801902220023fac8110fe91f8640887e08fab20443ea479990221e620fdc87103f51e8e43887a2900721c442c478590e21e123cbc8710f2d004640180108f7b200c3de477f90061dfa3bac8030ee91fae40187ea8ec7219c3b1486390ce218a3bec8670ef9211643388449127225444947dd912a1f723e8c8950fa12136455884c913f22e445b4855917221523fcc8b90ff11f3645c87cc90f3230443c476791821d9a429c8c110a5212646088488fef)) (q (ReplayFast.packedGroup 6 0x5164a4a8e9129063bac76a8ecf1ca6110403d8edb089a1714216882d104222ac02b8e1ea97717144559249a49210b2a2cd4951dd615ac748948307d620543ad881d0eea09dc76a8e1f1d8e5164a5b869d02ee52ec77854df808a00e470f54dd9a3a0d246c254db8ab60a62a6cc6b30b793ede07f83bf078251ec17c86311f6d535e07e80ff1d8251ec77054d589ca18743488648a9a701ec03e8f1d29363dd2a68c03907d64a8c03854cf8d224c12a66c76110491f262e287c90515532e0a1818ca99300e440e88150eea1d6c0398349198d531e3488b3aa98b0d241a58c469d6f0efc1e083c305263adc14854c3a98615b42b58ecea9873e1c2b98eeaa9833c7414d8f5ea97f0efc1e094bd821e0be2a5dc4a31d1952e607e8128a95b0114a568254a96f015c03954b58d3a270aa59c04102ee50b2a58c55b0cdd52be24e8ee0a95b1ed43ad9458a6eb01149ba54ab80ae05dc039546b877e0f047c6946b1e7552a60468298a94f01ec05554a58f7a094aa51d4830b0a38d2a50c8ab00e211a42d2549f80e21694071860b05a152763d988a4a9370efc1e194998bae026414c5497806e22929ced39d0b49525613c8e90a927171421654918f660952a47c84310494e7e2b6939f114952362b88254a91749f412954898a3a03340fd4a7594ea0d1c53b526781fa499a7e1c5711f85521e42287baa90b1d8c3dd548387820f0ca25c59d00d209d277cc04102ee499a75bc553003a09d2748cef91d223adca2554818dc2192a75bceb7275f01142b99375a6ea0faa78ac7bd04a93c3e9d781c89e1701f43dd877d015d0fe62c283f89e07021c2e2842e9df33be47874eff8c36120277cceb700823c0c78a857104aa3c0c78a8ef91d6e15c478580410f761ee43c6888b1dfd3c0e75b8041093e3c0c2b994810f760952a40ceb70ae60104a3fc81b07d53bfe095864b0dc23bfaa3ec1af28ed51d61cc8c52993f0f041e18c9f06922cda77fc1af077e07041d78efe9df3187ca3a8ef89e1703fc07e8f0b1df251ee1df83c128f3046c31d82f8a8ef1b841d75475877e0f0430d861d05f2046c7855473849e1edc05554719b520d2469347e18fc21c42a31c3bf0786518a628cc6d068a3142a37c3bf07864d1aa36c1dd075551ae31882f2a8d301ec05747b78ef21edaa33c3c10312519635a835ca8c702341485461837e04aa933c12924ce2292a2fc04128bb04a4a2dd26704a951662c28cc6a8af0114a0754558b22105aa29c629021211faa28cb47289f2d142828b4ca89b33245a0834519b5512e2508f02a893222c32454478c92222c3dc54458c3e1922a21c6ff075951061dc86c510f150fe3f68804a87b50f4a1f8db308d22b9aa1fc46b08ca2b82a1ecae91b6a119c6e54765808a1d941f153a38c724e8aa1dc6c50dd950e6020824ea86f19543338b4aa86b19cc0ab84b08dcf33c43735433817250c611981e4a85f00dc2b8942d80e649f412a542b80aa00e40399429a5460f92928c21927fa4942a13c67302ae1cf4114817b0f221e5c42488ad09621a841fb85a1084550960d586dd09fd4b3639b92cca847033c068802e847308e49da5333918e4ccc1e7542183221b141b6541f8d160d02a0ec3ed094d506e1d082812729506628581caa82f055c33984aea82b21d4917541385a6504631f8316a81f15cc1f54d0d87323432a06d23b005e0b8c19e4db79ba211946db540b88ca2ff294dc2230326141c94d852ca50f088c943432b8692055433a832a975f50246458507175d5026282850b174d501e0b584c2a80b141458f5403845205f2a00c6730d3d4ffe0aa815718954ff608c811504314fee0f292c7033a0a5a9fcc19f0746077a9fbc3bf033e08629d9c0dd0bf64eca9fac19f07114fce5758dd108d236da9ecc2330172034407a4439834210e42804b97972e14145c553ab84120fdc22a84ad08ee13f2912d22527554f1e9be93bf005d2c1613382c696030a542ff93c68273178c9c3813915e608cc05c80f527b248a2579caf31c062c142338de495e72bcc23584691bc12bce580846515e54f8e30380df08c14f869f08c92a68303649a0537b82b64dea9d4c38f05024d82206c0b5086e112209cc5e327c64fcc30380df24aa11841ee85cb086e179409c93a905720e9c0cf92d303ce4b1c118824d270e103417e835d05da15941ff840909c934462358dcc881b0e9c0f3819f25a6043c12685e3081a051c017440d881a10040cdc5bd04f904e62f29255086e172c22083dd01be181c1e18525199e0b1c124826b04d2099c94c85651a221bf439786350d0a18cc09c819b27ea07840ff811ca7eb07640854139805e01340e981d9027205b410c4d1183ce34440998145005d4fce9f185e305a24fc611992a6a7df0dbc9f49232a7db08bc996c281071e1b2c0cc932d27d70dbc9f4c7f9100d4f8e9f293e2a7cf02349ef53e5888a49529f1c5e301720b429f0cc8f08d62aaa55ecabd07d54f7e2e682948f9717b41c78281054e1f2c3e887d710160acc0f69336a7bb4a7c15953a9874e4ea29edc22f26594f661d489c28e0b0a041c782a70f961f443eb880b05661c1491953d79b9a2bac2338db6a7ab1b2c68a528783221b2c283836f250e072a9aec6d108664d142f284fb041212242ee935d08b91fce0ad867b03f61fcc19453d38262050401753d18af6) (q (ReplayFast.packedGroup 6 0x2f8a791c25f1d823c8c30f8629295e3bc2791c07f04be3b3c72985391d8e2e741e0827b29be530c0c4946706ba533c7784b9d9d822e747468f231d8e0c2c778856f1d963edc1b0861f05be1f8c44d94a8973b3b04101820b023e0c5c0f18b9c9dcf0b7c3f587b09dc3089c1e74edb8e7e1a7c457880f079d346e39f83ce973b3b2ca318ebb06c22e7433583bf1a362f8c1ce8bd69a370efc1cd83a11aad2e761df8b9d18a619ac64fc39f18bd01fe12f8ec11d9e14e47638e53077e01fc64f946d1d19327e03f80fd1a36228476d8ef10c3e327a76dc3bf2885346e3c683bf112a06bc1d5407f877e0c1c1848e8d1de203f4021861f193e22843c6812b035e01fc1d74c9f8ade010c1df864b0dc20ebc0d7930880ff3bc430f856f00861b84981864a80b3090c03f8059002114e67608535063a394c29c85370ade3bc4a318ebb1a36327c7738e8d093a3b840848edaa61f13a42404ee781fa010c09492b105b9327ea318ebb0a6a0c741df83c102de0d2c64f8d170502311a68dd4631d760efc68d83611d961bfc1d683af061a06bc74680fd00864c3a68dc3bf078233143328d1a8a733b047738e8d0a723ede08484971dc114e674694df0a72128c77845398a6a0c7430f85389dcf3b0429a831d01fa010c7738ee11f6e04a43c387e305ba187c24a8ef09f6f05dc70f4f878ed22072773c04301fa14d418e86290a730b74a3f87e884bf097c29c8ecf29463b9c778830506063a347db8e8d1d96010c1f5881d0f1e51aa791d4631d753b9e12f8ecf0a72394ca518ee7297e3e1a773d47b1dc218742ad8f231d7652ec76dc4451dce3b6c04385c509d21204922842ea97751ec770861d000a535c74683011d960fac40c888b2953192c3728ee6a94751ec1df83c127760bcc31884a6a93f1c8c38d8700a90748fc131453984be14e42b78ece8a73097c1df83c11d9e3bc431882f905e60c1407b8e8d008614e429a8243077e0f0431882f306063b2c72994631d7651ac3c384451db6021c3aa80551c3d51ae09581c11dcd097e169825f0ae615c4734946b1f1a0c0c18294631ebe3a7478e80411f6e0a6ca1c92638f761e3409581c11f01097e9ba825e9f6f03dc7db4f878c7e51ec2534e3580aa534212fc25f1c6a51ec7c38e111ef63a740209459293e520c12a861d01fe0f5c29a8243076a1ecc3dd87b9107a1e34445847f090249bc09486490c9619cc0ab86c30a12064c10e87330d42498c4568055100607ec3aa808109e9520e0718041290614d2a4fc0e305a6010429a946b1f1a0bfc7a5948384aa1eec3b98e2f245b01540bb806e84bf38d4a3d83bf078248b4a5f93bb0c36156c17e830126ea3e1c7348f7b1f1a3d2c7af8f2307ae3c7414d82510f661eec3dc8773111638bc01b825f28b30f0c30b82d084bf14d402a923f077e0f04071806f04be51641a2834b188a0e4c32254598a6a090c1df83c1188e314c9b9c25d050e21d212fc5350786097c1a28c2c9f4b3c544514f23877e0f0ca544e9180aa01ca739c69d0c9120a6414881c9c6b38d4022815382a6229271ad47b1ef60f5c73485350b0e090c1df83c1078638d417893bb05e6009474e861b0ab6010414c88a51e3a1ecc43a85c51cdf11147ba4e359cd238d4452825100823a74a318301298138d671787b50eb61eec3b985350b0e0f0c02a8037293d20a63de88a4904313a42174535904220a429a8045006e528c71745359d2220a475b88210a6a15b4a418e351e4622943d987bb0f6a1d5c3b9881b0eb60faca5094a31e3938d64148821053a38d42238e729c6b208429a856d114a1ecc3dd87b50eae1dcc40d875b26e6208429a856d1d22520ca5094591edd20a6a5d88210a6a15b471a8829006e094c3d987bb0f6a1d5c3b9875b294120a641085350ada39bc7d294e5105139be29a94bb1c6a1614410856d04a61eec3da881b0eb60fac2d2860b1c5e0f0c223929d05a138d641085350ada3a44a4182510f661eec3ab877d10363e9471a88210a6a15b4748948328b23dbc2238e6f01d6529aa5dc8210a6a15b4748948329ce00dc12987b30f761ed43ab87730eb652eca50c58500ae5282a73ce911d6e3892a72c7bd04a152ee75b8f229f33015c7cc4ed587860b42739ce911d6e14d4a418e6f1cb23b542208e73089a021ca5d54e180e24b442d254a3a946111c70b54a39d223adc410829d1c495256734829d1e394dce1f58e2e9f4b3a4429a8821006e528c01e80450002520c7d28f6f1cd211147cc8f749f4b3a4429a8821006e528c01e80012906111c2208e6f1ce63e6622683fa8a6b525474894831f32208439183bf0e5a085438d820304160f0c72380370a6a4dcc22384451f0e14c428084631f4a108ca2c844d195e36c46bd8d591b66207411787bd265a094a9b9d495088e530a29ad4951c8e3a049b9853529cd4dcea4a8e8129d22084723803729ca538479785c51f4a11047c3825326e65162a74c821292a3a4414e8eb71e5d539ea4a8e9129063e6402b8533298611047d2844d00fa49241fd54e5a92a3a044108e47006e094ca4a8e9129063e643d987bb103e206ca2c8f8708823e94226807d08595166410803707d52086a2c88211c3e00cc72954599042537ca72482190425164a72c4471d9d538e2c285a4a9c33adc74848219d22208475b8eba9dab385c02b8e6e9043) (ReplayFast.packedGroup 6 0xf4470a851528a23ccc02c8e4b02ea01543d5808300214e565a28fbd092a3ed4274939488fb11f49cac4451f5111f69868f8b168a128c75780431f7a12547da80ff09d211f4421881907c94c3624f8b44a5d7017c2c583fa923b187448e926e968b2d147c5844725d530162908525089a13a460252eb968a3e2c7258fbd1d0a085c102820d09423abc0f081bf01ea03ac1f68a8e8ebf210c3af4b45aa2a2d1242dc2290e7a14b497586a080b7016c3aa48578c3e1e3c2b783d1112a03f43258649043a064ca8282df05ba1424279839902aa215c42d87ef10021eac195805927293f1628f85230a2a14842928de91bba056ca0b80c7109a1e9a7b5c15704521cdc986852c968b3f142b783eb103a1ef412a8eee824b04945a2849f1f152d1609284a31d5e010c5a283eb0ae63bba5a2c125092a3ed42518eaf008603fc58541259f7a3f145a28e85088e3e2c2b7945b1dde01141f58819111604940a1813d1eb63ea428f85211ed63d145ad8fb50c3a13a43258bc50a1634127b5c61f0c961b8437283b31ed5516e7c58fc50a46148475784a7008649cc1ef92a5103a3d143c794b8968b2d14a2d84951f69516e2518fbd1eb63ea42748125013a08349a185211d5e06fc26d8bf895e303ac2268af0968b3ef4a2d803b007e2d14757545b9f8a516c250951b092e3ed2a8dcfc51f1615bc1f5881d0eea204c41e8f5b1f52049430e84e909023b0407b8f450286062426d8e4b2a3652dc7cd551b8426148c393852525ee104419f855505e9516e75781bf1dde15c4a2d812c9eb73d6c2228e84a8a3148429292fb8132175c21f4f5b8a4214942e58441087e3e2c04c803f1e660f9440e87bd1eb63bbc2b982529eb70a747774b43837e3ef2589c04324e62c2ea5d881c8197007405e40c7818e032c3aa491991521a82092c1251f7a147c2908b13162e2464102820d1686078c1858b0a968704947de8b1312320c245a14cd799ae1ba2092cfbd16262d0c0928eaf1f7a147c2908b1302922c5a092cfc51f7a147c2908b13162e06bc48c8205041a047c0f18f5b05f63d1477780fd008215c4a2d81249eb73ef45898b438a3e1484a284b1396262d0a5adc5230a4254325a6c34106b92d162508f8a96272464390871916262c6e335870096271b8417d86ff060e3d147e28eaf1dde03f430f8571008204a448ed2fb0c9524667de87210e321c9c2908f5b168a1aec5a6870116b60ea448e89191716141c58e49199f7a3d6c38c8727168a1aec5a6872116b61c041d4891d04261484589891b12322d9c1a3951b16a92c4e29285071626178c2328b1a923b084c28f8727123e24745c88b69068e2d5ca8dc5e50bba2e5e19e833f05ca2e1e137856496b72d345a1c51f168e14945a185e308ca2d225a6cfbd0a3e1484a288fbd0a3e148458b87190e4e2d1435d8f5b0426148c5a68b5b123e2e440a484e5283a2da49528347067a2d5a5adc51f0a422c5c102820d0a4a14145c2814903c202e4541c46715052d367de851f0a422c5c38c8727168a1aec7ad82130a46246c5c5814909ca50745b392a5068e0cf45aa4b459f7a147c2908b0b168a19ac58bcb17169a2e1c2858b8c969b141c2848b92968b2c2c7ad8fbd040a08345a2814903c52d1610987270a420ea4181833d168a2d545b383470cca2e2a5a2c51f0a422d145b48b57068e19945c84b458a0a2dbc5ad83470cca2e5a585cfbd0a3e08141068521168e2d142828507169a2c2c25186ff03c554662518eaea74303349d05517aa1a129aa8ac0451ddd303629185210a0a142c60653dd819a17d49ee55138e860f22a88c22f073a4e32088c11109213986291852101ee03fc07e8e7b1cc218ec248550baa163a12a87c761103154361ef92a4aa17542c2b583eb103a1ef412a8e549ce339c497b8e56aa17011472a55098e6e1bc2a83c6dd03560e229c6c7390d864e32a82c6270d8a0b7a9a8c06926a1502e1d292d2a80b502c5fa4b17962e501458c550386a60cfa958c0fd0c3e04a495882deaa030f8ca7fc9c50b494d360fe934ca9fb1d3c99154fb86be0a5aa7cc05f04c5208603e8820a9ef150424054f58c4a18a41b652798efa49e2a79c591082953c6095878b0ef553be2ad8296a9db1c7c27d54eb8da213eaa74c2b927bd539e2b68252a9cb01f4055418b8316060c10c54d78b0e015413154cf8b0a015c1fd4f998b0a3e62a47c481291e22aaa60c587279d52ee3c78128a95f025c04c8388a9531a34a0354a3807a00dc7e8547fa62a0faaa33d46704a951f69d7807e9cdf01fc9d78e6ea4c71cfc1e58f238a721a7a737c07f04be14d479d8e691d3a39bc18e8f4b1e46498aa21c65d06b93c8e07e94431f1a187c7915443877e0c24a2152639d3a3d7c93194631e3a0a6ca1c52639ebe3cec74e80fd0082498a737c04101fa51ac7c684951ef63e0431482dd0fd2211476084e91cdd51ae2b8861f04aa0b74a33c7e30f653c8e02085711e4609529d8d3550ece20127dbc22127613c8e1df87bb0f721e34445812b28fa192a760c1091d813b1e2b987649d8318a42404c99a91221f25cec393186914e640788ae80ff097c7608ecf1ca614e4763807f173a3c8c7468ecb01fa3b3c1e88535077e0f041e194631d760d8464c8cc504ba09eca618eeb1c3e23141f4881502de1d6c1ae86910b4d35be6b78d750a0e)))) (q (q (ReplayFast.packedGroup 6 0x1cc3b5923f04c65304155831b24624f9c30d87991e6d1e5e2228fad16b63ee41eb8047010615b412082fd021e1c841068259065a1da45a2923127763cdc1c4861b0b8a077443a814d1c9e1dac0b78037296d109e13b84268ed30cb4918855b10cd109e7de8189084d151691f876a884f0a947de82fd068615145ad8fbd021e1da4041856d24b602ac3cb87b1084d1da67de80ab0ed11ec60878b5b0e421c641068047088a05340ee83890e020bdc30d84470f623d9c1eb8b8c8f63147c291829b0f622c8461c8c3d0dca3daa5c6c56d04823d8c7b085c5008a50523d8c29b1885109e12087210e32397479480470c3a05340ee8f2d0e023c6c3728445084e3c9a3cbcfbd021e081410685cd27ce0a4c14a8371002a3d122a2cfbd05fa043c5ad925b01561cac39082170e32148416394510a8a395c7868f09008e05340ee8f110e023c0427486e51a11151615582a51f7a496c05580830a8a1da6a8584a11cd9151617e810f16b61c8438c8047029a077438087690a8a186c30e9231063612841308f7f247e011491747698ada1da43cb83d50f623da47b384e909423d84022922f247e20f4131800b09011ec637284a126ea3e123cbcfa30dca3d8a3b4c76909423de4325804526051da6120842787aa1484292864b1a1233ec44d842710e90a967de8b5b0686496c05580830e421c6428f85230a42395477a8ee5088a3b7c310876904fe1734046829706e23b340c48ee90e0213a43728c8b1bda37ec5c682a502ae08a40bd87970fa5188629185250c411da62228edf1d7e1714122856916b63b9430e83d7008e0bf408787b10ed250b4920c1dd248150b617e810f0e4208341c493bb05ee0c6c19685551d720994027805f255a3b62a04c08d05294e562e68866a61b00dc02a942ca4b7128c7dec0ab1ca2020c7478fbd088e3a827dec56d26e93ed62908525011e10fa3b2c56d0ec937fe6ff8c229dcf04243148ee69d270b3c2f34e0b8596179a063c56b07c6206440a888b0eb6496a055c0c7015611047058e2101d63a4a7d4c29f038602ba749c5250882020c2918e931da60fac409881d102a1d5c3ba875b294201c476c805525ee3ae2663c9c5198d3e6e2518f909f2718743244f8b87da50f27adc02502993d160f2814c9bff37fc2838e0482a70b4413b82c6815700f406380ab053a020c2b6844128a2054c79040ab807a020c2b68f45103a0fac0554f45807a020c2b694a48157148406385250b9610fc03c8441007a020c2b692791d0a00f42b680ab1e8a4e741294f458a3e1494234846b18f9113e150844e9e67043c0a64eef82120b7a757c44d25d53a5618383b29d2715b42b58ed29c1700fc7694af18b9a0a5a3ccc5c510e918862c385850a873ae497b8ed889df08bc3a283cf25224bca217c055174d03a63ce886b0a59031e04e80830a46081410685150a4a031c3108ead1d4e382c0f08eb507aa01f42b48af11d4200fc1f58813103a205491f881f0eea1dfc3ad8e9509de10bc2a185c10b863abc75192f71d26387402a80e90eaa331c039826502b21a4c34e86990f3205ea757ceb51d5a3a842b4803f07d6204c40f807d013a081410681e109de300e226842a89df3a542b4803f07d6206444588130eae0f5470585230a2a148427484ef1d560f7c9528e97048e187ca2286930d3221d42e0842710fa213c60184ab095e01741fd4c038a3e148c2928dd90a0e300a74ac5230a4a161c2c28e9325ee3a8a578c4931d5613a404e8217040a14845788e1d01ea3a5274dc5210a4a11346d84af1813a085c10285210a4a106c7518e1d01ea2bc274ac0eb15c906ee29185250b0e161478492f71f2503a601f81bb01d202a23ccc7990e213a1629185250b0e1614725cf0525ee3dca70ac3f708452206440889c8ebf0f5409281090ebd2e9e07594d0968b148c2928f1725ee3e72088c5230a4204425a1c10f05ed18862508541813a112223ecf1125ee3e5a0bac5cd0bcd031e04e8083040a08342518ead1d4e078403e817508fa150424c8ea10ad600fc1f58813103a1dfc05781c3018e3a6a2a0cead013a081410681e11d5613a428f8521174e321c0e194091d361bfc64545298dfe0eca23ec07d08fa20f4747856d007a113c3dd877d103602bc1f581c31d423a6c24c83031d56049474b447d8f663a3c227c56d076300f412941758946020c0ba87b31d1e00f4452417582ea3a6c1508e8e82eb20f404e8205041a07847538ead018e0c0c74b844909323aac092c4e91d81031e37f883d103e0ec424a8eab09d2208476085c51d2e0dc474a4083a61a020c74280c71dde0a7479994510891031e0928175018e020c102820d0a4207845d3417589462d12092cb452a32020c5a18e84818f3ef49868f8b01063a1401f80c707ca20743c78b450a4614842748fb507be4a9424e8f451d5e03f4a3040c79eb63ea2041d30d1f162d142518eaf00863ef41f28813107a207c24a8fb501fe020c2228fa9010b13a422684810a8210a2041d3950a4a148c7cd92f71e26090c40c8861102620f440f881d024a11f40ab930d1f162d142518eaf00863ef424a8fb501fe0f4470a85150902150431286210962214442780831f5210a421780c7089e021443e87ab0a52087428740838a4a148c97b8f130486049423e8157261a3e2c5a284a31d5e010c24a8fb501fe) (ReplayFast.packedGroup 6 0xa5aa45c10f05e94a46085814c90b34bcc9488858a5a34b44038548980ae5342959c6cb256551760ee814d004a02f2a2dd3fd092150b6133833ea55b099c95640b18cea1a82056c0b1000602b263fc46718fd50864548890914f206c7da47ed8fda229aa0cc0430c3e4a0aa0ac61f01fa0b7aa03d4ff07d502be095800f015d4f2e07e8e4a914f229c34f5399812a0a52037c03700dd3b9e1eb8ee68ebf091c3af533384564cca3e4c3d50f911fce28d87f285df15841774e738ad239ca78dc22b1e353ea603d8fa8a4cf0104933522580ca48929c0c223283105760ff815c9e6f163479b4eff84463bfa57cc50715f11da62bd8768a6ab00fc1f5530f877a5222793c1671e4d3c063468f00a60b0e6c99c5303806e539a956c1612a054a9602294a2a4d30e64a104f1384424d52459c2451165095e120825690b31d1442c4085810a3c4a920c24d049648be1d68fc58766067c1c54fb58ad60f9a7cac43701b211727b6c58d0b1e1cba194c67506513d8e6e18ae508ce36c27a2c1a109fd3d0603384129e7f081c0ff81e09e6f171c2ba85649e53018c10c4f2784da0cfa78dc3c7253e230278bc23301a20862786c0fd1bd93c262c3826280df522c0374f078a4a035410c4f05844e05ea780c495280d3bfe283852c9dfb0884115822714e13bee2ff85649df310cc77bd3630a6207f410085010e3e1f1276fc2230e8a4f2a74dc08d052d2be60c98e9a95df2bbc2328af88393088c0e44e9b8446072a742c221273139c61a383451721397639e94009caf010448e40c78d3a031a725c61f05b914a618485289c4703fc9874e1385fe0bd2706c46518e1382e07f80fd1e81342629185210c5e12423ccc0ff28bd0a2e2d0925b093e0a2c769856d092a3dfc07f8d091cda1e646f6c04124d20952684c28b093e041c2228f79092a3dfc1fb85a108463a6c2748f8499f71ef43104799837e3e12145c5a124b61e64145856b008603fc1f5881d0f1e1ef412a812b191739540df8ee8971b15ec2e687688f330a2c24a87991cf52316a008849114d1e662d080ab007615ac1f5881d0f7a00ec462428b8ad612543cc828b00860fac40e87bd118b095477247998b42496c3cc80430ad60fac40a875b103a1ef43c78813107a11fc2d38691088a03fc09582551dbe3ba41b184e91dfe4b123ccc56b0516010c07f83eb1026207441e878f0f7a04ac12a84451dbe3ba41b1812506063b0a2a1c73d25350d8e77481c11d9906ce15c8290810b16840428fbd0156395c75c84971e1a15b4120810707a611fc2a18f170c3a06cc2508f0506c60fac409883d10ea3c442df8fb51e12040c0928efa8367150c78b85a1010a3ef475c856d0366041a2a1c5a1010a496a0d9cefd0d3a52b42508f04810b3c4408387991e0a0d8c2b583eb102620f440f81b31e1a150c46280851e1123160d98f0d0f323c141b1856b07d6204c40f883d103a1dfc22285431cae06fc3d88f0928a23bdca34829d1d711ec627494f710411e660d98f0d093e3c4408f81070f32110478447998a42149422684e9283a36c20d9c1b309263c120d9c10707a615ac1b183eb1032222c40e878f10261f8c291852107be4a9477d824708ee150c7068515092a3c4478b861f0365150e291852101fe03f4786950d1df50fa6012801701790d8e0228eb8854b00d4a554107820e0a920dcc0eb015106ce44a930507d2192c16e81b30372215c2858fc4854b148c2928542820f16841b18fbd020e125c152426190ea5242083c3d706c61684055810704c21ec43dd881b0f3121161d387008f63525c1304799918a111c3c4c5230a4a392a1b1c36304c23be43cc827703750d8e07f80fd0f120a9431d83628f333c1c13080370ada09543da875b0f76206ca2e816f08fe147c29183eb0b4e3c14348841b09c91e5e9ce82548f13148c29080f701fe124415247698dfe179a34cc1dd19f1188602082548b071f8c123887505be16fca7d43638a4614941b1447f8b0a161c2d087691d0a098423f858189423ef223fc5850b0e1e5c5a287691d0a1e242c185810a6614f428a80350c4209543d987bb0f7220f43c6888b08fe124c152447f81fe11fc09484810c92192c0ab86990d864e023cbc769093e3a123c4c5230a4a384c97b8e0c8ed314cc9ba86208a7f1db43c44427808204a21b1cf3f25ee3bea152c5230a4a3c3497b8f948517168492d42618a46149471b92f71c4506ee29185251e9e4bdc77e41078a46149473841038156020c291852504c2161c2c28e71010609842c3925b0b0a2d142c185810a7a14fc2bf853b054a3ef417e810f008e11140dd8427248215b412082fd16b61c84106851507124eec1968e0d1e1a3c1c77b8f01255a021c14d804f1c46094401b87b30f761ee43b187c70ee6222c081810705160a24039807106c6030411287ab0e221a6432444278106161c29f856d0ed2388c01b82550f76206c22388c51d09098604182a50ada3ef417e810f16b6496c05587210e32109c7458fb9008e11147d687971e2e1e640a681dd1f821c0427487b10b9a4f9c155884524620c6c13087c3247e206c43f85a50c16179c2be83e31f2121162a68e0a8f633db45ad8fb907ae0904390820d1e6e0e242e2829b05ee186c43a87af0f662114129800509011e662228fad16b63ee41eb856d048205bc727803700aa)) (q (ReplayFast.packedGroup 6 0x2c642f2963b2c6a0e94742809d0d22139416785c72b9e0b24b1c827d090b09242cb95c10c1201a4242563b859e589c406886f25e61e8c58c82c90b8e58d43b483a5060e3a1404e9631a69a20143fb86910e3e1394b1b84410a0258c2b1cc1ff041e03d2b1bc8050fee129c2419630ac6b1c7c38b8b1aac672c64b1283432c664c3c96a93db266e380ab19cdb71a8a4f6c1cd8c51166158961e383cf0e865892b18cc752c5f35746e193a9196158b61cd8391164912ae33984aaac572ea45ee8bb52c530a041534e858e7e14b45fd8e851ab9589e38b9322ac4b30841cd8c92963357b41138221163135d66ba8393073e2f726bacd750722307ab11c48709c9588636181930a1213ca6dbcbd5068a2c726a2ce711a89274e6db8dcc9247274c491561f951a2b7ab0ec4671af5586e02f8264ab6f05240f34aff8a0e2bfa566c51b0ce64a12546d61b151a0e645665393ab6e4e4ab06c73f2c191fc63ee87f0ac370e4c1cf8a8a8a7314e4a005619844e087454656178802108a5f5c50517d554ee1c48b4295bb54ec0174acb93862ac41a58a72955f2ac44e18347155d2b0609d92d6950319d41a3951894eb2a0453a834b06922b02540cadd15020d14565561583fa14c2b09c73f0e762b6ab08c40b00d52b163398ac4ac1f10040354eef8c3e3bba586cb0f068e2c32486d5a7068e2432b06c7331b4d274e507834513a556aead58b7699e3142c678553b8e5a1cac089953aac1733ac6768543177d58262ac855f0c11581e39f83caab330f6cacc560597da35441cc8da6ac070e4c5ec56018b2a1062affd23f298156661ee95992bfb035422e55fb8e7a1cfc6d155198e7e5462afcc0d100d54ace38f8725091a4acaafbc03728d5554e5ac834716d551c6aa99470aa371cfca8d55f5806e49fc12755f380ca5702af8cd831ba20d2c5bc4d3b8ce619d469d55ed845e57b2af7c0fd0ea957b61118229161d57ae793940cabd333cc676850519d5579e5e28bc70a0a2f32af2c5071bf9578e2ca8410ab9b1524ae655e180420074009826d247601aaaefcdab17de0e646a944858e4a130c24283df1df536865f985071b4157765bb834b1b99576e0ab81551a590bbe79382ee935b26b44e1834b121557665b4821d17d9575e1a58b40abab15aca6855d38e7e57463a18dd0ab9f15d4ac155cd8a961822accc5572b315706396871f0e561c5cae055cb8116022410c55c98026005407055c780c61052ae2c5d10529570e04a8218ab834b6413a55a3a472568c01752dd82760d5c96e55bf82b656c2987c2e12816081c19e4de5a61e3792adec209071556ee125824d13fa548c4ec55b98cf6151aadbd2352875123e24784faab6b053c1a052b38caa18f22a3c51725663bfa15bc675077a033498787df115a21f415b80b10d3e1b1c364825d0ad2151aad9c1ab252556c62838193167d4e061ef942514b103a628580e9270156be2e88292ab5b213c40655ab88ca2dc2242c485098556a632b863cab4f24441a489ceab4b25cc4b88564ab4704bc0c65571869e55c2ad0c5550ab61822acfcb99072230caacec477109a505a9ccc38527320e1a67bc1a705291e9e67b87a6ab371c7c39282ed2b2f565c1a055998aba1822acbc2070715565623b9416ab27122421984faab23011c0a6558f8b8e179aac6c19f07460b841c3558b8172079aac4c249049a0ceaac3c5d12811561638f87170e01560e2c685bc9df7180c77d558197560e7c64a557b869a55eaabfc8a926f618fca00557b84ce55eaabec71f0e4a121432c863caaf70b9419d55798e2e1c941ac86530d7555de630834518913146a628c50aaeb09341ef863b0ac9241e48189070ac925fe4be897f0ac955ce172833ca6f719ec0ad871f0e4a21343f7937aaae30b949b3537b895e4dec23b82d30c7955be0708218aadb088c546556b81220a52925c733073a089c9259568a6df055c9b7436b8d8a0daaab4c39d069622e2678ccf12875557eaaf84e4aacf30d41a58b20aacb03fc6f655638926130aab0c39f1751557e24194a8a9570d64a55555d86e20a4aaadc2e124e955660b58340aaaf0874399850b2a1333c4a844aa588d611945525555913e5422aa9c34b068a3522aa8c2331e0d553e285839f10b155361a68318aa97047c253554985c2502aaa3c20706811db60aa83288eb301c43b687588f2708743c9817a8a8f151c3255545a5ee108aaa1c04507d5550602b92d129c50b9e18a82e7075d54fe085816caa7b19d41a486a09a0f341c0bd553b822e0862a9cc0d52a71492e9258806aa73022c0478f072a2a1172a9bc48309c954d63658878aa6700dc981805724fd54c60b5833ea9f3162ca7c550b822e542aa97c2212a5b0e7c45c485590aa201a93cc03d24f2529a3d2c03d24f202b20e7c1930f4a4f0a0e6c1cd03d6073a67bc7ef06512aee67b8abb08ce342aa95c6bb09c954a639f936eaa4f270c5398349155d33364e18ccd06922d22a92cbef0a8636729b7c22726dd548e0d5838aaa434a8c03b551f8b0e535c3dfc7bf0b4953de39f822729ed54766c684671b45546e1139519879614e4350551580ce12ec20b550b86e60bdaa82c76b00e1540e33a81552509032e00980caa8bb011ca2e54fb98f20d2c63054f7865650fc1e554ad868e2c8aa55c7170e4a198c2da86baa94b00d47fb54a386ee) (q (ReplayFast.packedGroup 6 0x165c2d0871f0bd20adc59b8b6d16d6243c5938b0f169e2d741de873d0cea3cdc0c88281072a151c3088657148e2d9c2478b64856f17a415b87410c22224444b88a910de294c77f8bb92a7a28349ae8d9e977327349ae8d22856f0adc6d44a5397e254f45e74597874a33dc2cb824d1df502c62d085e91b4636945b48d250e760d24058472b8b1a1794acc85c72b9e197c529872b2b9e168438f85e9099221c41c68d830e82184463089f11a3a329c5f28d4d1afa3cdc0c88281148d1cae396872b0e4a0e9467b8597049a4b3a529d3771b01291e2f48891111a4dec3eb87f705620c741b44597874a0ba467b4485895a0b24167848504fa171c2cb95c10c120344034842308821172242c4ad177217949bb82c9059e121215bd4710cd60adcac244858b8e1212504c84b096112b623982cf05920d6413d834d06ae291c2564a05a69a50ca256d59926ee2814acc930f26ee17a42568cad1b5228346948bf11b4a35541de874108ca363c263935d1b2e56e46cf44adab324c3c2f48a090e7a12b459b8b6b161e243c5a78b5d077a19d4232854716c64d745b344adab324c3c2e3872d0e3e1cac38b866b0e020e3418383ed283a108c23b84c707ee165430480d50802114c224809d016603cc05b93fd005e25b44c889cd13b227e40aa8281109612b2504d3770b8e566498785e506861c7c38b85e91b4632a45008d251aa21cec1de86750cd61c0418383ed283a108c25985951b2618242b2851b2afe4d7443d86cb1b3528166c285e506861c7c38b85e90e4a2d843358701074a0bec6c0873d056e11944f88d1d17ca35346bd83bb0cea3bec2a3863d091235fa15bc73d0452145c1d286e10e3e17a46558d27140e28245028c6b17de354c1de867502aa06441408547056e36745298d8c9097212c5eac7cd054d2d66426879e816302c4a10861088e711cc523c3a9017256da239c47309b6291a533c72d0e56027407893190389291e39285c705920b3cacc85e508e60d5c5e982372c4e1cb438f85e9148e16842c695cf0c12197c26880d52552561404e8445071a0e9422e83f72a2a105c0c68f070042047c180818f1e6e18f423b8a67045e4f6c62d880d194a1e8c0e24a6794ce1d0c62d86110442223c3e6962a94cf350c60d8def044207140ad879f109a12b2523c47306ae08dc16482cf2b321c942e385e517a627aea6595f304f9224e5ac8bdd071e2ea2239c5e505920b3cacc96270b8e17a43928b19148e11cc4f58bd317c216842dd9633101a202c4498cbf1c0630845338f370e8a21bc77f8bd52b6637f265fc7430c212f8616482cf08e627ac39285c72b3217945e9962c97731c5c3928b898cbe1aea4f5c473148e589c58c82c9059e0d6413d834d261e4b542f49599261e0d0cb1288050fae201c3e6880b11262e243a2880d10de20243ca85e50b8e2ee477f8bd507da108c2ca860908a61004224809d016602dc4f5866b2b0a159401782fb256527ae4c189a30f9627aa5eacb9514ce35246618d771bfa05540c8935d1bc92ee63a28bad18422f545dc8b1d17c218440aa82810f96500c15882a30066297a5c4ccbf191e380c60e8d730e86184414087cb05620a8c0528a5f8b0e4e7a529d5931df511ce52396271632179416482cf2b32171c37080e30e3e1c5c2f4872514a62f4c52f85a10b1a573c304865f01aa1c041c683a518b611cc97293db1012329428384c91a323cdcac98deb1a7e2e241a2937a9a3300845288417197b10cc22e448f8866123a652d3db100e1f345ef8bb717560a0499682a7182e02749a6934488e7171c149858d0c12112c6a18c8d1ae22e3c65e8a5b05020d1479b9119233e186c23985710c8a222c41d4c5b8e86184444c933698b30e6c1c88c5a96b30e6c1c88c5894bf1c9416796270e2e294c16495990bca171c5e9866b0d761216272848504f9294e523962716320b2416785c706860d64b12880d10de58d43b483a505f60c1c2f2959909ca58dcabe934d14be1d144e98bff1df64d1477f8a5294bf297c77d89d2948f179416482cf2b32171c3928a4716b22f4e5cb95892c7658e25acca471d0a1cfcb138b19059e0b242f49635071a0e94919880510161fdc44996310b422a043088bd3189e32945ac8d190696546c0c882810e120dbab18c2cf0b8e0b24b16c3ed0846165430484012b8209f2523ce852c4e2c6416782c904f65664987873f06860f3c404884d0b8e1cb439596350ed20c1c1f6941d098e108c23b83f70b2a12ac30480d50802114c224809d016603cc05b93fd005e25dc52389990f962782987c5c70e3e1c5c1d28cf705fe1c02742c73f2c4e2c643928e85079e48cc1a1834b2c622c44987962c9d0b1a4416796270bca0b24acc85c70e4a3a145c384e4ac7702cc05b923a972f0d34ac48b96970f0d34ac4816b2a6255cc5c34e85ac4e3a14b1d5279853a49e2b1dc5c705920b3c2f2869109ca1214ae7827c890b57cc242563186960d1c5a84e859d0a0b3cb1382c90b8e58c4b1a8769074a0bec18386910bca56642e3872509ca55f4b1b934d2c7258ec283963d0c12165426184832c7f36c42328dc4ac7b3bec9a28a1aac77501449f8efaac6f1cb43958447016603c407984a727fa12dc24181ad043133de9778cf725a558c62e396350ed20e94183869109ca58dc22396309d0b20343d1886f2c4e) (ReplayFast.packedGroup 6 0x6fc74a8ea8912f146428d85170966205c219888f9b76134c6f448178a3a146c28b8daf09a63762387cf8f108620641f147078a3a146475941ef90ba15d40f741f58c3e0b6a0f7c5670e1e147428c81f503de1c1c28b8e491f760f9c40b8813103a206440a80eb103e1ef443088371d061434287846d2c8e18443728897111e1e8c3e68445038a3e9c12b842b010e0a9ab23c5751dd94c561f593151f1d205e28e851708de205c1f14fbf8852171478f4f8f8c3a146428d847a9de7524430e85190a3620f423d485d9de621747c74fab8112023c3e243f98a3a146c1fc4eb380fa10aa42ed64710ba3aca744c1bf0a1d217628e85190a2e111c74484411f7e3eac0df807d0a1e10ac40f885cac97028c12956479de6591ab24c81307cd3bce9d78ef2ac8f12847c755af8c520b72a64c03300e14a562c380551026532491f93ce99eb17ec94a93de8f4f11ac2348cf481f303ec07c80fd0f4d5266ad794990f895916327865b1df558f61e086830e5d16ce034963c8b5b16cc2d68564ac871a0435d56418ea217ec298820108c1488e9118274ac7b167420a563787be121c97a53c586f24f1231bc6370c661cbab1ac6850e5e18dc2615235a46a0dba40bc839102d58ce316862b0e5d14e6115873f0a720f3a0e5c21f0742028c0e555938daa564ab18c6d3071558b6115962b873a48caa47c135028e4bd298fc133028a4bd298bc22b071e48ca350c0cd262d13ae3a2822f079e202445486730d42055c98f834b0ce61d141178517076e119430684ef079e20244028795109a21e47829435282e189427580ff00ae523a98fc34b263d4936404884d286a119ca71924d115558a62ba85bcac4b19fc33e8564ac334f240bd560d8b9a3a6ab02c6730d414c7ea01931f251d57ee16880df0c0e55f492a55f3a63e134203bc34b251d01d611981e0800301dc0008074abb3051405d81e6887f172c21f55cf8822578cae0c5990e5d56e67b685bcab5317ac2f68caeab4f0924163559999de2accabfc46919cd55f666782c6aaf709dc0c6406380c6104aab9c22b24651f8628e83bd0bea1f8415a557182c206320cdc2490ab215440cd55638aba153c2f35515aa2a116aa9ecc3719b60e746794973827a078a4b8c97112e600baa9ac6c503d954c62a485530bcd54862089515882e018c3e24b9d98662e7462154fb843e0e8405181cea7df17242f3428b8cba1aea0f6c38f05021d0c2f6828b056607b40f993ee85171f643eb87f9100a0dbc0f59336825b0a2c0414127825a001409354cb84820154a42d485049d52b62c694d8a0c30f6c830549d8726308a6bacd752c09524e3a087371b55366e6d385091b3551ce6fb8e050a12306a72bc5711cad48b601a922ca44b044c91254218e7a58325b2c6d316c94e261129618a65b1cecafd53198c26573a987c6872ae54b56343957a8edb0d243b652cf8d0e55c2959c68d2a6110e636c8438a4a30f6c928415182aa0542954d2b527114a5e3358318a4ff0c3c37f8314a20f372c6e2850717f941d626184e4a0c316542b250018e7a14b25f0c03d17c13fbe2328a249f97163430447e58ef21f926f2c2271bc93c1e8a8909b053a46a2742cccf089105f60be931f078d025e04b84f9035939c6826829f220d356e6ad829b054241d2007c1bf0256003c0544e0d84764a9a6f2cde509a137f617092ee9bdf124c31e4deb98ee383463a4bd38ada015c652489391262f4a6f2c899197d36dead58b789a87350c7ff4d97899210426bbc087292535ce58d8c6a9ab7447414f90549aab0a8414d90609a8b0a6c7e54d43a0023fdc7e48fd9116e3fc269fc29f1fdd34ce03d81bf015134a691c92f09a3f15bc8b8432d86320cb418b4d198c3e192a661c61d0c9520ae415842c995b2ddc5948b6116be2ce49968b7497730e445dc4b53868e2d4a655c055194b00dc93f82548ebf021c3af4c5988a64a5a62ac3e70072548256ec24d15b92f8603d829d28e520a601c88291f692f4e5f08bec966f2f4c5f28c61072a353258ccb19166d31466288b2697c335441ca8c6897b337441a38d3297a72f4c1cd839118a92f4e5d0838f17b12ee60c88fb697670d2468f4b6d98a252b45984b65874a0e225aed56309c92d660c981911ab52c365868db696af1464a9a4b4f8ffa1f749d04b37abda576258dcc5917560e3c5ef4b0d86962c32533c2812741294e117822716ed291e7388d4506962d5a504d4fb1651248e1138221162112b6256892293d7064c28381c8921b48fca4e489180ae5752395c56d24f1165e4a8850714a1151e38f87252b5113463a183ce895b24341a595a6891f34cc2328d2a88e70a0415840b188e60b3c16485c70e5a1c7c38b85e90e4a566425693770bca02c411b8bd3091e16842c6860901aa4dfc2cb92a7013a111422e83f70a8e138c32f84d1082e1c040af838d031a3c1c08f818f0e5622443a08611112e223c3d187cd13d6088c0e249eb973e2eccb148bd69123349c5f78d950446056c33d84b116b2299a395cc69195234946a88d930502056c33d8a088a8f136cae7448f8e4a171c2f284ad05920b3cacc80b117a608dc4f54485849209f2058c71f0e2e02c41d48b1a8163179425682c9059e56642e3872517a602c215bcd811b0611946bd40b1a6ee0b24167959908e6121439585bb0162171c2f2858d0c12))))) (q (q (q (ReplayFast.packedGroup 6 0x1c12987bb0efa49ea130c2610a46149402a805708f9098673f875d1f465144796807b0ec23e1424c8fb107ae09823aece7f07aa01f43b08f8504c31d7444b82608ebb00f400382410eba1de493d4761807a001c2b9858387ce20743bf927a800f001c3b04261894a3ab2003c49f000e3cb414e8b66836720aca2b40079f8251447d18007193a06cc73f807d0b9a010444b88bd0ae20904a4894511f460f543f1875504c2230c78880551c8909861af837105be3d0a0d9cfc1193a225c00394511f460f5445e8571011a32e41308f431b761f8c2c182df0afe35a41af81b31e2136ee020857129210986046804128a23e8c1ea88bd0ae209041b88297052216fc2a982b91e2209846b4c5230a4a11fc2c580831f2e10742084cb9811a327408f8cb91e862d6c2534cb9993a3f0444b88bd008215c4578835f28ce0b7a64ecfc1000e3ab464e80830b9a51442b88cb90892126c7d88e7f007a290c3708d238ae23e946614cb98b9a02340ee8867088e33e47888f851c8a038c71a4c9d8b4202ac5b3ce7f16ab111c3b0d3af1f09001e7e085710e421c641068f690e020a8473f808d27ce1734a74829705563c441c38a43010611fc3b081031eae1a74003939e8ec322f42b88897008209546f687b907421d82521c5750c2e179a44bc0ff01fa225a45ec61f0c3a225e7a18b5b1f61223e39b950890bf142c11192cc90bb0684330c23503c5194633086510ac920de1e186050e5d000e41b800290871644208482d835220b241fc83f0dd11c1e36c88310a01146e24184fc8007000c383851d0a2e146c2638dd88e0f000c28e85171b6510a6214834b068e2d52214cb670692348a001c8430852000c28c85170e0d10f636c8565087a1402214c8430a36145c28c8de90007000c21984950851210e2628ef90e1d21060d586dd070d20fe45e880f246520ee301840908c120c61ee857b112d20b60d2802e8c870ffc30184608a1b116c22e8725041e130a281c45b08ba1c7c64e442989f613f438f92aa881f1644261429983564daa001c8371062147428d8517000620b414c8dd91bc6120ca7542998a0620b2001c8370a32145c14c84c71b86000c4188837053210a442e851d0a2e140c51b8a390992120c6f0864309fa13ec10381a9034a1c7436c84c3081e16440178fb31dda00c4779450390620a6428187c508b6082425984fc8a0720c414c871f090613ea14cc837106210a4001885d0a3a146428d8517148a37a46ec8a43053220ec38f8efb09121434281820908b920ee28d8517106e0a64521851d1bb214646f48a45106210a4001885d0f8a116c10483ff0a1a122428085c90ac90a6628d8517106e20c428e8dd924aa32e428c8de90852000c41d87c508b6036406e84170aa6164499d8d69053220fc798483b8a36145c521851d1bb214646f48a450e3e3bec24484fa906f134c262870f10623bdc262851d0a3636ba36cc6d50db2159241ac5fb0f8920c641684330a3620c428e85171bb2134c28e851b106220b42198dae9063131c41684c50a2e10cc28e8db2905b1c3c26285190a2e1c3c383c4c71b851a162b793548a1f0354230450d8836107c7248f891f6600e42b79314899b560c2de846f8b221182236c58f0d0a1592227c0eb194910a6383846f08da1114001885d08523e0c7bb851d0a32145c4478f1f099a20c44168861106e36ea214c4451eee15a428e85190b7e17342148f1f1062210c7c78f7d092e3a7c2278ed088db111442e856907c620743de846d1c72525c76e446d8a3a145c42e856907c6205441b846d0c1620644308813103e000c28c8429099a16fc44785e71e561b84286446f8e0e1124237885d0ad20f8c40a88371082147428b885d0ad20f8c40a883708da182c40c88610b96000c28c885f0a1911be42e87070a32145c7358f831c6211bc41a883b107a21847c7850f1d063df26ddc46d0a1a182c42fc6e10bcd1c1e22384410e0d210673e846f1c851c1e383885c88df147428b846e8e0f146428b84a10926217c4208f8f1cf23ebc7cf8ea90e0e06fc41888610a1d217e28e85190a36145c417885f1cea10ac26680791cb64f7c5789255267637742628dd690bf217c41785190a2e1c1c7d08e891d4932062e485cb09f5225e2e58564907f0a04640446f81d611ba412c6150e5d133628e8519010e171421843f9899a1062063c0411149000e1f980c7000615d47c44003818e21747c18ed10a96159c28e85190a36145c1fc8f7d0c3a11ec423883f10821ef441b882f10be11bc28780032c9639ac222888f1f7e3dda1fccf831b7620941fc88971ee120962228e6b0a32145c41288610a1e3a0e0df84971d3d36ee2248f771da2152c2b384971d3e223c2278f1e911f147428c851728123a6c92a933b1bba134c6d8444f8082147428c8087085607be78a88328007147428c8003007a10ac73584451eed031e42e81ef0ace147428c83e310261d5c40f83f9018e10942158079010e4ebc227470f8a32146c28b888e889f14742b383e310261d5c1fc854b0a32146c76b870f1d7a12cc14b8295267649546eb40c7818e4ebc76b40c78ace031c22788970e1e011498a84451cf11c3e3878ee2889f4ebc76e40c78ace027401f931507d6207440c87bd10c2031c44b8448818f146428b8ee31f5e113c063850d0a1e3d947a986e1035e) (ReplayFast.packedGroup 6 0x2444501899389a627ca488c9db1222283c39989cf1cea264c1de83dd07be145c111850b0a5a21a4437887d288239aa4edce7513260f6c1ee85e90bea116c4fb49119da21354501873713b627fc26489fb1cea264c1de95b102ae13744884ed19cea264c1ed83dd0182033475988e893b713244fd84d51406142c39b8e7513260ef41ed83dd07be0a644ed84fb256a064438f820908c627dc06684dd24da2442767c3db07ba3922759d5fd13ed39d67599563059a39d2741c94b1d062562759ceb3140639a475ec9f70bc611945054eb3a6ee39d2756c3d907ba3aa605c84489d4b0f6c1ef815502ae3a7e4e88e9da9522912741ce8314c93a2649a94a9128d3a0e2838a589a8b3f3c6a28fc89cff0f741ef94ea9297252c284850b149d252e4a785051295273e1ed83df0cea19cc4e794a913f539d61658e749cfb05242534e79a72200a41ec801b07ba02f42244e7591d239a44fb8469141539a63038e689cd7276c361829913fd39a61ed83dd01be118a72dc20703fe078a724c5fb08b539160d092b49c874e44ab14e39a8161b4c18287009c63037c9294e2f85c204ea708c3992725378625984a69baf0e4ca1d428b8e8e0a2a6ddc4f7094d35e6285952d073e55544034d698b8e17243974d1fab9655ba663c50710b131feaef8c7f17be0e7c6bc4c7f87225272554caa918fe3232662c54b296132e6327865b0ac9328e3898388994317541c34c9d83ba564262fc56f0ad647da62ec61f05bd314e01f8c518ad6161ca034c4b80864c225c0c4671701311e2fd9600988b035441a47618c3e1d82619d307024d30c63469558985b331c7da4c2b87fa143a614c59d04ee49d413a4c278132175c14a4bcb8aaa15342de4bb187224ce20e7c509039d2e6e2fd840b08c12e5614880d929312db61df946c96cf148c9d24b55a7460be2592c19106d106960d2848b09f91306260841896470dcc17c445f8476023c22f872d0c0654e24c2d471172925be1dd81550f5525ae103838692cf1ce40c985091f6d25861c8933903224faa4aec73d2b7d241602a95d48f6f0a4404895c28f37089c9e44645821256ba2c4c10928d50f162d785b50ac90ed6a9f821885c72f2c0544287887e112212bc5590aa216f2128cb6d18a1093e2b9856d23d507d62b58d1e814f00f412987b7014d06562a9854b0b79056612595a682771a0c19e410185c60ce2002cecf000a04ec080815929a600f40fa8e9d032a25ac79d41958a6a0f040ca41f59d9e056401e94d3027604040028535077e0f049dd8f3b032b0654618824305aa096c4b09484832b0f0c61341598276040400283bf1cd2097c73794631e763c741b0946d1ebd04ee00287230e36080c10583c1078632e40fa8f5f1cd239bc0ee9463188a3c741408bb116aa3e0428085311942141c6514101800a3b3c7088535076a0f041e1813b1e76095c6148c4702b239a47379463023e3c741b08365055a3d7c18681dd1f1a2e6c2b8861f044209440e287b30f361f8c3b3810105b90566767803d049e04ec79d80050f6648fc0ac800b032a040407e81091d3a32747bd83c104ae311c4b383c3185204ec79d80051d9e384429a83b506c20d9c15782ad050e3d7c183830d1e963e342b882650b12162c7b784b3189612bc428884d0f560f1443d41599d9e00f4a6983c104ae259c0ac425782763cec0028ecf1c2214d41da83c305aa0c747a586451ebe0c1c1848e9d1cde3e3402094d304ae1ecc4b78b2307aa25747ba949b1e3a0d5c1ac836506ce0abc1568905130a089c39f950296473b3c0acc1590a6925be29a8243078625bc616825b0ea919160028361193904ee0028ecf0a6a090c1df83c1078651e412f8f7b007a0f5c4b58e9d05fa0c04a5f83051e963d7c30d855b1f1a0a4c2b8824f1e3a1ecc3dc888b027619149b98c2c8c8b0e4c1a3864482770f04623839107262e6c322813b298a2c8a4b5c3c1077e51e47bd83d71d9e14d412f803d29a603fc0acd4cb1c5d0016767853504860efc1e083c3000a056474e8e6f0082534c0fa8c2b12d6096c12787b30eaa03f407f8f3b28f23dea0acc005077e31146198005077e31146298159068a0d1c59284dd18b90566002853507860efc6228c2b04b62d9ca6982431d9e00f44b5824f0f661d540ac8c53023e3d2c1ab8359164a3174113873f2c312d9e1df8005188a14d4391871b1cd2097c79d831d1e962d9c7af8c3306163e347c087010dca317a5b3c3bf16cd311629a83bf197207d47af8e6904be077479d83ab063a0c1c7a54005877e0f0462281f504be39bc0028f3a83eb3b3c04e946f2929001600283c1077e311465c8f5f1d9e07d41868f8d28d600dc71741f587820efc662400587820efc6228cb91ebe07d40028f3a83eb03dc1df83c128f20bc41808f7b01fe3a72002cecf000a0efc1e080fd1d3a33141868f8d0ae2519c0fa4cb99d9e0a6c64ed46f1e3931f62c385a498830efc1e082fd05e12d9e183946c96ab111473448bd844e08ac53e4897901222a44268795069611ac39e943502ae581472e94030ad2015c926482b87c64c0473947618b0e0c742d3887f247e1f8c132800b05b9001e0038ee88ebb091403d8754800f2d54003426188d231f2003ce451cfe09847e08571000e3e8ca288f2d093303ac93c447d98820f9a003c2611f8215c473f807d007a)) (q (ReplayFast.packedGroup 6 0x71c1ed83dd2bfa245c2f184651241071e73f891b1202217c435879d0446141c0c9866b07b20f7c46b83cb2a96071a1e5c5610a9e15742ab83ca8a3b1bac28e485f8e7a3bfa424c83d1136330a375c6eb0f2a202477188e90e7e3b82375c2990dd619ac0ab83d907be3b8c474954b1e091e462b494cd11551bae14c86eb137a134c4d746eb87b60f743c888e32bfa26cc23286ea8cdf0a643379387137a3ab4471879188d61bae2f189c08cdf0f641ef866b1cf9147626989148797028c4834299853227242b0854f053219bc1e588e9135a258c4e1890b044e55a4404880d0f2a21bc28e89bd07b20f7c25384c5023e12b44da451da5e61414aa789b91c8a24ca256c1571e09114639b929a87970a641e588e9073a258a1e5c8e90532135c1e58e45137a4f3449943cb8ac2153c14c866f07b20f7c1e58e83027a129a1e5d2e513790a6614c84d705320f2c22888e906ae136c0a184ac89db0e7497285050a1628747228940895b00b4011802900364b844b8839d25ca141495a8a1c88a30a6426d8a3087970a64166c4db14410a661e58299059a253c2288e45149d11461e582cd123e298414c894f1dc61464228814914ca1ccc7528e6b07b20f741ef84a70c7e112425680b911ee1bac1128a21098e291434f88ad109e07ec2769416895b15842a7855d0aae25fc92588e888a30f6c1ef86730cea3a7a166c2992ac60b349ac939111b50b360718e7885330f2c14c8a6508a239e4ab14299879612b448f8a6110be23dc14c899f127a28e406685f50f210a6642f88f70e660f6c1ee83df1cd239d451c839f109214744028807113e0b3452e8e43115e293c14c84fb13ce4ad438e9441040e130c3398a44915f14249e1485f87b20f6c37587910e1a390c52e8ecf147217d44cf8e75073e0d2ca8d85a108462882424c34b2a5d1e46399821d1d4a39ac1ed83dd07be1e4452792b509f6063c103871d0d7a130c5668a448f231ccc10e8ea51cd60f6c1ef85190d86064c0fd950310fa27443398e9c8dd7030c0608a12895b06bc014801b115e02f4228d3592ac50f2e37583cb0a161cdc111852d10e6203c78988e887970f2c1ec83df08a239f4480445187960f641ef84511cfa2552228c2290dd61cdc1e585270a2e0f641ed83dd07be12b43c88795109221b429684a702923a244a58299256a13ec2818939040e1c744a2944109861144a1a8946895b0f2c1ec83db07be12b4a548ee31cfa08a41ec83df128e055caa5817a895b12b411483d907be129c08f814902f6055449a46eb924e29bc1e583d907be129c08f814912b21bac435879d10be22be1ec83dd0891217e4ac88af0452027442f81c6915f063c0c992b514b1217e04e89590a4e141c7419381256a27bc0c78989072a0712375c73d0452145c1ed83dd07be3bfc52c9381256a13ec4f78503031e081c38e86bd07722904261846708ca292c47f8a6b02ae19cc1668c99134d0f2e1ec83dd0dd60f2c22480b92ac623fc767846714810f2e3758a6f124e18fc4ac88e90e7a08a41ed83df06960f2c34f8e5d0cea24421e5c8ad115e21bc4078eff07964e041c889ee8dd718fc375897b125e39d452a892b07ba0f7c1cf954f0a16217c1a586bd0d8613ec48d4a5587ba0f7c4aa839f0a16217c35e86c309f62952497c6eb12f61cdc31f852707ba0f7c49784fb1d0623a4af692f310da21ac43988a9113e203c76b895514aa0e7c5014ed79dae2404744834b0d3d3b5e1cf952d14060d2c48d492f8a4e24bc95a8e830c7e1af442f8ed712553a261ed83df0ce619d4744492f8e3e1af438e87370a2e0f6c1ee83df031e081c10484c308c63b74285890112aa24bc4a3894504520ef40ab867319313b761ed871d07be081c26186bd0c7e217c47492f3073e21b44808955128e22a41a58e5c92f718fc4bd87370a4e145c1ed83dd07be142c4a5890112aa0a6495a84fb045224e40c7820704121c7435e871f0772118c2618945128e055c3398c99125e39d4ab4834b1e4532662fa8c9892f723a41ee83df045e0e7497992cd10d621cc35e86c3113e203c27d8edd12351bae31f87371c8a1bac2828ee914aa246c11488e9073a55a41a58809100e22a444f869f0e121ba2375c97b0dd64bcc47446eb9c8a1cdc4358873113e203c375822911d23b761ce956914062952375ce4512361b0c76e86ea92f7391439b85610a9e15742ab890712f608a436186e69dd33914282897a9dc70d2c4744edd873a23a242fc85f259a08a44804ed7873e23a2768c5b704f93af623588ed1d670f6c1ee84652bfa285a754c39f12cd28ce2328a3291e311ac4784e6b876e0ef473a899e9c8717ac2f68a13947239a44cf4a0f9e1e55ca505d147233e0a748484a038d861ce437549ffa7d249a24fdc0a31f6d27de106872e824b01142b9947f024927ce18683b290671a0c19d4081833e0e0a02dc08100b500460088833086103a639b80e893b7112c6bb496b85c20cec19c871d12d5275e94a8fb4938b15ac7da89c529c5273e2b794d0932713a4781458b8b16586a488c9d72952292a474c993140624444748a131d7a24f61ed83dd2bf9244673a82d111d2178c50948e993b6282c4e78a03122224f41ec83dd1d9e27dc2338ea911d107e61cb81f893b7273c50189db07b60f742328eb293b711ac47449cf922224f43708e429223) (q (ReplayFast.packedGroup 6 0x7ea481c7392ae63c4c46c45fd849a25b44c387390bfa24444948f13100e227c481895f062218fc48589790aba25a436286e892073c4c40482210e72257c1a1834d06ae0d644b289030d3e260a488c9870bfa25b439c891106860f24404895f069a0d5c1ac89651206260c113869e9223257c12689108bfb25b4126824b0bfa0e7c1c1819f1251251612681cd0dde047ca084941849a09241aa8832905f20bc6bb45fd8bfa25b249ec6712b6924e64f6850513c524d6118897292670934124824b070a0e0c38e9546924302fc124824b05020e5c8bb4785926e028c47241598b4209f205fc0bf02b20b24490878508ce0b2c47c492f869a0ce23c2c785059628ea0acc159017e0b2c52d82c912410c961b38323064a4a12496cdd7271a237a495d6310755249e39c962c9243056405f87851242246e48d88f49243056405f8785123f11ac2348a369237119447749178292078244cccbf1132544a2cbc59714b517f61c9896882b302fc2fe80d32c4e056248ac91512520e444b44915871e0e6c49b49098456134247dc96d14220e5c4ec45fd817e134c3c285fd142a23ac2348a248bfb092412585fd0ea20b1c478c2010a6123a605183a112cd238e10782c691bf23cc2ae88e48f2f0e4cab9478581be181c0ac40bf932a1e1449680bf0f2e24544c884d3133a4b9428383ed1336112421985e3132e11944d04785817e23a446f89a10f2e0b449f8878491bf178c05fc9a511c6266c2ae898f0d8a02fc1d688fb0342264439c891511be48cc403889f101221343cb9343029224244ca83ed11e218fc37448f1894e131c26c84771332505c4d148e3934a23c428288e3133923c64d28991122a23c247dc92d134a02fc1d7855d1336264448a850911e3237c9c648e9a70e267246fc991044e08bc47d89088f2f027405f891513221e5c4d2873911be24b41d782210aba073c4cd48df93221e5c4d287390aa2157c2f38445017e245405c939111be267411595731012201c426889f08ce265c2fd87c508b626541fe899911d20e8c4c78dd70a0a266c9d584db02ae2422474c9a5017e24544c883ad2482157435e899b0a0a4d6a3cbc5e313421e5c48b892c8f2f256c4c885e3134202fc37e86f7088a027448a8027003206bc98280bd101a4c8c3d1899d15f2266c2ae85010756082405887c50f0b11944cb40bf804e00643cb892d017e027405e88e9123623c205fc9910f2e24b4110891512b6247c16888df0c16185c05185e3134a3c4c4068785017d247e3cb892d1242267448f88f111d309342af8921133a247c4d28cf713221e5c47449218aa2157c9bb93590bcd247e48a899127b6201c44f87450f2e24b4126824b0a16071c47486bd07091e5e2a8855f0f2e3a4c3cb9387133a0b3c3cb89a108ca4dfc4cb479785a2178c46f891512b626444d287392c5a20343c2891f1242264446f822b05a2185c30589150f2e02fa490d05301d63fd23cbc8df12b6028416886170c162454124824b053a45dc8d480ef8b0e15b43cb40bf8492414c833909b0b0e15b42d2951f10fe03bc91f80bf04c5247e4ad8991134a1ce446f962d10121e541689391133a185430b8249088a119c4cb87c508b6082410081e3023e265413e818907fa0d0c48484ad1331246e48a89910e72259c4cd855d131e2ee4471850b1339245e05c938711be11ac4ce491592b626441c7839d131e269447b898a92230524187490b8a12280a480c735287523fe1268143062923ee26b899c8abb06ac2ae48f1934a262c3359377133a141c4cd86d1049a0c4438083431316269447b898f11e2264247bc24d04960e9497748f1934a1d2c4ce822f0e8e268c398898b049a0e44b0388090cd61bf418b831102860d34484869f131923b6219932691d3263c49688ed11d22692476c98f125a0e449bb92e5133923a611083910d8a4d6a471c4d31329236e30082c68de308d40f046ef8de21c0c37748d7850217b498e861087bf1ffc43783de915f0bac1c5469f8cea05543ca87ef115205ec3b6869f023e504a456c1990d960dbc15387d10ff921f62b98caa8f530e1c1c185d528111abe35286af0e5d1bae6e78bfb0a12370a360c67f0b3d1afe1c186de8cdf088c110821f15b11576126824b0dba0e2a276c221043e239a0e3c50b0dd900b677e83c68053089caf98f04804715bc1f5401b838e135400d8023038d006e00d81c709b23af2011c4d91441006e2ae81c7005200b4011801b12e219bc47484d509da2882337c55d1452178c51845618e8e2e222aec4d9038d155e1db81932761153e341833e87bf1cdc29643dd81821ea40e543db8d821afc43b43d98cea0d1c34f43cb8e3a1c020f5c1eb24690b362fa887c8533355473841c7838e0a641668a6085330a640e383cb147a23ec2358ecf14d10f2e0e3829911f60f2c2338a608797071c166c4d314590a660e38299059a298214cd37705310b360e3829907b60f74afe8a3d08ca178c53441c78532178c1ed83df038e0f6416683dd0a9e14341e5943c8a9f131c0e3c1c70a9e29241ec82cd14660f6c1ee95fd11e1153e2f182988a3b16e421143d9838e13142698a18859b071c52284c71441071e0e383d909ae0b321ecc3d9038e136c476846708d6285c7678a2887b30a640e384d709b6178c51083cb9d6628a20e3c2990cde1bac485851d123e) (ReplayFast.packedGroup 6 0x38c28b824d049600449778969017e0ef415782ad04ba259412d896d0e8a4f6c192880d03f6055419091c104f6404c8e2856d00dd097605f82ad049a092461889770a2e02fc1de85630aa2157c2ac896d27b620340fd814f02ae0ce41a98906818b029412e80c481930c943a2896c814b027c126824b00224bbc05f828113ca0324052829d0506239412e846b13d10a0e167824d049600449778937049a092c00892ef13d227649ed880d08ca1e8c4ef8af913c61b4424e40a581920934125801125de02fc1408283014a027499793db13b10296126912904924434125801125de24dc466823f20a61e1405180a50bc627a44ec93db101a11943d189df269a3fd49a280552992278c3b595ef13d50326126824b00224bbc05f8281126e0e6c4ec40c591ba25f42358980813f027c4be80c5013e0934125801125de02fc16a80e3059e25b44948981122a17b45d8911b100a1f5c15980c92bea402216ac24d0496004497780bf12da24a446e8915032203049ed933510090a1605f82ab05a1031604f824d049600449778968813f0934125801125de02fc11f809f119a27944ec891503964f6c8c8911b01c620143eb82cf13d217b415980c9018a402401b80710ed61dd43aa881d01fa0424a2b90d1234a126c8d0409f87ba0e5412681cb002202fc167809f1402234c52d93050bda07b440286c90d8e1f5c15980c9018a0a1416a89ba813f0e5416780bf013e027494384a514a21f2c4fe44a5894a4f6c5ea8806894b00443688a0708ca27d424ec43326c613ec24a8700813f092c1ca82cf0022027c50384a513fa1b4424e846513e912961258507234d027e125839520e6027c16782230322004405f824927b64fb440287d70fee0dbc35e870b0d921b1c15980c90bfa127452888d109491276839849d234e06fc86845fd817e4f6c40287d7056603249d082cf049228ec46784a598b60a140ac449da6c610cc38084a508910f760e5894d07ba0e3c49d43dd87ba092c05f82cf12a209248bb85ed119624ec80493db03da015440286c90d8e0a143eb80c505650f76126801112620b563358310850b092c88d824d232209248bb823f04f646a480485870ada00dc3d788770ec61f0416a93ce84bb178c00841cb8022065e05f82ab020b178c1684011817e0934013823f049600642fe825d093a0f740e5828511f602f44a386ed118224cc273873912060a0449086c5100a201c8c8911b20e61f5c3fb889f007a4e84a0d836f0dd2232c4a181f3020a065ca3584330566096c8d185f10021251e2fe88fb0032009c14280bd093a097405f824b128e0a0483989491276028c4734949817e0a0448188050fae1fdc9d093a92836252477c8942928f0f744a2c4d313b924ce49b850b13c9230649d850b140113d62a8855f0bcd0a162a8855f0bce0b3c2a8855f0bce4e440e5825d12660a14500850509ea27f2142c9330496127405f85fd050a0a0488d855f148646a42b685510bce4e44126919104ba1b14490823f0e72230440288070fee1f3444f93a906de0a9c3748105032e027401e946b2452095412d93130f6623443aa49338bfa02fc1428281093a15442af85e72722097448087391182201440387d70f9a4e84153809d03ce05244d849019402239c23389f489eb0684989843304024e9a142c5fd07ba276412e81cb0aa2157c2f3939113ca0f3449c880903422134a1988e503d648a4989846713bd07ae1268249088a119c27e850113be120c38e871f2626116c4f0820f27560d040ad89ca839702fc2fe893305060a141ee81eb039612742a8855f229e0a742f390992722111c22280b913ca47e490188e508ce06ca0f5c49d0bfa02fc1258281234d072e1ee849d04ba17f405f81cb127624dc14086c50e72375c0f5935a839713d41ee849d04ba17f405f894513b20a040c8941b0ffe1ff43fb87a30fba22d40e5890111ce281c9948946928b17f405f825d1e26201440387f7283624cc44f880d0f46127412e83dd0bfa453c14e8945135124ce24e824b234d13d62fe825d093a0f7449980bf1276252449b86c305024ea40cc81ed0ffe1ff43fb895110061f7440284f52742240c2128c45128524ce1ee849d04ba17f405f893313fa278c39c8281272524ce1ee849d04ba17f405f86c3032624cc4ec828128361ffc3fe87f70f46200c3ee88b5039613d448088e7084a281c6228947a74227d2499c49d04ba08849c649118a124e32376c9470a1624421eec8fb07ba097439c824d04960e0c0fe83850e261af40cf855d093a240c403889f0dda14c44998947929214144a649338dda071c488c50914990f76126824b0706063c0cf89330aba127412e85fd017e0ef40138249003227f44e6893b0a32142447d88e7017a13b405183dd20ce0c8c83f48fb8aa2157c749449d84ba17f4126824b073a0e8447d8081127509762fe824d0496284412e838f073627b4040895684bb284412e8343138e0d341ab835913aa249453682270e7e581c34f880884bb271c12680bf0bfa24441408285062219941268311061e27b424e893313aa284405f823f049229b41a384a5238244e48c091dd23ae09742b98ee6922328441268249049645dc8c89197063a27544a092ed14da0d2c492490b8d7a1b0c36295ba91834f6cab988f4864f20143eb880d077a030411588c1064e)))) (q (q (ReplayFast.packedGroup 6 0xef4126824904960da48b987ff03f60554190892506ae463a050c0a1050a238447380a50bf61b8400881eb013a0c9c1e688f30aba10cc2a883ae879b00441c6938f11e90c9e4738739014a00441c693911df2236448188f3100e1b0c28492c283d7239c05281eb11ea4e4477c88d91d5223ca0f5c8dd11ce00441c680bf0e6e0f3411788070f9a227c153892d0502141446f40a18dc20294008828511aa0c9c05083af0aba1bb2050c011014215741d187c0814307ac469897d140202844f241eb8bf60f7c37087370a0a07ac4fe89791272234405041eb8bf600441c680bf049a0924989843303424e0c27e820f08b64adc38e847707ee13641a083ed089202740f5896d13b227e45068281109612aa0f5c09d045a02fc0608011071a48cc404884d03d61c144b2936912ed0f7e010855907be11422a8c7c50412080448b44ed8906105a1efc433034213f4241841708b50c9e14288d5014a0c9c1ef855d27061af42a884ed12d91546008838d04564d6a276c0bf049627644f8828122424ebc1f691b087bf02fc008838d0aa225b427689ab121628044fe83a313b206641ef938a8aa300441c6855125ca29322a8c22b00220e349c6445180560084013801912e21e5c4ee432791aa00441c6832712764b944a6432780221b841d7855d071a093412583270e061af448586c3071625e40c789fa864f004437083af0aba0e342a880a3064e280422889fc864f0c9c008838d26b51546008838d0ac615442af855912da4b944bf48d5814a00842ac964109a64c6a467c6c5032234522f9c24d04920d4c97645f18e6e141496d44ed845a089450084d7121d0c9e116821f129908fe2848998814b13b44758011049a092c05289bf1362119c4dd939107660eac9da81fd2c61029614280bf09da0304008823f11ee0ea4193894313ea277c4ba821f01490c9e27684670be217cc47484ed08ce08ac19345f3928a27922f8c02b0042009c00c897d09a625c2193c011071a02fc48d82810e061cfc9d087d90ff24e2c0c8894d09aa254a11fc4ed00220c9c1d1823f147e28444f6898708ce08ac48d8a630e624c8211fc8d513be13b44ba89f5119e028605f828101821d8c40287d7056617c42f98011071a1fdc1b58807113e1f343628739045608fc38282a30dd202842b8939b291923569c884ed08ce24044be89e504561ce448d432789da0c9c4a18467129a134c49f432789da0c9c51f846714c6134c517432789da23542338011071a23942ae8327101a240c474c90109a627c2193c21f00220e343d1832712da27f4051850926550c9e19380a31d52286c2698a4c91cb0ebc00848d589da00441d7855d12ea250c51f89f511d228d2276c4ed11ce23e447e88ef11ca08bc11388f509ae2352472c8dd11ce1ce4008891b11ca0e8c47044ed91ce23e447e8011071a236427683af0aba244447948f991d6178c47c491b80220e3405f828127ba48ca475c91b134e134c47549a788d2134c50a491f85022d3ca0d432780220ebc2ae80bf01820ef42a8855f12f224a44c3897512da14643618193043e3c4c2fa87390aae20140a788790ce20c9c4ad89649237247c48d49a58aea179a4d1c0b5087611224d0c0671e51267e28494fa933b26240f0499b81ba00ba4ccc19325ce2154a97448181fe12024cbc34d06a64a424cac7250e2e1aea2d5c0b301e916a62d585330b5126462ca95c0931f09e4163498d83424aa421980bb0891006e00d8cb8878b006c1e2465180361942383c01b0e0d10f600d843c8db3006c36c446d803611b2416c01b1059262e00d948e9313006c9d64983803658924c0c01b263d25ee00d936c92e7006cb2245ad803616b24b4c01b1a51259e00d8adc92c7006cb1d495b80362e5a4acc01b170d255600d95e092a3006caf5494f8036568a4a5c01b1df5252600d8f36928f006ca1b493d8036508a49bc01b281924ce00d93d29243006c9e3491580362d2a0aec01b02b9241e00d935c8bef006c2fb48fb8036491a466c01b255d232e00d92989183006c91d48bd803648e20b2c01b02c900be00d802e8acb006c2b248af886601ba43bc24d04920d444194857942a3fbc50f47f38a0e3b7a0bec22702f91f2627f82868f8326ec28289b68f5f00fc1f24797817e27c450f93ed14351e1610589f6855b088c15640e9844603a23b1c7390f2d1b1e0348c288bfb15dca5642838ac60a0a28bc1a3115d13061a88e2e894b1664260449d81ba2e6a24dc117164507d62b981f487bb08bc45e410182c604021b3c74529250c961d28dfc85df043c62042d580360aac05f92f4855f146442b400f8076003a156c73719e10546123815085071a1c177425d869654a2122c2450f91096e1dd87f283970374b074105868a53da064c19927a900460e580110172072c5028010818b0b3c4c0406f81aa1f12008c011017e0aac082806f26ee0042052c0a30e09027e9ed929f056901be052806f049a092c00892ef122a25b2037c0a512fa24a4111824d0496004497789690322027c037824d04960044977896922520d9c05f8249221a0ab415780c512ca25b428b80bf077a0934124874527b6203440281fb127a21e2062c0bf055a0abc28b83bd019101be052897d1252088c126824b00224bbc4b48191013e031403785630aa2157c12485592b4a3b1c1f6918480df) (ReplayFast.packedGroup 6 0x125c390856f1dca0214710805700720f9ca6892831026207440c87e30eea222ca5b82af198605bc32286e51d863b34180831f01d639521f2c00f275e3b22094c53f0426003c1f284a716b61c8429182050a42063438581291d323ad470e8e970ade187c1f592831026207440c87e30eea222c32586e1055e392c07b84910ab6290a157c349296d04a65ad8477001e147c29085250252383c7ae8f390ade49cc30f88b701fa145497f8813103a206473287e31116111432582af1ea211342dfc50b1bb904a65ad851f0a46148409480f701fa12447138f490c3605dc2b79273186620640d7888b29022c5a094c7810b7e1e1c409812924e605dc72747819c4e3d240bb8b128b7f1f8c2df861f0f024f2a2dfce4f02ee16fa3c0c56f24e62c4c40c8349289114fe00783e5094e2d6c39083d30a4214947a68ea11f223cf412380fd0a7e38cc02b8177256204a41af87870eaa01e421f8f7900fa021c736960d1e410f961f2870b8a7e010c01c8e1c8a7f3a8401a8e3287cb0f9476983e51d4212547bf80ff001e3d343908e3302ee14fa1f2d3af07c9109e21380f71c160c0c17a43e5892a3b9474780ff001e3b241f28e21103a05dca5d4127884e049c07f870a8e43040c76c8103275e3dca29fc4270a7e0a922dfcb0b10210d8e0df8c4a801f09dc2df8e211d720d8c007851f0a46127c35a84e51da605bca1545bf8b7e09ec04145bf801e127c9d7851f06c6148c00786b509ca05bc24a85bf0ada1e647bf45bf8b42496c0074363801e1ad413d87ff1f7a1c84041878107da16fc5ad83628f0309ec39087810ffe081410681e31f7a020c1f6851f0a4215b49d78f61104a07042f195e6904b0fb42928f6103822f045e48ded08d2002c6528e328fff128c007478184f6020c007830b05fe3ef424a878086c73b4c76183630ad60f8c02192c08f030fb42df8e0b0ada4dd46f681c11ec11c86007830904261c9c962863106821c1626d835c8b7f0fb47478ed31dca0d8c07f8515808604ac95f83e486c316c42b24245848a30ea12dc5cb1485091661e85051885040e2918525083e210a07cc5711a3102ae01b8d22810b187430f88251dc9003e13d80f90206010408f8083010a003c376847f088e11142538b5b26ea09547c88f791e7a1ecc3dc824501fa187c3f1888b1ec237b416f864b035e02aa081c0830dda021400780f902063ef422393751ec207740c485148207020c23f8447088a04449ba8f79020609161c68721041a3cf41c3861f2c1a3c8414d8361048904469ba8f9081f3021400780830dda3bd42238ed301f23ef412d81dd1d9a1b947de81110b03543c1f1425b81060214007844701f23ef412186ed08fe0d0c12d8ecd0f02145618383ab008e1c84106945d1e660e2c16493e684b73bd412d87210e320e3438085148223186c30e81111dc914560238ed307a23bd428a8ee50312160476182fd1e65160630e8ecd0e42147c106852105a60e1c6618d6f11360d8443a8ebf0b7e3a6a28acecd0e42147c106852116b6044476183870ab635bc74d83611d7d096e37086e51d2a3b3207cced31dea1bb408f84a70ffe2d6c409881d10323b0c3f1878f111603f430f889505be192c0d7836301570d7ca3b400f81061bb4102820d0e0a003c72a80ab037e047c0f083ed042e147c10285210a4a2fe45fd85051802178c07a943c801f003c74580ab037e124cab28fb8801f0d0c007858107da0104730825528be1ee40b7888b0926147c29194d51cf5003e041847f0a3e148c102820d0a2a02ac0df803d023e07846f68255001603f407d87b30f761ee491f878d0efa222c7848265024e003c1de80c1044a096c07c8c0f181a1932382c0830dda212c4638e6d015606fc08f84a71bda2d6c38248c79096020c376937490973bd47698e550156047c45b84a7104b2d6c761455d8aba30023ffc56b26151f7e7138fb51e791f0604189d702591e5e6458e8e813f03342fa809e8f07111c25347818f023a3a083c055020d1e060c48ec88e1707047b3470581fa3cf2381c1971a1d1bb62b4856d1de9198e5ad8f3c85330a648bb9067053a44322aed60317c9071e39a83a1038d15460d092a907ea2632228c61910490f7e2ed85e10ac90f3629080b10e8e1b4439783698bba17944c143278cc6194c2b2432387da373a190c0d901ba24ca18fc10f19390a1617c82f50606541a0f5c2f905ea0beca834197978e142468240a58bda316a050c0a50142065c47e40a5814202940f589c713560a143a185e3137d0a164af8011071a09341259573101a20143d187f7050a24c41d580a30aba58c44db81fd15f24ed44dd428592be02fc00883a713524ea49c289b683d7065c05081eb045628420f5c0a1017e0aac00881eb13da15741d182d114ae255c0c989870146146450880bf018200441c683bd050a231c18f880d0f4607ec0e28af902e2298c26b8924863f00441c682492ae60f1c39f83431da229b2142ca5712ae261c0518a1100220e343c087830f3a202c57c957314c61cfc26a8a6c83d702844c380a503d606440cc895714ae0a1450880bf018217ec382809d086615420f5c0bf050203041908003017e0ef4126824903f6053c0f5892f13a907ae124824b03d6055418f8323124a0d5c8ba4321817e0a04008838d0fbe1ffc159870b271507ae008838d017e)) (q (ReplayFast.packedGroup 6 0x36041a38d3091f31734aae48f7807a539247ac61d288d23ce6bd84691b0502b601d94f1015923be37682f491d72b3c6ac84671ab923a656184671a55239eb0e8ad286472bb46dc846706451e1e36c8500815703fc0df803b01561e1c09548e5a4ae238699d950c91bf41448a181bf216d237621d84fc91b333bc673846519d922c6285850517f1211e0d381a3005d1fae49e80f489e708049b844738782058410c436d8bda11ca0e4cfc507090546097813f05a9048e075902a82430d3c56040598d96088c800886910a622c41ea819309e621ac3ce87f710da1fbc1dc873d15f207241b7836d29ea01f4091812102a2514c59f884700b21fac195864491ab120ca1248d385aa0b1a468c2b9184d01960328061043123362328a7c8b0700e42c148c7807606fc93748958ad248f2443c37d04312216a0f81630921220644a92bf0045212e0a38f3e909317ec3e292552ad5210e04a8218906f0d344a847ff843226243ff482b82e20712003c0071341209600389969023001c4c84451800e1142357c0070d5d1ffe00392908fbf001c68f47c1800e35a21dac00707691ede003925c8317001c0c547b1800e1eda3ccc00716a91e5e00388368f17001cb1a4789800e56e23c0c0072b9518de00386368ee3001cb19472f800e573a393c00724451c86003963c8e33001c78b470b800e3db2376c0072745198e00392508b7f001c9fb453f800e4ff2292c00725b1148e00388cc8a43001c932451f800e4a2a085c007021513ae003921e88ff001c3974219800e086223cc0070c6e516a213c6ff13e50f9692a8b00863f001c12486f30df2177496c8564854b15a44408648836300d40758d3281f703ec0d8812a842f17341498213984e4cea102c53b085904b61a584ea825311e433b84ae814f06f415080a6824f00dc9cf41118ade4bfa083c037281e4a8c042c0371d21020e0128296801f004c9b24007800e041c2518107010a020c37684a1092e003c0888ed31dca3bd430e882a8223003c08384970942021404186ed08fe4dd47c88f7f0d3a1874088400f820e128404280830dda003c76493751e9904462d3808501061bb444388851036222c1f18e731f21041e083816f025a04a45ad80850e4e003c38c86bb024e020c18a86ed13861a7477a8493022106ee66e8cdf0a0a3392096c49f024e02140838fbd02ee38cc09380850106041c7de81770ad64dd47104127810a020c00781271e9a15ac9ba8ec8824f041c0b78085001e1c6428f85230e4e0812083c085020e496c007872704260214083812d04b20cfc04181bb0ada1884a2f87bb01ee1e346848e0b024e18c42134107810a020c0dd856d020e085c08f9267094e4dd43314217810a3ef404280830376085c0838727001e1c6435d856d0a3e14849ba8f910d3a270c0a18149163a2e2c2838b90842f041c0428083037615b40078f4d1eba0114aa1881d0f7a5232106c301063d041e1f680850e4e003c38c86bb020e020c7158e4f0d3a270c10b814325bd08161f6849f2a5506ee7108107840a0fb40838ed3007206ea083c085040a0fb40838fbd006e06ec1068055285e3e6a106c789025a015ca178f908377021404181bb08fe1f047da8c2d2856207434e83e4837708141f680850106003c0dd4205810a041c7de8083001e128410281bb9e9a3ed401c942b103a0a940dd4205810a041c7de851f040a148c27281430942128c10643e5968a0a963ba94b6841b021404189c30d3a3e444148ef4840b021400787190e4e128c35d4107810a003c38c8727023e0834102810707ca125435d4107823e08341028b5b010a020c00783ed020e3d3479c856b25fd041e1f6811f041a08145ad8035010a020c08387710eea1e2c40e94b90fbd041e01a8073054a041a1f2c11f07c908161028213001e063404281291eaa1f0424f8f7e841b047c1028213001e063423b820d02510f961028213001e063410bc51f0a461392106c00f010a04b412c827c8253021400787190a3e148c39386bb020750742724085801e085c109851f040a08342908525010a0fb4250818d088e078407a812902061c2c58b82af8bc650f2081c129041a02142508205088e0784220853f020638dc71d85bf1c3104a610680850942081422381e1088214fc0818ea31d4e04a415783e48e17083404284a1040a111c0f084410a7e040c00781771e9e3d4473285bf837e301229fc0850942124c755800f1eaa38f40bb82050426063410b820d088e078473d80f5037e03ac53843e5841a02142508205088e07843cb8c04855f021422084470942127c08182af1d463ad47288ea70ae21134274807d1986493c21542af841a02142508205088e0784220849f02060abc0df8e571f3a30147d642af9d1639dc30e85711092388a094c0850942040c28f85210a4a3a8c2208ea709d211342df8c048157207c41e87b0810b04a425180851f22125c7bf861d001e3d3428f85211c660abc1f281491da600dc2b880ab04aa1b8437287b9162e3d8444583010c923cf41a4858887cb0214719812909463e4424b8f7f07ca02ac76943e58e42021471980570252128c7c8851f0a421b940cb8f6103ba3b4c7368571089d0abe0428e330252128c7c884971efe147c290813d02863b4c01b8d23032f065c2858505178902169d7812909463bd49d783e50252) (q (ReplayFast.packedGroup 6 0x390e7218c3c9caf395c6344e6989ca125ca544a9f953e2c9a3c2c1a10f093996ad683ce9cc30b8467b4c97975a0e7c64b4c9f8722327a5ccc39f173139769ff817a9933064464c4e57aac23242642cba5073e321272ac133028a00ba728c73f0e72325a54fcb33073e2c223c2c20b0f0a067c54f4e4f846602e407a4e4b98f60e7c5d04e459fea3b1c811413f8e7e0f22097c13f025e00ba196c4a1093e0cb2721cc351886553c5cc447388e6542c976492b92560eca71ec719076533164c48cc48a4b14d42924e3b97523aa46434e3798f631845d08ea918e522c62b489748dd71bac4588c010a0e3722719c23b01e920b641684fc9217082c4854e2f853a4022715d05b053e4482713c2a1053641e2710d09322920a748d042e3807e0b8c3d74bcd977a0e745e64d8fa8de363a70ec39517791ea617087a89c330b841c143818702045c17c4e0fa3b2406c89c8bd323c12eee1c7839b1775382e8429139053a465a6ffd1a721320a748a74dfd894639ba0d3c1a9034e1b7a6ebc3c1118200bc10c81170681363e7658e67053a3c623f0c0cd0fc135a6b1c92f092431cdc96d4719817208cc94e9639269a03d438c89209aaf02e4531d34d00e927569a6929d254e298a24dc49b13a90d3e170834e97731cfc5dc4d5592c658e267accf527be007420c4d5392f225dc02290509a73010c8214d35a6461392344c6890b3d34ce8cc9087053a44ea694c3bf0431347e8fd920b238a50648794d19a056408c7ef9419202529760ee8a5d07651efe2c387bf298134561d783b305c20e2a66ec56d19b934264be819f185934160ea8373075d33c624f842299bb00dcaa04a5d86022972662c847075d32fea148070997345345f9914a993b05944608c3a97e717145f94c3387660ebc17d8aaa97e7021c22692491d5d2f8e035882c97af30cc5f18bd7072e2fca645c05700aa461a622cced25ca336a620d0a722d20a748de4c3b8b1e1a3a5f1c38f073a2f8a619c39b07420e546ab4c2d985a361c1cb8d4c985b0e741c78d62981b30345bd8b51068e2d82614c7710dda0c5a60bc6390621303e2ec85df11962922606d4dd068a0d2c69a4c0596d23694a1a8d9297d72df45b08b111d522dd25eac42108911a663c08698978b172c3e24bb1940e0cf25cdca0726cd2b0e5698aeb020a2b0a5cbc5c90dbd2e4604a94a297130c1ca2e4b87940e0d0250cc77114312c2e1d98b0b075d2d9e2ba8adc96bb1cf43998e0492d302dc059896896b728d41c54b558aea58a4a9886fd0dee1e225a7c2e1075d24860678920969737fc2858505182d2d163468836967f1b5c36d83c494670efc23f851f8a3e28ca591c137005d2c76183835c9627588c08e49e793ce1ec2585c2fb07152c062858bea95f32d742244add8f82179a530c5d514c12b36a3c84a695571b74a914a9f8f821b7a25ac4b509c929be34e912494db0ddc2e6956b04311c86522872094d715ec66285e694d317942ee8a0694cb1dc49e849f1803a27c2531c007083129861bc829294bb0e2c1d74a59886e1f1252bc3ed08452956003841694a3124423c802501c1293e2928726949b291428b470589b21c12525ceb7040255ac2a987269493281c23f4a458e3a0dd419e4a41875e02c41d54a3f8d060d442b04a3d8e8e1c8251dd5251b510d3e1a79366947304740174a3786ae054251ac5c914671b5c2b24a3196ce1a242b24a2f968e0d246654a2d8a0a5442514c733133d12d625a84a68a8b151403949d19a4a27446d24a218776030c4ae4a1d845229da50cc637094d285e00d8994942b0f0c40892a094274f8c97d4a118d3a483a503c68b0d0e1592501c6d9105a14024fcc4b925ed27de263868e93eb0a5c2ad82f88d6308049df45d38ba611fa193c32706291a9e35386b108fd27ce2e6856493e300940b649ef89a61d4a4f6c47f07161bb434749eb855602fc1e1829702ca279a4f4c6ed24610dde1bb809515e1279e1bb821893cb0aac05f83c30dfa17742f286370ac9278e37b86fd08fd27860c5835d13bf1aac35c847e93b318e436f49d5923608624e8c34916d127361d08b6e82a3080410781510319272e058958e93931f042f380b11359271e95984e493832fbc1ca8d52937f1a748fe49bd846a26ee6f084e49373588c83a49b793061aea4dac0a317c926ce0c0818704311d8634e85690ec10a4604687a9052126c604580bc92cb259484d49afa91247624d6c9850bcd26ae12c85350dda0cdc3e085649353096429a821911821c9a4d3c4c926a12686104820103c5266638e87130d7525f64cc897d17c926661ce839b1801264601c80551321265e5fe839b1b0517f638f85fd0e01264603894d10ed614cca41498d847a08624c3c58512f126164c1852292ff1be43b8497d8742361a4bcc56b280d25de2b594ff26a925d602a858729c125b6ad0894892cb1a7484e495f994e2ce41a58cb292af149413a4953a0ba1a7482f4951821e00ba4a6c0f301e208624a2c209041e04724a1d29b0852377a49ccac315d60d1c569493195422a7c1a38aaa9207240c551492f803e1242496c0b10a45249636c84fa91c32384a3c40af80761e343be80ae9237044c0b64917a8e2554c4c249119b1e0d1469c490f8a9e0cfc2c785bc9207240c638490b8e461402481c46718e924068f981bf211518862b8862091fb) (ReplayFast.packedGroup 6 0x2acc2358cec9f434a841634f858a4a1822765ce451d963e148869151120a45227cfd341005d029e03d80e3014d3e760758e1e9f37232c3804f9791820d027becf7d1bc53e4638996149f1f07d42b8856d24213e365768dd308d236e2765cec71efa3b2a7c4d1531d8e47f2267c4df099d3e160759052824b48148e291fb024a45427c1d5ad286939e673c8d869f03453c76391f89e8b49c47a24f7f834213f27bec0eb21253dee58d88ee9ef3079c9638b42812f046404b4f7783ea4d52413d5a11851162e413858a9eeb432c86990f917e643da748c317094e3a4473d4f73952e2a542348c069ee31c74392872914612ae655c82f49edf4f8c9a88efa9d0720442b246dba29e42e40df90528bab1b6c74140838baa0dfc041879891fb23f46e64f6d803a2bc272bcbfb08ce2fd256fd2e512422b7a5f6cbed1cad3da65e8834717fd3d9e814900318a6408a5f6cf671b4e0e845f64f67873a0e6c60f4ccb9386337c1a38cca8123001c10c8091005d13ce503935e86430c842794f65917a4b5a421c0911085332666489c282a305441634f61a8fa0012664ccc9068e336a4f3d56b13cd3d7e05d80b5117906060c08b1f8f0233e24e6c9cd163e2c3a4e6c39b13993d761b983389eab105c7aa8a549eaf12e477b4f55803a06b2267c4cf0825392e4be8e4a9ea7185c13e49b5936a2b4a7a8c7c51d9e037420b483f8e7220fa5c2cc2708912a0e5418b849e9f36e457684671b9d3d362338d908dcf1cdc3734b1f873a2c7a790c37f1e413d2eabb8b289e9343c40bb90269e872ea4542846717453d060b48f40982f305c7954b3199b6575c4e14b2b965a2cc4584854316553d0606e961097c7081c1048be29e7f57746c04c5f95d60d2c53c4b0d961a2f3c587834917e1239e4738d809237317ca6848879236221a79ec9c319be0d2c5a34f3b826a0744003802e9e73125c24a831903d129f610f8a7c94e308b41118a709bf314246fc4f37807201147f94f33a27a44648858bf3227d3cc689c93af23ad3cb632a86670ac93cae18894bd06313ca6034897a9e47475c76391389e43175436f4f1f81a638ca77fc5b31dfd3c7658d82f49e3317ec1678fab19f10a3e14782c69e2f11fc38586089e2b181c71880df2af9285697b8a1511b53c4638585649e1f281c19f4effa56610447a08599067d229ea6b88a70f853bee30380df058d3bde23f88110d1d3bd6503833a9de715dc35186ad0cbe2b72776c209058d3ba6828864d853e4462323c3f1016e013229bc64d0a6e191a773c735133d2c8e0a58b229dcb03c42754ee3857a5712770c4351dbf252c0374edd8a122bf276cc2cf15653b5e08b83889da72c6c17b4ed191ca309ca834ecf9296116a54ccc1d153211ac610433386662632766c4f908913b0e9f182869d3b156c74e40ad837e02b2702d20f1d8e45b26f1cec3229108fe5fd8dc3047e373a6bac1bf015d32e688d8cb9221931fe7028b68960f35d463f846b15192bd65838af5160611a46f14af588ca11ac57a4ecba75e3b0a764c32f06e6086247dcb1b11f53b0e8d08be121253afe37c86f314913af639981ce9d730ffc21a85649d13119c6314e0594ee119c5b14de7a4aa4bda5c0c8cd08d62e026b9c1db03aa0862583cb071c0a119c6f34b1b82263a224e0cb1b138235ca2fcc3df0bf2167a694c6d30e152aee2bd87c10de6179a55cc117022634a417945d38e8e1aea2e7c5cf0ba52ad64a5850e8f4f2aec3d38ab508ca2ae2328c651132929fe29189e3002129ee1d0839b19c9196e32d8522919b29fc4668a7a9d6f0f0434187c09d5b011475649b78e8e26da725ce4b18c13ad63a3870094930f045244eb386fa536c17c4b4f86322d3c18a4d39807e34e2756c03d00824122755d33b075d3a9e38f80b116153a96392871f0c7a252a751c48912493a86a028bfa9d3f0e7c6a645618ac254c274ec54d0bcd359623584691ac9306e32c8c099062112254bcc09152e119c60d4e99929611823c7c78f24dd13de27b844897771cfc5dd4e97940e25ea749c0b113c53a0e17083849697149c5a54e39806e095218fc5e5063d2eee1a5936e80b70f4c02d451984421462525cbbb2b3d0b0e1618a4a93970b3c4e5496d8c2625b2440c043110103ee01d80fa87b31cfc1ec42858c620a124c7c607131d16ae06785aa92b31a344ac4e138dae3a0a5aec73b16b935e6111927691bb18c470941a983522372090c16102410f7e50783de870318e41c044a580ce1292507c2cf0141149612c85248aaf087c507447d807211f228cc5190aad27ee1cd89fa992f088c6bc4c85874a38e24aec3bb12b924deac4893698db325c6364c65990a3192748d5072a19364e8ab910f22aa2fcc88e4c999b4e36943998c989aa30cf4ac488c097632ec4124833899332c645b48d93195236946a88d8b17da369c3398157077a32624bdd58912f53a3eaeb8cda9d1737545be834b1b0d291e8a193af23d1274652389d09d13045c10c4e8385d20e1266bc74d0d750e1e318838699331b1464c48b98e72335c45c4e7fa896130a73dcacd062d39e61c88d629a5b19cc6964e77977e336c1cf8cf29ceb0594259806a9ce3559c4e14e6d8506159202cc50700b128c6518847e9733310c5cc8c349cd7110c2534b27964e2cb2156c39905592cce0e78c86964f2c9c599954f1611)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f4a0e814b026e032c67c8b1f1f2a06a40b6834d19f202244d892e30196027411e831104be2c7c1da82e1066a4644ac28af5114e2c1c69090ca937f5614ac748a7952e3dcc23588a692a743740e181c12089229e54b8a911ee5221e5e9902689f3296420c409987da11242e58197110e0d34263864d047a028413d827705a2295c15583c309f2125c0a5813705fa02644698efb0e3e56141c28af5160e229a27cc3ed1cf6507469d8e911f660134a5784f925fa198a453c8a71efa408a443c3ed032e11242e58319026e052c24b864d0142026416882d5110e09e44d29585058d221e4df88871e62291c8d181c314de254c54c49bf8622099c1708b051df656145798af5160e3cc44df8f231a921a747c449538542254a53acd3f1fe9254e4a98ee91e612436a6b80371219221e4e88a7508d6245a326c197098e56dc22283ed0292115618c834d1785065e269819683cb26240f242bb85a23e84211419787da1154878898b19f2125c0cb85e50bba028415d835d0c9a0b445788f87284a37e48ae82868c9b0aec1ae90f108aa262c67c8497032e56141688f87160a3bec1049261050d0aee878823d08aa262c67c84c7092e065c1e595850bca1774050864d28de2bc49ef86d3284a3b0c15d863d0aca09ac13e42bba46a003c15d88868c9b262c67c82d123d2477459d864ca3bb50b41078b04a1e343c422291dca1e3028422a90f1092e051c09a8f5aa1e3028422a81972452561426382d1058e09a41358279244610348784f5b81321122381c26711a5065e22a8703131633e438181969c87390c8fb8bcc9c0309dc77d82d0931700547ad48c186ba23044c582188e07115470080b50e060d740eb83c103a2011c050920ea47b06740f2523b9dc611fa911c147026a00ba381c45524461c0c91cc3e92b211c0e911819788921e9c5e491e90866065c83983a1157d065e3818fb1032d48d6133827ca4471154700804703a2111405a81d71d3a02842638135005e48d49118d5b0aea266c3d35235a8de173403289a504f9488e460826d1e4e0ce438e953a9c03115422485cb134a02840a381350f4e1034b0b802e8133333c04c8c27284a10fc017840127c5335666a850b0a0e380290fc5cb1349483e46082191daf262c168445587da1152179c2f51dae0bca689c5cd25f92afe6898abf08d6343a8f4cc3f153a11ac61e445588aa47a43d352038bba33da8f4c35d05a24954222941d078202840f3804d047a1e9c06f860722d247a28fbca7b1c8547768ee82d0a1bb43748ef81bf210911561688455088a477222ad41d0786131c050844903ce01342e5823d08aa15d42d8841f04f2290c2b293e32b0a122424692fb11a51156211827d25ee1004229845523d314fc52c51dda4aa1e9a8e2c27b084544e692a82d09ab72b446f3827c94df2ea45d5846b150919368d18f31054219324dfc953275e356c4df91fa92a7254c537829f2272454a537ca6f2245229e9d78ff5221a229c8a851bd8b9a33dc9a351a5869a4692626c08308fd2cb6596869f1899469e3a58700a1e3108c87882d094e308a453851a584fa387613382d09497292c6688e1d1869468e84393af20a10b16162956aa323234c1684e279c4e37fa8c7c26725652fce8c1919923ce2fcc8f2518784f2551244ac69d112945ce8a38ec723d93dc638a8f70a2d309b40b381caa2bb281c2b2894b0b6209bc1ff859ea2af08b4ab651398d3a4542892ca35071143e6503895aa1ef09bc13e4ad18846512c13e42f196360bc2546d61f151a2b441c88a9aa12f4094075909691e3116c22e871711e143c695092f7058d432e8ff9203234e2fcc8c450a187fe180c22d507f87820cc43e041238246427283cc7c508ba180c20b4fa39f4633ba4cdc99b20eb252c3e24f8f951e2ff42348bf4918b19cc0ab88c5096107d67c781f522be15a48ae5073a3f24ebc8a7502b86620dd423f501393361182801c3bf05e12966017899b14b12b5656a8ada8d831b0453f4bcf979e4da45f44ec3883e3b0a5f1cbe309fd3fbe26293969f8b25546eb4f3b83ae3cea0cbc197157d157651a855d05da0e2a56acad515b11e2637986f90f1137e650382ed2a8e4b4a6a3cd4726d237c26b3c46b08ce359a5e4cbc7151211ac5e44cd59bf2381a5e1ce7b267634ea156cd0319aa33fc1568bc29f8340b47638ffe956f270ca1a8ab692bb03044ae4ac3958629e27dfcefd2c0d3ef617e88409bcf379c21148858aaa54344424fbb8072010c7ec4fb98b9a092c2ce944b146a29227c3c2670e093a7e6698cdb07222efa73cccf319b633b4aa78bbe8abb081c1b983408733157473c8e9f06be0e642ae4f779b06374c1cf8bfc824b04949034d49a2a23b1c8fd42539a92094c8a8910d22923fd4a608f871eed094e9528f8f04a53e7e0e58f9e95ab11942358ad48d4332c43508db29bef374c6e784651b713486285850915fb37dc6ee846915f92e3e29684ef10da31fc426869f286a34825bfc4691b1523364668b7f08d22e3a7d9cdbb1a753ec62358b4a952714145494aff88d62bfa7d7c45308453eb65ae87370e8238227c2cf8508fd266e06c899a9f4f0184230425384a63b1c3d991fb230a57fc8114df3a0ba4ebc8504d49a0a63b1c8494d3baa2e0c5a1e5c71507952a462328a908cf734ec6a4867b1be53e9620486889f47) (ReplayFast.packedGroup 6 0xb344d18f451f2d101e54184ad15f6119c6ed42cd8a0a513c2568cfc834f176c2f08a070782186430a8a1907be1e1420381a6845b0d0c2dc81550c2a186421183f709b6131c04885db0bc21c141e08a6503ea0c6c16582770c160ecc721811d06864a3c404884d078229940508a19094e457423b89c3151212acaa78d0282ab024430c86150b721c141e080a10bb6178450384c7084609dc0aa822d0aaa1bb450c8341028e04d40b38bdf083108b60aa834304ee16e42ed85e101221c1405086190c2a29241e08a650846136c2638cdf140e0f7c8ae84070f0a069c08f8497028e04d491180b513463d6c11686bf0a0a2b5c2338d88845b1af41668197071a28741168920859b3a2455041a78bb617845038c8f094e0d0444281ff041e268c9be8dd682ab0d0c0488cdf0766390c070411d93164f7c67c8d4704a503866728bbd0a1641ca048c5b9098e136c21183f70c32185416582770c160d0c050834d15621b9c0d383dd0122155430d86590c6e286467a81f5023e052c0a48137060e08f45ef84550832007414384e701c22fb455b83c70532351c78388090b0e1694426887f158e4da441e847b212d03861ee928f10121e540708a8317823974782873702aa351a070c84d0e8a0f74aa78f43073a351c9b48c1106922c52048c5b909b6069c1ee860b15620d3426385db08460fdc30c861506860f7c77b840707fe1af404880e10c7e125417f8309023a0b345f683c711722b7a166c3dd251e1d141668809109a2a0c4278d4b26d237d2427c8c5069234f239bc39b03823972166d54f11720e747a141a78dce182c2dc8ab1098e136c21186190c2a0b2c1a180a1034e155450c8cf5023e052c0a48137060e2f7c709881719320b3428586bf9b5a3664a138b6e859b2fa45f89427161d069e373860b0b722ac41a684c709b6176c21183f70c321854165834307be3bdc20383ff0d7a205c166809101c218fc24a82ff06121afc0d3811dab6e576472d80b502391afe6d68d9918a62dba0d3c7370a162fa45f888c5161d024605084970296052409b830705fa2c8c11e816d034e06a404886be81c316e421183df07fe101c3058ab1069a131c26d85e10bb6186430a82cb094e36ec53080e1047a30cc52840e18b3202841d18785257613dc4d181db0176038433146e78c1616e455886190c2a0d0c37384ef109e28640a4830717da41ca427c3430b72108c1fb84db098e0d3437383dd09de182c55885e10bb6186430a83df1dee101c1ff86bd109e0e345f68df1029256dcaec80b51cb6125417f811c909f13bc1e3935b15bd1b9e30585b91562131c21186190c2a0b2c1a180a10dce155467a8a190296052409b830717be384c77190728dcf182c2dc8ab1069a131c26d85e10bb6108c1fb86190c2a0b2c1a183df1dee101c1ff86bd102e31fc166822912420e346f8863f0dce2e3a166cd251b4a32a46028d8b077619d4a10884f059937c626384db08460d0c050838d1b76052c0a4813705fa2c8c11e8ee302da069c04883829b770c5c7618bc2924328744908f4c971f36b4a108b8e9a8f0a6478385870b4a21fc91f93cf1ece3512647c4a707820cc4472950d1b7611425c9ce071be250d45c94c53a8422312563cac726d22bda56fc809109a351a50eca1d15bd2cb61168a1c956f31a46478e5118d20f3c5968808956314d400293af1dd6314c03f4a73956229cc7328ab6823b0284017811d017923be80188ee983f1f047414c0b83a6053250ace390af62454418856513e611fc92a868d14292f1e6148ef70da639ea5e0cc0b183e119c54d4a8997822f1c2338a889d133a246344efda84e3192774c08901c13b8e5f68a8d17ae13bc7444bc3898e2f0a761c423098e50747d988112ae93ace2e48f570f8139d631b8ef69cc317747964e398d161e5a4fbc57b2a623a744fb4b639dfa2c3a5a9cb5316c537fe6ff84f29ae3006c4c187969acb149413a4a399aca35c24c4c989147138aea3c826f2ae9389e23f859f0db137fe4d58b9a99af260c66b4945858e25144694d3fa1e642e48688fdf208e15b424c40738ee6002c039411d93120472607c41b1a7d2a5e1e08c0e92232a5c4884df9812a3aca507c5711c71154650785509b2f180c7d24a5b8a4e3eb24c7c7392c550a3e06b828e8587082416145d181be263a162c5d105892546126895093e7092c4f94a2581420b3c52d49ed81420b3c51240c5818a02824e4c2cf139126f61df89ec8d3f08c44de434986921a7a6a4c0131ce927ae4f582949a7f16446cb4c0f8e92303a2fec7170bf926a612489a8935709344d5482587822092383c57b0e0d34861d28e6099ab136c04c4c8795524272612cc91190e14245d44c239dc6313260ec3a1114d0d862ba83609833181c5efca9114b12f7644585369767468414e9092960f4cec368937915e12aa68d5829d22a52a9e66a8c1d184a141460c4aa5ab9a26fa471c0eb1c890266269809885cb0b94503833f122a238a54bc34b17652a46200901295170b948ae426195522a941308aa694df29c480049f793ee2b72326ca9b183e11ac611433595162f7c2358bdc832f389c7158dfe81330cd420f8099088a111c04e864d047a065c7b091a5098e2f0c22ac0cb026e05b458f4335813211142238197098e0cd424b8454866b131c0cb8099013a111c7b084450c9a)) (q (ReplayFast.packedGroup 6 0x139425395750966167a56cccab25d108de19782370431084e1098aaa95af01d45854ad598f23124630810516512b1eac08c6a902f11941cac817072a2f6c1c78be6872b0e541cd8d4e958b0594afc4abf898a104a55bc4a709662392558c6ed1e4211fa3acd47518dd0f4e1e980570eb12aa6497841882b7576c5b9815b16a112fe25f85990c661a3a550d2d10b4d2a26ab58ca10f612a0e408841694fb30c4a0f841894f7015480d4a7380d2107c13e4a61a9d606b2528cdd51b0e0d1c69b4a3b8cbe1794261496d92da11524fac4452b0a1f124d9c24900d200ba443d1ff2412221c8a7496da5de292a4b4d5792956252a499c011224918263048a7e8be717cc4b248c992560e0a42fc575059e0b242d7896d1359213e12c85352ae24b8439347cb84b214d43e087ca902f318c5d1839118ad1f2e37e86f713c60b047c2470f86062d6a2f9ce0b1e0e1a7455444c38022232c75a44738dd6065a1bec09516360df44fa4237812a0df4a778ed2828333849728d0a82633dc4261410796362322024c0490172217c02440e9a65a5742024c0e9078208dc2f9816106a64bc40a08131127a205c3c0893312aa001c0a1828304da4bb45a181ab094611cc79383cb09b6135c024816f08aa1bac08341e9a4b21c3a0c1cc691c763242083d14f231247e4083902681d303a40a18a5106ae03a64d980e90092136c26e8cc90312336c61b8bbf07363cc2074c817136600444b482370092205c4d984db09ae060c04e8e6f06860b3c164894d03d2390c0c78a15035633b45df80e91b0e31ec6e98cb50f96358a0f4ca3b109e07a251dc09d1476336c61b8c9b19de1f2c6694a3ba7ce4bba0f4c1e9094d26ce26d89b293ef4b9451d49b3902e03c44fb814307560efc26b89b3031e06ac04e8a1493ef27dc528c4dd09b6205c167819b12d128769ef892a93ef205c07889f6942b33b466d8ceb186e1fcc5df49f786ae0eac1df84d706b6205c26d818b075606ac1c6809d2c16270a4f2d1bd02e9115622a8b9886272b3418948c99e3a568447748699b0236cc6588bfb1b8621a46e74817a69a205c11b89e5028204c43f584a31191279640b8d689323351448290929243402448291a091ff141c63948dda6a20b1c77d95e2918b15bca87481786ae205a460c06b1989213e1058209109d22f638e87131575213e58d88dc902f135c26d88168093012405c88c4809323140248237109e2304103849f119202cc45e48c98496093400888ff1255231611b884f2c722306250818c910b4d4413e4869819a146242fc13d14c5214e2b888c8909f136c1ab84d7088e205e11b82cf254e23623c2c2cf11b11cde42f963e8e1f384c2b246e7837e144a35fc219163637e232ccbaf18491926af28c208b8f213470a943487bb0f74596433387ba0ccc1128ad88acf19d45624407843a29f21b8d50d1da2495a199c3dd165a2da210bcbc3184e3a420ddc52d10b221a44298c6718de4d245cf41a79b360f1c404884d172650d42848de8812f2c046d0409189b2136c0508091034e025c53586f30df20d741e08655238a285416841a789a6136c04b809106ba3b5413d8423034e335437e86f710220b4413b80a1098e4a8410b84190026007400f81bb001e302c0ec88c0837706ec253421785a23b5419995fa8377024476a827b08461bf437b881104ee10640b381bb0e4a171c1a085e52ae906ee13d842301223b5437e86f71022279416841a78122025c1a180a1098e136c04c838d0ea61c141d683b3080e0f040cf81af0ace15d421183f704ee0b4415587a7267a49543038efb22d210343878445278a0dc4911821708fe19c4253847713862d748f48abf034e29cc0dd83b7124e3b6ca8c8809100a1b8c42688790956183468045b98ad60f8a256d069053a45e223dc3e3275e206440a888b0eb611ec8b89445226911ee2d3853d0b0e192488a445594f62f32199c6071df60e9c4f183770665101e048809714d605d42f393ef012e024404c835d20fe48ba116c22502f5025e116866b012d0aee9d78ba71a85025e116835701220d6404c83a9060e0e9437e834d094e134c263823d04ee0b448e295fb07860554b0080cb000e025c224422d89a602441ac822d06160d3405087531d3a54c44188449013a39bc4fb422d89a602441ac875306ae0264183838d2a623a741a68343098e1a3ca0e847704ee09ec16891c507864a841fb822d074657ec40b8419003a007c0338af1092235cc15d81a10bd2085c5798af5265a0b341e38809100a2134255840708aa11a42358dd888ab2bbc57b44078cf651046b542cd95aa54742358b7e834f069c9d78d432226416c0758990845b0f0c17d8357047a0ebc29f849125120af455542178436078458c41a7a1f6456c78691c88123178c048415582aa1bdc50c8ef682ab19ac5e3409189b2134c048411d842e30ca048c5b90846186430a82770686028426d84c701221c141e08a6502aa0f74116811d034e047c6878739079e20243ca8b4702f6055c67f411d845a0d0c2dc86150c32108c1fb84db098e0244382815507ba0f0453281f506360b2c13b860b0766390c1e38809109a04742538477138612ac67f422d868616e430a86190846136c26380910142176c2f0870502aa0f045328a0704ee13bc94788090f2a08b40d3811f092e051c09a8bdf080e) (q (ReplayFast.packedGroup 6 0x480c59b421797da012454f8c6d1c96131c77e41df9382205c44941038942108a056c05510a5016613d80ad042e040c164827700b2077c9a6963907da1c141e582bb0681077e08180ad042e0b2413b805903bd0aee22484a7184e0aea0efc1df269a58e4156c04926ee0d0c16785e5137e0ab446c806f184e4b24525810685774b2492b42ad87961b4427f84831d6a0dc45a64217815a298c0818059015a0eac36982c9269a085c37e85dd0bca0fb4a0e84230892204461395751255085e02c80ad02064ddc1c6934d06860b3c46c9345020f33b45df8cdb198e33aa081c0ad00b2040c08381df08aa09dc071821707da0a460fa80e903964ebc88680551fe9085e0ef81a3868639e2083c10300b202b416484d31c66033c9a682cf27be33cc66d8c3719de326ca9a8cd319464c8a081c0ad00b2038653183b2815b02e402c80e3015a0384081869106aa1d1c13b82c901e203ccac280b3016e111c9f38f7b03ea0044083896d005e013c0e54107820e25b452581a30521041e0fa847b01d1040e0708011015a0164024827701e203cc1ae810316360cbc4a68781016e00bc223810703560bb49cb8d49094d072e07494d1275e3fd20c1d177124246a2083d257094d040e024835d0022258c1e5834081d310548a440e1815a016416780e106aa1d1c1d582c901e203cc07483731636041c47780b3016e259c00384452bf903a61d586d3013a277cac396311556063c9bb8705142903860568059009209dc16480f101e60eac1ae86d31d9230c437e93e726ee565c555872508f20d746188102815b016405680e1049a027416780b3016e03a41aa86b90d5609dc16480f101e6308c55c8b1b05e2041c36b802f2a0e0e240c782070396135450a40e9816e02cc02c80e1049a01241ae9227065e0cc44a680f101e63f1405b80b3059e03a40d58183088a2c020c1c09d0836336c5df8cf31d5233aa074c1170166495c17b81ad0c7239ac27d40e180b20d0c02483b30022111c13b82c908aa4f9c074835512c630c44e183410e2a1c749918d3503922c6452b82ad094e0fdc23b84ab10a2203c1e380e119bd03a61a1804906ba53f426c8e78815b0ecc02cc05905f6562c02c80ad03060b2417d834d042e01249bb8b190bca177413b934d01620bec1268359069a0d0c16784e51ee22b7c220806f264a0adc6db8ea113a603a41e78809101a0d2443787371a61060e0569377016602dc22385dd0bca016417d80ad079602c4126834d057609dc16480f101e64f9c58d802f03063a4215dc04904ee2b7a056c05905f6562c056423faa6205d449940ad815a0b2402c82fb069a085e1f684c7042d07ae0248b19059e2fb41b384ef0a5a2c3c436884d179e0e845938c650b8e31b20c1c405158902b605682c904ee016417d824d06b20d341a181eb1c964d3402484e516320b3c07182f903ea060c15d827f268e2354375823f05464ebc20ad1851956408a15dcde305760a6471a8ff483073b2c0c188d5268d0be6a98857d08821e1c0ba8473030507ae02484e5059e1d4c17d824d013a03c407980b3016e2c6c0b2802f129a1afc7a0818f104e07ac72582cf056e3a8407486eb1f6d02b6164827700b20d3426982fb05f238cc70680d1157e093471980cf27be0b3ca98934d04761314748857d08821e1c1fa87eb01ee392c0718d3f015a32e414c8f070ada2b646f640ad81c6221c71b80ad1a7d0be611d82cf01e202cc05b8b1b088a111c74e8b0105f1077e119934d03bd0fe61fc8414834f1bf437b85dd1461060e0d38c7511fe2e820aac1ad0cc501660c1827705920d641a6834302aa4ddc18b804900b2129c74984bf084612d202cd34d2c724ddc0588317074a0ea41c6804907ea0fb424984e51626498425487a5095a3d0452c89dd143e244c49f8a2b00b2286a256d34d24c201241d4937716320e941c682cf1d420adc4e984ad078d1e969a684b71e822e549a08970896f0b3c6f54155862e060c3d280b301e603c49bb80b1074a0ea41ac834d0092129c29f84b7129a06b424195370dfa05548e244b786b20d3425b84e502da47123d2c31703060e9416483a926ee02c41c6835906860b3c221806f07da124c6f594eb1d420adc4e9813f095b2034402886f0fee1cdcb1741bbaa6215f427a817516b5060e58a8a63062e0b2458a81bb14da060a15dc4ad15ad08fe3e987d110de202c1e38d85200236020d3cc7510b231820c1c317075e0d7c0fa934d04ee0e341ac8343059e038c25384491d3a11dc2128c2718663a9c11f91c5098e0fdc24880f70306069c2568d4315de350c3d283630576015485847a5a23a44ac85d915f03621f9462e44ada75e12b45f08cab2015069e0fa804901c62c9c3d28d43034e2bbe8ad911300aa0aea0d3cb19154e2ebc0d38ba88f4b4ebc3d28be1236206fc869418380922c6416780e303062b5c82a8fc91c6a413256bd3af095a32ac7e8423f868601241678aef0a1e1bac15b8859047d29b611d934d2c724c8c3898a6d15ad06ee18b82cf07e64fbc596418383060d9c5d781ba965b4d34167817515ad2c562228277088e0c5c05c83af016e02cc07980f1059e2c02587c2cf1b4e36442328daa9603129c99d853f1d3a13d42488d49005d2bee5ff8d851b8e3aa46ea4af79b062ff46e28ea91ba505b6033816c95df0d644dd4adf86b2) (ReplayFast.packedGroup 6 0x9dc1b28a0b02f21eaa123c3b9048e0b5c195867510ea1fd4364871085b30b6416f83bb065619d431393b683770e34150829b20fa4d1c9ef91bd012a06ec9d788168edb06143b6856d006e0214a4b81270f661eec3da87570ee6206c3ad94a10b4a18343f687d9050241f48db917d26aa1b1c3ed91b28fdb038c16847db88364d423ecd4970f761dcc3d987e30ada3294000800b00a20b6415a87f106551db60c2856d010a09fc9a3835f292e049c3d987bb0f6a1f8c3b9875b0b4a183415887db0fb21fbc3e682a701d65324000800b06560b620c2c56d05a2038c6554085810a475480c8825226e02148ea818522fe406402a856d2966161ca4b930d024e1ecc3da923f0eb64f3c2d2876d0cea183c3f645a781d621f2042d137010a4ebc8e540858942436c04288592032169c8e5841d23a6164441384472105209e2bc91371e8e03ac413829d054246548e38617049605d44f98b5511960da46f74859a032169c22091ca8b4f06148bf8055226e436c2b994b30b4d209e47b877d0f7650e2042d1cf226e436c0c2917f104e472c13d91c3203205dc042876b0eae3abc22091d2904f44dc86d80410ae60fac67d881c8b4f09ec8e1428980ae53220c2c18504f247520c2c86d0572465415591370ada406413b91c30592099c42c9083104e0a741d887b30f6a1f1c3ad82890a76169c3488184904b209486d4181830e060244bc277062921b680c827923aa44dca4b87bb103621b4841856d01d62f4c8e793550d8e4d4420d91ca910f094c91c45d38d06174a436c27923aa216689b9019292e1eec40d8fb5088e472a428c1dd04a651720c0c0490301209689b882910490d461a8813a904f01f403d91d311a24652412c4a123950616075893082ff2e240ee818502fe2c7a40bc29b054246cc9f390a28fd728c454147e584d60b1a3e9c26905a11e964aa835c8f0f0b443a4c2bf04f91cde36683c48e0b13545aa46cf807a3c2c1d846bf98e22a8c2348c76825b2c8435f8c3f025a30d235fc2cf153a2c842568c3487330e6437590728d774bdc13e46b9853a4672355c1ab1556489410c4145828a013225dc27b09751a263a485770de61764309897f1e21196e12c85350492196a278cb372592392a275c8f315a512fea1e84c71bcd08a61148b0909b62e8225dc2791ea50fbe13395fa845313c45d484eb09e20b3c5d484bf12522e8425d8f4307e208a49d98a5907d20fba331c6cd0d9e0f1451f463984024ed22e7c2270ce60d2c76d45c38d76145e33e867f07bd13c62698ba0897f2e8425f84f1009213847a144bf9612134c5d484bf0a2e2eaa278c5fb1756134c5d4846b150a01242788b088a2f0b3c2fd8f4289e30b3c275cbab097f2e845cf84bf175a04b42638ba4897f13645d0422997520fb425d8bab0e8211ac54280490a1e30ac58483f7174a08a4296886d109a50d426c8bac89772e8425d84db161112ee5d082cf1e8614741fe8ba5059e2e7c5d48a8509b22eb4256c89700ed0fbe2fd8929095a10cc224932721420fbc36c44ad8bc62eba255cdcb09de360a254d29d020d123e2508448890310c47fa9153221a490c23dc055139d10c69d791fd0ae203a220ac5cf1e2d103e9e2923a880b3ab469c43cf93fe3c4a1e3d47b092e0c521d0c5710ae647b21c4c049059e36dc15b8345091e01241678db7068a34c2052c011071a029405f425784ae06542ba962908da103a1b9c23d07690d9e2ba89852c510d2657580a317fd0d061a086ff094e0d9c1a08377264a1bf437b85cd28de092c0d389e314920d241b48e75004a38c49ef43678c0e561c22443498c6e28c424843418b9a21240ba432f8b8613c4240924508610be62b28d291d350bde1838fbc85e3512c7d38274857731dc551846b18e90ab62598688852307f42804105820a34da10bc74b0bca3e6a0f5cd4514ea0a84717418389761392083c27b020e004438c8059000e0d641aa8107059213640c182532c724d3413b82ac8307012400782cf01c654c422a827509420a42083c059000e0d541ac81eb0dee041c05c937f03a6393c06784a1042d041e02c800706b20d540f582c926ee0e341a1804907561364129934d030648c4ad9810684a7012477241eb859e3a741d983ad291602e49bf81d30592393c0dd8449019e10fc6138aaa83972d046768cf32bd23dac67441839316287204bcc9116662ea2003c27b0396004438c81cb0092025c1ae831b00b20b2413b800701c6262c9ef934d03d60fb40c184552592292a0f5d34d00920d7418d80e30942060c22a92c91d3d060e0fa818304a60a640f58f06842f125c3e441eb93220a747fa8e352291072e024809706ba016413b8007059e072c9bf96390e324f6412684f514fa4ddc52b8e688397012404b835d00b20b2413b800713160ecc1d593df26ee177437b85e50dfa145c0a6801900962924acd894b20c20a1c081955e812f01640a48059060e004417e82c904ee001c16780e3026e052c49e8e332c724d3425082910576125c7ad83831f3e077a003c059023e0d0c02482cf01c6011c05980b9088a111c0fa8277059203c407984eb104a042c18382fd00222c8c02781cb0576134c0818401092e001c55280970bba33dc530409787ee131c02482cf1d3a1d4c10b8bed03d63bdc5eb89cd0dba2a9c04b942707360e7460942bb9c96)))) (q (q (ReplayFast.packedGroup 6 0x1c5c392861316cd0b161628ce518860e3c66c42c58dc22e741cb839d19a1094622d82c508b902b615c827c814b1adc3548b6680b30fb42f280590892029426c810b002211042e58719269a131c21180ad063a4bdc034941d086e09dca748b232592270c52580a504a209f218ed5750b3a295a128c4c7014a1364085801100920fb42ee85e514ae11248c382c92896309c54583c70be639c2105ca7b230105b634e8c8682ab042c164929d02aa029424286fd0dee0b3c263827d0a4a090c0b684a10206112462c8a6913c505b6052815502164a74164824304fa58e4531816d264a082a121c27d2896295a105c3ed230e129c037950d0e4a0cf20b6c6f70dfa09f429282c9059e11046138ad1084631644f18337112e24aa0aac4a902170fb402cc16d013a042c0aa83071cde01620aac10b02da02740838b6d1cdd042e26380a502da1bf408583bf074a09f4124804901e203cc428939505922b4425386ab08f254343928d550679042e0b686fd0dee02942ee85e5016602dc2228423098e042c12485251bce39b4a25410b814a108c26380b9088a02dc05985e50bba13640b686fd09a61bdc1c6809d090a3a5c08580e30a6a001448582431eb22414714410b902203cc07880b9016e02cc2b28e971d46042ca0e848d02a905b605680f107da27d42639186815b02b4052827c821703c4079810b020601240b6894d0f0206b424b94ea815b527c08340a58aea012416780a50e2e1c6c3a386fd0e9600441f685dd0e3202b4224934d2c720d84083827905924a4c7878c272592082c18e825113a2245c5868b3b032e1194283814b026e10a45ef8dde863b00449a692c90e320fb418e8a4b078f382c791431d823e004438c83ed059e038c0a5813709022f7c0ef420b8626131c59d8a4b1c1604b2056c0a50dfa004438c83ed0e961d1c38d8715016602dc22280f101e6107c05680110092038c083827905923f149ef89d11e660c7410395f90c46082a18ec0e32592082e4498430815b02b422280b70166029437e80110e3217743a3871b0e6215d42d08049059e16c41b081071d460a0c48b84c70cf6082c5f78da91b3a2dac283885a84174a3c277880912321922056c0a50e2e111403780b701661bf4008871907da038c232827905924f7c20f820b040e4b24056420b8022038cafc8623015b0e542188cb8814b09e426983ed0bba02942a18719015a02cc222841f09b2082c18e86cd06c10c76afe857500920b3c380870b0aca041c751831d10a20b247e58a18863b1c041c6809d01c602c41d28a192c1a2c8c02782431e660e849d78ca52039090e02482cf13a2245c5868741253610a46a08d9f068a2e2a105c09d0e52082c391946f04be1c04495836104f60f1c31e40ad89b2107c94e83ed08924d342a1871904f202942ee84d30aea1b8402482cf01c616c416483610952232c613861b25261c041c680ad0e4a18cc31a850f050e01e412191a313a2245c58684650e82250a121c2430f5e4ebc40988190fc6222c1e99147010a45ac322831d22290f4e2b7864a848710548ac910f22563fdc8aa8243021200cc1e94415807a2f848cc9179232646bc8d9831d0b1102b602482cf01c63a4c20a8b3b0896158c2cb913b230640748f68d330159165e3d788130eae165c88592eb2279165e763829d0742401c71a91748ac73f34832905110fa421a2a1c279014a0fb4167824b049a158c05f801105561bdc2a1934d08924a741c586971d2610549f883aa8a87004437b8279014a0fb404e8445017e0aac2b182cf083e1a5cafe96091ec211fa052c4d30b42012416786c900220e343748207041e58e4727809d088a4c9426c8b190a860294512859713ed150e008838d141a27f4500854312751ba6126827b06711b262ee85751aaa3c3c1e081068d2f131c26c8c3a8ceb00f414e94a68c4f44ec3959198825b270c61e812d1871188e42392c88c1f000c39d85ed072e1b14307869711ad184616c828d05c21c9438f95968c1f1b1439d9441111a22d4308869d0dd114ce4f88842887b361c6bf8ebd17c90dbe9a893e305e10d9608495f685b3009400a828d11a50b5e93981bb97ba2062000d11f000206ec13b917a80030b648cd82d721aa038c000900c85bb1b1c9a842d785ae12848d642d7837645ec16b827923710b5e16b900d20ee15cc9aa881d0f7a525a16bc2d705b346e40dd827922f50b5e07980f1201a06ec8bd80e305ae4354000827723350006063817700010b5e8068573037645ec0718f2502160b5ca4491b485af011c05989b284cb15dca6c41bba01a0b5c8dc825904f6466c0dd91bb0d660b5c8dc803700aa038c038876b247e0124655887d0a6646b4132831b0842303216bc0e30ada32aa123c4b328a906ee8cd80e3141e1eec3b9917b245a4354250887d2359000693e8000824f15ec9f7958f0d4e29aa006d4970f661eec3b980370fc602140c2800d0afe14f409387ed00e1049e005804f05ba0b7c18d835f04ea4d1c8be829d20e100360dd8185292e1ecc3ab87bb0ee615b401b87b50eb6528440d87e30006021409385a50eda183c30687ed017e3294000800d0016014402982d907720d7c9a3824705ba186c311862710f61c444268801286a0b5c14e9355236e45f49b0836f236616743638cb7031e15f421e92f685af1f541dc9071054e) (ReplayFast.packedGroup 6 0x51bc4bf831e87332e342bd817528de0af44f28631063f0c7c13e43959b1e01fc14f8eba870715f42208ede86e7204c2dc4365a0ba448c14f8f06866b17944658a3085b71ae48a2424796ee29e42358b78817b02f439e873f1b0102f66e687451b0900c601880bd244107e66c0846b1b0507362bd85e6801315ac004418593b616ca006d0c5001a4ebc87e400d801a1084220800d03f2061487f8c0f089607347f58eb12202111c82580eb218a091c86b824b0af2164460786a90d6e1f042f38a7f041a130a123cd770eee19d2106c45924aa23e41f28ea5003a091a0c2c1851fd507e60068feb039a15e42de859121fe061602b84470882412c1029100801b3fac00684412201003688290c5001a4c0c3dd877d088e07e4825400da20a43140c284472096073414e82a121ae43d42e682b92aba0032102c07d006603ac047950480135344004847c839b3fac30b9105039a061486241cd840a412c16593e721ae185c8828feb0c32185416780a10c1609dc862856d039a43fc2ce944b152e525c3dd87b90f6a206c3ad85a50b5214f416d87e704190b6e87490c521ea553414d84552ace08c4427420d9fd6083418a89ab0afa0f9c87e420d859e028454b831b075a0d7c16d80850bc226aa0e6c617220a3fac102904b0c16538c43f8757299e11340e64205a18a185c8828feb0c1606140758cdd21fe167413c9105040a027414e82a121ae43d413c82b9220a23e47f586c719ea0032102c56d07621eec3be881b26aa43f4220910103f323dc0758fea830b00dc86685870ada01540fc904b01d625d4038860b0ed648fc13182ab030907e6414844721f907c62b687c310360f9a0e6c4452201072e07588b08353417469190a68307487485781bf22090606452856d0f6a1d6c2d294e30b0e46320bfc6c30be105e6104820103c105361a48afa820749d44d592b2812f079c114408f903e1d5c02b844d040a0fea031d3511df6018c46e40898942125c0508415008e027408f81cb07d233e40c0814d0352023c2f185db0bc2022404b84d5098a134c3a88531043607fc0bc817f041a2ec457d8beb02b63034081417fa1f230347984179812e023c3a885310436072c67c84150302134c26284d50112178c02383e9029a125c0d4809d023e0d0c1a6815b15f62fac081c17b087a1e544048fbe812f072c2508cf9011e178c78c804707d210540c0814d092e06a492f89b1012e040c0bf82fd07060e62081c5e10bb6178c0508f530b66185c25184a119ae1bac7348c0d148d025e0e584a1011e3c6406584c70122185c08140898396128467c808f0bc63c6402383e9082a06040a68089019626c4251838d012e392c263809106220dcc1708394812f134c725408f839610540c084a3011e0e342f98097008e26c492f83e9029a2d9459b408f8142125c25181cb19f210540c0808f012e073402389b124be0fa40a68b65095206a404480cb013a047c0bc8183098e50f20e6c5e5011227d410684808307072c2508cf9012e17942ee84a90112011c20a8181019626c42518497014213940488099041a1bf437b848106e629a477a8a490c7a24547c24179898a134c9da907904363e3c5ac81c50f3a201c0648d8316f237441a58fbe81934cdc6bd846915a5025e25481cb19f2125c0d484150302027408f8097098a134c7258afb17d62bdc9c4843d266e0d2c40680290f4607c40ab81c517ed025e25481cb008e10540c0925f1362128c04b83370aea02649f78a5c812f072c67c84150302025c263808f0952011c24b8089136250f428681831319025e25481cb094233e402383e9082a060424b81a924be26c425180a1013a047c272809101320e34106854317be30647ca85e90e3e0fdc1c581790b2e2c5c5538b5d012e03247d881cd09e62bfa0e6ca93153503262cb81f9039a0cd454a8c1501922ed20fccd6f1bf62c0c0648cc0839b14242798cbb119e35b204bc229175e087404b4179948e158c568831b039a07e49f08fc1165638145ae81790d3a223c04b41cd8c9a07343cf879d109a21ac5c98a7114b614b20fcc365039a2a6419a8b5d03f22ed45db846b150d0d963d087a30fa222ec15486ef275e40b41b291c88a8702641c68091013a047c5798261114e2bd42a18a47039a1e843d187d111760aa437793af1421150e2cb850b0b6e13ca254c1cb19f2023c04480cb09b2135426490792879072e25184970142105402381d103ba075c09e80b51e76488c0328543039656141e585dd0bc617942f9816509ca21c439b86c083971284254841503ae074405080b5244601947a980910a86011c79d813d0292125c22285db0bc23dfc0b281cb09c905960b28130839712847a980910686047c26481ca8953150c20a80a1016a011c79d81dd027a128c22285f3287a12a422e45f389b202622a1c41503ae074405080b5244601940238f3b09aa134c9c39391066e150c13e410382063d4c2ce84188b6f11a46038ee71bb9165e5a594728b13556c9a8833a8ac7459c9d7920c8a8704f40a480a11dae1e92279c50b1db912a605084150402083c04480dd24462c7a246c5b70d6e16bc7cd833689033a947d5439597da2a3423383948863059c19c4429aa4e33344e1846b145d105625083d3800a0274a3e43bf84de13ca1cbc57b0d121e2219bc5752a6202942de431d8e5a)) (q (ReplayFast.packedGroup 6 0x8569d790b8820f00140834211986e336c1cd8bbe840722bc21994ec80e3081c7ae403d92922652002c03d093e001201ec071007a39341ca800528de111c79a84991d0d00f6038839504be00f4723825f000a51bc22382031e5e49e4740420384be001422380eb1d0100f60388203042a385c1088e1b0c421eec3be803d28de389414e9469037e39021d8c79b1e09085629a805500e20e54a4b8ca50f6a038c3ad8c7d0c163b52053d4871c4501c61018ef11ca6387c019825f1dd6029c00285350e5a085494e8f9d00e211040e587c515c21194573439584be15b47e1425f840617c2108c4a10009080e223800482df24445a98b82814f0fb4002407980f24e245b140718e36080c2984005800a01c41e993af1dd501c67b08071014e001470f821104060f0c1d88e25053a1d9203fc56b157901c60028039014e0f4c29a83c1298601c412f8dfd00fe39bc20a8e811d0e397c3b0930d14be398c0b78691163901c61e994c30a6a01540028039014e09641e083950b0e038c024860100e21a443ba881d04fa0d741838309194a3a349398ef08b0f00141e983951daa14d401c860b18a10e5629a85a71dd5029e1e9946f014e00141ca807f1cde10547338e5905363b1a1cac0050a6a169c1ca80eb00123baa053c3d328de391c00294df1c5a387c712829b29ce1eec40d80a7082a17f470b40a79c3e38b4a378e2507a6391ca6180051cde386c05385350b0e3b5430589768be72cec0248aae872b02742f983948c03015401c856b0b0e2a822fec56b26a917ce1508d8e87a70f4c2f8d29d28b111e610481a108f116de2bd85f70d5d04ce015801f026626722cbc0430aa1162e0c8943b1a1a384445d875d00a207ea2b1cd67147115761108d1a8aa323140114543a08e43cc0e590c88a670b3c551452d9082284a10dc21b1abd07060e08bbe8a1b0a7c11444f3967a2cd41408b20856b17b415a44598cc628f2203c4d91ab9081602b820480e70104310945f00e61eea1a0c87706810bbe17789e8863f1bfc18f440580421162041c71301050f761f0840486670ccc29383dc8447088c203428f8c020a3a003c2cf000d133620a8886897b08bc2938b190092455a254c54d0ab912061e188fa88fb127c60d42e5849a0b92236c94b1ea1075e0eb869e88b3004c54841e5802207921fdc4150d31020e38f808287ef0b3c003925925de179a1f3c58b25d50f968288ec7210d0d06341883685f31b0c57242f5986e0b3c5598ced0496336c3a285e319e654f44938807113e154467595e92785092e6768ce711b2119c76c421f99e62acc5df8c37145233aa10dcd5908ca35720c0c73b0e6a375207cc0070b9a092c2f2802d0de603e43a58d7105a103e617a85e5000e173412582d1057a0ae4016866b1d7e0d7413e40c9898a5432016c239005901e610e821f044229da016c4d50e960bd426982f9276a080410d85e5270e001c2e6824b06821c947b88a0705a21c041c686e128de001c13f83e52c1a333c578820d0f8a01e401284a109261cbc3cc8c0d0d7e3e3c0169221019215c469182550f661ee444580f9202e473404791d0819348840068085030603f42b688a50f661eec3da87570ee61d6c0649213294240f2064c8a50f6620f43f1827f0c523b0416f88ad0d960ae44da8961030100b635f82a30fa2202c064802d1b050f9638083a506ba02b21a0c0070e960bd426982f905a251bc15e847e85f317942e6824b0e3a1c7c36988cb0526333c5789255003a131420982b90b3d0bd6269946f0e0a4ed410081ff04721d2c2f2938728de001c2e6824b0bfa0d9c2aa85910e16163c17c8e990da62aec17a820d094209ec26a8319285a292c59d90dd1f1d0bd6a3785cd04964d1c7e586d30e160d9a0f8d09b20ce424c7e7905303e2535a14ac39b1c1d001e1648006841b583474240d389662aa2003c3e5268e1b4c61385cd28de4f9c17a824b01a6001c3a38eb507ee0a542ba8bd50f6e1aa43858609041a094214ad34705ea1b4c75a85cd052a0074a378340800f001c61393e72779001e9bb85cd052a0074ab58c2727ce012412584e52c72001c2ba84cd08da53cc57c4007a8de0bd49a393e7000e58e4024937709ca034c2e68295003a0d041e583e7237906f64a990dd211a06f487243e79e7239fc13e43418da61bf44ab827c81a74ddc17a83e70b9a0a5404a804907ee174c06983cb0d1a055427240d3a68e173414a80952a92034c024898b07ee0f9c13e826f184e179436982f50b9a092c2b282ed25a618f437e87cb09260d021fbc2f528de041a1f3c2f528de041c9f38c270b9a2f549bb824b0aea281c9a386d3052a0074ab5946f00920f9c2aa8bcb05da182493a907887cf15d4125894913e628f42c989c682d73dc44c184e481a708cc1f380d327ce4b2c9a340d387f6034c02483e728de4e1c11982f50b9a0fdc37b8b91043205ac0aa84e5057a28f21fdc3e701a60124a3782330b9a0fdc5c883a704322bc429984bd057a278a1fbc2330b9a02e49fd43e785920f969f38175184e15f422443b18b9a51bc4f3431fa8de25fc31882bd23790bd65c6857b0b9a092c17a8a4328de1bcc37c870b0aca18c416491bc85eb0b242e6831f171a15ec0ba865d0df21bcca3780490496279414a863105fe009479682f510220e667808cf11a690c7e1cc857b02ea) (q (ReplayFast.packedGroup 6 0xb42231c4630dfe1e6625181e688c7128c39285e30dfe268405c80110c561114379855f08c64e1c33587a68f1f143c373458b855602fc48a4139827211ac1a58b488007000c2c5478980064a123c0c0031a0d1dde001896e8ecf000ca20471b8006338a388c0030f5907ee00181fa8df7000c3b346f580061c42352c003117d1a6600188788c8b1bec37a847e8c5b0ea418c45f787524b720e9c5dd0dfa074c0ec86f70e3629a434c45f584624b840f045b78da6211228bc9991d6912de1368f9685cf0b9c1d942ef896e240a138c2cb04e900d616780a1006a185c138864f0de616da138c2ef006a111c222851707be0b2c2fa862d0b3a2b44724827127220a16332824a84e30a14167874d006a15ec17780a1088a145c2fb83df0b6e0b2c9f385f50c5a09c41f489b1092a20b495d866511de2322142c2cf006a0bbc22384450a2e0f7c16593e70bea18b42ce8ad11c92005c02380bb2b92392c352864526760a1410a830f09aa092a322c4d5006a145c1ef82ef059e02842db92bb088a0b2c22385f50c5a2b442ce8e4904e202ec72586a5008e1bac32284dd0479191604e957b0c8a2fac1bd8f4923bd1a9631f814f040e07fc9a5849509fa21a437584bd111e4b946c3462d85de09f22fad0f707bd145e01a86a5099f18b422844cd873a239a177c6b5006b111c01a42158d920eba01ac6150c2e1d3416780a1042a00d42f884450bb6170c2f083df06b20d541778983156e167a10ac74d04ee170a01ac0350eee185c28b899906b20b3c0489391049500d63bb84450c2e145c4cc835b06b20b3c048834305964f9c34880cb099a178c1d98455042a2acc6738c9b1a3e39e466d8d19006a17d42678f1b14be32e23bbc6170a2e26641ac82cf01220d0c30a8777088a178c3e28201269639e23bbc6170a2e26641ac82cf01221d3499082f48a2f145c22847698aee184c2b2459b929215dcb14859b0ac9157e2bd86f90bba19342b241958ed2157c00d819483430684378459b8b92148204dd34d013515862cd8560800301ec03e80008ee716fc377475da03a3b1c7f946e7a7c60b42344ca170d110e5e37f8011072d192e05082d1122a054a302c2c105a1029e24f80a687af438410290e2814f135c3a5853104021e642f183f326ee02849c386e10bba110422382d101f218142b284a1014d06a689f914109d2450a053c61b05a214c410084932442149c05383d70dce1d7432581a88ebb440c69190c28dcf45b469192188c9706fc373822910ca1e3c62043d78f360032053d2210556149c05383d7001a192c45287b30f761f1c43186e7242a46fc14e88b28c9745948b580ab22dd0f5e05392210a4e15a4325889b1142228c44e881f0f1a1dcc43187bd0eb622943c0878907ae42f4859899321810f5e1eb87570ad2231c07f91211ffe1d74a50804f0eee4582053d221014e15a4325889b114620f43de88a52086415c82d8e2320b1029e0068fd72152429482f90ad014e525a3cdd217215e4874055921a8f33178c21084d50e960fcc2de937701f214c4100878b8c0a0b423c4d167037e42fa3c0c513218245bc48e91668eef181492a83f88c0b18143f2477185a20d348ee44798bf623b2002c00508f10cd600283348b6f00142db40a5800a02923b6c0052aa10cde0028336872f00141cb448d800a12323b5c00510a11d9600287ea881f001420741a7800a069a129c00504a50d9e00283668ec300145414237800a08da3acc0051d911d060028a888e6f001442f437d800a0df239ac00515611cbe002902a8e5b001460f4729800a3aca393c0051c4d1c8e0028c4c8e3700147c2470f800a3d52041c00501051c2e0028ef28e0b001477b46ef800a3b4a376c00516351ba60028adc8d9b001445e46c9800a35ca363c00512591b0600289e28d730014518449b800a126a357c00518511ab60028a548d57001450c46a7800a2992351c00516a91a7e00289e08d3300145274697800a1a9a346c00513bd1a2600289848cf700144d64065800a0192334c0051391198e002894c8caf00143ff43cd800a0f32326c0051021114600284508c9300143574645800a1f7a31bc0050f810ed600283b48c6b00143db418b800a062a319c0050f6118a6002878a8c47001431b4613800a1dc2304c0050e4d1806002870a8be30014376453f800a14fa291c0050a451486002852088ff001423f4219800a08622d3c1930fe5161e0c7926116b1150e63b80a317f914d602482d08a3f2f5c1148c9f0eb1036606c9222889f1c7428f4415a446079a1e9c34b2c0d0f0e32b86690ac90bae00b82eb1aa10f0620b8559005d049e0028126872b3ae483a401b800a15d435686a30b5e1f0400d8adc870f1c3c1d74251a7c6309c128402d805a3f7a12fc44d15c231c40518bf4805b00b48238215888e0852016d0b904be027469f80071a260e1c00683950afa1104877820521da0f040ba9585005a1f147c543c19a26097c019809d0c16186430a88350a864bdc15c859d04ee040e081944a870f03ac12f90f3072a15f42b68033013a34fc1c390ed040a11048774387800a097c8798387219225d430588bd02ea0c7c37c881113e50e1e2e6801129d2167446180950aca28d41c3439584be43cc41490ea84bf097c10ac21521d5097e24f90b9001a15c47ef827921920154223844f208d) (ReplayFast.packedGroup 6 0x81c1fd84db165d0fee1a5834519261304627411b8236507201ec3ed08b617fc01e89a5084500f622d803d08ba083c100820921424f8c12883ed11e2131c26d84d908520fec2244429a64a1c9404884a72a1a0cf4304809124fe10a479993af17e500f601e857d137d00f605080910a9a00f466a454d8a9a26fa423c68f0dd1031e2b680c690473c4c42a93488c6b252431a481186062b323e1c4d70f8601240508f5f089e337a3e1c4d70f560d5c66f47ab827a17d2014cae915a600a453c4183811204ae2518106821302143c6881b28ae484424984a1243600340c1810902551dbe07595408e833c9c49b4729a036476c8cb91e103a64762385c3070612129a04bc09d012d19b61aa88228bf717ec3d5444f86ae2b020cac617032900160fe8004831b1c4c227415f82be0632099c01702650f7630b870a811b0054046403b87ba00ea139c55904e506762c8819c8027004c3e142eb804a0baa1e9c22707a50df6104837c880b007c202426586a60992246c575091912a62aa84a8866b177419a462b8ad654020aac6ff02a918963a082188b13156c3944587a47a262a0e5c033039514ae1708588865f189419741a78bca069a10bc011042d07a600881e886fb07f41be451b85c20ce2276c3b3075e0dd418a44cf90222baa221c62b099d031e9ce80c684070284a1e84330a06080c2a483f30892110c38f938309f6032c2764443886648dca8a82090a35080eac9894b11da54c436c41a5879a0b3c221843326c6564c45782030a06069438f85ff09064d443b080130042266c4d2866d0edd110e16785271bee142c75081491aad0f3633585e30a4e211c02480b1115e36dc15b852b079a1a4442b8deb0e320d2c750928f073620343d180490da21394a9b88d509fe53ac2c3934d013a110caa581c4908f1b44050943d2b2623b42f2894a879b02c44578857079a274a422c61310611f961cd80a3054d170e07790668a8b127c083408d804a0234469405f8fca443c8aa8ff72176170c02f80410a891f967dd83eb1026207491f87750b864444a5b8fec8b8753e48b194d71ff1165e335814907520c5a23fd53102ea07a2149c5cd27320a4a232d233266e1f92139c5490aa609cc77a4045808a4a947fb803320a90f463a3836908fd0496092920882e31d342e1403b9d5a415401d90ba8223373c2778d86815327440b78465122d000607180010151000e30f803f07a222dc07e859724e62204a0c8111102606dc39981710fc6000ca0a47b18176013232dc74726a21ec432d964290872f2c98843659e0e0d9414d82a120f5025e08f81bf012d210618c8fa2907b10d4767483391ea1882417c4a1005916ae2c885aa85671c443ee82b2877f1bcc1df44b9897212cc253866b0af61d4c374482d81d607aa413d1512236452c8a681d31fe920962ba85aa904716ec2e948178846379ca2548119a223742279c17709e5200601f85508fff44e4a1e47f58b5e28ea3f9c2290fe306fc126404397022332020c043008252923f6cb3b06ba09323f5c5530a9616aa3f3c6350c0216aa3f2c73f0e7238223efce5503c10a46148934a8fb73f247e98fd70f3e3f1a3ecd08d211642443cf90508fab13f47c884fa8f7f15a43df476f820e09f239bc6cd0df2184c2af467580b20c4232bc309258918b6a988e9d18110b6e6998d5305b516f6168827911b516ae25d85bc89330dd41d743d79dfe25521ddc3bb076e0ee468b424d87ae4114126844721bd0f5e7ee849921ce03ac12690df088216ac20e83d68b57185c22090e300fa42dc2bc803304f2431c02a94c90ede1de433a80a9219e001c0ba8b07014e2b94872850715cd160e2209138893303ac12690df0b4215f485b827d0ada16ac66e90e10932160c86782cb0c2a18647dc93468b57182c2c1d0b70ada168424c90cf0ae7001c05682d0849b0f8412690b688c701ec2b9829d0b050efe37c847e84cb012405085490aa60efa126d3af21bd074e7cc844d105e208a022c03f007201147e4419d883e099209cc1390cba0d0c9c385e30bba17940ce80a105a226dc1b485af0b76148c303943c833b17942ee81390cba0d0c0ce89b726fe1cda0cec139068600441d484850686092412688330b76513209cc3430c5a04e405d80b5017202842f18a691c3a25ea09cc3430c5a04e453485dd0bca09340509639176104e62f183430c5a1f540ce8acb270e118c79e82d10d82181c09c82cc833b074c1a1862d033a07fc2d5419d833a005479395890faa50b42f182d10466033c32b807483a70d0c316958908c6178c3ec82c90fb64dfc0e98a628fb758e419f47d9868618b42f182d11c3a50b4425897a88c70044231922b03ce3c9c19f9223033a50cc2f18e1c8fab0ea4aec84631e4e24dc05a95b688c7118c1e5443184da10c2316c343167619ac0a4862c8f534fe41d187a88f97183434c46898bca177434447c7874a4a5a3e1c01d1e511f0604484a68f6f018477447b18e3a1a043b047af874656da3d6c4312782280c24847ab859e028452c47a5859e028422789bc8f430b3c05083ad089e48ba3cfc0410c421eec3c687b3107a348c935850924dd0e6622a93f505890cc602482ff0cba0d74198827b0c62093437c857b0de61cb41cc479d89721c123cdce57151d1e6637f87990de61be4231847f08a21bfc00880b9128e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd2189cad314f22bacb098ac304ba32ac998430f87760d244da80a32ba60f245728acf0ace2d5c40242f386ba12a41d5427b81f218e40a942178796561410b827b04ee0b4407c859f098a018a134cc6118f64e34639426197ca30049c68bf88467281c39a8b86844748bc1d685cd25fa16fa105c8e91a61077e15b8ea1073e37da0d6c6cd0d2d06562bc841d0b5506269c3865d0e8e178ca1e85b705a257ec30393e304d609a413c82770cb500160c48357032a06b42f184d70462132c0ce84450f06239416586190c2a001449a838d075a084c0e6d5e9188906b60ca835b06ae1e6422193d0833b07849a781e6832b178c1ab834309ae39e20aacd371baa37246e78aed196a37044ae8c008237028437384530e6d010e08d801b000616c402180a10bba0f0a021c01b097606742dd85b1032a000c0aa8445013a02842bb863f039a3a740ba8495107a136c25184d3124a09840d68af5183a010a0d6c9a1097616f20cac4bb0036000c0aa8445014216c42dd811b0aee18fc181830d0dfe05d40e68e9d063a136c24a819d09a6249441e838d013a12ec13c81ad00872bd40218af3032a229a0d6c1db03aa4df44a282d0832b1ccc11181cf2aae2bf20aac01b0976046c0aa8003014205b6335862c82ab0fb400dc11b0976006c0aa9531104a194c2cd4155832a004208dc4bb0236006c3598842803712ec1cb86ff0022006a08dc4bb0b76000c53586f9014216c408d85dd0ed1046e25d85bb000629ac16880a1128d045e7a983df0b2605c2085c5df0bb2260c36040a5844e3e0c68d40919b0a0e7c5ff40678c321aaa02cc0030121004e1a9835509c9000e03380a5000e0fb426384230006111405c80b70166016400983af022e26cc40b81631499004e0528003088a0fb426380671ab6042c167805909ea000c05980b7014a0fb421180671aaa0554392833f067a004c4d98951023505560018445014a0fb421184c700de4bdc08bc0a500ce09f2085c4d3014a136416780590ea613d474e8003016602e422283ed0846131c03380070af61b3424a93d10bce563c76f86e909f6162497b84a50baa04040d64059800602941f6842309b20b3c08586cd0df21bfc277865500221c94534879c800702941f6842309b2134c0338007059e038cb1c934d000615642cc953107fe16742ca87190d8213bc19f92c9022e077c8eb901b0416246a001d34d2c7202941f68423098e1364033800700922754119816d0bca17740aa893300223cb4465856500b20f2c31e8bb1092e0eec1898a4b018a1fb484291d72036478c00191c082db02941f68423098e2754119934d09b2134c0338007059e13d40b683af076611f4179871f0dba13b409b814b089213e45ef801d087d0bce1d782cf0ea634544de827d05830b04a25416d814a0fb421184c713aa0b2416784f51d3a08cc100934d014a0fb421184c709b2134c033800704fa2b4497b83950af6094c224843302da19647c0416d86ca065c0b68aa684a7147c70c845482db05b41e3411780920b3c0544067820e019c37f80110de61be405285dd093e108c3268f2c80cf15ec05282cf022e004412982ff0616179ca988e9d08fe172cac58edf19e211f4263849501661064640801f00ce06b60d6866284a70b3c0934117859e0c2409340a584f6045c052810b04a6045a052c117014a094e37c86f30c02094c0088e60814b094c08b8007269a4b240528a05149601249bb96390796136402c84c7067a04b40628e0a84a7182408bc117059e029427a8e3c822f0c74167857527de0b2405289a5022e3a74003830f047e0fdc9fa934d05e609e412992b306e25072187c2cf0aea16ec31a80a509a60c7416789a5022e3a741ee958b0c8e09e4187852101e603c43774521859e0c742ba85bb014a269408b8e9d09ea487ca9884c70d1e1eb4a0e43dd814a0c7416785bb1d3a0b1490f806f09ea001c5a1871900920b3c1f6825304f258e41e383390151045e2e4855b0a424f42052c0a50cd60f74052811707950f7605280b10d820efc33a41178216199a052c31d059e54c42ba85bb014a02dc08b8e9d09ea107c39683dd098e082466289550d1d1cb616785750b7618d64f786e8814b0b3c0528117269a0c742ba83dd859e4fbc27a9531000e1c6426983af1a2a1d4c26389bc822f0b3c90f811727790c3e2ba8007059e54c49a68933243e038c20f842104f2147c65c93af204647f45d98c8b10a5045e167857527de3a7427a9531016e02cc08b83190622254426980d1083e18d426389550ea6211a08bc2cf07ba134c05980b71d3a13d42ba827901e21d4c3748c9d0cc6045c017841f00d5045e09b8117061d18263048667a69a0552304c6ff0215171e28385b304f915363e084488a0f164441244ef8df2199c32a86ff0de6004439644e38b1e209222ec049059e36dc4e982b7044e498a22dd33b1fdd10a66e8834b1b050d160248b30818b012459d407798d610a464680c50e7a1174597845b19060d2c03b8c7710120fb445485c70b425812062cc9308520d14062871909b20aea1a2c429191a08a461f83450a16141c64a8c8909b20f321a2cc6b25ca0d14277445d89ae11721cac3951d31117602484db0575116e2638c768853134c63b43fb8cd6469a1a2cc6b187e27045638c7707f655246278345068e2cbc2718c9287f7) (ReplayFast.packedGroup 6 0xbba064c093001e11042f18005059e01ac223857d04ee185430c80a10976182c06483b3093e124c26a85310faa0d740ff831b186e176c1198c8703d60d943df82988193003c22085e300d60b3c0028619069a14c424984c503fa080427e88350192036411440e990465884274938c81b33184638815b18f62a8c63980c30a31032600784410c3214c4100883503fa124c27e82cf00d6111c2509221098a127c1a683590126178c00282770976182c1a1815b029a032416982fb01ba26d406c8fbf0ce6202442687ef09620ca412f8bd11a5e208c69b40dda0a6170c84d40c986b205341a6815b244201e41a18317075e0d7c06e8beb087a05f47df873f0192201c99887cd01de0a9c561906b20c641bc836806d0ebd03760ad8079136a3efc39f8809109a22a406480d90ce612bca0084b10ad2538c43f88890fc61ef43b78eef114a3fc206ccae301462fda064d519150234b2049c00f0bc601ac725408381ba03640bc406b801e0fb422384a1272205e4220883500d60d64125406b87da111c2508179001e4e440098441106a079c1c682cf05960d0c2498f7f27ae240c4738f63064604fc516824b100a1ebc3fb962e807737b4ab280fd202d004e2f1800f801e0fb402c400f810600ec00782d100264f94a1e40138076004c050816d0076004c007812700d61122009c00f00763e8c009800f007650f41689255088a38041bb85cd04ee57ec14680df27c6020c1ab8307074a0e8c11e804d2a6227ac3564083801e00ec04140138076003c009808388821ffa009c00f007650f401d80a1001e09dc1688e011a2657ec9f1828d01060d341aa8353012608dc11e801303ae3d0420a40939862004a041c03b05a2380404182772bf60a34050800f1f460d5c1ac831709ca3d0459140838076380416893e301060df4689803b05a20af4007818b0d3e1a3417e84b909c901ae08d82ae80bf01f4216842b0a7613a41319004807700ec05c8007020e017c17f800300761b3418483850af6272c1ac82770086111c04e804901c6003c58c8b37017a111403782ef056e4cc49d791fb0ada03a202fc1070092049c37f801100be06b41df8a6906b9017e083803b024e1bfc1988049002209dc39280b701663e5ca32403b820e15ecb1c8277009200ec37f85dd066200445c3866b288500ee083857b0c7e4d340018007001e0d0c27a95311d3a049c2f388311dbe0d6418482ff24b21d4ca18851f0dd219c422e400f80761514007403b801e4c8c38b94fd00764ddc001800701c654c474e833700be1114083857b092a195c09382ff03d2131428f9521024a209c9d7856d04ee03a202fc00f26ee13d43168106807702e40958a6280532d841e78b5e801f00a4007874b04721ad42ee86cd014219ac796835d0d161e5c1684029801e15ec09381752b1e0c241858029007626840a9403b80b215ec0938e9d2a6205d418482ff03d2028428f90730c9638047c68f8f041214243838dc515ca11a46d8400f801e00a6053857d0bce3a74a98958f02ea4fbc220844707da13543f580291c9609dc168864b1c020aac10495c70d7e2c2c1b281eb1972243414c4029894205e40a9400f80b2028426b84d5042e54c40078029060e51741ae83ad076611242628497033e08d49908135028e509435687130e2e404c3e492fb01261d640e44029801e016426a84d7042e54c44128e9d094e13140fa803b013a111408c85310e2601ac9a98fef01ee045406485310e26016426a9531104a135c16882770556495420886bf044606bc1c6805906860d340ad83a3041a00a49d78ded1ee900a61548d9300be1f3c28a8795045a00a2035c06b075d04660ff8201046a0854035c3e908b500ee26b805909aa085c74e800f098a54c441284490b9604641a682d104ee1a3c099803b03fe0804297806b082e4f8c0a7802508763fba0a7c40f18660a1a035c01d00d6103c031403b823204cc1d784d700f20b44155804d007607d42538477098a0e3426a80a1068614c438b82d9033a3be4619848b1d9a104413f92fd005e0864027814f1f1e1afc0d081e500be0a8c9f987cf0fa22134405941708ca35f20f2d3af04aa1ecc91f81e5014606fc652902c83cb37cc7849068834300a40518fc71be641244149042833b129c7f7828701be14fa099c235026606847f74119876608d40ce400f8232022405084d700b2135410b8e9d0232079410f811f2a6220941a184c5001e0a1c0f8898a801f135c02c84d5042e3a7426281190142079408f9531104a0d0c00781f1869a09dc16882ab1c96056c0f8802901d63fd4179d3af2045003e00784170dcd079626a84d7046a05249908147030607942c3835d0e2a3de425b421f80b2135426b82172a623be4262841102323be402c80a12b3209dc16882f7026e052c10688d30e3e125c5f1411980b2135426b82172a62209474e84a7098a046477c885d04ee0b4472582ab005a3e3c8399599037e0d3418b81f1088a238208cc4c5094e13547f78d3b0232270c330821e84f7138426f8098842f179405382170d460e349c3807901420d0c13b82d101f207d4700827b0e4a17a42c584c505e64b541d2870b077612240ad86bf1f1e2d641878313067e574c1e48809101a07ec0618d2b26f636ba19fc3bb16c235f46c28d831afe35ec68e8d4d0ce61cec06187770d96)) (q (ReplayFast.packedGroup 6 0x105c49784a681bb03741f6912a81bb44cc0698085000a449c06e80d3010a001489380330d3a1684083800309ea13642698af314ae100421b843324462a9a083c0d3020e0f842244107800a041c0018088820f021489380dd862a1364a5a40d3806615ec06e904f088e11140ba912b225e44cc88b8e9d2a62041c4c98d771e0644c4225844d09ce034c8964107903e0dca06ec57b006603742e585e681bb127c2a0407d8dfe44cc0e191288067001489385e300fa413c0838441226644bc01980dc820f01f482786190c2a0014893912b0ad617f440a875b0c1616a42d2869d0afe021430983de80fb186430a860b000a111c222912b225e44cc2dc8813103e3fc47a98039272a25e488b857f13260f7c3119130806701f43058205225a00cc44185a90d3a127c042403381d600cc167860b10721de423a84710372149c225850b08360c8a07fc4d5020e03fc08482cf0bc63d3a084c8571bee00141b4828a820f13540838857287a1c64750410789aa0014142817081ff135414284c909aa137407f81072b56087430581af0dc21a4415b81df1e26553c4048dbd0f2a055c0bd811f2a9e36cc2f58f131012213444c84a708ee12bc38486790cee0a9441f41078c1650f442b8343056e0e2478986831aaa2034125833d10de13041698d79079e101a07fc4d501fe0d0c0b88dcb1af221cc4078f131b0503fe26a80ff020e142c25584d5059e239a083c4d51b0103feaa78dcb000a05c207eca8f15a62bb44118ae481f715c441940dd893e002a06cc19103f5032606484a6819f250422c40c989925432057c3a3258d02ae3f581950261017e09e813880bb04fc40488a907b1016e1bf8379062100ee2c7858d0d8254c2006d3e71709002e2208447000a03242509221019e002c006857104aa1eec01d805d201a0a7402d405da44215c412a87bb0efa1ecc40f841b00ba017c14e90110156124c807405f8d9e23dc0df90111aee112c23485b31ea601da02ecfe71fb6171441084931fc9016e81a8d751fc500ee2e68007088e12849108005019e0324005800d0ae209543da875b0f72222c20d844100b616cc24980dd00ba407c802803b112a40ea02ec0050c3a330c3708a4300ba02ac06c824c80bb4084739903e80b717340038441109244e2006c4410019002e25080c90882002c006d041001a40dc0558493207900ee21086171486029ca1e400b888e128491080cf0ae209543d9881f0192110424980dd00fa002c7f38fe51fc213a4601400b80fa0f542b882550f761e343d9881f247e090400280fb0016408471f90312072113407f926f10660cbc216875500b606dc34a869b0b8201743c4400b8ae206fc0558ded015e00ec817800b05420a742269025201e23e415582b900bd037681a8fe30f3e40ca06cce731fd1033e25080c908823fec7ec8fff0156124c7fe40c98942111c7ea84930fb5026e2eb88da812f3e8c3d3841f27c500a60148b7c8127081c10488c081031b449bc406b92e6148a02cc2652abd01064b9864480631e5442688a9002702949ab80570e720edcb0294350b9e19cc2b494e30b0a190443f875b0eae21d41ed88ab0bde1bd2007c0cf0135001600785e30082004c007806b00b2001413b86150c3200c4272809306120202049c35d075a1cbc6184081810200c40208013001e01ac02c80050c2a186418383a30e161aac25a953708a218dc36f4081801e01ac02c8005008200c400982770c2a186425d852907663a5425a80970d5617e2018c01300d6003c16582770c2a186425d82cf0c164e4429483b3075e3a540fa82fb06be1aac0408fef01ee00941f493df0062024c6a180c901b231743f4878d10360fac85d905528c2456a06cd04f226a072c88440c9a0be45bc8af83630019024e0fa82550f661eec3da87e30efa1d6c9d7809305be317429e85a50211024e8e4908121b240540d891928103004c00782cb0239010600780130c2a0b3c050810b06b20ecc9c883ad0d1a1b74035838d00b20732009c09306b2004c020800f00d6016400282cb0c2a186416780a101b21abc06e84e52b6e4f9c064857b05fe125422280811efe2e5c2ed86b88193003c03580590126037402080d91cb600141ac84e5012e032206ec00f2722010206cc0930292010204bc359001e01ac02c80051375024e0078041272201ac02c82f48083003c2f1806b012601040c184488127003c0358059088a0b2c6138e4b00d6011402c8277001e12ec30580dd01b2238c2994041801e01ac02c82cb04ee12ec3058041184e11140228e4b005a024c06c809701b903661b2829918a23882049c1971f01010603580591c96003c03582770c2a186425d860b005a0104049861307be15fc06c80efa3f64ebc8a840d98c56452407791848127003c167806b08920fa406580350125032600785e10bb60b3c0508f7104ee185430c84bb0c5217e2049c00f00d6016400282770c2a186425d84a70d560f7c15684e509220a4477c871d082617e2035c3ed0afa0324049800f0882178c03582cf000a01e413b86150c32028425d83430bb605ac22886bd03460d6427280d9075e4cec51986eb1b2e04449ad88e681b303240078005059e12ec30a806b088e178c2be84a1093e068c1ac84e5069a02842ed816b08a2124c22082770c321abc18b83df0e460e046cb84fd08e6) (q (ReplayFast.packedGroup 6 0x2fac60688b90209005e38f87130e3a0e3403385db0bc6178416780a1000a005c99083b3075e13b451986d700b6007c25d8107011204262ce8259059e182c1378c0d15862b54070c045018a34cc07580e0820f00147a940178e3e1c4c38e80670bb6178c2f082cf0142001400b83af14661b5c944801f1ea600141378c0d0dd6291a00fc2cf014216b40b84017802e019c2ed85e3000a007c00a801d134617ec12583a30292276418a4103981a2cc44ac84e4803f001430b801700ce007c0838171050e040c2724107800a178c00b801f0dba13dc73e83ac82070b3c050849d0bf6488c3d8401f859e028405d81db03aa3d4c032802e802f001403382cf1ea6009400b871f0e261c742ed85e30bc2028400f83b3075a4e4451992f90b3a13942438164803f00147a9801f004a005c38e8937020615541384103800a1c740338f530bc60f7c08b859d026e13b418a9391022626e2033c00500ce040c2ce8f5282070fb428e4067800a3d4c1f681070206001430c86150bb6178416780a10aca184c2f883110c2e0b2c2f1842300ce2b4453980930832281c4ad8a3302c60ebc0a285fa820f0fb416586190c2a185c2ed85e1059e02840028f5308462b442ce8dfe820700147a985db0bc20b3c050861709b2186430a85e30d4e0fb416580050846019c56880930b3a281c67a89ab14661e8416283c7138639c4565882d12c9038684789872111037684d92052052081490040938b3a001430a86190596040a033c5db0bc20b3c05080051ea616742b280051ea601a416784c70112311c033408fa04247bc8f882052119021602580a707da160c157404b810a127c025408581260fb426a808f076629ac2508084811f0014250849f011e0e3418c408f8afa11041f6844701261354250849f098a037429887152a62563c74e80a108da135c1fa8175000a1afc3b88c0d05a2382c03982e7011d0376a988e9d000a14bc3748b4f0d1d034e00285c681270fb42238441014215f4ac7953107ea034c7c584c5046a128420881e1133a079c05087d30125034e04187c4811f0b5446987d30935012e22080a10afa563c74e844700960fd47c5899b0d621f12025c57d08823a74047804b014200141f683f51f162104173899a80970284025810f13363e2a062cfcd200e0a747f9408f894201f6002849f062a0fb403980a70bc63e8c039849f014e178c22083ed088e001418a857d000e4d3453188d900de24ac4df407387da111c03e82cf000a127c18a808f0ea24c841d98072811f01f430b808e812f49d45cd84e4811f127c03e8005062a092c22085db000a15f47249255106a083c5d8944b000a09f2042c447000a01ce0f38bbf156639dc0de86db25d2048c016857102ee01ca03ec441000a127c18a857d09ea4fbc74e8175088e0fb403e80491dbe2364a7e80e103920b144e18c371d1e382a03ec3ed000a127c18a85832b31017e7bf83a3257500fe00288e71e9e20fc1108333045608bc2fa8a94806700148938033226a00fc0248007222e3fc4021805f2256111c9a684a1059242d418a8075119213ca02fc033226a00fc7f882792212010c04280e308f500fe7f8807d006644d430b803f0aea05d488b921f225e021c02f80850842107c895912d0ade023cb24407d806644d430b803f066d017e0198043226900fe01991350086017c042807d0dc200cc89a84450882413c895803f0046207440c8775111614dc34880970d46107c8968ff101d60a2204bc085000a00cc89a86e100fa017c220912b22661114827803f00462064430881d0efe44a41888fa90386445c28991bd0a4e025a02fc05f00fb00cc30b913480bf44cc062807d010a001489380d3088e413c02f84a1000a42d493f81bf1791017e02f85f50271034e895856f014200cc89a85750bba159430d86e10b01031604286e1006644d42ba8005224e1d2c26b853103fe17740538bb12256112404490b524fe531c16b407da25e028401991350aea00142aa858f0b1a1644360912d1d9e0c4422685e30f4e09ec6734033800a449c2d0803301a617742f2810722561104053807d0142042408589b7010a03742aa869d0dfa1bdc579864d1d9d01f6083912b088e413c06980a7088217940198005224e01240038139222e031437f807d0a1a44a2062c0030b420014042869d018a274c2e98388818b000c00295fd24aa01bc16e87251396265419d80c48217041c89580d3014e110400280330b42449c05086890212021434e913915e50426083912b088e413c06980a7088200cc3cc86ff00fa44a411488a7053e49548de9116820f034c89985e50bba15ac08580030142041c08885650c5e44c41f18109063e204c2229117103e264c8974111800a449c06981070df21bcc292910913ae3fc2085c0d3020e1e6437f9129094600140699133216a49fc0e04107800a034c3709127010a1a7416b8107216904261f0800501a61b84893904f02121bfc042869d03761a12084d04f000a034c89985e50bba449c008912903860374379879904520a7c88b831f041a46f4224855f0a59037600885a1010a0c444db94b481a7034c06e84a12256041e0428005224e15a41f1881911161a7424b8f932261037606e80332a623a7427a80d3010a001418a9127296a00cc2d08005132a13542648fa311b20e0ca8a84330a1e) (ReplayFast.packedGroup 6 0x357c02f87632ae6374c1c885f717f9017e23580491f462034437805f1ba635e40908bfc80bf11ac02482bb0bee2ff42a185a717720f346e2405b809202f46e58d5d15ce50f415d9317100a1f5c94083ef1961016601480790696016c03c803516620d0c02f955b06962dcc33982e1086201644af802914a60b3c5bc8db714120354033907916fa10d46904079806a0d0c598805f05c210c4014955b00b23cfc03e82cf13a6282406a9079184e10cc1928dc7145a375202fc05912be00a479f8b31006a0d0c02f834b1ac201e403ec00d099d01e616789d300f2371c9f68c7880f3035465e88af0e4a1c5c38f80b11e4e1d849c18dd524ea2ffc16983ce80bf01640148a5316622dec5af8079059e017c6db8b7d016222bc65640798052016e006824680b300a479f82c918be11ac16595f080530edc01a834300b2135c02d834b0e7e2df403c8a7900fa2d7c1c986c50ec620143fb80911672463c03f8b7305a619cc014836b0ece2c4413f85e926421c548ee40918fae00d41a180c1001a2de42f682b50d32096433992b316e501f626b805b0696016403c8a7916fa2cc401a83432ab60b845b9867300fe257c03e8a0880ff099c19c833b03fe1c54298407d84560d2c033800d16f1019e155839d0bda019a03cc34b16fa2cc401a8343059e08ec1648b7912be17b402f8b5f2ab60b845b98a090ce60e740338923033e05243d440678e7e0d2c1db9233100a1a64361821316e9017e1a582cf16f20b244af95351411016e26b80591baa016c5758b31006a0b244af873916f6089c02f809117fe48cc40688051006019c6b082e101d2084c6e340678fee506c63c405f96620b244af82cf1ba208ec05c80af141254d46b0405b80b2375402d839d18f1016e26b8b7b01c601646ea8739044e2cc401a8343246620143fb800d27e63be46e386c300b64c8495e87150e2e56346b09361033209fc38d91dd0182257a02dcdc71baa1ce41139233100a0edc5ff8afb03261424072855702e61bea02cc05909ae4ddc62f405989ae038c59880a1006a4ed40ff85dd0bca43e201fcb7908d22dc201acc0d009224e401a803f00b208e447e405988d600345ec403f94a2303402c8035007e4ee47b4405989ae23f201ac035001a360a01fcc0d06861eac6068343046204f40af80490142332405d80b5129d00d660680350f863034024846b127100d66308be5181a012449c803514a211a4773846b1af635fc77c8d80806b30340248939047211ac47e402d8af6005c37f8b8d2a620e1a00fc2671e1d005e033800d801a185c0168093088a392401a809d0bb6178c2f082cf014200147a982cb04b2219c30c87b7002e4c849a584d70196392c0ff803f0e5208541d9933b21f2007c6b2403f8142303487c8b30802f240c7a7805b017a239c00b822b2ae6201440387d70f9a0a9c350846702fe36c4657933b050223aa00bcae715c2027c556400d8c2e024c01685db0bc6178416780a1000a01649c886150c320b2c3d5803f001a0ccc22886bd00fa3d3c473805b00be20fc94487270daa1b6431f826f02e2005c795807880fb0b3c050808308c1017e30b802d00b200142f085db012600fc22886bd27220b3c3d58333059600342f1860b12063d3c473805b1ec620fc516863f15ce05c408180e080b300b430b85e30bc2024c02f80590ea20b2cb2084d7001a01f40498e4b059e028430580050c2a114494487270db20ebc137807f012e03ac5518ae1151e2bb4556891f159d025e082909480ff406c0f58f4a80fb01640168449084a0b2c00684d70bc6185c725805f059e03f403e80eb08a2007c0f58e44803f178c1d9801f002d01f62f18e4b1c6e2fac04985e30bc20b3c050860b000a114402280e100fa01fc4bc89870afe42540c683ae80ff4ebc82e407d9fa2424c0bb8017084e4122039c2f915d9016630a802d0892109430b85e3059e02840028e4b00b21a443a681710c9218fc42286bd0afe011403984330dd603f403e90ab00fe427a039c79b1e9e239c337883e80b300b4224842500be024c2ed85e30bc20b3c050800500e6025c063843300b2557c1ef92cf0495031e72582cf0dd603f403e845109324262039c5e30892109416780730dd603f403e909f275e416a03ece4b01da0984051826880e7178c167800508661e6c10589031e9e239c9eb83472a9e2b9c05191a280bf00b42ed85e30bc20b3c05080050e2a1c743928a071ee2260c165805f02d601cc23c879b0416239c9eb83470496468c0a187f1148d01ce72582cf000a1bac0aa8a4711fa12f4972817f1afd017e2f18617005a392c2f0860b000a00349a584d703fa30341e383b3075e0e2c3d28a4723460c042bf82db0fe500b62f184a10c2a186401685f100e500fe16780a127221eac0b5402d8c2a186425085e30882111c30b80930c160f7c2bf803f2642017c38e85f904de01f439184991c9600b406e80c7104d017e30c8617000a149413e403f8c32128430b85e3059e024c2208e4900b6111c2ed85e1000a09f403e85250d7a00fc31f824b063213b41ba8e2b00bd0416a838b3721363f3c4e2909280b7016c7a74093800a12ec13e806726a21784049407996620f1a02dc4cd1205007e389871f0c260f7c31f86bd00ce00147a9825904de007c3328108803f0b3c03c80670bc6027401a8afb087a)))) (q (q (ReplayFast.packedGroup 6 0xa603c8dd30e964c8c57484d51ba2025c5fe8d8300f2135c03e855d101222a44268795100a2de411080131b8a064cae983b7098a36fc0ab85cf014a4d5c09496050df601b40618790802700a405780311ba63ddc0094031806202bc01484c51b7e1b4405384d707f621c410880bc806300a42628dbf071a00c46e980a709ae135405ecb7902ae360c6e8807d2ba6173c1e983b10c7e202408f959d094d00c61c680290027135c0098029098a36fc26a8030815f025c01440319ba21ccc5bc82251446289c6c1807d2ae620244078030812f4e1c6e9807989ae2de404b8d82805327b400980e300f250f2009cae91b06004c6e993770051004e574804916f227b438c80128053372c3688d83017a0e344388029015e12aa05ecd831b964b94057c1a519dd01e6071959308664d8c101850329d61b44326848300f1004e11387390dc23ddc919880d10de2ff405786e1044e1ce47bb8013246502be6bc8dca812f31dc113898f00272024454884d0f2a203c5118a27098a36fc26a8dd10852004a01ad639269a00d4002827d000e000c16785750086243c4e580970aea2f2c3f58f2b2592179a04bc575002216bc33d89330ab63caa01ac03500fe0d3400182c9012e00d403f934d2862012416e85b305c22e5459b832d013f01541e34097806a024e26c89a680ff0b24a25403584f2295c03f803504ee4d34a1882cf01c6004413c8093012a37ac75082b707120a5204ac9690a1d024e9a6943101c6024c12880670129024e1678deb01263a8203fc03504ee025cb1c934d28620b3c008930f156a01fc13c8deb1d42027c049c09307360ada049c0e30125027e1678ea106a228fc26082b705a637dc1e7821a80ff09e41968422806b09dc04b934d2c72004411d8f1f04f200d487c80af013e0cb403f40af8c4a0b84319409fa69a50c402480e3012a01543a78eb6806b08ec13b8279269a019478f8e3328620b3c07182750586027c04a85610069027e78f8242812f09dc2be8003269a50c407180070aea15ec04b89950a1e03fa04bc00d012b13c47074093801a383a048d10b085e44ea045c049059e022c1c4408d8ea61c12045c4d90151021e05b86ed136501fe11d80f501a24a9cb1c848508460fe42a485530b3a3c3a038c8311dbd019e024805480b72a3c2358bfc80ab003459840398072005c04280ee807300e441791510072127c904920b0f3e124c9034039a3f6016c814918b00aa00e40718cbe80b7019c902800300e247ec003805a80e3112c22685b32401019e8fd88d122a240a48d48463088a426a02dd1a90b8a021c0d99150803b005c042401582920c6418a83a31021003600a800d0a6a005401a834312be282403e85ed00fe019c7458139003a016c014831b16c22f9410e8d4d0502064403882d3164a1fec3fe884d0fba0ac49d0825907ce4acca1a8d7c80e30a0493a84311afa055c0388d7b0116030456980b10a1e4d4420b85990675022e1de82b280e30ef40668a670fba1c4200ec0671d16007400a803505c20c941d2829280cf01f400a8a0900fe1cec4af85ed077a007401a83430dc2183c0148d4d2ab60b84ac68d7d17ca392c33980671afe1b0c28492c30d49019e0d58aab184e140200ec015006a0d0c38e86bd0e3e00744af80672ab60b84369852b067a0cec745820f04b201c403fc0291b0901f600695f080e31ccc0148d7d0ce61f842308d7a80cf257c1de8a090d7a003401a834300ce016c0388429069617b439d8d4d0502183c74586d11afe4d843fe87f90fba1a941b6867304b24acc6be40719b0a374465981ed1ac1019e5b08b7903da2d7a02dcb37027230b2023c0470cc603cc078808b03a204345a28741005e1c94345826d12aa0f5c457851b0e1d007600a800d0a69005600a803504ce0d0c033896a802b0aac00e8343006a01c43f5801500b63cfc033807c80b7099c0b092ad146e146c39282971609005601a8267055600740068611002a3cfc02d8d8080fb0d0c01a82ab002a099c3f58043052e0c442ba82e4807f00fc53c406780ce01c61a192350069019e00686a2802b0d0c01a80bf003a019c00a87250e2e50b40ff8530802b00d41338343002a07fca1684e304f9005601a826706860b24308801502021c0c046828f00e200d41a1833b00fa025413e8043276a1bc45a7407d999e0c1424b84a10a9901c6503857504f9019e59884d719d900760068067003a2cc402480290a4e07e45694059803a00d4006852716620124956868704ce0d0c976816104621dcc06f87a6803b00d41a182670a4e0034164801d00b2017cafd943c80bf0e8c4b540598a4e00d4164823d0686463c133805f05c225ac038827306761ab4392800d00b21e3c473405f8a4e003402c95fb11cd007601a826706860584956851b0e4a054400e82970fd609f200ec03504ce0d0c29381610a360034164918f003a017c78a943c80cf00a4653405fa6a2105c2cc935e805300d402c8161009200a41a18265001a50f47d1805f069e556c170851b0e3a1c949a882672a2a118461395bc80bf00a402c8049001a133c7d1803502c202f41a1805b045e017c567806715da0e4c919880d10de35e42278a8e80cf012457492cf287a099405085f7151e0aec03386cb15ca10cc26580798bca11b2033c1ed12c22ab413f918f1edd017e0248fa308d6) (q (ReplayFast.packedGroup 6 0xe26c84c90006121402e802b0042009c00c800900020e241e0850f01620c72001c00900ba00041c480030e4a1a0433e867f00de0dbc00340038592000c004805d00020e2400d8301061a4dfc00585b50b5e1b1c1d78b3f0022125c31e401b85924dfc0048003001616d42d786c7075e00442ad82e9064d00464a582f1000e3b7a005c27d28960252004c9410e3200244a08d550006017400583b30f0a1bfc336400b89820ebc52080ce801325046aa813b00064dfc00484c1060600b41d785b50ba5002609d89410d060ecc1d5874700820bb439085d30bfe0f12001c00300160024000805d00361e141a28683051600442da85af0a4601acac2401b8016002400080490162033c02a400b80120004005800300ce008c32f85168017000402e8049059e002c2dd80a9167602c420f850e8017004403380230cbe1d1c2da85af079619a2004c0090036002a011c0492899002e007800b001200440008049059209f4a25809500065132007c00f0001002e00480010046002a016cd55261e3b8487c402380220124001801b00aa25a403784450069002e00480110002000c1a28d550a9e002c00dc2cf243e0c74037400b80b2024c287400980020174004800b001e13643c2400f8092000c02a400b801600440218035063235540018046801700040058035016e02cc1a0400b8092015413e8011006a02dc059883713f2295a004c00100ba022a003c435078a09f2000c009001e002c00d83f30d224d3416784930942127c126922100ea1f640168023037e08a4003844114160004037877b0efa563c43087bb0dc218840d485108047450c01191f2805b4d3403a824d00ba0b3c750890111be06fc011c0fb23e9003e00483f307ea002c167819b0e32012402e84e5003658e424f84a10926093405587d904fa001c220800f0046034c75081bf011d008e220838300de57f414182c08037111c004400b87da002600d800b005a00240038003004644ec80e9199074200dc164844523ce00cc22581ef1aed00ce167805d00260adc2d995a902b22262011c01b00160024003800301c63cdc9d78ff32232451c22280230ade44fc4098e35103e0614885401b805a0024001805d059e004c00d85a1088a57f415b8899059256a200dc2cf00060174009802d0012027402482c9009e1114afe8deb056e36dcad4822709a2316c40387cd275e0a9c80e91e503a6479a005c02d00120274001805d00920b3c31f801b090a09f41648013008a002c22286ff2bfa02e41d782b71bee2c64750933b0e86073c64b8dc28017000c00d848504fa0b24022804f049e038c8eb89af001500b6004800701c60e34008802d04fa0b240198045009e4ebc8f5901d23320a6ca9991e4809f038c89d8ff3228a224489e40458af6000c2d982dd0b3a18c4038403380120e3401680f1059209f400180e303ea00cc89d8ff329a2015c89e8e4f05ba01fc10882e1166d00ce003803322e60a6c8cf4033871a001c001805d059e4ebc52391990dca0a6c63d89f51bd500b6167800300ba004c02485a1008615d422289bf059201bc15b8db72b523792004c009071a00d41c6934d000650c41084009a69a58e4001805d059e00243b688570e310026024805d16320b240038003059e038c009802d07ca31843ae8c2f0bda316c0048626805b001c1e38d33275e001c0628d330092017458c80e31d8a414488c807b005a0ecc37f9143228e0b8c0df81b50ade534462a805100a61e02016d051000e34cc01980c505924d34b1c82cf01c60e9427a9531005a451c2b794d10122013c13a8a451a2900ce022800701c60eac1d786e10dfe4ebc8a39051223201ec171855111be187c180803280bb020c030823b059203c402e84d30b660b7422f808680bb134c01c804909a61354041827900c208ec16480f10136029402a809d04b20b3c07180070a624ddc05b80b901661cc438a95310052392c3a089a91c1e2b5413a818f1a0a0ebc0278aab17d62bec2d180af00ca18fc262815b00ba087421e9331194a097202ecbd100ba2f92057c0b9013a012408f84c502b60ec43c98be4814b018424f80b30942019204dc4d326ee020c13c84d50492012402a953d0e32038c1d98e0e80c3134c0418e0d1c66018404b84d526ee09e41648249059e4c8c389953104ea1c64003934d0092038c68a825300aa383a04bd2f70b66100c1fc4065816e4ddc041824904760c5418c86ed005e3414032408389aa4ddc13e84d300fb1fac52140798dc61a62036c3b901b101662ff86030ca100e600b801280173fd417980390086002a01cc03905e6001c00e403985e6402401c801d01c6111c3958fce806307dc073817c805345149d791ea802700c45748d830052372c03e806d00f2062463b82d100b24a3c40287f708ce36d406f80131abe0e9c3cc89f48027004c6e2838f251a0b4c2cb8cee80db00c457480291b96360c3a280131b8a01b4018802913da50f4041809704621eac09e853526860574abd8e0103ce495404d8b90812f27b4014803100fa0624a1e8d8315d2372c6e88b79095a36fc3cc808505a24f8c2058de1081a488a03ec0291b96004c6e28dd30a0a360c63b839d25c901e60188ae90052372c6c1874500263714036cbfd220e064c4fd80768063360c0148dcb002600c48838c77132e4b92018c9ed0e31) (ReplayFast.packedGroup 6 0x1c00293e324aa4d442e58032801313640038017000a1d4c00580091d3a54c4021857b0b1605d4374868f0e922c12005c01700164d44081400b800e005ca98810a8013002400b80072a623a743a9800b230e03042be88468017005c00395311d3a1d4c017800500162e5c0128af1007a040434786e90afa3cac00a83ae807b005ca988e9d000a09f42ba8a43063a1ba406c815111a61a3c104808b07e2345405d8144804b002c00b80071d3a00bc012849101320ebc0a4941c8017005c0038e9d000a002c16c804104f9002e00b80072a623a743a9800500161a3c31b8033948609f2005c007000a017c28d8b4f02ce01d2004c017000e3a7400280df018e15d413e80df0c0e1f1421b8007002e3a74063854b080a4f8c01780050182023404c86df06f60e8c276810f016e0ed2003c0170012002c0198007074a00ac0229255015e10dc03a40078016002437f800707da1bdc37e85e50bba00143708017005602f406f860727c649540638065083e111430d80ad007a00ec26d812c807b136c59d403b941634cc40091a28067001c1f680070012179401980c700161bf400b803d0d5500ce0848008800f002c37b86ff001200bc00b80330076001c27280e108ae014404280c901f901463b5848e800f001400480070077005c004803b007b181c015403b80161bdc37e80090bca00143f3888508c100ce00586f70dfa00242f285dd002e0e94015860727c6018c7b680b28017002400581090bca177400280f50162130cac2846e8017002400b800b00564f8c0318507002e00142b9400b801204242ee80170132190c03540098012005c26d8036801300142ee85e500ce002400580170066022c01b40338cd6019a005c65f0fea02c2004c009002e00140428037230e09f2004c0670752005c0288009007a01da004c38d00ce0ea42d08051000a177437f85e5020e02f400b802b0076006c96a83a5005e014c0058057246620343d180610066020454080088103005c042838d00ce00142b180a30322071408f88110629015e39f87451c05002e6ce8da9001636346d18d951a4e28845f7405380ce0ea401e8051802e014c030403d800a177437f85e5020e02f40338017005600ec00d92d504f216841d2838d010a0254019820d18b61c342f485eb2a3205440b7402f80a200f4017804f802e136c26c808a805f014401e802f002e54c474e857b009e125402b402f810200bc03340818cd61b4400b8eb5013100f60288017007a107c040933f0055020600286ba807b014401e83ed002e3a7421180f1018500f6028803d14ae005c002802b267e1aec01ec6ff00a2005c0408067083e10cc01e4081802e00ac2ee8081074a0a5c13c805101861bfc06584890da213fc2a38eec81970c0431d941c817b16ec0584051802e032c2ba80bd0d4600ec02893790d521adc207802b0ba200da05ec0cb008602f400b850701fd03c62e584391d55032e00b800504fa02e49a880d10209021e00b808700ce024e92a802a810f000c033801701a6001420f827d01e202641c6841b03ea021c74e8faf00de10dc222843311a2013404980f702221c7495c82eb09da04340d780cb048a2cec3f68c4b1a6504460018067002e034c20d841f1f5e001413e83fd1d3a00ac046c267011903c626c8002810f000c26c8067002e000c06984970836100453580e3086e026c001801714d60ecc04c400380ce005c04384d709aa2cc40098181004633cc66d89c312123be426283b7101220146758ce91152000a00ccdcf08d60062033c01700ce134c07840cf8c621bcc067410f830e0764013410d802e001452381410be611ac665410b800a209413e4109802e037c01540fb81f600da083c017006d04162308036810f005c04340cd802e0332081d3e3006d03fe069803681fb005c002927f010d03ee00b85e72b1e2f1207ac0170c9e1bcc06780d280030004275405b8002016a00ec001003901ce000807281e700043c54007800e0c82042c0010109012e000804a81e30004acc401f800e007a01fc001007d03be003898881db000426740e9800e18b201ec0010079039e000820281cb001c1e140e380021532070c00707a1037600387de81b300042de40d5800e1cda069c0010dcd03460008604819f001c2af40cd80020aea065c0071ec9031e0038394818b001c19a40c3800e0d82060c0011c3902260008088817f00047c740bd800e123205cc0010f0d02de003812e8167001c3b240b1800e26da057c0010fa502ae00084be8153000435f40a5800e069a050c0011585027600383668137001c91140998002335204ac0010599024e0038bde8123001c87c408f800229ba045c0010131021e0008fa28107001c52c407f80023e3203dc0071ee101d60038b2280e300041f4406f800e3ae2035c0071e59019e00087a680cb001c52440618002229a02ec0070d710166003899c80af001c4924053800219ba028c0070db1013e00388308093001cb1b4047800e2602022c0012bf501060038948806f0004a1e403580024fca019c00115e500be0038906805b001c465402b80020b42013c0010479008e0008ab28043001c017401b800e159200cc00115d900460008ae0801f0004573400b80022b6a004c0011591001e00080a080071b0c33987cb2c090006002800f0002002400184d90045))) (q (ReplayFast.packedGroup 5 0x5c0574025802e02aa011c0170151005600b80448027005c01a4011802e00aa006c0110696089c268880d0f462024426860b001a36e401b938717ea0e6c051801303e6071408f80230cd6029c26284a72b2a36ba009c00d1b72182c01b938717ea0e6c1a5860b0e86089c26888070f9a20343d19387017e4ccc05187e504fe4ed40fe957f16ca35640c8882b00d900361a5822709a22024426880d0c16004c01b800d017e3b9c6d884c51b5e055ca0b806d08ee50946ac400d8c16003401b4013873a0d2c018400da70e36e41ce834b044e1344404884d0f2a1d0c0d784c51b5e055c5dd94170a7205ec07580152661002e00784d5002e004c012800b000600140068181141634cc01a800100fe0edc1ce9513275e00a440291430c1a1a4c03c403d8092000c2bd803d0066003c222802f000a19242629521001a1ca2025c38d009625f2027c38d060a0e14616404b846a4ed468481e28093134c007402399ce11a40114019802e0062023c069012d0106053800e807b005cac74033802e1b32017c0172a6100b600b80e8804f32143e3401981f2003a00ac5712ac9003e0178007804e005c073802d0066001c26584c9002a009c00b801301da0604007808f10d6227c00b8013002a009c00c846b00b601cc0e3400f802a009c6e78dc317f6267c0074033802a009c375402d800e131c0664015804e00240038017000a00b41d1819f2ab608fc2be857b002900b600b802b005e009c019802d057e00240038005004a00f42bd918f002900f6013801701f500ce00b81750afa0832016c027000a00b418e827c805b001c00292b300120b1c104820101b6035c02380dd1342111c05d804701ae036c1078049102203ba013c017004e001c00286d30bba1794004895900f600ac01686f7182d009e00485dd000e179403d8017005600b401986fd009e010424b8041001205240a18027002e00ac09b814b05aa00cc37e87470bba001c2f2807b005a2564002804b0aaa00f412b831102d2120201ec017005609ac01e800680971c5c2ee8017013a00dc00b800504fa02bc38b8082808300cc00b80050dfa00242ee80070bca01ec015802d063100f66cb80368067177400385e500f6005c015805d0f2e034401784c9021500be2638006805b1be4379879701c9002600384c7001217742f28067002e001401784b30812102c016802b0c0e495405280e101aa02742208445086e132c253809b015a084404f402f80ce005c069400980ce005c00183fd01a5001e00b80070012000c0338e9d01a600bc0378092805f0024003857b010d009600b804a8017005c19b4009802e00ac0048017006e) (q (ReplayFast.packedGroup 4 0xc12c8011006a00c4007804900664954000864909ae00e40508013007e11a4006400b8012004415c8043001e005401e80490066012c0278398801309dc00480890031002613c8277005200ac00581dd0d92002408980bb016a0082005c08904ee0024005801507660ebc174800300e24cec2238fee8017111c13c8011000649540124009862a0022001c8d1000600140078015088a110412d802d003200d4014804d00360b9c04180470846002a00dc23500b1000e00784d3002a006c21b8003005201d200dc8d10092002e0078015088a1104016800a80330c64004c00909a6000c00ac01504724ed400d874b270e019c37b801900a2038200cc3ab0dee17942ee8067000a07fc0fe8011003e4f8c303864d00ba00644de4015a76a07f400d874b09a6131403380150da64b249698701019e094200ac01500cd006e26993b503fe17742f2800500460244008820104721d2c26a8c0d004e006c01a827c803719ac00285e50bba01043708019008a006c30d862301c6111401d4027a63209e400c82c680474ed410081fd0e96134c011800500a6009c00a4053804620ec02880c4802b00449f19351002901463038010802f13540074001802e0002022c01701e500fe00b803e806f005c03b4035802e0342018c017018100ae00b80b88053) (ReplayFast.packedGroup 2 0x109b60024000c0050092001c00a8003001601f4000803704fa09640188c611652312463c822709a250fc195400b80060152004c4d7000d000e26a80068003005c024800f002a00bc412800504fa0074000800308910006005838d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35905 : (runProg 6 (evenMask 217) (s35905,get4 s35905 0) p35905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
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
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R (R Z6763 u68 68) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R Z4538 u96 96),Z7702,(R u79 Z744 79)⟩,⟨Z1798,(R Z5156 u36 36),Z1798,Z1798⟩,⟨(R u127 Z2847 127),Z5868,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3794,Z6961,(R u1 Z207 1)⟩,⟨Z1025,Z4749,Z1025,Z1025⟩,⟨(R Z2108 u42 42),(R Z5404 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3050 127),Z6090,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4052,Z7151,(R u1 Z420 1)⟩,⟨Z1320,Z4899,Z1320,Z1320⟩,⟨(R Z2345 u110 110),(R Z5574 u26 26),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3226 u110 110),Z6252,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4302 u86 86),Z7332,(R u108 Z595 108)⟩,⟨Z1492,Z5033,Z1492,Z1492⟩,⟨(R u49 Z2595 49),(R (R Z5713 u36 36) u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3393,(R Z6554 u110 110),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R (R Z6825 u68 68) u110 110),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R Z4576 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 Z1858 108),Z5190,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2926 49),(R (R Z5964 u68 68) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z259,Z3848,Z6998,Z259⟩,⟨Z1093,(R (R Z4788 u86 86) u96 96),Z1093,Z1093⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5438,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3096 u44 44),Z6132,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z460,Z4112,(R (R Z7198 u82 82) u110 110),Z460⟩,⟨Z1349,(R (R Z4938 u26 26) u86 86),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5602 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z6312,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4358,Z7434,(R u79 Z648 79)⟩,⟨Z1520,(R (R Z5078 u36 36) u86 86),Z1520,Z1520⟩,⟨Z2647,(R Z5746 u96 96),Z2647,Z2647⟩,⟨Z3455,(R Z6615 u110 110),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R (R Z6880 u68 68) u110 110),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4648,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R Z5338 u26 26) u86 86),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2966,(R (R Z6014 u68 68) u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R (R Z7049 u82 82) u110 110),(R u15 Z308 15)⟩,⟨(R u88 Z1162 88),(R Z4827 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2235,Z5505,Z2235,Z2235⟩,⟨(R u63 Z3126 63),(R Z6182 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4152 u36 36),(R Z7232 u82 82),(R u106 Z500 106)⟩,⟨Z1393,(R (R Z4969 u26 26) u36 36),Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z5645,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z6428,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z690,(R Z4412 u26 26),Z7567,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5107 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2712 49),(R Z5778 u36 36),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3500,(R Z6700 u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,Z6917,(R u65 Z126 65)⟩,⟨(R Z939 u20 20),Z4716,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2028 u104 104),(R (R (R Z5363 u36 36) u86 86) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3005 106),Z6052,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z349,(R Z3994 u26 26),Z7109,Z349⟩,⟨Z1262,(R Z4860 u36 36),Z1262,Z1262⟩,⟨(R u108 Z2286 108),(R (R Z5539 u26 26) u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3177,(R Z6210 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4259 u26 26) u86 86),(R (R Z7261 u82 82) u110 110),(R u79 Z544 79)⟩,⟨Z1452,(R (R Z5002 u36 36) u96 96),Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R Z5670 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z6496,Z3324,Z3324⟩⟩,⟨⟨(R Z719 u110 110),Z4490,Z7640,(R Z719 u110 110)⟩,⟨Z1712,Z5136,Z1712,Z1712⟩,⟨(R u118 (R u102 Z2791 102) 118),Z5833,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3543,(R Z6739 u68 68),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R Z6782 u68 68),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4543 u96 96),(R Z7727 u110 110),(R u79 Z748 79)⟩,⟨Z1808,Z5169,Z1808,Z1808⟩,⟨Z2855,Z5872,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),Z3800,Z6973,(R u65 Z221 65)⟩,⟨Z1046,(R Z4754 u26 26),Z1046,Z1046⟩,⟨(R u106 Z2115 106),(R Z5409 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3061 127),Z6099,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4062,(R Z7175 u82 82),(R u1 Z426 1)⟩,⟨Z1327,(R Z4905 u86 86),Z1327,Z1327⟩,⟨Z2358,(R Z5580 u26 26),Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6264,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4312 u86 86),(R Z7349 u110 110),(R u108 Z607 108)⟩,⟨Z1497,Z5048,Z1497,Z1497⟩,⟨(R u49 Z2609 49),(R Z5727 u96 96),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3413,Z6559,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z6836 u68 68),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z4580 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1892 u38 38),(R Z5314 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),(R Z5982 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3860,Z7026,(R Z269 u38 38)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4796 u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2189,(R Z5460 u96 96),Z2189,Z2189⟩,⟨(R u108 Z3105 108),Z6147,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4126 u86 86),(R Z7216 u82 82),(R (R Z483 u26 26) u42 42)⟩,⟨Z1364,(R (R Z4942 u36 36) u86 86),Z1364,Z1364⟩,⟨(R u40 Z2468 40),(R Z5606 u96 96),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3259 127),Z6328,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4374 u26 26),Z7441,(R u79 Z659 79)⟩,⟨Z1545,(R Z5084 u86 86),Z1545,Z1545⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5750 u96 96),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3462,Z6620,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z6891,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4684,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z5342 u36 36) u86 86),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6019 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z317 15),Z3886,Z7057,(R u15 Z317 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4835,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5511 u26 26) u36 36),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3139 63),(R Z6188 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4170,(R Z7238 u82 82),(R u106 Z504 106)⟩,⟨Z1404,(R Z4976 u26 26),Z1404,Z1404⟩,⟨(R u113 Z2525 113),Z5650,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z6448,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z694,(R Z4420 u26 26),(R Z7593 u110 110),Z694⟩,⟨(R Z1628 u24 24),(R Z5112 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z5782 u36 36),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3525,(R (R Z6714 u68 68) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z6922,(R u65 Z130 65)⟩,⟨(R u84 Z949 84),Z4724,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z2040 40),(R (R Z5369 u86 86) u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3009,Z6062,Z3009,Z3009⟩⟩,⟨⟨Z364,(R Z4008 u96 96),Z7117,Z364⟩,⟨Z1268,(R Z4865 u36 36),Z1268,Z1268⟩,⟨Z2300,(R (R Z5545 u26 26) u36 36),Z2300,Z2300⟩,⟨(R Z3199 u54 54),(R (R Z6220 u82 82) u110 110),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4266 u86 86),(R Z7280 u82 82),(R u79 Z556 79)⟩,⟨Z1468,(R Z5008 u96 96),Z1468,Z1468⟩,⟨(R u49 Z2543 49),Z5694,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,(R Z6520 u110 110),Z3328,Z3328⟩⟩,⟨⟨(R Z723 u110 110),Z4502,(R Z7648 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5142 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2806,Z5853,Z2806,Z2806⟩,⟨Z3560,(R Z6745 u68 68),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R Z6789 u68 68) u110 110),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z4550 u96 96),Z7767,(R u79 Z752 79)⟩,⟨Z1812,Z5181,Z1812,Z1812⟩,⟨(R (R Z2881 u24 24) u54 54),Z5915,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,Z6981,(R u65 Z232 65)⟩,⟨(R Z1070 u86 86),Z4760,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,(R Z5414 u86 86),Z2135,Z2135⟩,⟨Z3071,Z6106,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R Z4080 u96 96),(R Z7179 u82 82),(R u65 Z441 65)⟩,⟨(R Z1336 u82 82),(R Z4911 u36 36),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5584 u26 26),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),(R Z6280 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4326 u96 96),Z7412,(R u15 Z621 15)⟩,⟨Z1503,Z5052,Z1503,Z1503⟩,⟨(R u113 Z2623 113),(R Z5731 u96 96),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,Z6568,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R (R Z6852 u68 68) u110 110),Z35⟩,⟨(R u79 Z785 79),(R Z4588 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1897,(R (R Z5327 u26 26) u86 86),Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R Z5991 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3866,(R Z7037 u82 82),(R Z273 u38 38)⟩,⟨(R Z1151 u24 24),(R (R Z4815 u26 26) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2214 u44 44),(R Z5469 u36 36),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3110,Z6166,Z3110,Z3110⟩⟩,⟨⟨(R u106 Z489 106),(R Z4134 u26 26),(R Z7221 u82 82),(R u106 Z489 106)⟩,⟨Z1371,(R Z4950 u86 86),Z1371,Z1371⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5613 u36 36),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3264,Z6339,Z3264,Z3264⟩⟩,⟨⟨Z676,(R Z4390 u26 26),(R Z7449 u110 110),Z676⟩,⟨(R Z1551 u86 86),Z5089,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u84 Z2683 84),(R Z5763 u36 36),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3467,(R Z6660 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R Z6905 u82 82),(R u1 Z89 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4698,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 Z1983 40),(R Z5350 u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u106 Z2994 106),Z6032,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z331 79),Z3955,Z7071,(R u79 Z331 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4848,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 Z2278 108),(R (R Z5521 u26 26) u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3153 127),(R Z6195 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4178,(R Z7245 u82 82),(R u15 Z513 15)⟩,⟨Z1424,(R Z4981 u36 36),Z1424,Z1424⟩,⟨(R u113 Z2529 113),(R Z5659 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),Z6464,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z702,Z4456,Z7606,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5117 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z5786 u36 36),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3531,(R Z6721 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3763,Z6931,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z953 84),Z4733,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5374 u36 36) u86 86),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3018,Z6068,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z382 88),Z4028,(R Z7124 u110 110),(R u88 Z382 88)⟩,⟨Z1282,Z4878,Z1282,Z1282⟩,⟨Z2312,(R (R Z5549 u26 26) u36 36),Z2312,Z2312⟩,⟨(R Z3203 u54 54),(R Z6230 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z567,(R (R Z4274 u36 36) u86 86),(R Z7291 u82 82),Z567⟩,⟨Z1478,(R Z5013 u36 36),Z1478,Z1478⟩,⟨(R u49 Z2550 49),Z5702,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,Z6535,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4514 u36 36) u96 96),(R Z7663 u110 110),(R u15 Z731 15)⟩,⟨(R u102 Z1751 102),(R Z5146 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u63 Z2821 63),Z5859,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3577,(R (R Z6751 u68 68) u82 82),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R Z6817 u68 68),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z4568 u36 36),(R Z7837 u110 110),(R u79 Z757 79)⟩,⟨Z1817,Z5185,Z1817,Z1817⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z5956 u68 68),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,(R Z6988 u110 110),(R u65 Z239 65)⟩,⟨Z1075,Z4766,Z1075,Z1075⟩,⟨(R u106 Z2170 106),(R Z5419 u26 26),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3082,Z6124,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z450 65),Z4102,(R Z7190 u82 82),(R u65 Z450 65)⟩,⟨(R Z1340 u82 82),Z4917,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5595,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z6306,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4346,Z7424,(R u15 Z634 15)⟩,⟨Z1510,(R (R Z5074 u26 26) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2634 113),(R Z5742 u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,Z6590,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R (R Z6870 u68 68) u110 110),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),Z4636,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1905 102),(R (R Z5334 u26 26) u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),(R Z5999 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3875,(R Z7042 u82 82),(R u102 Z288 102)⟩,⟨(R u88 Z1156 88),(R Z4822 u26 26),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2223 108),Z5495,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3116 108),(R Z6172 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z496,Z4144,(R Z7227 u82 82),Z496⟩,⟨Z1388,(R Z4956 u36 36),Z1388,Z1388⟩,⟨(R u49 Z2512 49),Z5630,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),Z6404,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z684,(R Z4404 u26 26),Z7465,Z684⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5100,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2692 84),(R Z5767 u36 36),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3493,Z6672,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R Z6911 u82 82),(R u1 Z100 1)⟩,⟨Z917,Z4708,Z917,Z917⟩,⟨Z2022,(R Z5359 u86 86),Z2022,Z2022⟩,⟨(R u106 Z3001 106),Z6042,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z341 79),Z3978,Z7097,(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),(R Z4855 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5531 u26 26),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3164 127),(R Z6200 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4188,(R Z7251 u82 82),(R u15 Z524 15)⟩,⟨(R u84 Z1435 84),Z4988,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2533 113),(R Z5664 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,Z6482,Z3319,Z3319⟩⟩,⟨⟨Z709,(R Z4470 u96 96),Z7634,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5128 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 Z2781 118),Z5824,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3538,(R (R Z6731 u68 68) u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z194,Z3771,(R Z6942 u110 110),Z194⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4741 u36 36),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2095,(R (R Z5380 u36 36) u86 86),Z2095,Z2095⟩,⟨(R u63 Z3035 63),Z6079,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4038,Z7129,(R u1 Z408 1)⟩,⟨Z1287,Z4891,Z1287,Z1287⟩,⟨Z2339,(R Z5564 u26 26),Z2339,Z2339⟩,⟨(R u118 Z3214 118),Z6242,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z582,(R Z4294 u86 86),Z7297,Z582⟩,⟨Z1482,(R Z5018 u36 36),Z1482,Z1482⟩,⟨(R u113 Z2570 113),Z5706,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z6540,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z738 15),(R Z4530 u96 96),(R Z7693 u110 110),(R u15 Z738 15)⟩,⟨(R Z1786 u36 36),(R Z5152 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2837 127),Z5864,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3591,(R (R Z6755 u68 68) u82 82),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z6768 u68 68),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z4540 u96 96),(R Z7708 u110 110),(R u79 Z745 79)⟩,⟨Z1799,Z5166,Z1799,Z1799⟩,⟨(R u127 Z2849 127),Z5869,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3795,Z6970,(R u1 Z211 1)⟩,⟨Z1026,Z4750,Z1026,Z1026⟩,⟨(R u106 Z2110 106),(R Z5405 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3051 127),Z6091,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4058 u86 86),Z7160,(R u1 Z421 1)⟩,⟨Z1321,Z4900,Z1321,Z1321⟩,⟨Z2347,(R Z5576 u26 26),Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z6254,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4306 u86 86),Z7333,(R u108 Z601 108)⟩,⟨Z1494,Z5034,Z1494,Z1494⟩,⟨(R u49 Z2596 49),(R (R Z5714 u36 36) u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R Z6555 u110 110),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z6829 u68 68),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R Z4577 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5191,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2927 49),(R Z5968 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z261,Z3849,Z7000,Z261⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z4789 u36 36) u86 86),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5439,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3099,Z6136,Z3099,Z3099⟩⟩,⟨⟨Z470,Z4116,(R Z7199 u82 82),Z470⟩,⟨Z1355,(R Z4939 u86 86),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5603 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z6314,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4362,Z7436,(R u79 Z656 79)⟩,⟨Z1532,(R Z5080 u86 86),Z1532,Z1532⟩,⟨Z2658,(R Z5747 u96 96),Z2658,Z2658⟩,⟨Z3456,(R Z6616 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R Z6884 u82 82),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4678,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1957 102),(R (R Z5339 u26 26) u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2976,(R (R Z6015 u68 68) u110 110),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R Z7050 u82 82),(R u15 Z309 15)⟩,⟨Z1167,(R Z4828 u36 36),Z1167,Z1167⟩,⟨Z2241,Z5506,Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z6184 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4158,(R (R Z7234 u82 82) u110 110),(R u106 Z501 106)⟩,⟨Z1394,(R Z4971 u26 26),Z1394,Z1394⟩,⟨(R u49 Z2520 49),Z5647,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3273 63),(R Z6436 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z691,(R Z4414 u26 26),Z7577,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5109 u26 26),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2717 49),(R Z5779 u36 36),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3505,Z6706,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,Z6919,(R u65 Z127 65)⟩,⟨(R Z940 u20 20),Z4718,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2029,(R (R Z5365 u86 86) u96 96),Z2029,Z2029⟩,⟨Z3006,Z6054,Z3006,Z3006⟩⟩,⟨⟨Z353,(R Z3996 u26 26),Z7110,Z353⟩,⟨Z1264,(R Z4862 u36 36),Z1264,Z1264⟩,⟨(R u108 Z2288 108),(R (R Z5540 u26 26) u96 96),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3183,(R Z6211 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4260 u26 26) u86 86),(R Z7262 u82 82),(R u79 Z550 79)⟩,⟨Z1456,(R Z5004 u96 96),Z1456,Z1456⟩,⟨(R u113 Z2538 113),(R Z5671 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z6504,Z3325,Z3325⟩⟩,⟨⟨(R Z720 u110 110),Z4494,Z7642,(R Z720 u110 110)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5137,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z5834,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3553,(R Z6740 u68 68),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R Z6783 u68 68),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4544 u96 96),Z7731,(R u79 Z749 79)⟩,⟨Z1809,Z5171,Z1809,Z1809⟩,⟨Z2859,Z5882,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),Z3823,Z6976,(R u65 Z225 65)⟩,⟨Z1048,Z4756,Z1048,Z1048⟩,⟨(R u106 Z2116 106),(R Z5411 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3062 127),Z6100,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4068 u26 26),(R Z7176 u82 82),(R u65 Z434 65)⟩,⟨Z1330,(R Z4907 u26 26),Z1330,Z1330⟩,⟨Z2364,(R Z5581 u26 26),Z2364,Z2364⟩,⟨(R u63 Z3238 63),Z6270,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4314 u26 26),Z7350,(R u108 Z610 108)⟩,⟨Z1499,Z5049,Z1499,Z1499⟩,⟨(R u49 Z2610 49),(R Z5728 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z6560,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z6838 u68 68),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R Z4582 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),(R Z5315 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),(R Z5984 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3861,(R Z7031 u110 110),(R Z270 u38 38)⟩,⟨Z1129,(R Z4797 u86 86),Z1129,Z1129⟩,⟨(R Z2210 u44 44),(R Z5461 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3107 108),Z6148,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4128 u86 86),(R Z7217 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1366,(R Z4947 u86 86),Z1366,Z1366⟩,⟨(R u40 Z2469 40),(R Z5609 u36 36),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3260 127),(R Z6335 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4378 u26 26) u96 96),Z7443,(R u79 Z660 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5085 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5751 u96 96),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3463,Z6627,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,Z6900,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4692,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z5346 u86 86),Z1977,Z1977⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6020 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z318 15),Z3903,Z7058,(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4836,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5517 u26 26),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6190 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4172,(R Z7239 u82 82),(R u106 Z505 106)⟩,⟨Z1413,(R Z4977 u26 26),Z1413,Z1413⟩,⟨(R u113 Z2526 113),Z5652,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),Z6454,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z695,Z4422,Z7596,Z695⟩,⟨Z1629,(R Z5113 u26 26),Z1629,Z1629⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z5783 u36 36),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3527,(R Z6716 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3759,Z6924,(R Z139 u68 68)⟩,⟨(R u84 Z950 84),Z4728,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z2050 40),(R (R Z5370 u86 86) u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3010 106),Z6063,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4010 u36 36),Z7118,(R u40 Z366 40)⟩,⟨Z1273,(R Z4866 u36 36),Z1273,Z1273⟩,⟨Z2301,(R (R Z5546 u26 26) u36 36),Z2301,Z2301⟩,⟨Z3200,(R Z6222 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),(R Z4267 u86 86),(R Z7282 u82 82),(R u79 Z557 79)⟩,⟨Z1469,(R Z5009 u96 96),Z1469,Z1469⟩,⟨(R u49 Z2544 49),Z5695,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,Z6524,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),Z4506,Z7649,(R u15 Z726 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5143 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2814 63),Z5854,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,(R Z6747 u68 68),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z6807 u68 68),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4552 u96 96),Z7786,(R u79 Z753 79)⟩,⟨Z1813,Z5182,Z1813,Z1813⟩,⟨(R u118 Z2886 118),Z5918,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,Z6982,(R u65 Z233 65)⟩,⟨(R Z1071 u86 86),Z4763,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5415 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3073,Z6108,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),(R Z4082 u36 36),(R (R Z7184 u82 82) u110 110),(R u65 Z446 65)⟩,⟨Z1337,Z4913,Z1337,Z1337⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5585 u26 26),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),Z6284,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4328 u96 96),Z7413,(R u15 Z622 15)⟩,⟨Z1504,Z5053,Z1504,Z1504⟩,⟨(R u113 Z2624 113),(R Z5739 u96 96),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,Z6572,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R Z6857 u68 68),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4628,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),(R (R Z5328 u26 26) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),(R Z5992 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3868,(R Z7038 u82 82),(R u102 Z277 102)⟩,⟨(R Z1153 u24 24),(R (R Z4816 u26 26) u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2217 108),(R Z5471 u36 36),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),Z6167,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z491,(R Z4136 u26 26),(R (R Z7223 u82 82) u110 110),Z491⟩,⟨Z1377,(R Z4951 u86 86),Z1377,Z1377⟩,⟨(R u49 Z2509 49),(R Z5614 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),Z6340,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z678,(R Z4392 u26 26),Z7452,Z678⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5091 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2684,(R Z5764 u36 36),Z2684,Z2684⟩,⟨Z3488,Z6663,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R Z6906 u82 82),(R u1 Z90 1)⟩,⟨(R Z887 u20 20),Z4702,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2015,(R (R Z5352 u86 86) u96 96),Z2015,Z2015⟩,⟨Z2995,(R Z6034 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z334 79),Z3959,Z7072,(R u79 Z334 79)⟩,⟨Z1235,(R (R Z4849 u36 36) u96 96),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5522 u26 26) u36 36),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3154 127),(R Z6196 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4182,(R Z7247 u82 82),(R u15 Z517 15)⟩,⟨(R u84 Z1428 84),Z4983,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2530 113),(R Z5660 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3316 u96 96),Z6471,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z703,Z4464,Z7611,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5124,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z5787 u36 36),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3533,(R Z6725 u68 68),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3764,Z6935,(R (R Z165 u20 20) u36 36)⟩,⟨Z961,(R Z4737 u26 26),Z961,Z961⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z5377 u36 36) u86 86),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u63 Z3024 63),Z6070,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4030,Z7125,(R u88 Z393 88)⟩,⟨Z1283,Z4881,Z1283,Z1283⟩,⟨Z2318,(R (R Z5550 u26 26) u36 36),Z2318,Z2318⟩,⟨(R u118 Z3208 118),(R Z6231 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z568,(R (R Z4276 u36 36) u86 86),Z7294,Z568⟩,⟨Z1479,(R Z5015 u36 36),Z1479,Z1479⟩,⟨(R u49 Z2551 49),Z5703,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,Z6536,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4516 u36 36) u96 96),(R Z7674 u110 110),(R u15 Z732 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5147 u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u63 Z2824 63),Z5860,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3578,(R (R Z6752 u68 68) u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z6818 u68 68),(R u65 Z23 65)⟩,⟨Z758,(R Z4570 u36 36),Z7841,Z758⟩,⟨(R u108 Z1846 108),Z5187,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2912,(R Z5958 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z244,Z3842,Z6989,Z244⟩,⟨Z1081,Z4767,Z1081,Z1081⟩,⟨(R u106 Z2171 106),(R (R Z5421 u26 26) u36 36),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3084,Z6128,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z452 65),Z4104,(R Z7191 u82 82),(R u65 Z452 65)⟩,⟨Z1341,Z4918,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5596,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6308,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4350,Z7426,(R u79 Z645 79)⟩,⟨Z1514,(R Z5075 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2635 113),(R Z5743 u96 96),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,Z6592,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R Z6871 u68 68),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4638,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),(R (R Z5335 u26 26) u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),(R Z6000 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3878,(R Z7043 u82 82),(R u102 Z291 102)⟩,⟨(R u88 Z1158 88),(R Z4823 u26 26),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2224 108),Z5499,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3119,(R Z6174 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z497,(R Z4146 u96 96),(R Z7228 u82 82),Z497⟩,⟨Z1389,(R Z4966 u26 26),Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z5640,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z6410,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z686,(R Z4406 u26 26),Z7467,Z686⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5103 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2693 84),(R Z5774 u36 36),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3495,(R Z6691 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R (R Z6913 u82 82) u110 110),(R u1 Z101 1)⟩,⟨Z934,Z4710,Z934,Z934⟩,⟨(R Z2024 u104 104),(R Z5360 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3002,Z6043,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),Z3980,Z7106,(R u79 Z343 79)⟩,⟨(R Z1257 u26 26),(R Z4856 u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R (R Z5532 u26 26) u36 36) u96 96),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3165 127),(R Z6202 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4254 u86 86),(R (R Z7253 u82 82) u110 110),(R u15 Z531 15)⟩,⟨(R u84 Z1440 84),Z4990,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2534 113),(R Z5667 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z6484,Z3320,Z3320⟩⟩,⟨⟨Z711,(R Z4472 u96 96),Z7635,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5130,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u102 Z2782 102) 118),Z5827,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3539,(R Z6733 u68 68),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3773,Z6943,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4743,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2104 u42 42),(R (R Z5381 u36 36) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3037 63),Z6080,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4044,(R Z7133 u110 110),(R u1 Z411 1)⟩,⟨Z1315,Z4893,Z1315,Z1315⟩,⟨(R Z2342 u110 110),(R Z5565 u26 26),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3216,Z6244,Z3216,Z3216⟩⟩,⟨⟨(R Z588 u44 44),(R Z4296 u86 86),Z7299,(R Z588 u44 44)⟩,⟨Z1483,(R Z5019 u36 36),Z1483,Z1483⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z5709 u36 36) u96 96),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3376,Z6546,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),(R Z4532 u96 96),Z7694,(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),(R Z5153 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),Z5865,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3593,(R (R Z6756 u68 68) u82 82),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z6773 u68 68),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4541 u96 96),Z7709,(R u79 Z746 79)⟩,⟨Z1800,Z5167,Z1800,Z1800⟩,⟨(R u127 Z2850 127),Z5870,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3797,Z6971,(R u1 Z212 1)⟩,⟨Z1027,(R Z4752 u86 86),Z1027,Z1027⟩,⟨(R u106 Z2112 106),(R Z5407 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3056 127),Z6092,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4059 u86 86),Z7171,(R u1 Z423 1)⟩,⟨Z1324,Z4901,Z1324,Z1324⟩,⟨Z2351,(R Z5577 u26 26),Z2351,Z2351⟩,⟨(R u63 Z3234 63),Z6256,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z603,(R Z4307 u86 86),Z7343,Z603⟩,⟨Z1495,Z5035,Z1495,Z1495⟩,⟨(R u49 Z2597 49),(R (R Z5715 u36 36) u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z6556 u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z6833 u68 68),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z4578 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z5192,Z1871,Z1871⟩,⟨(R u49 Z2929 49),(R Z5970 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z264,Z3854,Z7015,Z264⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z4791 u86 86),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u106 Z2182 106),Z5440,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3100 108),Z6139,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z480 u26 26),Z4118,(R Z7201 u82 82),(R Z480 u26 26)⟩,⟨Z1356,(R Z4940 u86 86),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5604 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z6318,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4366,Z7438,(R u79 Z657 79)⟩,⟨Z1533,(R Z5082 u86 86),Z1533,Z1533⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5748 u96 96),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3458,Z6618,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,Z6889,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4680,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5340 u86 86),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R Z2987 u26 26),(R (R Z6016 u68 68) u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),Z3883,(R Z7052 u82 82),(R u15 Z314 15)⟩,⟨Z1171,Z4832,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5509 u26 26),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6185 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z502,Z4160,(R Z7235 u82 82),Z502⟩,⟨Z1400,(R Z4974 u26 26),Z1400,Z1400⟩,⟨(R u49 Z2521 49),Z5648,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3274 63),Z6440,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z692,(R Z4416 u26 26),Z7585,Z692⟩,⟨Z1625,(R Z5110 u26 26),Z1625,Z1625⟩,⟨(R u49 Z2719 49),(R Z5780 u36 36),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,Z6708,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,Z6920,(R u65 Z128 65)⟩,⟨(R Z941 u20 20),Z4720,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2038 40),(R (R Z5367 u86 86) u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z3007 106),Z6056,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u40 Z357 40),Z4002,(R Z7114 u110 110),(R u40 Z357 40)⟩,⟨Z1265,(R Z4863 u36 36),Z1265,Z1265⟩,⟨(R u108 Z2293 108),(R (R Z5541 u26 26) u96 96),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3196,(R Z6212 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z551 79),(R Z4262 u86 86),(R Z7271 u82 82),(R u79 Z551 79)⟩,⟨Z1464,(R Z5006 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2540 113),Z5683,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z6511,Z3326,Z3326⟩⟩,⟨⟨(R Z721 u110 110),Z4498,Z7643,(R Z721 u110 110)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5138 u36 36) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z5835,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3557,(R Z6742 u68 68),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R Z6785 u68 68),(R u1 Z11 1)⟩,⟨(R u79 Z750 79),(R Z4546 u96 96),(R Z7755 u110 110),(R u79 Z750 79)⟩,⟨Z1810,Z5178,Z1810,Z1810⟩,⟨(R u40 Z2865 40),Z5890,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z6978 u110 110),(R u65 Z226 65)⟩,⟨Z1063,(R Z4757 u96 96),Z1063,Z1063⟩,⟨(R u106 Z2119 106),(R Z5412 u86 86),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3063 127),(R Z6102 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4072,(R Z7177 u82 82),(R u65 Z437 65)⟩,⟨Z1333,Z4908,Z1333,Z1333⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5582 u26 26),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3241 63),Z6272,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4318,Z7369,(R Z612 u68 68)⟩,⟨Z1500,Z5050,Z1500,Z1500⟩,⟨(R u113 Z2621 113),(R Z5729 u96 96),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z6566,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R (R Z6844 u68 68) u110 110),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R Z4584 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),(R (R Z5316 u86 86) u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R Z5986 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3863,(R Z7033 u110 110),(R Z271 u38 38)⟩,⟨Z1141,(R Z4803 u36 36),Z1141,Z1141⟩,⟨(R Z2211 u44 44),(R Z5462 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3108,(R Z6156 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4130,(R Z7218 u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1369,(R Z4948 u86 86),Z1369,Z1369⟩,⟨(R Z2477 u44 44),(R Z5611 u36 36),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),(R Z6336 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R (R Z4380 u26 26) u96 96),Z7445,Z669⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5086 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2678,(R Z5752 u96 96),Z2678,Z2678⟩,⟨Z3464,Z6628,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3719,(R Z6901 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4694,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1978 40),(R Z5348 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6026 u68 68),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z3927,Z7067,(R u15 Z320 15)⟩,⟨(R u88 Z1218 88),(R Z4838 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2273 108),(R Z5518 u26 26),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3151 127),(R Z6192 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z506,Z4174,(R Z7240 u82 82),Z506⟩,⟨(R u84 Z1422 84),(R Z4978 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2527 113),(R (R Z5653 u36 36) u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),Z6456,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z696,(R Z4426 u96 96),Z7599,Z696⟩,⟨(R Z1630 u24 24),(R Z5114 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z5784 u36 36),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3528,(R Z6719 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z146,Z3760,Z6926,Z146⟩,⟨(R u84 Z951 84),Z4730,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5371 u86 86) u96 96),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u106 Z3011 106),Z6064,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4012 u36 36),Z7119,(R u40 Z368 40)⟩,⟨Z1274,(R Z4867 u36 36),Z1274,Z1274⟩,⟨Z2302,(R (R Z5547 u26 26) u36 36),Z2302,Z2302⟩,⟨(R Z3201 u54 54),(R Z6223 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z562,(R (R Z4270 u86 86) u96 96),(R (R Z7287 u82 82) u110 110),Z562⟩,⟨Z1470,(R Z5010 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2545 49),Z5698,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,Z6532,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),Z4510,Z7651,(R u15 Z728 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5144 u96 96),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u63 Z2815 63),Z5856,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R (R Z6748 u68 68) u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z6808 u68 68),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z4558 u36 36),(R Z7814 u110 110),(R u79 Z754 79)⟩,⟨Z1814,Z5183,Z1814,Z1814⟩,⟨(R u118 (R u88 Z2889 88) 118),Z5942,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z6983,(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),Z4764,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5416 u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3075,Z6112,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z447 65),(R Z4084 u36 36),(R Z7187 u82 82),(R u65 Z447 65)⟩,⟨(R Z1338 u82 82),Z4915,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2401,(R Z5586 u26 26),Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z6290,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4330 u36 36),Z7422,(R u15 Z630 15)⟩,⟨Z1508,Z5054,Z1508,Z1508⟩,⟨(R u113 Z2632 113),(R Z5740 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z6580,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R (R Z6859 u68 68) u110 110),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),Z4630,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1900 102),(R (R (R Z5329 u26 26) u86 86) u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),(R Z5994 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3873,(R Z7040 u82 82),(R u102 Z282 102)⟩,⟨(R Z1154 u24 24),(R Z4818 u26 26),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2218 108),(R Z5472 u36 36),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3113 108),Z6168,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4140,(R Z7224 u82 82),(R u106 Z492 106)⟩,⟨Z1381,(R Z4952 u26 26),Z1381,Z1381⟩,⟨(R u49 Z2510 49),(R Z5615 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z6346,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z680,(R Z4400 u26 26),Z7453,Z680⟩,⟨Z1553,Z5098,Z1553,Z1553⟩,⟨(R u84 Z2688 84),(R Z5765 u36 36),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3489,Z6664,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R Z6907 u82 82),(R u1 Z91 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4704,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2016,(R (R Z5353 u36 36) u86 86),Z2016,Z2016⟩,⟨(R u106 Z2997 106),(R Z6036 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z335 79),Z3974,Z7074,(R u79 Z335 79)⟩,⟨Z1247,(R Z4851 u96 96),Z1247,Z1247⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5526 u26 26),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3162 127),(R Z6198 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4184,(R Z7248 u82 82),(R u15 Z518 15)⟩,⟨(R u84 Z1429 84),Z4986,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2531 113),(R Z5661 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,Z6472,Z3317,Z3317⟩⟩,⟨⟨Z705,Z4466,Z7631,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5125,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z5788 u36 36),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3534,(R (R Z6727 u68 68) u110 110),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3765,Z6936,(R (R Z166 u20 20) u36 36)⟩,⟨Z969,Z4738,Z969,Z969⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5378 u36 36) u86 86),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u63 Z3025 63),Z6071,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4034,Z7127,(R (R Z401 u68 68) u104 104)⟩,⟨Z1285,Z4882,Z1285,Z1285⟩,⟨Z2319,(R Z5562 u26 26),Z2319,Z2319⟩,⟨Z3210,(R Z6232 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z576,(R Z4282 u86 86),Z7295,Z576⟩,⟨Z1480,(R Z5016 u36 36),Z1480,Z1480⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5704,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3359,Z6538,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),(R Z4522 u96 96),(R Z7684 u110 110),(R u15 Z734 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5149 u36 36),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2826 63),Z5862,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,(R (R Z6753 u68 68) u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z6819 u68 68),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z4572 u36 36),(R Z7850 u110 110),(R u15 Z759 15)⟩,⟨Z1847,Z5188,Z1847,Z1847⟩,⟨(R u49 Z2920 49),(R Z5960 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,Z3843,Z6991,Z247⟩,⟨Z1082,(R (R Z4785 u26 26) u86 86),Z1082,Z1082⟩,⟨(R u106 Z2172 106),(R Z5429 u26 26),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,Z6130,Z3086,Z3086⟩⟩,⟨⟨Z455,Z4106,(R Z7192 u82 82),Z455⟩,⟨Z1343,Z4919,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5598 u36 36) u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6310,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4354,Z7431,(R u79 Z646 79)⟩,⟨Z1515,(R Z5076 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2636 113),(R Z5744 u96 96),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,Z6600,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R Z6873 u68 68),(R u1 Z41 1)⟩,⟨(R Z810 u96 96),Z4644,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1911,(R (R Z5336 u26 26) u86 86),Z1911,Z1911⟩,⟨Z2961,(R Z6008 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R Z294 u86 86),Z3879,(R Z7045 u82 82),(R Z294 u86 86)⟩,⟨(R u88 Z1159 88),(R Z4824 u26 26),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2225 108),Z5503,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3124,(R Z6175 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z498 106),(R Z4148 u96 96),(R Z7229 u82 82),(R u106 Z498 106)⟩,⟨Z1390,(R Z4967 u26 26),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z5642,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6412,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,(R Z4408 u26 26),Z7476,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5104 u26 26) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2694,(R Z5775 u36 36),Z2694,Z2694⟩,⟨Z3496,(R Z6692 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3742,(R Z6914 u82 82),(R u1 Z103 1)⟩,⟨Z935,Z4712,Z935,Z935⟩,⟨(R Z2025 u104 104),(R Z5361 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3003 106),Z6044,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3986 u86 86),Z7107,(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),(R Z4857 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5537 u26 26) u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6203 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4255 u86 86),(R Z7254 u82 82),(R u79 Z539 79)⟩,⟨(R Z1443 u96 96),(R Z4991 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2535 113),(R Z5668 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,Z6492,Z3321,Z3321⟩⟩,⟨⟨Z714,(R Z4474 u36 36),Z7637,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5134,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z5828,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3540,(R Z6736 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,Z6945,(R u1 Z201 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4747,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2105 u42 42),(R Z5393 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3045 127),(R Z6087 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4046,Z7136,(R u1 Z414 1)⟩,⟨Z1317,Z4894,Z1317,Z1317⟩,⟨(R Z2343 u110 110),(R Z5572 u26 26),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u118 Z3218 118),Z6248,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4298 u86 86),Z7306,(R Z590 u44 44)⟩,⟨Z1490,(R Z5020 u36 36),Z1490,Z1490⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z5711 u36 36) u96 96),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3378,Z6547,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4534 u96 96),Z7696,(R u79 Z742 79)⟩,⟨Z1796,(R Z5154 u36 36),Z1796,Z1796⟩,⟨(R u127 Z2841 127),Z5866,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3594,(R (R Z6758 u68 68) u82 82),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z6781 u68 68),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R Z4542 u96 96),Z7720,(R u79 Z747 79)⟩,⟨Z1801,Z5168,Z1801,Z1801⟩,⟨(R u127 Z2852 127),Z5871,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,Z6972,(R u1 Z213 1)⟩,⟨Z1038,Z4753,Z1038,Z1038⟩,⟨(R u106 Z2113 106),(R Z5408 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3057 127),Z6098,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4060 u86 86),(R Z7173 u82 82),(R u1 Z424 1)⟩,⟨Z1326,Z4902,Z1326,Z1326⟩,⟨Z2352,(R Z5579 u26 26),Z2352,Z2352⟩,⟨(R u63 Z3235 63),Z6260,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4310 u86 86),Z7344,(R u108 Z604 108)⟩,⟨Z1496,Z5047,Z1496,Z1496⟩,⟨(R u49 Z2598 49),(R (R Z5716 u36 36) u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,Z6558,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R (R Z6835 u68 68) u110 110),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R Z4579 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,(R (R Z5313 u26 26) u86 86),Z1885,Z1885⟩,⟨(R u49 Z2930 49),(R Z5980 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z268,Z3858,Z7024,Z268⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4795 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5454 u36 36) u96 96),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3101,Z6140,Z3101,Z3101⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4120,(R Z7215 u82 82),(R (R Z482 u26 26) u42 42)⟩,⟨Z1361,(R (R Z4941 u86 86) u96 96),Z1361,Z1361⟩,⟨Z2454,(R Z5605 u96 96),Z2454,Z2454⟩,⟨(R u127 Z3258 127),Z6320,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4368,(R Z7440 u110 110),(R u79 Z658 79)⟩,⟨Z1536,(R Z5083 u86 86),Z1536,Z1536⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5749 u96 96),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3460,Z6619,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,Z6890,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4682,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R (R Z5341 u86 86) u96 96),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6018 u68 68),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,Z7056,(R u15 Z315 15)⟩,⟨Z1181,Z4834,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5510 u26 26) u96 96),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3137 63),(R Z6186 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4168,(R Z7237 u82 82),(R u106 Z503 106)⟩,⟨Z1401,(R Z4975 u26 26),Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z5649,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z6446,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z693,(R Z4418 u26 26),Z7587,Z693⟩,⟨(R Z1627 u24 24),(R Z5111 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z5781 u36 36),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3517,(R Z6713 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z6921,(R u65 Z129 65)⟩,⟨(R u84 Z948 84),Z4722,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z2039 40),(R (R Z5368 u86 86) u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z3008 106),Z6058,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4006 u96 96),Z7115,(R u40 Z360 40)⟩,⟨Z1267,(R Z4864 u36 36),Z1267,Z1267⟩,⟨Z2295,(R (R Z5543 u26 26) u36 36),Z2295,Z2295⟩,⟨(R Z3198 u54 54),(R (R Z6218 u82 82) u110 110),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4263 u86 86),(R (R Z7279 u82 82) u110 110),(R u79 Z555 79)⟩,⟨Z1465,(R Z5007 u96 96),Z1465,Z1465⟩,⟨Z2541,Z5684,Z2541,Z2541⟩,⟨Z3327,Z6512,Z3327,Z3327⟩⟩,⟨⟨(R Z722 u110 110),Z4500,Z7644,(R Z722 u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5140 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z5836,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,⟨Z3559,(R (R Z6744 u68 68) u110 110),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z6787 u68 68),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4548 u96 96),(R Z7763 u110 110),(R u79 Z751 79)⟩,⟨Z1811,Z5179,Z1811,Z1811⟩,⟨(R u40 Z2876 40),Z5906,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,Z6979,(R u65 Z227 65)⟩,⟨Z1065,(R Z4758 u36 36),Z1065,Z1065⟩,⟨Z2121,(R Z5413 u86 86),Z2121,Z2121⟩,⟨Z3068,(R Z6104 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),(R Z4078 u96 96),(R Z7178 u82 82),(R u65 Z440 65)⟩,⟨(R Z1335 u82 82),(R Z4910 u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5583 u26 26),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3244 63),(R Z6278 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,Z4322,Z7411,Z618⟩,⟨Z1502,Z5051,Z1502,Z1502⟩,⟨(R u113 Z2622 113),(R Z5730 u96 96),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z6567,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R Z6850 u68 68),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R Z4586 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),(R (R Z5317 u36 36) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R Z5990 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3864,Z7035,(R Z272 u38 38)⟩,⟨Z1142,(R Z4813 u26 26),Z1142,Z1142⟩,⟨(R Z2212 u44 44),(R Z5465 u36 36),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3109 108),Z6160,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z488,Z4132,(R Z7219 u82 82),Z488⟩,⟨Z1370,(R Z4949 u86 86),Z1370,Z1370⟩,⟨(R u108 Z2499 108),(R Z5612 u36 36),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3263 127),Z6338,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R (R Z4384 u26 26) u36 36),Z7447,Z671⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5087 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u84 Z2682 84),(R Z5762 u36 36),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3465,(R Z6659 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z6904 u82 82),Z88⟩,⟨(R (R Z885 u20 20) u26 26),Z4696,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 Z1980 40),(R Z5349 u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2992,(R Z6028 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),Z3943,Z7070,(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4839 u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 Z2274 108),(R Z5519 u26 26),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3152 127),(R Z6194 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4176,(R (R Z7244 u82 82) u110 110),Z512⟩,⟨Z1423,(R Z4980 u96 96),Z1423,Z1423⟩,⟨(R u113 Z2528 113),(R Z5655 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),Z6460,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z697,(R Z4428 u96 96),Z7604,Z697⟩,⟨(R Z1631 u24 24),(R Z5116 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R Z5785 u36 36),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3530,(R Z6720 u68 68),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,(R Z6928 u110 110),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),Z4732,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5372 u86 86) u96 96),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z3013,Z6066,Z3013,Z3013⟩⟩,⟨⟨(R Z374 u24 24),Z4018,Z7120,(R Z374 u24 24)⟩,⟨Z1277,Z4877,Z1277,Z1277⟩,⟨Z2303,(R (R Z5548 u26 26) u36 36),Z2303,Z2303⟩,⟨(R Z3202 u54 54),(R Z6224 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z565,(R (R Z4271 u86 86) u96 96),(R (R Z7289 u82 82) u110 110),Z565⟩,⟨Z1471,(R Z5011 u96 96),Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z5701,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z6534,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z730 15),Z4512,(R Z7656 u110 110),(R u15 Z730 15)⟩,⟨(R u102 Z1750 102),(R Z5145 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u63 Z2820 63),Z5857,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3575,(R (R Z6749 u68 68) u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z6812 u68 68),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z4560 u36 36),Z7816,(R u79 Z755 79)⟩,⟨Z1815,Z5184,Z1815,Z1815⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z5954 u68 68),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,Z6986,(R u65 Z238 65)⟩,⟨(R Z1074 u86 86),Z4765,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5417 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3080,Z6120,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z449 65),Z4092,(R Z7189 u82 82),(R u65 Z449 65)⟩,⟨(R Z1339 u82 82),Z4916,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5587 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z6292,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4338,Z7423,(R u15 Z632 15)⟩,⟨Z1509,Z5056,Z1509,Z1509⟩,⟨(R u113 Z2633 113),(R Z5741 u96 96),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R Z6588 u110 110),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z6862 u68 68),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),Z4634,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z5330 u26 26) u36 36) u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),(R Z5996 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3874,(R Z7041 u82 82),(R u102 Z286 102)⟩,⟨Z1155,(R Z4820 u26 26),Z1155,Z1155⟩,⟨(R u108 Z2219 108),Z5494,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3114 108),(R Z6170 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z495 106),Z4142,(R Z7226 u82 82),(R u106 Z495 106)⟩,⟨Z1382,(R Z4955 u96 96),Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z5616 u36 36),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z6348,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,(R Z4402 u26 26),Z7460,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5099,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2691 84),(R Z5766 u36 36),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3491,Z6670,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R Z6909 u82 82),(R u1 Z92 1)⟩,⟨(R Z889 u26 26),Z4706,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2019,(R Z5355 u86 86),Z2019,Z2019⟩,⟨Z2998,Z6040,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z340 79),Z3976,Z7081,(R u79 Z340 79)⟩,⟨Z1248,(R Z4854 u96 96),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5530 u26 26),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3163 127),(R Z6199 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4186,(R Z7249 u82 82),(R u15 Z519 15)⟩,⟨(R u84 Z1434 84),Z4987,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2532 113),(R Z5662 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R Z6480 u110 110),Z3318,Z3318⟩⟩,⟨⟨Z708,Z4468,Z7633,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5127 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z5823,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,(R Z6730 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3767,Z6938,(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4740 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,(R (R Z5379 u36 36) u86 86),Z2083,Z2083⟩,⟨(R u63 Z3030 63),Z6072,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z406,Z4036,Z7128,Z406⟩,⟨Z1286,Z4890,Z1286,Z1286⟩,⟨Z2338,(R Z5563 u26 26),Z2338,Z2338⟩,⟨(R u118 Z3212 118),Z6236,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z579,(R Z4290 u86 86),Z7296,Z579⟩,⟨Z1481,(R Z5017 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2569 113),Z5705,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z6539,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R Z4524 u96 96),Z7686,(R u15 Z735 15)⟩,⟨Z1765,(R Z5151 u36 36),Z1765,Z1765⟩,⟨(R u127 Z2834 127),Z5863,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3589,(R (R Z6754 u68 68) u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z6823 u68 68),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R Z4574 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z1852 108),Z5189,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2921 49),(R (R Z5962 u68 68) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z255,Z3847,(R Z6997 u110 110),Z255⟩,⟨Z1084,(R Z4786 u86 86),Z1084,Z1084⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5432 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3094 u44 44),Z6131,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,Z4108,(R Z7194 u82 82),Z459⟩,⟨Z1344,Z4920,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5600 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z6311,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4356,Z7433,(R u79 Z647 79)⟩,⟨Z1516,(R (R Z5077 u86 86) u96 96),Z1516,Z1516⟩,⟨Z2645,(R Z5745 u96 96),Z2645,Z2645⟩,⟨Z3454,Z6607,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,(R (R Z6878 u68 68) u110 110),(R u1 Z42 1)⟩,⟨Z811,Z4646,Z811,Z811⟩,⟨Z1923,(R (R Z5337 u26 26) u86 86),Z1923,Z1923⟩,⟨Z2965,(R (R Z6013 u68 68) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R Z7047 u82 82),(R u15 Z305 15)⟩,⟨(R u88 Z1161 88),(R Z4825 u26 26),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,Z5504,Z2229,Z2229⟩,⟨(R u63 Z3125 63),(R Z6176 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z499,(R Z4150 u36 36),(R Z7230 u82 82),Z499⟩,⟨Z1392,(R (R Z4968 u26 26) u96 96),Z1392,Z1392⟩,⟨(R u49 Z2516 49),Z5644,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3271 63),Z6416,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z689,(R Z4410 u26 26),(R Z7485 u110 110),Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5105 u26 26) u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R Z5776 u36 36),Z2700,Z2700⟩,⟨Z3498,(R Z6699 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R Z6916 u82 82),(R u1 Z104 1)⟩,⟨(R Z938 u20 20),Z4714,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2027 u104 104),(R Z5362 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3004,Z6050,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),Z3990,Z7108,(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),(R Z4858 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2285 108),(R (R Z5538 u26 26) u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3175,(R Z6204 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4258 u26 26) u86 86),(R Z7256 u82 82),(R u79 Z543 79)⟩,⟨Z1447,(R Z4992 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2536 113),(R Z5669 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,Z6494,Z3323,Z3323⟩⟩,⟨⟨Z718,Z4482,(R Z7639 u110 110),Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5135,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2790 118),Z5830,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3542,(R Z6737 u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3793,Z6960,(R u1 Z206 1)⟩,⟨Z1023,Z4748,Z1023,Z1023⟩,⟨(R Z2107 u42 42),(R Z5394 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6088 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4048,Z7144,(R u1 Z415 1)⟩,⟨Z1318,Z4897,Z1318,Z1318⟩,⟨(R Z2344 u110 110),(R Z5573 u26 26),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u118 Z3221 118),Z6250,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z594,(R Z4300 u86 86),Z7331,Z594⟩,⟨Z1491,Z5032,Z1491,Z1491⟩,⟨Z2594,(R (R Z5712 u36 36) u96 96),Z2594,Z2594⟩,⟨Z3380,Z6548,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4536 u96 96),(R Z7701 u110 110),(R u79 Z743 79)⟩,⟨Z1797,(R Z5155 u36 36),Z1797,Z1797⟩,⟨(R u127 Z2846 127),Z5867,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,(R (R (R Z6760 u68 68) u82 82) u110 110),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35905 ok35905)

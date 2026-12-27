import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s38902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 846774596413128754) (lf 57349)) (node (lf 319523) (lf 1008923975214694486) (lf 8707908135768241799218) (lf 319523)) (node (lf 14698504331) (lf 8265069188806141919290) (lf 14698504331) (lf 14698504331)) (node (lf 1076488969238724782) (lf 990899676537126980) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2885902347) (lf 3539325) (lf 1099008061383540844) (lf 2885902347)) (node (lf 1071961176664260774) (lf 837748703581650960) (lf 8707908145663846449220) (lf 1071961176664260774)) (node (lf 7852466245) (lf 1044909887320743944) (lf 7852466245) (lf 7852466245)) (node (lf 113643491687329514818043960) (lf 972892974609006674) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 79724123619464) (lf 10939727896) (lf 1062970465587003428) (lf 79724123619464)) (node (lf 4362543129) (lf 1008911876090232856) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 118760074805336) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 828737101985349640) (lf 2056431) (lf 2056431))) (node (node (lf 10478164998020038606860) (lf 1008901980485607470) (lf 891816085010481200) (lf 10478164998020038606860)) (node (lf 96718788228421268288176160) (lf 864791195288076342) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564517) (lf 990896932791222314) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 972854491231944716) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3391835) (lf 972878684514615352) (lf 1335443)) (node (lf 127005875314855) (lf 138551552344184) (lf 7969903268128231079992) (lf 127005875314855)) (node (lf 129757137682572) (lf 9298167925027583557696) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577896691) (lf 972886383981690950) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206973497100812292) (lf 13087211555) (lf 108856349163556) (lf 1206973497100812292)) (node (lf 133602945163411) (lf 8265123208911926280208) (lf 1098993765584617552) (lf 133602945163411)) (node (lf 135804250415303) (lf 860285394758287372) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315707) (lf 1062968266563772504) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 927831143905607708) (lf 7969840207837843128358) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 1135030259721961496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 12818186276) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 7748461248061741924360) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939724) (lf 963877534855512118) (lf 972886377069330480) (lf 8117414157133615939724)) (node (lf 1630403) (lf 1008919577503727694) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 6375997488) (lf 15638257863) (lf 15638257863)) (node (lf 3408175) (lf 9002893890470824935436) (lf 3408175) (lf 3408175)))) (node (node (node (lf 882786900221427845) (lf 3228003) (lf 909834886801080388) (lf 882786900221427845)) (node (lf 127555698237576) (lf 6862891436130552741904) (lf 7748515319844572790844) (lf 127555698237576)) (node (lf 999912930287337614) (lf 9298167937122211463254) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121131109) (lf 122609103142986) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 927848735286345744) (lf 101160438923300) (lf 1171471)) (node (lf 7852236837) (lf 1134992876326060056) (lf 9003074076237361938520) (lf 7852236837)) (node (lf 6510288921) (lf 1004421473555382284) (lf 6510288921) (lf 6510288921)) (node (lf 139105067245805) (lf 1099008059235991647) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642887) (lf 105564391079971) (lf 801734197529428010) (lf 14429642887)) (node (lf 35738222026781) (lf 8043564128240474112028) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714764448) (lf 115455096930340) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3350935) (lf 1098953083654373384) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 1008908582051905594) (lf 1044953867785797680) (lf 1564833)) (node (lf 15503909063) (lf 9297978763947629002798) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 891817741525762098) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 9932767268) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271623) (lf 3506545) (lf 120956211920976) (lf 13745036271623)) (node (lf 15906349197) (lf 1134999474738790416) (lf 909834882237677636) (lf 15906349197)) (node (lf 120410953375891) (lf 860288693024784392) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 122609640030288) (lf 7986798647) (lf 7986798647))) (node (node (lf 26939175854093) (lf 95668450738200) (lf 1098986069003108388) (lf 26939175854093)) (node (lf 101717107859607) (lf 981880382318559256) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 14966489136) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872510601273245884) (lf 828743704423890952) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361555) (lf 138549740724348) (lf 972875381952888880) (lf 10537361555)) (node (lf 16980123837) (lf 927827293198991388) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 860288695038050342) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 1098959682335047692) (lf 3408153) (lf 3408153))) (node (node (lf 6509830173) (lf 105561169879104) (lf 8707709977384637136946) (lf 6509830173)) (node (lf 127556637982856) (lf 8265105211006091182126) (lf 127556637982856) (lf 127556637982856)) (node (lf 1639378441399517284) (lf 882810542942093372) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293509) (lf 93468421128234) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 945853788215459890) (lf 1106053)) (node (lf 1400995) (lf 1135024764781297750) (lf 846777890384609336) (lf 1400995)) (node (lf 15906463941) (lf 1135009369001230394) (lf 15906463941) (lf 15906463941)) (node (lf 7315726385) (lf 1062957277017636932) (lf 7315726385) (lf 7315726385))) (node (node (lf 11476770955) (lf 3441023) (lf 972868784883023908) (lf 11476770955)) (node (lf 35737416622097) (lf 8043645186436697161744) (lf 1098987168514834502) (lf 35737416622097)) (node (lf 1531287651155116100) (lf 1098953083654496264) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 8389615731) (lf 1044950569250971730) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 138551552344088) (lf 1099008059235991588) (lf 1204243)) (node (lf 106115288719529) (lf 981897974504865816) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709890977949) (lf 120956211945564) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 972852292208689160) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 95665565229102) (lf 990895278289027120) (lf 121506572230805)) (node (lf 141300197695649) (lf 864793394311331898) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638241477) (lf 105015306240048) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 7231925394598193938444) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3277149) (lf 1098979474081218616) (lf 872488965)) (node (lf 8486322024707362447522) (lf 819734300642705424) (lf 990893079265935416) (lf 8486322024707362447522)) (node (lf 44535523139655) (lf 963883578008715342) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 1004423676470984774) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720907) (lf 878287698908119056) (lf 120952453464100) (lf 86321394720907)) (node (lf 1089971177395601554) (lf 9298167898639304491024) (lf 1062970465587003472) (lf 1089971177395601554)) (node (lf 8191327264458147414166) (lf 882782499154460684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 1099000919121363032) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 981874339434151964) (lf 8560172046994641551398) (lf 85771907383428)) (node (lf 103916399648939) (lf 837761900137103388) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 122607492284452) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 8707691939896383438856) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 100066497855542) (lf 972888576092618800) (lf 270359)) (node (lf 1459221259480481796) (lf 117659019444310) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 118753631862832) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 1098955282677628940) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 990899680093896772) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 8043483056850111528976) (lf 990895278289190972) (lf 10994736874783047434250)) (node (lf 6510223439) (lf 1135030259722158176) (lf 6510223439) (lf 6510223439)) (node (lf 138554908754148) (lf 990902981514461258) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301985295) (lf 981891930814890000) (lf 1044936275599491108) (lf 5301985295)) (node (lf 1387172460931514404) (lf 105564391079960) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 15034163414) (lf 1044912086343999500) (lf 15034163414) (lf 15034163414)) (node (lf 141304224719069) (lf 6567671468958578475016) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345598984) (lf 113260973285454) (lf 7969840210036866383914) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 8043600157037493141532) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 122610042732580) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 9002983960264349253640) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 1135009371618508858) (lf 1062977062656868400) (lf 1564827)) (node (lf 14564253893) (lf 8264979110216524578862) (lf 14564253893) (lf 14564253893)) (node (lf 16040960235) (lf 972882534818578482) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 127553281785892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188963496369373188) (lf 3408249) (lf 972892978165776466) (lf 1188963496369373188)) (node (lf 129754989936780) (lf 7895990169053459496976) (lf 972885277557784644) (lf 129754989936780)) (node (lf 981902380672499858) (lf 909801897895477256) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 120959097602128) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361882121) (lf 102265520603160) (lf 118753162035236) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 837769590141796376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 105015978131516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 972858892500008968) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 837765199141748782) (lf 846777889042399280) (lf 12550627475)) (node (lf 532543) (lf 1008892086491807772) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 76971182948364) (lf 3375389) (lf 3375389))) (node (node (lf 4362346513) (lf 963883580894396494) (lf 8707746006181656166450) (lf 4362346513)) (node (lf 1663051) (lf 981880384332185646) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 1004421476776607804) (lf 1941733) (lf 1941733)) (node (lf 3227975) (lf 103364025614384) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1062947378527305778) (lf 1597573)) (node (lf 56628003266567) (lf 119859854639194) (lf 7969876246530466807864) (lf 56628003266567)) (node (lf 15906463885) (lf 927847084408291392) (lf 15906463885) (lf 15906463885)) (node (lf 7047094321) (lf 1098986069003329604) (lf 7047094321) (lf 7047094321))) (node (node (lf 13624369291) (lf 89619861889040) (lf 828755793682972708) (lf 13624369291)) (node (lf 1369129474381430800) (lf 7896134284241535614992) (lf 945866977925791818) (lf 1369129474381430800)) (node (lf 48934106488855) (lf 122605479755788) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255332411) (lf 1098993765584724050) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013707411) (lf 107213659275292) (lf 91264834207782) (lf 12013707411)) (node (lf 105565532897448) (lf 981902372551442456) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101304989) (lf 129755191083116) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 6789203534629336137736) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638221) (lf 1135014320159031342) (lf 107757508788272) (lf 103914654638221)) (node (lf 1153027620231151776) (lf 102265856655418) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1099008067021611204) (lf 107758515421232) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3309863) (lf 9002812825677532119052) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 103364025778236) (lf 4630618117)) (node (lf 101716168335497) (lf 963849490866044944) (lf 8707809059874974351416) (lf 101716168335497)) (node (lf 43435743043599) (lf 9298140911126400680014) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 1062958370959122502) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155211) (lf 878297594512916496) (lf 828760191729549348) (lf 1155211)) (node (lf 3825623077) (lf 819740897712504856) (lf 1099008059235991632) (lf 3825623077)) (node (lf 1777753) (lf 1004413776973873164) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 1062972122370768988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910023) (lf 89620667629596) (lf 801734195516145706) (lf 1677910023)) (node (lf 138001260109995) (lf 1008898685977493532) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537232) (lf 122608700391460) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162371) (lf 882780299124572168) (lf 3162371) (lf 3162371))) (node (node (lf 516123) (lf 864793393975787578) (lf 118753162035248) (lf 516123)) (node (lf 56630687948871) (lf 123156577583200) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 127550328922160) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 91269397528612) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 945864783331737670) (lf 13355786375)) (node (lf 15772016811) (lf 783718703803252752) (lf 8560262131081817030716) (lf 15772016811)) (node (lf 1513262256791076880) (lf 1004379691844468744) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16913440996) (lf 1044946171204460618) (lf 16913440996) (lf 16913440996))) (node (node (lf 13892722831) (lf 107212048367632) (lf 103359462211620) (lf 13892722831)) (node (lf 65424633159703) (lf 123156577386520) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 1099000914021089292) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664527037) (lf 7969624018563054534664) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84628054252200188107210760) (lf 123156577386531) (lf 972870983906623530) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 9297996768450533867548) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 127556167467044) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 81373256089612) (lf 3244301) (lf 3244301))) (node (node (lf 1826967) (lf 963875884313002048) (lf 7231952437086679138354) (lf 1826967)) (node (lf 14564253833) (lf 7896071250339426730030) (lf 14564253833) (lf 14564253833)) (node (lf 16040943819) (lf 1098983324385181746) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 846767999343362086) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11342520455) (lf 3539321) (lf 990910675210174552) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 6863008529720864587792) (lf 1098986069003206724) (lf 91277957943850287122169870)) (node (lf 6241853523) (lf 945830694914506760) (lf 6241853523) (lf 6241853523)) (node (lf 66528440295513) (lf 127550328922192) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44533509529617) (lf 113260637044760) (lf 134148203872292) (lf 44533509529617)) (node (lf 9076653868811560468630) (lf 1135007169977434136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 108861584040006) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 74770012209160) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 878307492130979886) (lf 101160438923312) (lf 14698373275)) (node (lf 1581247) (lf 837765199477293102) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 1099000915765919782) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 1098955282677268492) (lf 3490077) (lf 3490077))) (node (node (lf 12953329821) (lf 1008919577168183374) (lf 945853783786258482) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 864791192066850870) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 909391) (lf 909834889686761540) (lf 909391) (lf 909391)) (node (lf 3162443) (lf 9932767280) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 891813891221798968) (lf 1597575)) (node (lf 100617059377319) (lf 123158389522528) (lf 891813886658396216) (lf 100617059377319)) (node (lf 15906611341) (lf 963875881427320896) (lf 15906611341) (lf 15906611341)) (node (lf 1990771) (lf 108858027147334) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 117660831105059) (lf 97859890708516) (lf 15944059559947)) (node (lf 7718002739) (lf 9298086833846011674640) (lf 9002956974950468698186) (lf 7718002739)) (node (lf 103366625961301253300994070) (lf 1004393985764278284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599019) (lf 1004423677678944344) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 6936777503711955402790) (lf 12013756563)) (node (lf 32439015923739) (lf 1008926169741606936) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 134155385077876) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 9002812823478508863496) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730829) (lf 878307492667850806) (lf 1044942872669356080) (lf 121508719730829)) (node (lf 581699) (lf 981890283158061120) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 111063492804656) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 9002839847275296391180) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 1044938477575929916) (lf 13221568645)) (node (lf 101166412513416) (lf 1134986279256260624) (lf 9003002001051137835064) (lf 101166412513416)) (node (lf 113813078204559) (lf 8265123247394833252438) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566579) (lf 1098987168514957382) (lf 8389566579) (lf 8389566579))) (node (node (lf 1187981) (lf 878304191582781456) (lf 972875381952888868) (lf 1187981)) (node (lf 7852154917) (lf 963856087935844376) (lf 9003074072938827055186) (lf 7852154917)) (node (lf 66526963769431) (lf 945832893937762316) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658419772) (lf 1062977068226936936) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 95668787241006) (lf 972870983906361386) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 6862972507520915324956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471083827036192) (lf 12818448420) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3285391) (lf 9002893888271801679880) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 963872585778118714) (lf 134148203872304) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 7084369475098456277038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 134148203995184) (lf 15638257833) (lf 15638257833)) (node (lf 3408183) (lf 101165002326052) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 945866982354993226) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 927833891879370768) (lf 891820483728162884) (lf 8633913991695749628042)) (node (lf 63227757748243) (lf 74773166325768) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 1098989367538212938) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 11274575896) (lf 945863679390810148) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 837765192095219736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 105014501736486) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131196) (lf 81372987555848) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959660571) (lf 11275272227) (lf 846774590507466800) (lf 3959660571)) (node (lf 12685107357) (lf 9298023790048298139676) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 134153237332004) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 945837295004172300) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 1008911880586788928) (lf 7231970451485188653106) (lf 1318945)) (node (lf 15637979273) (lf 9298023799943902789678) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 882810542673657912) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 972868788909965350) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756683911430455428) (lf 3391869) (lf 1062970468271489116) (lf 756683911430455428)) (node (lf 131403384971431) (lf 819734305072136208) (lf 8117540277710028996676) (lf 131403384971431)) (node (lf 7852499027) (lf 1004421473286946824) (lf 7852499027) (lf 7852499027)) (node (lf 66527500640313) (lf 134153237332048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 79724190736521) (lf 119857706909720) (lf 990910671452045348) (lf 79724190736521)) (node (lf 8120639543) (lf 1135009369000722456) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 9932890192) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 74772159692808) (lf 2105583) (lf 2105583))) (node (node (lf 10478020867438799962124) (lf 981880387217866798) (lf 1044936275599491120) (lf 10478020867438799962124)) (node (lf 1581121) (lf 981880387553411118) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 882810541734133802) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 846753699786522636) (lf 3440927) (lf 3440927))) (node (node (lf 15101075617) (lf 1135020366734786638) (lf 1062947375842721842) (lf 15101075617)) (node (lf 14698537163) (lf 1135007169977974838) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 122608700489796) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 127553281785904) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 882803393432158258) (lf 90117)) (node (lf 352291) (lf 1008923977362178134) (lf 9003056040948131495986) (lf 352291)) (node (lf 129207314768011) (lf 9298086856935755857978) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449976937) (lf 1004423676336767044) (lf 7449976937) (lf 7449976937))) (node (node (lf 5033517067) (lf 3359103) (lf 91262686642212) (lf 5033517067)) (node (lf 1071961176664260750) (lf 9297996761853464100880) (lf 9003056050843736145988) (lf 1071961176664260750)) (node (lf 7852499013) (lf 1062924286098661384) (lf 7852499013) (lf 7852499013)) (node (lf 113643749955258445145505848) (lf 1004421478253002834) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87970662170764) (lf 8053612568) (lf 1098999263142838308) (lf 87970662170764)) (node (lf 8120705081) (lf 105561169854488) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 118757188690008) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056415) (lf 846751500763267080) (lf 2056415) (lf 2056415))) (node (node (lf 10478164998020239958028) (lf 1008913530592428078) (lf 909830483788398640) (lf 10478164998020239958028)) (node (lf 96718788228421268019740704) (lf 963870387090407478) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6778560549) (lf 1004423674591936554) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 990868890009862156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3440987) (lf 990893083024130104) (lf 1597587)) (node (lf 127004935774343) (lf 702640708586242064) (lf 9002920936257845018680) (lf 127004935774343)) (node (lf 1062970471896088716) (lf 1135012667536113728) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846332147) (lf 972886377539240006) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930122) (lf 89619861536784) (lf 111055640854564) (lf 1206980094371930122)) (node (lf 133603213598867) (lf 981863891657768976) (lf 1044953867785797712) (lf 133603213598867)) (node (lf 119311441649815) (lf 1004400582834143244) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 1062972122102333528) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 927848736091652124) (lf 9002857875967457067046) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 138546787581976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 6375735332) (lf 1843423) (lf 1843423)) (node (lf 1056865) (lf 7969822176946659196936) (lf 1056865) (lf 1056865))) (node (node (lf 8117414155484147122316) (lf 981891933365026870) (lf 1062958370958917680) (lf 8117414155484147122316)) (node (lf 1663171) (lf 113260972933198) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 14965932080) (lf 15638257831) (lf 15638257831)) (node (lf 3440943) (lf 972854491232206860) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3309923) (lf 107762072289348) (lf 1105927)) (node (lf 1400875) (lf 7084252365015470014480) (lf 7969876248729490063420) (lf 1400875)) (node (lf 1071978770998050958) (lf 1135024762164019286) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 991349) (lf 1004418179181199434) (lf 991349) (lf 991349))) (node (node (lf 1140973579) (lf 963859940119330832) (lf 945857082320945188) (lf 1140973579)) (node (lf 1387141674337452068) (lf 95668786282520) (lf 9003074085033454960744) (lf 1387141674337452068)) (node (lf 8120901657) (lf 990868890211549196) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 1099008066416705644) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 105564391891008) (lf 7231952432688632627242) (lf 14429905047)) (node (lf 68723839311931) (lf 8264925057125391384604) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005191840) (lf 122609640030244) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178761) (lf 7969939270536971042824) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 1008913531397734458) (lf 1062968266563715120) (lf 1826977)) (node (lf 14430036103) (lf 7084387489496965791790) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 105015306485810) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 115458653700132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271621) (lf 3539313) (lf 127553281785936) (lf 13745036271621)) (node (lf 12617859212) (lf 6715398548333900709904) (lf 7969903274725300846660) (lf 12617859212)) (node (lf 133605092909203) (lf 882810539452432392) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 118760074313808) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361898509) (lf 100059182293016) (lf 972886377069330468) (lf 44531361898509)) (node (lf 135802102669479) (lf 1008901980485435416) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 105015307042866) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 882786899952435208) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 138551552704636) (lf 1044932977064558640) (lf 10537361547)) (node (lf 139101174472861) (lf 8043744272225569259548) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 1004410480183771174) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 76969035464716) (lf 3424537) (lf 3424537))) (node (node (lf 2214797329) (lf 107215269593152) (lf 9002857882564526833714) (lf 2214797329)) (node (lf 1044953874094915720) (lf 963865985822670894) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16980484331) (lf 105015977574460) (lf 16980484331) (lf 16980484331)) (node (lf 3342661) (lf 1044928581971279914) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 972875385979732018) (lf 1138821)) (node (lf 1466531) (lf 1135024766928781398) (lf 7969840217733447778360) (lf 1466531)) (node (lf 13624713357) (lf 7896134310629814681664) (lf 13624713357) (lf 13624713357)) (node (lf 8657936465) (lf 1062957271447494724) (lf 8657936465) (lf 8657936465))) (node (node (lf 13624254603) (lf 3473791) (lf 1044926379994693668) (lf 13624254603)) (node (lf 4362477615) (lf 8265006115321614434320) (lf 9002956972751445442630) (lf 4362477615)) (node (lf 1761367) (lf 1099000913752653832) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1044957723190165586) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 92369446002716) (lf 801731996492890150) (lf 5570453523)) (node (lf 105565532897448) (lf 1008919572671741976) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353243) (lf 122610311659612) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 990866690986606600) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 107214061633582) (lf 1044938474622779440) (lf 88521223348365)) (node (lf 869299194305118368) (lf 927843789094633530) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443613413) (lf 105015708942384) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 801717704855011340) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3342685) (lf 882808890990297148) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 837748699420622864) (lf 1044936275599687736) (lf 8486285992611741450374)) (node (lf 61028331806795) (lf 9298122896727891165262) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880243) (lf 1044943978019749958) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940491) (lf 92369916657680) (lf 127550328537124) (lf 9731940491)) (node (lf 1089973376418857106) (lf 1134986279257047056) (lf 1098999263142838352) (lf 1089973376418857106)) (node (lf 9076798002144061571222) (lf 1004410478438940684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1044956066809110620) (lf 2072701) (lf 2072701))) (node (node (lf 10470203524) (lf 981891931620196380) (lf 8707755006783841157158) (lf 10470203524)) (node (lf 103916399648923) (lf 864783497901375516) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 105015708942372) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 9002839845076273135624) (lf 17249050817) (lf 17249050817))) (node (node (lf 778273) (lf 107214598504502) (lf 1062960569982206000) (lf 778273)) (node (lf 1876165) (lf 1135024765116842070) (lf 1876165) (lf 1876165)) (node (lf 16577781927) (lf 120959097602096) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 8560262104693537964044) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 1044942875622441028) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 8264843985735028801552) (lf 1044938474622943292) (lf 10994736881380117200906)) (node (lf 53331750412305) (lf 127556167467103) (lf 53331750412305) (lf 53331750412305)) (node (lf 16913441010) (lf 990902975072010314) (lf 16913441010) (lf 16913441010))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 1062950674377408548) (lf 9731956875)) (node (lf 1499191) (lf 113260972589080) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1062926485121916940) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 6789032397843495747592) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330573015638421454856) (lf 113262785265742) (lf 9002857878166480322602) (lf 10330573015638421454856)) (node (lf 4362575901) (lf 819740902141902876) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 120959097602084) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 8707908112678497615880) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 1135014320964337722) (lf 1099005860212703280) (lf 1826971)) (node (lf 15637995717) (lf 837765196256067630) (lf 15637995717) (lf 15637995717)) (node (lf 16846266603) (lf 1004421476105519154) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 129752305074212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496839159814) (lf 3424633) (lf 990907376675291218) (lf 1188963496839159814)) (node (lf 15839232140) (lf 8264925050528321617936) (lf 990899676335702084) (lf 15839232140)) (node (lf 1089988771729391762) (lf 1004413776705437704) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 120952655151184) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398541) (lf 107214866432024) (lf 120952453726244) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 864791188308672536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 107764958527556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 990873291009523720) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 864786790262095907) (lf 882806686598234160) (lf 14698111123)) (node (lf 516155) (lf 9298167905236374257692) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1004421475300212774) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 972854491231846412) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 963883583041880142) (lf 9002893911361545863218) (lf 6509830161)) (node (lf 58829979639883) (lf 1008901982096457774) (lf 58829979639883) (lf 58829979639883)) (node (lf 2072813) (lf 891820491177246788) (lf 2072813) (lf 2072813)) (node (lf 3260743) (lf 107762072191024) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1098976175546335282) (lf 1138823)) (node (lf 10846928735012479320070) (lf 1135026963804553306) (lf 8560172056890246201400) (lf 10846928735012479320070)) (node (lf 15906611397) (lf 9298086860234290741312) (lf 15906611397) (lf 15906611397)) (node (lf 13577380159482921549904) (lf 1099000917779185732) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 13624500363) (lf 11275624515) (lf 846770192460890148) (lf 13624500363)) (node (lf 1466419) (lf 8043708236831480463376) (lf 972888576092667978) (lf 1466419)) (node (lf 65426781003847) (lf 105012755988492) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255266875) (lf 1099000918718709842) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161191059) (lf 783715955829489692) (lf 972868784883105830) (lf 14161191059)) (node (lf 12886417576) (lf 1008923970718318616) (lf 12886417576) (lf 12886417576)) (node (lf 139103322218653) (lf 129752305074271) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 7231925392399170682888) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 837769597188259894) (lf 945863679390810160) (lf 103914386137229)) (node (lf 1153027620231119008) (lf 1135009371954053178) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 122608700391472) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 7231952416195958210572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 945859285773598780) (lf 4630814725)) (node (lf 128105521160359) (lf 981863889643962384) (lf 8560262128882793775160) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 1008919574282502222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 1062972120894373958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940485) (lf 819744752043212816) (lf 846774590507466788) (lf 9731940485)) (node (lf 7852204083) (lf 837755296490422296) (lf 8117540285406610391122) (lf 7852204083)) (node (lf 6510288983) (lf 105012756348940) (lf 6510288983) (lf 6510288983)) (node (lf 68727329235005) (lf 1098999268176199772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 107212853674012) (lf 828755793683021866) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 92369446699036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106389051217826615441096736) (lf 108858027065380) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3187075) (lf 7748515291257270468616) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 878307492936286266) (lf 120952453726256) (lf 778267)) (node (lf 12027736550504854511682) (lf 1135030262674980960) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8121032807) (lf 129755190755376) (lf 8121032807) (lf 8121032807)) (node (lf 3424565) (lf 93468420816932) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 972886381096009798) (lf 11208351879)) (node (lf 12550758539) (lf 819747500822282256) (lf 9002983988851651575868) (lf 12550758539)) (node (lf 1728595) (lf 105013293678600) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1062960569982378058) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 972880879511109668) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 11275272216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072694859) (lf 12819005476) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664395965) (lf 8559919828922833928200) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330573028833030774792) (lf 123156577935456) (lf 8707836073776157229098) (lf 10330573028833030774792)) (node (lf 12953559227) (lf 7600923335263932383260) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 127550328922148) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 828743704692326412) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 963877535526600768) (lf 828760193340211250) (lf 1564815)) (node (lf 15637995657) (lf 8043645202929371578414) (lf 15637995657) (lf 15637995657)) (node (lf 16040943787) (lf 1099000916571226162) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 882796796362391590) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9731907717) (lf 3187075) (lf 1062968269248233560) (lf 9731907717)) (node (lf 91277957943850287122137102) (lf 7084369458605781860368) (lf 7969939303522319876164) (lf 91277957943850287122137102)) (node (lf 5973368901) (lf 1004418174752014344) (lf 5973368901) (lf 5973368901)) (node (lf 66528306077785) (lf 129755190755408) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 82208726765350394861289480) (lf 113262784528408) (lf 972892974139195428) (lf 82208726765350394861289480)) (node (lf 1515577) (lf 864793387331960856) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 122608835264582) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 801715503818375176) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 927848737299611694) (lf 945857082320945200) (lf 8043618171440365453450)) (node (lf 1564859) (lf 864786797241565230) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 105014769352746) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 747674507178983436) (lf 3522845) (lf 3522845))) (node (node (lf 15100813469) (lf 1008919579315667022) (lf 972875381953134642) (lf 15100813469)) (node (lf 12175328513094792527882) (lf 9298023804341949300790) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 909359) (lf 909834883244310596) (lf 909359) (lf 909359)) (node (lf 3195211) (lf 115458653700144) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 909828289731313720) (lf 1204363)) (node (lf 96218610196615) (lf 1135030262339436640) (lf 7969885253729721565240) (lf 96218610196615)) (node (lf 129757137682628) (lf 8265123235300205346880) (lf 129757137682628) (lf 129757137682628)) (node (lf 7986896979) (lf 122608834707526) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944059559941) (lf 117658683621443) (lf 101158828245028) (lf 15944059559941)) (node (lf 63225878437907) (lf 8265105194513416765456) (lf 8560262138778398425162) (lf 63225878437907)) (node (lf 103367511432038939215151126) (lf 860280996711710732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 1044953867785855064) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 878304192388087836) (lf 9002812839971183280166) (lf 14161240211)) (node (lf 67623924949035) (lf 119854821228568) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 105014500835364) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 6936804508817045258248) (lf 8658067521) (lf 8658067521))) (node (node (lf 6936696433977169445004) (lf 927841589735833654) (lf 1062957271447273520) (lf 6936696433977169445004)) (node (lf 614467) (lf 1008911880922333248) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 111057050353712) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 846753701128798220) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 1062952876085444668) (lf 10000375941)) (node (lf 127555698237606) (lf 756690508969115664) (lf 8707908139066776682552) (lf 127555698237606)) (node (lf 131405532717199) (lf 981902374564741206) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389599349) (lf 1099000917913403462) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537246853) (lf 864780748316999696) (lf 1098976173398310948) (lf 10537246853)) (node (lf 4094107685) (lf 981870486713761816) (lf 9003002018643323879512) (lf 4094107685)) (node (lf 53332287348761) (lf 1004418175020449804) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672658288700) (lf 1062977062656868447) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 107214062026798) (lf 1098971775351783466) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 7084333436405832597532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474265) (lf 6375997476) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293443) (lf 972852292208951304) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 963877535123947578) (lf 972892974139195440) (lf 1319067)) (node (lf 14430101703) (lf 7896026214343152943150) (lf 14430101703) (lf 14430101703)) (node (lf 15638241449) (lf 1004403883919212594) (lf 15638241449) (lf 15638241449)) (node (lf 3424567) (lf 103364025614372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 1098989369685868618) (lf 13356032135)) (node (lf 12684976269) (lf 963862688898400272) (lf 7969885260326791331908) (lf 12684976269)) (node (lf 63228026183699) (lf 860280996443275272) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147447) (lf 1099000918181838922) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 11275624472) (lf 972885277557686308) (lf 13892968591)) (node (lf 101717107957927) (lf 864786790262095896) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 105014770171946) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 765693309640589320) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107144219) (lf 11275624568) (lf 882803388063301680) (lf 6107144219)) (node (lf 16980091067) (lf 7896134290838605381660) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 134148203995172) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 972858892768444428) (lf 3490065) (lf 3490065))) (node (node (lf 2214830105) (lf 1008913531800387648) (lf 846774591849726002) (lf 2214830105)) (node (lf 15638143113) (lf 8265069182209072152622) (lf 15638143113) (lf 15638143113)) (node (lf 1941613) (lf 945860937456959544) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 1098969578476568614) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3416479) (lf 1098999265290518620) (lf 1138699)) (node (lf 131403384971407) (lf 9297978747454954586128) (lf 8707836088069808390212) (lf 131403384971407)) (node (lf 7852417093) (lf 990866691188293640) (lf 7852417093) (lf 7852417093)) (node (lf 113643749955258445950943320) (lf 134148203995216) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88520417976457) (lf 119859854393368) (lf 1044953867785797668) (lf 88520417976457)) (node (lf 35737953558553) (lf 927847081589604376) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 14966489168) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 1062924286098178056) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875817996) (lf 981891932828155950) (lf 1062950674377408560) (lf 10478164982626875817996)) (node (lf 96716463925156082222497824) (lf 1008901985317683246) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693637) (lf 891817740988891178) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 882782497342357516) (lf 3473695) (lf 3473695))) (node (node (lf 1008911880453062800) (lf 1135020368882270286) (lf 1098976173398556722) (lf 1008911880453062800)) (node (lf 15772278987) (lf 7600923351756606799930) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 945863680263340100) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 129752305074224) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 891810592686915634) (lf 90119)) (node (lf 417827) (lf 117658683899990) (lf 9003074055346641010738) (lf 417827)) (node (lf 8634058124478159274122) (lf 8043744288718243676218) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449944113) (lf 1044942878508122180) (lf 7449944113) (lf 7449944113))) (node (node (lf 9597722763) (lf 3383707) (lf 846767993437601828) (lf 9597722763)) (node (lf 1071961176664227982) (lf 7600923328666862616592) (lf 9003074065242245660740) (lf 1071961176664227982)) (node (lf 1531274456747098180) (lf 1062972116733624328) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 113643749955257345633878072) (lf 990907373118521426) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87970662170760) (lf 13087211544) (lf 1062977062656868388) (lf 87970662170760)) (node (lf 8120639513) (lf 1135012667535654936) (lf 8120639513) (lf 8120639513)) (node (lf 15101305051) (lf 122610043224152) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 882780298319101960) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 95665565057059) (lf 103359462211632) (lf 86322065875085)) (node (lf 106115557171361) (lf 1008906383364194358) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906709733) (lf 1044940128319766570) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 1062926485121531916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 1044936278552674360) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 92368640606224) (lf 945857082321141816) (lf 100617059360903)) (node (lf 129757137633420) (lf 8043744299713359953998) (lf 129757137633420) (lf 129757137633420)) (node (lf 16443662547) (lf 1004421477447696454) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206980094170578948) (lf 107212047581200) (lf 5369102372) (lf 1206980094170578948)) (node (lf 837769598262853778) (lf 9298140877041540218896) (lf 1062968266563715152) (lf 837769598262853778)) (node (lf 118211661586583) (lf 860288693293219852) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 1098997069152944216) (lf 16846250171) (lf 16846250171))) (node (node (lf 10470203538) (lf 963859940924637212) (lf 882796791798988838) (lf 10470203538)) (node (lf 94905178124558541550600218) (lf 783718704608559132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 14965669924) (lf 1827035) (lf 1827035)) (node (lf 1056833) (lf 8117396129536604045320) (lf 1056833) (lf 1056833))) (node (node (lf 8117414157133615890572) (lf 1008906383028650038) (lf 1098987168514752560) (lf 8117414157133615890572)) (node (lf 1728707) (lf 1135020367070330958) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 115455096930352) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 1044912086343876620) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 945863683820109892) (lf 2617319431)) (node (lf 58827831894059) (lf 7600761199080276983824) (lf 9002893916859104002108) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 1008926171352268890) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1024117) (lf 972888576562495562) (lf 1024117) (lf 1024117))) (node (node (lf 3154255887) (lf 963877532305375248) (lf 972878680487821348) (lf 3154255887)) (node (lf 1387172460931514418) (lf 100066832859160) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 66526963769369) (lf 1004423672578670604) (lf 66526963769369) (lf 66526963769369)) (node (lf 139105067180221) (lf 666609719791681544) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 48930482233353) (lf 105564391104576) (lf 7969822195638356869162) (lf 48930482233353)) (node (lf 4094124061) (lf 783712105122873372) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564941984) (lf 118760074313764) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 9002956938666584981512) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 102265521111098) (lf 1098997064119550000) (lf 1269911)) (node (lf 118211393151111) (lf 7896044228741662457902) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266859) (lf 97862910869554) (lf 8255266859) (lf 8255266859)) (node (lf 3440955) (lf 118757188632612) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 129752305074256) (lf 9739988966106397196292)) (node (lf 15839232170) (lf 6862972500923845558288) (lf 8117477227315245695044) (lf 15839232170)) (node (lf 133605361344659) (lf 882780300131205128) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 118753631862864) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175854089) (lf 100066497314840) (lf 972888576092618788) (lf 26939175854089)) (node (lf 100617327796375) (lf 95665565057048) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 122607493087282) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 81372987916296) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 819750800632234030) (lf 1062947375842476080) (lf 12550643867)) (node (lf 16980091037) (lf 8265123215508996046876) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 1004411579695415334) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 828739301008506892) (lf 3490073) (lf 3490073))) (node (node (lf 4362346521) (lf 1135012670153392192) (lf 882803388868755506) (lf 4362346521)) (node (lf 127557845958792) (lf 9298122879135705120814) (lf 127557845958792) (lf 127557845958792)) (node (lf 1941739) (lf 1004418178241675324) (lf 1941739) (lf 1941739)) (node (lf 3162439) (lf 97866467393584) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 990889784489246770) (lf 1204357)) (node (lf 1315106069256880132) (lf 1008926174237950042) (lf 9002857885863061717048) (lf 1315106069256880132)) (node (lf 15906611403) (lf 8043708263219759530048) (lf 15906611403) (lf 15906611403)) (node (lf 8657936433) (lf 1062972120760156228) (lf 8657936433) (lf 8657936433))) (node (node (lf 11476787339) (lf 3506559) (lf 1098969576328445988) (lf 11476787339)) (node (lf 3288719377) (lf 864770301345923088) (lf 8560262136579375169606) (lf 3288719377)) (node (lf 48934106587207) (lf 105013293711372) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 1062964968028889170) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 92369916755996) (lf 828753594659766310) (lf 10134659219)) (node (lf 12886417590) (lf 113257751363608) (lf 12886417590) (lf 12886417590)) (node (lf 14832853149) (lf 127553281785951) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 1062924286098276360) (lf 1958111) (lf 1958111))) (node (node (lf 103914654638229) (lf 1135002771930857507) (lf 1062952873400696880) (lf 103914654638229)) (node (lf 1153027620231151800) (lf 963872586113663034) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 105015977410608) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 8117369110137863028748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 891816090245054524) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 864770297587499024) (lf 1062950674377605176) (lf 8486322021408760414342)) (node (lf 61028331806791) (lf 8265123242996786741326) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846315731) (lf 1044943972181205062) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 107213659176976) (lf 129749620228132) (lf 9731940491)) (node (lf 8929061901273685835922) (lf 92369445945368) (lf 1062977062656868432) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 891789698409218060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732019293) (lf 1062970471157170268) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 972868784883367974) (lf 1237015)) (node (lf 138001394393267) (lf 927833892684677148) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555800657) (lf 105015977410596) (lf 53332555800657) (lf 53332555800657)) (node (lf 17248821441) (lf 846751502105542664) (lf 17248821441) (lf 17248821441))) (node (node (lf 221207) (lf 1135007172595253302) (lf 1098989367538040880) (lf 221207)) (node (lf 1613957) (lf 1008926174573494362) (lf 1613957) (lf 1613957)) (node (lf 15503777959) (lf 122610311200816) (lf 15503777959) (lf 15503777959)) (node (lf 3309873) (lf 9003001976861882023948) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 1062957274131955780) (lf 10134560903)) (node (lf 12550791339) (lf 702640714760290320) (lf 1062952873400860732) (lf 12550791339)) (node (lf 5436465169) (lf 860264503768612872) (lf 5436465169) (lf 5436465169)) (node (lf 16443654372) (lf 1004423676739420234) (lf 16443654372) (lf 16443654372))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 1098979471933243428) (lf 9731956871)) (node (lf 30239992635415) (lf 117659019165720) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 1098983321835044876) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 6936606350433440595976) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330573028833030774806) (lf 117660831776854) (lf 882798990822244394) (lf 10330573028833030774806)) (node (lf 8389140541) (lf 7084387479601361141788) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 120952655151140) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 9003074032256896827400) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 927847087293972544) (lf 1099008059235991600) (lf 1237135)) (node (lf 13356277897) (lf 9297996778346138517550) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 990896933328093234) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 134150351650852) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188963496839159812) (lf 3449251) (lf 1044950572203835474) (lf 1188963496839159812)) (node (lf 1433647) (lf 783705508053106704) (lf 1044942872669454404) (lf 1433647)) (node (lf 1089990970752647314) (lf 105012487913480) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 122610311200848) (lf 16577650871) (lf 16577650871))) (node (node (lf 26940249612297) (lf 105564055535640) (lf 127550328799268) (lf 26940249612297)) (node (lf 9076653869361651925142) (lf 1008906378532012056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 107762072412228) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 1062930885047582728) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 864786796906020910) (lf 891813885987192880) (lf 12550627467)) (node (lf 516151) (lf 1134992876326813724) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 990868890009763852) (lf 3440925) (lf 3440925))) (node (node (lf 6510092321) (lf 981897979403911246) (lf 9002902918560800620594) (lf 6510092321)) (node (lf 50033081278475) (lf 9298167915131978907694) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 891820484734795844) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 108861583835184) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 846777894948012088) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1135026965952036954) (lf 8707746009480191049784) (lf 10847144907794593103878)) (node (lf 14832672909) (lf 8043744292016778559552) (lf 14832672909) (lf 14832672909)) (node (lf 13577380159482921353264) (lf 909835982755938374) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 7453250302387237781643) (lf 107215269134371) (lf 93463857414180) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 8265069165716397735952) (lf 1098989367538090058) (lf 3959873587)) (node (lf 65426780905495) (lf 76972189581324) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255135803) (lf 990910678095855704) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 1062940778772693030) (lf 12013723795)) (node (lf 1531963) (lf 117655797940248) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 134153237594228) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 801715505831755784) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 878304194132918326) (lf 972885277557686320) (lf 121506572181645)) (node (lf 1597507) (lf 927847087629516864) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 108864469516336) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 7305739392490930634764) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 972880883537870908) (lf 9463472261)) (node (lf 128104447402121) (lf 1008885487810838544) (lf 8707836081472738623544) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 9298167932724164952142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 1098987168514752575) (lf 2007157) (lf 2007157))) (node (node (lf 10537279629) (lf 878301992559493136) (lf 882803388063301668) (lf 10537279629)) (node (lf 4094058533) (lf 864776894657298456) (lf 9002984000946279481426) (lf 4094058533)) (node (lf 8120901719) (lf 76972189941772) (lf 8120901719) (lf 8120901719)) (node (lf 68726792364093) (lf 1098999263142862940) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 846770192460939306) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 1134999475544096796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 111057050353700) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195139) (lf 7969876220142187741192) (lf 3195139) (lf 3195139))) (node (node (lf 188431) (lf 927843788759089210) (lf 127550328799280) (lf 188431)) (node (lf 12027664488512300269574) (lf 138549740404856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121032805) (lf 129749620613168) (lf 8121032805) (lf 8121032805)) (node (lf 3522869) (lf 9932505124) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 3342701) (lf 1098987170662613062) (lf 13355835527)) (node (lf 15772115115) (lf 837761899331797008) (lf 9003002003250161090620) (lf 15772115115)) (node (lf 6107619411) (lf 81372988039176) (lf 6107619411) (lf 6107619411)) (node (lf 8121147507) (lf 1062972121162809418) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706443) (lf 1135014318145765392) (lf 1098981670956531748) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 138549740404760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 9932890148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104127525053) (lf 8707493781512778776584) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269787) (lf 123156577386563) (lf 9003001993354556440618) (lf 1269787)) (node (lf 106115557187741) (lf 8265006121918684200988) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 129749620613156) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 882786900220870668) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 981890282822516800) (lf 8117396152626348228658) (lf 1826959)) (node (lf 15638143173) (lf 8265006131814288850990) (lf 15638143173) (lf 15638143173)) (node (lf 16846250187) (lf 860290895269298232) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 91269397872678) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11342520453) (lf 3219847) (lf 1098997066267263064) (lf 11342520453)) (node (lf 91277957943849737030778894) (lf 7896026197850478526480) (lf 8117513256112264724548) (lf 91277957943849737030778894)) (node (lf 7852466259) (lf 972882532000006152) (lf 7852466259) (lf 7852466259)) (node (lf 66528306077753) (lf 129749620613200) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907429036952849072140) (lf 117658683621400) (lf 990907372917112868) (lf 82209907429036952849072140)) (node (lf 4362543159) (lf 1008908577555300376) (lf 4362543159) (lf 4362543159)) (node (lf 8389369947) (lf 122609103700042) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 828737101985251336) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 963865988708352046) (lf 972878680487821360) (lf 1286173)) (node (lf 1564855) (lf 927837192024866862) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 93464864096298) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 801717702841729036) (lf 3359007) (lf 3359007))) (node (node (lf 12953329809) (lf 113260637388878) (lf 990889780731052082) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 8265069186607118663734) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 107764957970500) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 118757188632624) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 101165002522680) (lf 1335435)) (node (lf 127005338443943) (lf 1135030264486920288) (lf 8707755016679445807160) (lf 127005338443943)) (node (lf 120959836651660) (lf 9298140903429819285568) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986896947) (lf 945864779774967878) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 119859854393379) (lf 103358119936036) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 963849493148254224) (lf 9002983996548232970314) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 105012756086796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 1044957723592818776) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 864780749122306076) (lf 7969822193439333613606) (lf 14161436819)) (node (lf 67623924883483) (lf 1135026961187029016) (lf 67623924883483) (lf 67623924883483)) (node (lf 778331) (lf 105014769303588) (lf 778331) (lf 778331)) (node (lf 1056889) (lf 7231952413996934955016) (lf 1056889) (lf 1056889))) (node (node (lf 8117288054694580748428) (lf 927848737836482614) (lf 1098986069003108400) (lf 8117288054694580748428)) (node (lf 680003) (lf 105564391538752) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 122609103093808) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 9002857861673805905932) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 1098981673104474172) (lf 13221601413)) (node (lf 127554691580040) (lf 6420169578360718196752) (lf 9003074058645175894072) (lf 127554691580040)) (node (lf 131405532684431) (lf 9298140915524447191126) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389599349) (lf 111063492853834) (lf 8389599349) (lf 8389599349))) (node (node (lf 1155205) (lf 878307490117713936) (lf 846777889042399268) (lf 1155205)) (node (lf 7852236857) (lf 1008892084880637976) (lf 8707908156658962727000) (lf 7852236857)) (node (lf 66526426882073) (lf 972882532268441612) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672121417788) (lf 1099005865245966440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 102265857007674) (lf 6936777505910978658346) (lf 14429642899)) (node (lf 1548349) (lf 7600842270470639566876) (lf 1548349) (lf 1548349)) (node (lf 123709890961569) (lf 14965932068) (lf 123709890961569) (lf 123709890961569)) (node (lf 3318163) (lf 1044909887320621064) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 981886984287633466) (lf 1062964968028782640) (lf 1319063)) (node (lf 15503843527) (lf 8264961095818015064110) (lf 15503843527) (lf 15503843527)) (node (lf 128108541542568) (lf 1004406082942500914) (lf 128108541542568) (lf 128108541542568)) (node (lf 3506487) (lf 107762072191012) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 115458653700176) (lf 7305658333200028598407)) (node (lf 15906349227) (lf 1008898685172187152) (lf 8707755023276515573828) (lf 15906349227)) (node (lf 102158438020456222074355730) (lf 105012487651336) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896983) (lf 115461539381328) (lf 7986896983) (lf 7986896983))) (node (node (lf 7600842263877932630150) (lf 11274838040) (lf 990899676335603748) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 927837185984806936) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 12819005488) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 81372987654152) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3959644179) (lf 11275272259) (lf 891810587452260400) (lf 3959644179)) (node (lf 139100906021021) (lf 8043708243428550230044) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 134155384815652) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 990873291277959180) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 105561169854499) (lf 7969840214434912895026) (lf 2214830097)) (node (lf 127557845958852) (lf 927837188803641390) (lf 127557845958852) (lf 127557845958852)) (node (lf 8389501035) (lf 1044940129259290680) (lf 8389501035) (lf 8389501035)) (node (lf 3195205) (lf 846770198366617642) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2885787659) (lf 3441021) (lf 1062977065341255784) (lf 2885787659)) (node (lf 131403384938639) (lf 7084387473004291375120) (lf 9002983993249698086980) (lf 131403384938639)) (node (lf 6241853509) (lf 1004423672310235144) (lf 6241853509) (lf 6241853509)) (node (lf 113643749955258445950943288) (lf 134155384815696) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 720655664502898824) (lf 123156241842200) (lf 1062968266563715108) (lf 720655664502898824)) (node (lf 66524816023607) (lf 963875879145439256) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 115461539922002) (lf 6510321693) (lf 6510321693)) (node (lf 2105535) (lf 1098953083654012936) (lf 2105535) (lf 2105535))) (node (node (lf 10478164998020239958042) (lf 1008901980485435427) (lf 1098979471933243440) (lf 10478164998020239958042)) (node (lf 96718788228421268288241712) (lf 95668786888750) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693605) (lf 105014769614890) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 891789696731316236) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 981902377450422358) (lf 9002983983354093436978) (lf 1335331)) (node (lf 13893197963) (lf 864793391090106426) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 972885278027612228) (lf 16040911023) (lf 16040911023)) (node (lf 3408207) (lf 134150351650864) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 97866467639346) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 117660831383638) (lf 7231970454783723536440) (lf 1368227)) (node (lf 14832722117) (lf 981886981401952314) (lf 14832722117) (lf 14832722117)) (node (lf 7315726417) (lf 1044942872669577284) (lf 7315726417) (lf 7315726417))) (node (node (lf 10403029131) (lf 3408255) (lf 91264834125860) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 7896071233846752313360) (lf 9002920943954426413126) (lf 8781505959233624260750)) (node (lf 1531287651155116114) (lf 1098983321566609416) (lf 1531287651155116114) (lf 1531287651155116114)) (node (lf 2056315) (lf 1004423677276291154) (lf 2056315) (lf 2056315))) (node (node (lf 87970662154376) (lf 138549404860440) (lf 1099005860212703268) (lf 87970662154376)) (node (lf 66524816023577) (lf 963883575726948376) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 120959098060892) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 74772159791112) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 95668451344430) (lf 972880879511109680) (lf 103914386186389)) (node (lf 141300197728441) (lf 100066833399862) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 1062942977796333610) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 1098955282677366796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1062950677062189112) (lf 1089541)) (node (lf 6715398561535624495238) (lf 783705503086870544) (lf 972878680488017976) (lf 6715398561535624495238)) (node (lf 1695823) (lf 8265105228598277226574) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 990900776048754758) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094371930116) (lf 734172510832263184) (lf 118753161773092) (lf 1206980094371930116)) (node (lf 1089973376620322978) (lf 1008885489422041104) (lf 1098997064119550032) (lf 1089973376620322978)) (node (lf 9076798002144061571270) (lf 882810539720867852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 1098997064119607384) (lf 16846119099) (lf 16846119099))) (node (node (lf 10000416900) (lf 963877533110681628) (lf 7969876236634862157862) (lf 10000416900)) (node (lf 94905178124557991190806554) (lf 819747501627588636) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 105015306240036) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 8560117987306438590472) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 1008913531129298998) (lf 111056043720752) (lf 270363)) (node (lf 1613893) (lf 1008923975550238806) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 118760074313776) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 1062926485121794060) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 972885281584382020) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 7895909104260166680592) (lf 972880879511273532) (lf 10994736881380318601250)) (node (lf 8781650092016033906830) (lf 9298167939321234718810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554908754148) (lf 1004421477716131914) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 981874338628845584) (lf 990893079265738788) (lf 5301739535)) (node (lf 1387172460663029796) (lf 102265856147480) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 15101272279) (lf 1044940126306500620) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719085) (lf 630578717038575624) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48932092846089) (lf 107215269986368) (lf 846770193803214890) (lf 48932092846089)) (node (lf 8389107771) (lf 9297942725255005323292) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564909216) (lf 118753631862820) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227913) (lf 8707836055084459556872) (lf 3227913) (lf 3227913))) (node (node (lf 1269903) (lf 107214866939962) (lf 1062970465587003440) (lf 1269903)) (node (lf 8486466157489704943750) (lf 8043618181331607306286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 945860937054306354) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 120956211920932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 134150351650896) (lf 1188959098322862084)) (node (lf 15839084684) (lf 7084333429808762830864) (lf 9002920942854914785348) (lf 15839084684)) (node (lf 1089990970954113218) (lf 891787499385962504) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 122610042732624) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175837705) (lf 107214597963800) (lf 115454224498724) (lf 26939175837705)) (node (lf 135801968418983) (lf 1135002771930857496) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 105015709696056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 945837294735736840) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 1098976173398310960) (lf 14698127515)) (node (lf 1135012671898730652) (lf 9298140883638609985564) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925283) (lf 122606687223846) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 882782497342259212) (lf 3522841) (lf 3522841))) (node (node (lf 6509830169) (lf 1135014321366990912) (lf 7969876243231931924530) (lf 6509830169)) (node (lf 127557845942408) (lf 8265123225404600696878) (lf 127557845942408) (lf 127557845942408)) (node (lf 16980484325) (lf 972882535489667132) (lf 16980484325) (lf 16980484325)) (node (lf 3211591) (lf 101165002326064) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1044932980017791026) (lf 1335429)) (node (lf 1368103) (lf 1008926176385433690) (lf 882806687403638840) (lf 1368103)) (node (lf 14832722061) (lf 8265069192104676802624) (lf 14832722061) (lf 14832722061)) (node (lf 7315529777) (lf 1098986074036666436) (lf 7315529777) (lf 7315529777))) (node (node (lf 11476885643) (lf 3539327) (lf 93461709930532) (lf 11476885643)) (node (lf 4362477585) (lf 9298023783451228373008) (lf 9003074066341757288518) (lf 4362477585)) (node (lf 65426915254343) (lf 81373256474636) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255332443) (lf 1062972121699680338) (lf 8255332443) (lf 8255332443))) (node (node (lf 10403094675) (lf 92369446264860) (lf 846767993437683750) (lf 10403094675)) (node (lf 12416630952) (lf 1135020364117164056) (lf 12416630952) (lf 12416630952)) (node (lf 16980386013) (lf 127558315311208) (lf 16980386013) (lf 16980386013)) (node (lf 1958079) (lf 1098953083654111240) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 1135002774548742190) (lf 1098981670956531760) (lf 121506840682645)) (node (lf 9445602264933595545760) (lf 1008908582387449914) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443547845) (lf 107764957872176) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 8707664920497642422284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 909830488754569276) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 927820693310210064) (lf 1098979471933440056) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 981897976518230094) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 1062958376529264710) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 783715955024183312) (lf 134148203610148) (lf 10537246859)) (node (lf 4094107699) (lf 783712100156669976) (lf 1099005860212703312) (lf 4094107699)) (node (lf 9076798001593970114710) (lf 1004411577950584844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 1062970465587028060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910035) (lf 1008913529384468508) (lf 8707836071577133973542) (lf 1677910035)) (node (lf 102816351084699) (lf 963862689703706652) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 107764957872164) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304157438144) (lf 9002857859474782650376) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 221199) (lf 1135014320695902262) (lf 115454224498736) (lf 221199)) (node (lf 1630279) (lf 119858042699866) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 127556167467056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375413) (lf 9003074034455920082956) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 1098986071150985284) (lf 11208302727)) (node (lf 11745452171) (lf 9297861653864642740240) (lf 1098981670956695612) (lf 11745452171)) (node (lf 6510223377) (lf 630578720997998600) (lf 6510223377) (lf 6510223377)) (node (lf 138554908754148) (lf 1044946177043005514) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745239183) (lf 89619862323216) (lf 882808885621522468) (lf 11745239183)) (node (lf 65424633258023) (lf 119858042454040) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 1098955282677751820) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664527069) (lf 7231754255613330292744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330573028832560988168) (lf 119858043052122) (lf 7969876238833885413418) (lf 10330573028832560988168)) (node (lf 68723839311901) (lf 837755300651417628) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 122610311200804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 81373255991308) (lf 3195149) (lf 3195149))) (node (node (lf 1564823) (lf 927848738507571264) (lf 6936804531906789441586) (lf 1564823)) (node (lf 15638143175) (lf 7600923345159537033262) (lf 15638143175) (lf 15638143175)) (node (lf 15906726059) (lf 1044940128856637490) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 91269397610534) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9731907719) (lf 3506553) (lf 1098993767732379730) (lf 9731907719)) (node (lf 26941189349415) (lf 9297942718657935556624) (lf 1062957271447371844) (lf 26941189349415)) (node (lf 8929206034056095482002) (lf 74773166686216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393785) (lf 127556167467088) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 44533509398537) (lf 107215269134360) (lf 129749620490276) (lf 44533509398537)) (node (lf 9076653869361651826838) (lf 100063611633688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 122608701046852) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 1098959682066612232) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 864786790463569966) (lf 909828284765110320) (lf 14698111115)) (node (lf 516143) (lf 819750800967778350) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1062972118746890278) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 1062926485121433612) (lf 3473693) (lf 3473693))) (node (node (lf 10805813393) (lf 981897981551394894) (lf 9002920932959310135346) (lf 10805813393)) (node (lf 12175328519692063694914) (lf 1135002771931463726) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 909415) (lf 1004411581708681284) (lf 909415) (lf 909415)) (node (lf 3342663) (lf 111060607123504) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 882806691967041592) (lf 1335431)) (node (lf 10847144912192639614982) (lf 123156242038880) (lf 9002893914660080746552) (lf 10847144912192639614982)) (node (lf 15906414733) (lf 8265105220901695832128) (lf 15906414733) (lf 15906414733)) (node (lf 13577380159482652917808) (lf 108864469598278) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1155085) (lf 113260637044803) (lf 972870983906312228) (lf 1155085)) (node (lf 3959840787) (lf 927820696129224720) (lf 8117513259410799607882) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 122604942032908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599027) (lf 990910671653404760) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 1098969576328527910) (lf 14161207443)) (node (lf 33539064487979) (lf 1135024762163740696) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 134150351650911) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056893) (lf 8707664918298619166728) (lf 1056893) (lf 1056893))) (node (node (lf 121508719730837) (lf 864791194952532022) (lf 990899676335603760) (lf 121508719730837)) (node (lf 565315) (lf 963875884648546368) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 108858027065392) (lf 7986798663) (lf 7986798663)) (node (lf 3195179) (lf 828739302619283468) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 990895282047385660) (lf 10000343173)) (node (lf 128105521160329) (lf 79172890460176) (lf 9002983986652628320312) (lf 128105521160329)) (node (lf 131405532717255) (lf 1135020364117508174) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 1098987173548294214) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537279629) (lf 837759150552727568) (lf 97861903990820) (lf 10537279629)) (node (lf 7852236851) (lf 927827290380009496) (lf 9003002015344788996178) (lf 7852236851)) (node (lf 5973401625) (lf 122604942393356) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419804) (lf 1099000919389798492) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 1135014318951071772) (lf 93463857463338) (lf 3691175955)) (node (lf 9224227824150620029082) (lf 6715398554930970476572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 122609103093796) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 8707745983091911983112) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 927848738104918074) (lf 129749620490288) (lf 778263)) (node (lf 12027736546106338197510) (lf 6863008546213539004462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311524) (lf 129757338239024) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359031) (lf 97866467393572) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 111060607172682) (lf 11208417415)) (node (lf 102816082649227) (lf 864783497096069136) (lf 8707908141265799938108) (lf 102816082649227)) (node (lf 7718264915) (lf 122605479723016) (lf 7718264915) (lf 7718264915)) (node (lf 8121147495) (lf 1098989367538040895) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222791) (lf 107212852920344) (lf 107757508788260) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 819750793317302296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 14966489124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131228) (lf 9002641686692668473352) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946378259) (lf 123158389915744) (lf 828760191729549360) (lf 1946378259)) (node (lf 139101174472891) (lf 864776898415689756) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 129757338239012) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 81373256351756) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 981891934036115520) (lf 9002839868166017318962) (lf 8191210140627507527822)) (node (lf 14564237449) (lf 864786794020339758) (lf 14564237449) (lf 14564237449)) (node (lf 15772246187) (lf 1004406083345154104) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 945847191145693222) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342585993) (lf 3375485) (lf 1044956069761974364) (lf 11342585993)) (node (lf 96218744414351) (lf 8264961079325340647440) (lf 9002956971651933814852) (lf 96218744414351)) (node (lf 6241804357) (lf 972852292678778888) (lf 6241804357) (lf 6241804357)) (node (lf 66528305946681) (lf 129757338239056) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 82209907429036952849072136) (lf 117660831105048) (lf 1098993765584617508) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 102262634922008) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 12819005520) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 882780298319003656) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 963877534318641198) (lf 990893079265738800) (lf 51131384569869)) (node (lf 1564847) (lf 963865989043896366) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 846770194809847850) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 828739301008605196) (lf 3408159) (lf 3408159))) (node (node (lf 15100813457) (lf 113262784872526) (lf 1044932977064804402) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 8265123229802647207990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 107758515519556) (lf 16040943823) (lf 16040943823)) (node (lf 3293515) (lf 120956211920944) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 945857086750343224) (lf 1597579)) (node (lf 100616656707719) (lf 138549404860536) (lf 9002902921859335503928) (lf 100616656707719)) (node (lf 129755929673868) (lf 1008911877701107776) (lf 129755929673868) (lf 129755929673868)) (node (lf 7718199347) (lf 1004418178912763974) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 119857706909763) (lf 107756703318052) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 9298122862643030704144) (lf 9003002010946742485066) (lf 133603213631667)) (node (lf 119311441748167) (lf 76972189679628) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 1062968272133914712) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 846767994779959334) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 123153356161048) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 122606955348004) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 828737103596027912) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 963870386754863158) (lf 108857020432432) (lf 8117414157133615939732)) (node (lf 1614019) (lf 1135012670488936512) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 12818448432) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 882782498147827724) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 891820488291565636) (lf 13221666949)) (node (lf 1044936279962468488) (lf 6715317483540607893520) (lf 882808886426894396) (lf 1044936279962468488)) (node (lf 1071978770998051014) (lf 1008923972329013334) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121131109) (lf 111057050402890) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286285) (lf 927831143100301328) (lf 882806686598234148) (lf 1286285)) (node (lf 7852204069) (lf 85769960259608) (lf 9003056061838852423768) (lf 7852204069)) (node (lf 8120967257) (lf 972854491702034444) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792886373586534460) (lf 1099005860212703327) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159239) (lf 107214867333178) (lf 7231925411090868355114) (lf 12282159239)) (node (lf 4362575931) (lf 7895990175650529263644) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564942040) (lf 115461539381284) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326211) (lf 1062924286098538504) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 981891933633462330) (lf 990910671452045360) (lf 1319055)) (node (lf 13893165191) (lf 819750797746552878) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 882810542271004722) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 108861583835172) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3482023) (lf 118757188632656) (lf 1122313)) (node (lf 15906201741) (lf 92368641392656) (lf 9002902928456405270596) (lf 15906201741)) (node (lf 133605361377491) (lf 1004400582565707784) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896951) (lf 115455096930384) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 13087604760) (lf 1062957271447273508) (lf 1187857)) (node (lf 135802102669491) (lf 963865983540641816) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 9932890160) (lf 138003407855819) (lf 138003407855819)) (node (lf 9335178535360133824700) (lf 801722106659618824) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6107389979) (lf 13087604856) (lf 97861903990832) (lf 6107389979)) (node (lf 12953559197) (lf 8265069172313467502620) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 860285396503117862) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 1044916486806503436) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 105564055994432) (lf 8560136024794692288562) (lf 4362346525)) (node (lf 118760544960648) (lf 9298086850338686091310) (lf 118760544960648) (lf 118760544960648)) (node (lf 8389501029) (lf 1098983324787834936) (lf 8389501029) (lf 8389501029)) (node (lf 3227973) (lf 882798995385647146) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033271307) (lf 3506557) (lf 1099005862360285288) (lf 5033271307)) (node (lf 855780147877691534) (lf 8264979093723850162192) (lf 9003002007648207601732) (lf 855780147877691534)) (node (lf 7852499033) (lf 1044940126038065160) (lf 7852499033) (lf 7852499033)) (node (lf 113643749955258445950812216) (lf 972892981051457618) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 720655664502898824) (lf 123158389325848) (lf 1098997064119549988) (lf 720655664502898824)) (node (lf 66524279136281) (lf 981890277923356696) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 122609640570962) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 801715503818473480) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 1008901984982138926) (lf 882808885621522480) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1135002774884286510) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 972882534281707562) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 76971183046668) (lf 3522847) (lf 3522847))) (node (node (lf 303139) (lf 981902379597906006) (lf 9003001997752602951730) (lf 303139)) (node (lf 15772377291) (lf 9298023806540972556346) (lf 15772377291) (lf 15772377291)) (node (lf 16040714415) (lf 1004421477313478724) (lf 16040714415) (lf 16040714415)) (node (lf 3457359) (lf 828760197903614002) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p38902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f749b293f2a7eb4fd423a848120894fd6834847b208d11ae1d2846a9faf3f5c23d8fd2a7e7077c1a093f182b205f29f7c71f0a3e4f9c22a881f1042221443d882f102e21040d4849aa7db1c7c25f84fd27ba4fae0f093e9907605f43b9c7d90ee54f460f693d0a7cf057c34a845509ad4f9634e83348a73146c29c53e3898612fc25a8b12a7c3146c38f88410cf64f7e419886b90da21aa9eec51b03c213f429a53db8b4616f29ecc04f006e01e29ebc6f70dfe1b5a235c63108d54f560b180af03354f4e2938669078212b29e0c52725ea4f0433484ac88d7047423553d18a361c9c29a935107014f3e1d185d70ad90cde1b98336a79b170c03e854f049221143cec7cb0f394f2e97592cf08aa30fa9e4c11308d90066008801900f14f1e00a8078a78b4f1423b847121b54f16879847d21b14f0e293852309914f06027822ca77f149429384668b5716ac2d38710a77b093419a53bb851a2f5a9dcc3a5022611aa9dbc69d066d4ed67e184771f8d4ece395838ea7630e942354749905a1d229d7d1a5235a10a48dc525fa4be499c21492708453081c2d18228a61f185c3cfd30f0f3d1d0606282728c3b166430e82cf0a9e085c3a08844a75b07bc1ae851527510ce61b98338a7570dcc34e8338a75305940d053a78e2a4e9631e86baa74707bc05a8102850b0ddc14253a186e207c41c5539f8aea16da9cec2810bf317f42fc856ca737080c03e824a87271cb41c94ecb9d963c040748f769d9703ac0778ecaa7331c5c35d53978406020c12547e1905a1f829cac58b0da219229c9c6d30c954e460f987030dea14442a246a98ab6157435452f58b5a4bd2420c4bf0a691e6639685448eb31cac36e4137889e07ac391851b0be60dbc0628315105e20d4442885f0eea1e7c441875910ba4e3413980f501ee185430b82430b2a011403e80290b8615c4125879b0f3220b4432873b10821e3c003854f042e04dc32f81b90de605543438338a71f1cb40fc8390a71b17cc1b7828d018a09c29c5c0cf02054e261b193878e560e429c2c71b06fd4e0e28d8723089e14da9c0c1f507214dfe1cb857b0751202e2bc880aa6fb0e842948527078d4d760fb935c8a8f1cb42a3410781060922080c107037e04022a3c52303f2151a9bdd37b0b0215f4942537ba1be15e48705379a6f249bc2bf92b0a6f315e42bd927088df047423742d786da0b5a9bbc7450fb94d361b4934ca6eb00b41d453738742015406d83c6a6e30b6c97a536f804a4bdc15082eca6db1f349b5c8850f3d4da60e081d301fd4d9e28d853702f64d96418936390f61daa9b0c4c526394d7e30b930f0ff51a6634c86970ad94d760678104a6b71744300422b840e08aa97ac20725e94d661b88392a6af161c2de535583ea041a9a9c15b09b1110e29480db08854d463ea8837907220da9a7c3610db14d360f68382a6971a540af8322a69314941b986a70e214d1e318811d05514d160fa80fc834b188432641a3834606ec0d2532f8a9e4cbc2f053438b3601241dc5341a17a4cfe033933d8f061d1643a8744a677044499cc03b266f064c090533590a21e12999c815110a1d7a998c02901d20282997c84d10e620f2996c3a90bc21f7c428c86510a14cae336814305d91fc63f888730fb5083601882030b060832994c62f0d4e0aaa993c66d028612aa992c0a50fe221cc3a65323826a19640a8868326431d9441c886ea63f06fc0de82850e0e0bba98ec36d0266196c16c86830f6e2214433412b8d36139a092c12b001a049298dc5230a8d4c662d1823305c2015c1165317a626048298ac5c10bc14c4e087810d03ad110e2ff844285070ddc14146e18a5217fc22346df8dbe1bd437047938a52110a3a0c7410f251fb641687eca6231bcc30b8883261f221442c47e590e61fc2399c7330fc91e564398794a61b1f9c3f9530b8b864c2a405c6b10bc11ce639c880a909316dc39bc73710911f9e39b87e6a61721342f053098e7a1e6a983c5e10fef1fc4439884c8f2f1c5c30b427f86ee09fa39ec73d0fed1e363c688750f2d4c1638e867e8f1721cc3c5530390ca1e62980c5950b6d4bfe0898128a5fb20d497dc85f0eb14be609e814100494bde09f813b00490e461b883908513031414480f6a5eb016c11652f38a4a0fe422152f186aa07c41c846518f82221443b438186d20e02325c6510aaa192a977d2ef06060bd45c352ef973a0be45c04bf1a5da2fc418282f915d52fc69768bf105ee2c0a976c30305ea0c0457752eb898212fc2598b14a5d31844307923aa5cf06f40e281a0a5cb081c00c855f045d4b8e0df81c703414b8616d830ca17b07fc10650b3840e157414f822ea16342c485990bca5ab4b5497082af057642da970d1db05624342859d0b321aa0ac48f150b1a1620af415782bb21754b6696c82bd057642ba96fc6fd0dea059419b50b385660afc85952d3a5a622f41468970a5bb427415c9158a17b42f4858d2dd056e0b0485852dda19a0ad48eb52db85160a3c53252d9a1360b048be50bda17a473c15c920ca3174b64307860723154b668c6861124ad4b5e180830312094b568e990c1056a4822969c28b051e22c2968c28b051e29b2967d2cf097e12d461c52cf988a12cc61d52cd807604a2965d2cb005200ac7a752cb9db200bc76252c98ad615a4963c07100ea0092962c1ed06fd) (ReplayFast.packedGroup 6 0x52ae1f48432a953017c107823ca94f1ca4287943aa8cb143c3949464a94b4dac3ab54a386fe50cc0a854a1a5ee0bbaa4fc0c90869527635384eaa937055c0be549981560092a4bc44f051e510aa1fc5f1287d52561c0944f01e9524e350816905460ceaa46c5f305165232a48c0cf291f0934141548da8aa218c30a548b8eda52263b1814ca90f207c3b45485a6c61ddaa41c405083d520635e88818ee62202a3fc077020151f60af8695064951ee06793a2a8f3013c1155477a83e14daa3ac5a3045551ce0f985130a8951c62878544a8df059c274546d8be210caa35c1c701fd51a63e5887ea8cf0fe42745335a66a1782a24c1e1289151960fc8544a8c702dc0f79450a8c30fe4221541783e6505aa2fc8610c2d51761fc945b82e21a9c274545987761102a2bc3bb088a1c1c256545583be514e3928380a8a30344081544f8eb61f52a26c0cf0505512e3938380a8934e0ca23d36502fd511641b87a6a8871c9c1c09441a6a214daa1fc0c7086550f642e861690c71f5c431543b83ee1512a1cd3630ec150dea168538a86b0bcc0a854338eca1f52a18c15b0d16115426b542f8a6e50b641b8860a8571fec3ab54298bfe0a0aa13c5f504e550967848f0509023c3aa11c68b09ad508642b8882a83f1af4a0ec8571061506e9c19419a5fa03da1c9c3710725505e28885448f3b1e743bf5415907e20baa09c04b009a075aa08c5850b79503e0dc8844a81b03d430a875d10c5502e0098078a7df16149ed53e7877612b29f0c0c701ed4f3684f857f215d4f2e38c84ff0a694f0614285fd0b794ef623d8feaa73b1f2441d53858f820c8a9bac11d0c620aaa9b7c009002a04a29b3c09702014d8635d85790d7904de1b98136a6a7080c9e6532d86ea4dba991c39726594c7e32c93eea63b12fc9f052c5a7c64f2a30ec2010c39223e1bb939c911b07849b3488b80564d02444c4bd2645221610393c090f74fd482748418e3e210243cc2ff263921d617f936090e714749f3474186de1d02436c37727791e66291879890cb0da49c2485f872e4dd2083c5c7020d20e628e9352905b070498f48258aee42f21c1c369070509c61b78270848f080c123424b8406092a124c20304910fde1cd83f6851307a414445378a3614da1d9c39907650ee61cc83b885b30db416c42178402085a10ac2010429084e100821284e70dbc13943f387360fca16ac36d05a90b4e1b682d286430dac190427586de09d23ecc36925890dfe1b4837e86fb0da41be437b86d20dea1d4c39707510ed61cc83b4876f0e641db445d873a117226cc51d09b110ce290843289ab147426a47798fb21de23ebc7d90fad1f263ec87c88f7f1f643df47b58fb21ed23d4c7d90f511d9e3ec87668ebb1f643ae41b9907206e2409c83910251dc641c8770900320e440047cb907220923adc8390eb51d9641c8764800f1f2c00347898f961e223aac7cb0ea91d2e3e5874a8e7720b439d4753905a1d4a42ec85f10b91ffe42f87fe8f4b217c3d2481190da20423d9c86d0f652066436881890af21ec43c482190f62082407c87b101d1f0e43d87c28f6321ec3d8483f910a20fa39fc8850e7d207e442881e902b221440a47fb910a1fea3e0c8850f811ede44287b69053215c414480990ca20223fac8650fe91eae43287aa8ea321943a8480790ea201a41ec87310791cc643987308de7222c3794887911e1bca441c8870de5211644686f290872224379483f91061bca2a7c83f0a9d20f641e854e8eff21142a7477d9086153a0dcc77d03711dee3bd81b88ef31dfc0dc47758ef206e239fc7750371001e39f80068e771cec00347358e6a001a398c731000d1dae0f0851b0a6e20c443d876b27e10c9e1b58326863f0dac18f432386d60c8a192c36b0649135e28e84d6892f147c24b449b8a3e126a24cc51f0931127628f849c886b148421a43f187360fc21fac39b07e90fbe1cd83ee8a6b146c29a45318a3614c2299c51b0a654fe60f693f8a7cb0dcc9f2412b8a4a04aa9d9c37127650e4e0fc8392a79f08249e753b786e64eda9d6c0b727594f261d293c8a6e316b49b8538383d64e0a9a6c72726994e5e2e39396a71707d49c5446f8c6211ba994c20b26514d2e1b5934aa6870e649a1428186ee0a02143c377050d111e294844689c71494271440587461012220c529088110fe294843e888b14a422242eb86ea0baa177c37505dd0bc61ba82f088cf0e94233433b86e60cea19ac37306690cce1b98332845b081c116422f840e08ba152c20b05490aa610582a888d30e942344227840e089a257c527095d12b629384ac8957149c25542e986ea0ba2176c37505d94bc61b992f0855b082c15642a784160a9a155c20b055509661048258878f0e841e3446d874a11b2253c527094d12a629384a8871b0dc41c6438f86e20e3a1c5c3710715150e291854289d7149427544e78a4a139a272c52509c913a629284e88a83148c2a0453f8a4614fa2a2c5230a894ff61d093fca77f0e949df538983e24e22993c527264d4d1e1059346a6570dd49955319840e4c62a04c5870c91501e0a6940590661d8e4368762a80742bc35790a88eef1ddc0dc54018b0e16f47edc55d0c91206e41c881a8f7721b43dd4fd79fae3f6a9ffc1f107214ff602d85ad078d4fee06b80d300494fe628d87270a694fde39384c109fa)) (q (ReplayFast.packedGroup 6 0xccb24962b057237046e790bd0f061cdc3219608ac9b0dd41b8830aac9734bc15c8dbeac930dcc1ba83772c8f0a9c152855d2c8b0054117564381120962b20c07d014158fe2ad822eac7b0dcc1bb963b8bae024c12c563986ea0dc43f187dd0e961cdc03485b7060a0c346ef454f8a9e16dab1bc5c707e55346a6887bc9cbb10a473484cd1cb958d607380e91b3d58ce25e84c5153558c654e8a3709762a9a99ed33d217958be29080c9037158b63f38734993b331c3088c9cac570dd41bb96298b5a016c117562380fe588a1d9c5930765589e04185c707e9589603f80a4ac471e1c3a980a4ac431894323561f86e60dd4b0ec11d0c620ab268dcd5f0141336666c8d1aac37189c1534d6180fa02926afc7510f09336666c8d5f05623584b0cc37506e20c32b0bc6252a2558563c387e10751584e0ca92ccac231b3c325560f8d9e193ab06c6d506cd582e2c98047077158262c9939eac0f127c9dc5605806e580e089812699b30dcc1ba957119b1580631293c8abff0dd41bb95fd809e089aac3c5f32b0d572e25e95caabf70d3443255f986d61a3441f5573837e071cab955f78f6e1f32a4ac72503d20a3ca4a55f58412081c14054df88c612ba317c62f29bd57ce34686bcaa7b00949fd953cabe307740bf55ef85060a14128821d0ad957b637b84acabd71be498d55e98a6a4f7c34254e38192538aaf3c4f10d161c640f094c506a255a2abcc1eb018e55e429c55e5816e07bc0d055e38b620f82af0c1710d4e139aab5c7192ad5033606580cd004951c63949470a89f513c1c155df82b257763468322a7570d6c9d555d98a1e5762aedc1f90f31576639485eb06b61b72aebc66b05e1575638c84f10a6d574e0f98542aba307dc98d55cf86be0e42a82c1eb08965412ae6c4ff02fd572e09a8659093557263dd87c4ab8f507435f548186925202a23c1e102b613cca238534a95b0bfca5642d985fe04cc32d82d8ab8b050c25755c389e22b02ae0c68b28ed56fe0f38150ab7b196433f54ad826652b20b0c1610335046e08d811703ad52b638f81e7098a52b2addc68b09ea4e62adcc1e5069a1c6cadbc30106fd56d61b9816503ad56ce0b28338ab632c8c2788b1aab5f13ec26093d0a9ef42cca7b4a97952e113c2268c32952f2a9c2248a96ab5b17fc06d8444ab570f341e5823cab530f341e58240ab4f063498955a58f861f3aad1c0770209512e0f6944aab43145436e559f86ca17ac05f826aab3b05949db559b85ea29e2accc62729d9565e313864cab2b056c27b817ca9e720fca79540d818e077422594c50ef74bf407a42258e4607aca06414981ae089414240e58ef603d2070c15906d60774072817901c2039c3ba8763029103963b687690ec61cfc0728148aaf755ec0b582a4ab27162c3245591808a085aaafc5ff2abd563e13f958d839a0bc2abdd3472af60a9aac5c1db02f9562634586bcab0f0a3430a5585851a2d12ac1c7650f79522ea458182ab030ae4787557f8df21512abec6ff0cce19b49dc84e6aaf718bc273557988661ffe3ff8834aaef02fc1ac93a8aaeb199c1555573817e066aab6c29526953e7627d81e72ad93cbe8c78f9d01ce3cbaab8c111054955be0a184acaadb1304ab5c5352ad3507435d5567818e03145ee54778e3251daab2d3fb0509558e1d283a309c9558614a9158aabf036c142555d880205bc274555787f2555aaadc64520f550e6a1c8178aab31de440155578dea1be42749555838e1e4aaa9c64520cd301e346868b180d554618493592a9f1bdc37c9530aa9b0d4c9c7554b910205faaa4c7710f8d52060ac868d290205faaa3c7630ee955162ba83a8aa8708ac177554182fa220435d553fa90e05fa3b5c4ff0ed554f61278282aa771f1c3b8817caa73056c26b5537838e13a22a7c7370a9d54d604b8266aa670864140827f0e0e54baa67c4350866164ca6783f4aa630864142952f839a0bbaa96c15d0645540e1a99502a853036ca14552b814254a63aa87e2aa4f1f8c1d455258496011439d879aaa471cdc3ee552183464b8c0d080ff006e01bca7f551f87761112a70c37329c1547601b94130049546e1dd843eaa3300dca8bd41300f15456a0e8534aa27161c32654678d36519aa88c3bf088153be0f084c129de4f72a87c1670a120682a21c1ed2885126609a8455093154362a985630c99542e4108830aa130e040bf95078ee21f52a82c0c701e950362f880c72819540ea60824d072206ec0df94bcaa031c04a4754bb82b252eaa7fc16102c60092a5dc349297553f60fa9386a9f7059c0d054f989ae11d435b54f785ca0aa23bdd2fb0ef553d641087fca9e7216430a54f18a7253bea028152a9db163c32654eb8bc221563aa8854a9d31ca434e86dca9cf1fec21954e58cca1c42a71c5f508655386350833729bf18ac38854dd8bea09c2a6dc1f1275153662db94d78e6e1e0aa6ac6f90509534e3ea94d1906e14e2a5fc165297d533e39e877ca99b00c405254cb8d36141c36e54c9818a17cca0654c7869e1c6c1c054c589fe530e38c8536a983093437a86f90672071ca474137851a04daa5fc24d297b523c3808338a9771a3419254b98e3652de1c086bd296b215c3e754738e5251caa59c51103e61e62a58c0a50b6e1cdc3a754af82ce519aa1bd4370c2952b629c940502a1507e391941f2705) (q (ReplayFast.packedGroup 6 0x2c1c2248b12acaf585429b564b86ca1b72b1ac7250be207a42269633a87a0e0ab0fc723089e4e0cb0ad42d0c2d5826392837ca87b50f43e955c5a96a1aeaa5bd33d00d932469e18cc1296e3242ae1c2cb061d54261378214a96f11cc65d946b8a4e149498753418c4a4efa987c11308d135661d2846e995f35640334c99995e4ff464c53078e321afa972c6a702e20ce2579c34f06922bca859c71b0d1652da76fc20704753ae628d84fb0c76210473cd3df0cfd39ce55d95c3157939be33c85b69cd3046c9d84e5d837651aa727c2db21660aa271ed6332c6138be02482149c57168c6d54e1781d602826facedf05723b626f1c69b09c5377e07480a69bbb01fc0504dd182ce13aa6e7c07f1b65370e2c98047076d36ce2e083f29b5f170c9cd4dab85b608b26cfc69d0db136662ca95909b2b164c2db4d8d85b60aa26bec66d2b8934e61e3805107cd346e03f85c1260e0fca68ac02f00563b3a688c25302da0cca652cca1056258646524d078b0600cc85e4ceb86e60dc40cb8d3899d31c84671c37f191b347433f419999d633a465982290332323266dd4c70e7e1f320cccce30332336a67ec6250c99066667e8d070572066468a4cfd890611dc68a8cfd0c4a160c019864b272a1aac68d8d109af7077ca844cdb84b6336a0ccc37306e2066469cc6d306cd33a66748cb3045234e26b9c229056a36fa6acc28d042934fe2c18033075134e615a8ce29a5b170c2f04d27870634763eb88709a37170c9914cf78e420e0a659c2291a5e32cc68e4cd983260492669c113259932ce649837306e232cc66c8cd303260d9a66cccd91a4d32ce6938cb319b30abc6964cb3996634fc6698c9d80763272659c47b08ee35643698d4a98a7154c6294c9d83264bfa64dc3db047531863c5821498bb006c1524c5b86e60dd4ab8422986e60dd4ab882292c3e0dcc1ba8cfd08f6586c68a422986e60dd4ab88cea813b08a466c8c5b0452027462e86111b113176b248cd898b759246e142299a7202742bb81ff18c2346c114840b082a316c1cc8593217a1e043c2885118ba181c71e8e690b824c5441e86ab0d5e186473c8c7f8b1e191a62ec09d1a3608a420b83a71ce61844b2c4c5b9a3608a420b809d19b258ac71786091b2908a604e82290c0e18246cf4229845202746d986111ce508a61148c5b193a32ca62dc1d31a3610242098c611a7202742bb8cd92c560dd41bb92e5040e072462d804f007208bc85e855b0f021e1c3f2875318ba02540128c9b00fa590463f8e171c7a33dc2e3811307ea39741f94c7f80fa3364b1580eb1b2a31fc6cc4c9b813a35cc3088d7c98bb346c2098c6106e60ddc12e825900f602840528c9b01d636ac0bb8d8c98b7318469c809d0aee0dcc1bb8c5d2c6a42f43c387532c82028462d807b2c95326e73481771bc5316e6308d39013a15dc66c962b193635ec62d8d7d008e03a49a04d858ef22074ae54d1b813a346c6c786111be9346e6308d39013a15dc85e8d39013a15dcb0a4cc7810631fe2e3842907e5318669c802b05620ae463f961918c131fe66c837506ee013c6e8822f1bbe16fe2a8855d0c9902761148cd9013a37446ee8d390562373a04ec22919b258ac04e85bf1d72105c1f045bf8452595a04ec22918fe331c9878eb9013a152c715409d8452331c9878eb918fe3364b2d85bf1a3636142e38e4f0812027268dcd39005608a41b9837704b201ec6d780e71a3642f2715c22919b258ac71580470a9258242048e6f1c9e10a403f9651076d596e114930f1d72331c69c8c7f005642f41148cd92c5638ac3c087870fca1f84b2d8e05081239bc72784292cbb01fc1f9565b9a7200ac1d4530f8452331c63f930f1c9e01fcb2d87870ea64cc4737565b9a7215f4b1ec02b21794c3e114965b1a72331c2be8c7f005658f46c290bd00fa1e043c387850f2a1d4c428824901424cc42f085f301ce1c5c9878740acb7170c2e08d852c7a393ab2bd6571b5d3136626802d0052329a626cc6300623132b2ccd8f082e36cab2bc2290c1e39ba3a7c74f0e8a019ab2ac0a510aa4c52636c74d0fca0fca62ecc5d0c2231b2b28d30d07e557fe3cd87531ac134e61148d391aa1339e146828f15b508a6aff8cd32bfe33641ba8377045208ccb288ce6aca718949d855ff86ea33641bb85a32bfd5946158964919c5593e03e807f1af258f46f8564d84d6098cb25c5cf04b158e6b0a90bcac1f171c3ce93969a57011c6954dcfac92373ab04d6090aee15d469756099c0a160c6a847758f761dd271bc1352b7a383e990814c8f3f0a34ac3879f0e8134e669086111a7137562c5960e9b8f136c2334dc1808e01a2695c0e700cd314e2b18648813b592404e8d2f1b7e592c15a8e0f1bc233ac2c586d12c11027604e96491a4e314c68ed6191a55321e31293b898a70dcc1b882b3055e35646698d2d0da20d9c0ba819304ba324c68e8031075254a46b0409d86ea0ddc0198dc11b8e0ad41588c870b1638dc6ea825d04c242f43c38753013a314c027822f0aba4e52629d60918a502761b9837106ce05d4b048c8d19b63374073807d013958261ba83770c9e1574affc22f1d7b002400a81269c6f1b446ead6191ba9374611895fe990f00ccb158e371d7a377c2c9964d0462321c02396390751371eb248dd10b16193432586250d9e371c23b8dcc9b83) (ReplayFast.packedGroup 6 0x35aa6b3c5b103a235bc3038d669ac70f246b14d699ad236ea6dec1110e1136ee2c98595278635aa6b4c5930b2a35a46b893411b7634f42398e249ad3164c2ca85b108ea35a469e4dbb8b2616542d893411a7a11c404f942d082a32626b4d46b08b534f629385291ad24ff470f4c998a4e14a464c4cab8f161d0a648c0bf02411c2601d812683a3116c04f946b03a2350c64b8417083234c423b8d4e83a3116c0e88709082e1064701946b1d0e4f0c2398e988e13027c69e8cc483a3027c6558c9108b64f0c0e886fb0a4e070c384852907ba0f9c1d093fd1a7201442b08dbd05e209846dd8391061936f601d870303960444b36802501124cdc19c4dbb9b760ac415d8dbc9b77375c15a8dba9957116ca35809f082e32ec9e18caa9cab1d2c3f74e4389f630c2655c471198132466488caa9c830b6c1534e178aee383601996389a7b32442098caa9a4b02fc0924d1f860232160a68a95a8660dfa04fc09f2ce2321454a84091a7a349468f4d3d806234c2692cd3d0812343c69895450fc61d54b2080eb1a4937e6a91939e9b3b006c0944d938036002c0934cf3808a222a642c09f2ce23214a9a4ce1858a1ecc3e24c85805e343c2bb8c850fc60ea46794c858a4a027c29485cd080a006c03d800b190a00bc3aa80a502ea04846704cf3813e10246c98c85805e343c2bb809f0a4a14a46ab87870ea61f8454a85cd081210141d4807b1c2e37e254ac09f2ce254d204fcd0f013e2a540178c8519e6355c3c387531b3a395403f80a101d639da6dbc175014936763048d0e99e7027c54a8c85005e343c2bb8d9d1b6e355c2e0807f19e53216209802f1a1e15dc6ab87870fc20ea46424da3822204826abc02f104931cea6c90bc952b027c22d8a95006231cc2098d0f190b364c3088df898e7343c0148031190a31ca67ac6071ccd321630386091b4531ce72a8e0d190a31cc73b4a9599ea2a546ab4e3b87ae107a54ac09f08b6104c54a8d3128d611ec6a14d37885259fa67dc28d17852a56692809f19ea355c6878d3719f62a5472d4cfb99f634de2098d3099f701fc6878575152a39f41d480eb2a552a562ba8e41152933d668786071a7933ce29185250f0e1e143a98851014a17840ba8e8a99df00dc9e3812698e751ac74785270a520f341eb8e331d465a04214848d160d31ae0cb85230a4a3a7254ac5230a4a1b3c28b8175014a01fc69b473583da1c9c1c1935127f1116e67d8d0f0c223382102c73108b620f204fc09f152a342c67a8d19040a120c677446f99ca0ae466b42059a32343c102847f1a0908161028cff099a33ec04b81d50386149429483c907ae33cc62b80ff2ce508161cf807f0736149c292846f19ca4efc23482050aba042400a83d726fa315c6798cfb005210a402387350fce370a54ac09f012e075429181c30a4a14a4a938c6b28d6390cb4283c907ae03fc71d8e611c3e31cc21480e9152a13bc5494e3b813e549c6358e432d0a11e473e809703aa070c1e483d71c7603fcb3e8c8aad0b51acb42847108fe3a4ab42cea908f23a0a721d46b1c8611e472d5559aab210ca712c5270a5216542c98d6327fa37ba6b5c5270a5235ac9fe8e249ae3149c2948d7127fa38eaa93c09f1d6e51ac7438e4d012e07540e195271c0639b423a8e9907ae0f2407f968aaa4f025c1d3841ca85b149c29485950b2635b66b693fd1c51027e04f8c6a9c8f00c40528e418eaa549a63cd42d0c2931ae04b841c813f4d0404b85230a4e14a42108c6b1c82027c74c8e871cda31e472383cd1c5212342148c269c8f39b404b81d50a46149c0e1852501fe31f40748aa108aa2a6a63cce6d1d32025c0ea8527038613042598c791c520f3407f8c7d01d228c263cc5270a5210a4583409fa68231e47418e610a5a398403f809703aa149c0e185292d0a10a470f93fd079a35a407f8c73008a00a407480671c8e1d1c27b8751013d5a1629181c3039614942948c2d09ee13d45af8c350da2068263cc5230a4a14a426684711cce5a140748c79079a3894214844f18595a16733807f012e075429181c30a4a14a472380ff079a38946a48429005e30b41f884fd0ff21d5404f4e478a461494b4384fd154139067218e4708e23932635c09708424d040ea81c307ae03fcb448e431c9a3904635968501d2148c293845509de2a6ab44c09703aa070c1eb80ff07924d04b448e871cda5a2e63e967d1c515a2604b81d503860f5c07f83c92682148c2949685099a39846398e1f01d210a42778a94ad0b025c0e181cb2d165a240d09684ad17148c29284fd0a0217ac62356898da2192ab43c5230386072c2928a491542068427d86d115495a16291852516ca13ec2f58b66ad0704441555681891a10a429185270a521304613567d81d210a4b3e567f8092166c1db567d8a4e14942948a9108aa2a4ab3dd3df0d0559e60cb8124acef05d40925675a80e14d2992d32507e959ce074842915254c8e2bd9322ace31494294966f8126175c202566d822259ae31382aa9d3b1b4c28b4e8b8d56145a687cd0f1d3a51ac74552c590d61a0a74ec5230a4e149426492c51d3959a628a8124ac6b0a3cb1a5667a96a1ae2b32c5eb0dad598e178830cacc300fc093565f8222049a739ce732cbe2c6427f8b1cacbf13cc27c8b20acb7189c32754dd81925372b2cc2ef054d2c4e29185270a52)))) (q (q (ReplayFast.packedGroup 6 0x141429f576d8376139abb5c45509354cce9998150aed313fc1a796c0aecf131cab75765827a11b20b1c01b02c6511abb1c1ad11195d86099968caebf13a4271816b2761510639394410fb15d760999438aeb750cc74e57598cb21272a68c1e729a15d5e3918538a77f1c8c298539fa73e3f227dfd3bf1f7d50e60ed943902995d5628384e8a9a30b6426294d0aea70cbc0eb57518e46184c29c54b7805652daba7c3bb0c01551eaa3814c952b07941a58a95029d5d3608c81d6ae971124a56574986965b02ba3c17102d211b2ba2d5db27264e3aba1c151264219faba0c78b1c5d5cfe1d583e0ae7b050c177573b9c1a4852b9cd3890c95318663087809c5f166c7175737837a12b2b9ac1bd26355cce08c96ecae63077cb97c34f10c95cb601797272c815cae0f78102ae5300bc05197279abe42f2b92c15b2a9656226facdf51ddd5c8e22a92b4ae2f1afc0c0c181034e060a35fc63d0e2e1db43b8886b10fe4e9c35f86e92e2d5c8627686dc82a71a144378765029f054c0d4814eae3f05649f6571d835a05f2b8dc29305893e3e15c8f8eae3313fca62936503055c5e304867cae2b18f481e57138e321daab88d3fd26e609fa5c0c2f717015c3e39094a2ae1b5c3418282f914515c3653c82f7146d5c2e52c970988922972b83c30515b55c16974922d0c1248aaa51c1e529455c0e9ba82f0ae03142c36b56ff82e20ceab7ec05b04555bee10c830cabef1c840f295f6adf30794b7bc37f1a3a1a0ab7ac643098641d2b79c63d1cf214e2b78c65b1d715bbe707867eaddb0cac15556eb83ce1314099871f2d8d1ed63da8870add34abc30492b0adcf182493756e5824a5b7eb7096dead871c0437c96c2adc74a8c30492a4adc31844307907cadbf41943049062adbb190c16456db8e2a18f433f56d98cb604cca0756d7809e013417856d59ed2039c77c56d38e3e079c2628538ada3102c22056cfa1e20acc85b56cd82760aaa3c6c78d04291fb63c887ed26855abe0169322a9a707b4a695105a20a183cb665105ad5e4412b66c60921d95b2e346941eabef0b64afb837ead931ccc1dc56c7a80e14e2b62c14d035a05e2b61c50f0dad5b069fc93510fb1534e39394d30fb15afe0fa9358ad7b1a54a0a548b83b6522ab3dd67b0a715aee3a98ddca58b4b1429c56b98cb61a0a962c833014f196c96240a3814e000c05156b7805a019c9bbd37710bd5ad69ef8538ad67033c13f4613906a217430956b18c7a0c0c90656af8c2243bab56c2790c015aae0f7819aad53170499156a790ce19fa657c0450fb61f8c3c5874b195d36ae2aa855105b636ac00a82acac1f0e6cb074e37897a38daa9ed5f52a7957be2fc95eea9e3079ca7854c9851a5322996c56926595a4e3329692994b08a46524cbb89de32eab52c03107513ae638a8eb89bbf00a46ef55c189e25702abcc44b2af11e7e2f9879ea9ef015ca7b4225889a0892ae6c1e12b993e7638c8f9ca91b1c94a46555b8a02556a98fc4b9263d1dae1a3876aac731674b1c533782324cda745c1e11d1538ce9f18e329bdf07ac6f74cf589e633d2b51c02f21795a862bd9314ac5f0dbcb1754bf86b252faa4bc1eb292d50c627b94309083146c42048758e3e21d2a93c13f2a4d5a7e01588249a2b00cc68a54df8cca537aaefc3492bbd576634e95d8a98f077ca63550f83e6543aa62c1e12989519e2859466a95f1434a57479983ea1e62083c203020d1f6639387d8ad3b06ec0e38102ad375a6cb4e89c9068224d2b4ec343069e2462b4dc9b113ca0d2448e56998aea217ab4bc07d0b860922b4ac19702515a4e2b5856925f200941e184acaa4307bca90569187fa0354220556f8cda55bab47c59d0b3e1c42a0fc4ff283d573e0f895ce9d7312fc75c568d8cb60b5ab45c24d25c95a2629b87ff08695a1e20b8100ad0b059c273568183e61502b3ec69f02ce117c28684e6ace7174420256398b9216142b655458a1a11b2a9ac05503ad549e10f82ee9e13549c768ced101d203bc7c04ed19da203ac7845527a362548e79d80e71f45536680582b51f89511e093819ca85b419c15c9006a77f401415c9054a73f403c15c907ea66f072c0e492eb8c5e0aaa751c52901a2075a74ec1e502993a3e10383a10b5a1a62745c4f30a6923de47a88f70ad939de0ef81e903ca288a589c4b91625399e0f681e5163d398628d851f187d396e26084fd20e138ce9758b1f25d612dc61f4e29852a0b12712c36129f9387e2fb856c9c3714141fc95570a8a06ec0df84e90e021e4a6f7c28d018a113c3bd93829baf031c22685f10869370e0fc872d0a8536ee37c87010dad35be0fb81029ad717c4b0f4cf582b632c265dc4b310e6542c2994cb783c205f2658c1e102fd2c4e38f95bc83a316c49e18cf503a2027c66041d199ea4d042d88cbb1ad6074467a8d6f0b62123404f8cc5080e32c465b9681162535ae2388d6b19eb35bc9a0841519ea105c6dd8e6d0c0e3ac26ddc4711d1e181c7304cf59ade4f0c20b8cf51d4535c601b81269adf4f0c0e883af0b620f726b5d3410b6232ee04f8cba9acf56f46b2c81510cd358e38f94469a7b06540924c999b861fb43c341d18b62027c64c845b0a4e14a4a358d3d1ac64ff46b281d11c66181c70d4d659ae211e423d8e29082a37ba6b1c5b108b651ac69e8d651ace35c423a847b1ac6) (q (ReplayFast.packedGroup 6 0xb4ac32d8650982621260bd875182e620c25c8afd05162b7a60bc4c5097a305ac3ad865310a12ecc3a5899893e0f82c4bc5a5078d492e926860924953cf679e86110c123cfa79ecf3d0c1e3d2ac4ac0d10881624e15c9010adef1c84b7b589182b25e4293dc70104b60cdcc43512fa1fa49ec2c1912eadf31c84b7c512da1fa4b042c0912e9e773cec95290e9244e15f46798233225941ce8239073311a3f12c47d0c5246a4844c46c57d1c19622e02b822eadc7425c1379088a57b5b8c308860f257944be7a390fd19e644bac44c1ed03c2079c55a5153a25e09bc8a956638466598ac43c5d304b161be970823c802f1544c374013802e004c004821f25ee0172c42cb0305162b92c41cb0105162b8ac40d52726591a16be98684a5af4b5c4f1830511dd2d4619f834b069a2d42c3fc1db2fd961f6133826b06b20962c3dcb0103b62d52c3cc135190961de1048266b0eb2f8c1458c18982f305c5f0587381720402c38c34b3066541c0c1586f8aa61802c2dd6c10fb213b43e88dbb10d6616ac36c57b2d6d5ac61a696b0b0d7077c1a598332a0e05e2c34c34b067e2d3ac33c28b06960d345a3422f8e1e1c0438686f9045d619660f828b17d5305e1458c16810f1c3c3868085810e02140eb45ab8012002c06e422f8b5608bac31c59d0b4e08f2c30c1432fa20bc2c2fc6432079612e17f984a9363082410589d52dfe26c2c2ec5010e321304bfe585b8c6a1a02c0bc1bd302d615e1839856b05760ac3af58598ca257cac2bc4c3304561160ed871530896156099984cb0a7056c0dc56bd8a365af474548818d1613e40ad8880af8318f438f97c0b01b290451f868d0cb66032c28c1bd05d9613e262981ab01b5224421579189fe5e44ae64bbb9c6e2eeabf3c4c30e3a5f9c5a1980d166d5f9e38e81db27da5f9c5de57db906206b49b1817aaf5704d432c84c3060a5f6a707ce0f0d051ed617986431c521ed4bd5584b8e2a612ac26c4c32fb5612e0ed98498986611631d9820b087076c70747b98266610cc228a412d1a190c3dc87b11c51611e0ed814cb08b610c14a8a40a8431a2ca10584383b65f9ac20c4c32fcd60fe37c9416b07b1c0437c86d908321b6a9f6d407035a4fb2a44c133291160ee32197aab07323bc17f8998ab1f0824103820b2b1d60de1a59594b06b0444b09583383be0d2c1bf5831840e08e2c17c45f0c6560b60f5844b0a715ece27d97b2ae9312fc27e83032e9160ae0ad873eaf4f04cc71482952f4e1ebac14c55d0ac61802c13c6e910ae4e9ab8ec34b03b65c741bf58258a0a139ac11c1e5069e1404432971d8fa21f543b187712e3922060be8881274d6086099865b2ddd4fa6393830127d1607e32490b0b03b1c64b3a581b8e3213fcbfe5819826a551ac0bc1cd020560163808707053e6014178581587f24d6a646c3072b7218f464653e986964fa2c09c34501c160469ef97a8b01f06ec1c855418a025502c06c1e72fcd602638a9808b01708bc11c580983c25feaad0c7010df25682c03c159068a05f2b3ac1e7098213ecb3a5405a80a14d2c02c1c50675600e0f38eb8aeeb13140f381330e3a5bac308977502995f9e09997e6b003081c10582eaafff4f7c34057fb86a25feabfec1db0a6a20cc418876326c65c76b8e814caff713fc31e97c1af8214d2bfcd5f90d1a0d24bfbc8770d755fd628f94310d165fce4108882afe316742de57ef8a025fb6aef834902b254eabf5c7230c7613ecb6d86810dd2182435b533f826200ac99f969ea7d3079ca0384fd27ba06b49f44e1f8bf6387abf4c64320515f9e32d97daafb3050cbec8d7cafcb1c3c3869316afc70c0464257e1a04e182481257dfa82e5b92990d3211d395f762588546990b079464257db8c865bbabecc63105e15f5e10d805cad8f04cc0f382f72d8d5f56be88d7c990b0d2c64257d3874a0e8425357d184160e94318856caaa30e9c20f482d8612554410c882caf9f079cb634e798c8639e2be6c50509c5501e26081e7280e4f72be5c209040e5aca342d2f909591a0634286e50d015f262638546a74b0d0c34693a4af8f03740eb57c38c7a1c7cbe157c590ee4e9abe1c5312f8320cc418886b10ae19fc37493a6aecb12b4bb284a6ab07560c16b57bf89d6071425757bd83ce04ccbd257bb8d16056caa057b9910205f2a51c13529455456a8a95f2af6f21ac42b97818c7a5e02bdac7bb05ad5ece1a696c0af075e0c0a757b183ce3ae431d86e91f395ebe0b3850d09d15eb637486b6af570bcc184867f0cb628a2bd4c4c50e3e14e2bd3c7b70f820b4c1378320af4b501c29957a389fa078c182871f2ec65e8607394eeaec70c14262871f2ec65b1abcfc14305e1052e1a894c509fe20cc418876326c6052c0d68cb6ae330d44b8c5307aa2a4c1aae3c71f0c7a571abcec1390935571e27f94c506a2571aa54d4a929595e6e02f823caf331a3435c579783ce14e441893632d8e53c40d680e702f14fae9f58536af2b086411d579383ce078c52e5791a6ca14d2bc7c41108815e360ac9438af175e1cbc4c611273d5e1ea168fc09cab011cb058e5500cd5e160ac813528715e0e38a87610eca215c43797818d721ba433f577f90ae4c1abbec05108815dee3f68e2eaef3190c83d577782661c74a5695bf0c225dd63b2886f2d715dce0ac975caee31c6427d8534aedf) (ReplayFast.packedGroup 6 0xbfc5395663851a2ee2a91c7192d114b161b087589d175bac9624bbb869a0d2c5274a27837615123dac0bf0f690f16b1c92f9078a537c01247b5944e0f3c2ce86f92cc61ed413085c9072218040df978e8f6b598c1848a27079e16ec2588233046e0bcc2ce85b1012e62a42f68e8b0f6a548c26395db271e13b419e835306c22eec146871d155e2b7c5738ad90a3e196431e97f89777078c146871d31762eeaa91c4b10b62548c19e97e7254a113cc5c4bbb97762cfaa91c3cf0b3a548ac5bc28d310f62dc5a147b5b152167411b8233144e16ec1e7966306123a2c25882f324f64e3c19e835306c21ed293dc3cf0962132493d833d06a60d843dc98051446602451c527b8df21c1c1328391011206ec0de927b268e12ba745c4b105e6025c74595232f0b0bcc19e83533189548e37c82650722082404485d32c8606ec0de81bf0c0249ec8a4844107464f3c1519522ac630a345f59785177d3a2ec4686f9149a29e4b1881db02660d4c0a6938f04ca0e443b18aa70ba606fc41987230c02110474583f91545598ec5493bb25a6289c1e785bb096208cc179859d0b62025c37c870719ce0c34c4398cb0b921804c6696632da22224c64968eacc70c340a18d7d2fa2598ac66d2d30b621c1c89098c72c725f64c6658cbb152339c9dd84b105e616c4132833d3196078cc6784c72da2634609a814d0eca21bc3218680b19f0c34c548ce727760f3c25882f30b621c1cb4788892da2050c6be966326ea0d6cc6158cb89624484c65968f098e63365348659026a3d1ac65c71d05164fb452158c9883210442a281bf0881631e14588baaee70a2c53143c581b24be41e2805ca70b196cb6d81590d1a0a549c2886697775dcc31e984517755dce5e0977317996316c46828d168a2efcbb98bcab1870a3c1468b3b17b25c5e2808a7186a25c5a3dac7b9145228ac38e87b48f731c743dc8a3f14f629c40ed98c18a021afcc0356c583b65b120c1c28b14862a3c0ed850106a21afc0c158b7977a61145f65843851a2faac02caa9146a29dcc228a4aa69f1c0437c934eaf0b1c8cb634a27817e289a79dc28b14dd289e51385471e7558c6bc6988c9e77289c37c8f3b083214fa79dcf3b315250e667384c327753ceec548ce71e760a3479d98a925a6025c2dd988704ca0cf418698a9277608cc1798707051e2cecb18835b17860564a1c812d026a598cb689375264d58c61478bd9316e18f4324812520e93ceec548f3b19cd44be5338a3d14c6077c32d912e9e7762a4969823305e6025c2dd98872242454c17982370c1e3cea890ca67147a1c9464281ad30d53d1e145871d1486610c3414a2784660bcc2ce85b1012e62a438086f90bda1c1c7a385db04c2097c2e48601300a0c241c881d9037606f419c93e71c66289a53ace3d2c624a9425c8a30944f289c53a9751254929d6ba8828d17c22d0c5e4851f026a604a513ca751456289c5118345224129d6bc68a75149629fc54d83452f0929d6c5e977514e962febba8a62af1b29e45268a8102660d14bc658059e8e62a49dd968f300a60462628ce6950f5b44534ca8714d1601611b82f33022339ab47d68f300960462ed85b10bda079cc5f9751889e5d42b68c28d2da1222638f81e71112196407798110d0562fe2ce85c90c0216c489698bd150e0eec20b83deb17b1c7c0f398bb8cb204d4707512d94ce28f4bb485eb14dd3d1e7a3912d31524a9425f988cad1f0a3cb4756d1851e2f42543c28b150d4eeeb6892d1277562e638f92c503d614e4419886b2d7262761468ad6a58b1c7c5118a2903c24b12c46cae5051a28da99ed33d00d1339e6738a2d0516289ab47c28d17a94a96571828d146944be1a596f69e8f44b43838f472fa608dcc54870f0e1a5a3c184912f070a4a92c32d865051e0a345ea84c517ad6196b6884c5300b29ac1458a8aada34b44546568f89866192897c6f904ca0e44044968ea25b3d1c1198237016202f4896912ead1f1c1c0dd81bd070a12ac132934724f54a9605880bd225a0f7c1dd83c3313a009406e92f9023612aa896c7070796102c2568685039a1104c4e4f47846e38cc7a34be3a0e62fac25d8be2a0e7131425e8be09e8f08cc37c870f0e1a1c04b47912d20e60f2c952826506c204943258f46a54b1be42e9825b0c020e440df96d0a0e70494839512d8b7662a4383830d25a6621c132912d06ce02f405892a5082a36ec32695970ad64bdcb3152a5846644ba896c5bb31524b4cc438265061a08cc1ad98050c9204947a3d05f0c1e3d1c077912ca25f4a94307912eb10f0c3437c870f0e1a1c04b4787070412174c04498870ada0a7c93d81c52cc5548e05e8024a2930efc02e5121a29209bc8904ed19da2548a952d269254a623487458b786ce6014186512f9e8e03bc89758b5954e2aac27f8a4cafcf0a34bf358b395420a345f357bf8e021c1cbdf4ab1956a0bf455858b1b0720bf447358afae262bdac56c2952fd962ae4f182fb135562a603b9872addb075cba696ecb14b4094308901ca80b50140a7551589fe5452ba6c70f0e1a0454ba6564b8e021be41b298a48a271c0437c85132c95629e1298094b14b193436c545183ee5142c51c72506fd6286176823105e1627e0479886b13b15842b38600b1371c841bf4c038682300ac42d1fb056a43c2c41d0d123b60ae492758758266))) (q (ReplayFast.packedGroup 6 0xd4c53c978d150212c414a8dc309da5fb2a54c1ed0a713cee149829514fa05941ac83368c833cec54745f78bee021c04b98a90df21c1ca5495cf29a20e349ac833d04c20d4c1b081d9037a5e9c17693752da214ac6b186412e095346a68844f2952534417983092f4617dc25f81eb0e3e14e4419886b051a2b5cbedc65b0c8619fabd1c6f92b9e17dc22797a2addb0d84b7657a3851a57a6b7597a3166d5346a54830905e61be4ae785f70a5662a438394d11452288c45195e90c22112451780b1017a5f542588a7507761a12beac71f2d7221bc41b93dcabd352a4c5485f729a212fc37c95cf1446078438f8539106621acc1d54d186120bccc5f836f29a2079c26286f92b9e1c7c38085ed0c221124bc783610bd660f43ac863509da57a2bc7c1e7098a1c7c28d9775148a28fc527865b2912603441988430a6a1a2c276945d14915dd60f384c50e3e5fecbba8a7aa9a3079c262830905e61be4ae7871f012e1c04bd4883310621d8c9b196eb147e5fecbb196c514f613b419e96eca95317dcc548ce7295202fc18281e7098a1c7c04b828f317a5e3ca6854a9817e52a2bb9c5e70ad952a6a5498a919ce079c2fb84c50e3e021c04b98c922420a2c52197fb151e5dcc2f592e8af4f090411d804f045d52a605f94a8af4b215c35b578fae7603bca77573b83ce131438f87010df25e5cb9d9762acc70a3cb3154a9b152025c04385f7295217acb72577383ce131438f87010df25ea4419883110761d8c9b187d7225e290cbb196c52e7713b4b90c33d2e3717ac36e54a985e6339c0f384c529520a3ca68c71f317a5fecc5d54a985e6339c0f384c50e3e44841458a432ff62a3a5dcc71f295253422fbd8a9311a02fc2fb8bb9012e4d3e37c927b06c20e34184934f089e14acb18534f8df20d841c881bd0a561c1c2588e3327a64f9c3009829002e1724326934eaddb17ac3ac527b83ce49ea996c4b127ce38ca299c1e70a665f6cbd24bb9817e62a42fb81e70a56025c37c932d071a0d4c1b08bb8a65b62a43918a4d0bee0bcc1848a790f6b04cca0345f7b1524eea043c5f70df21ed40439359037607641c6836106a60cf41c995cf0b3a025cc54932d254a610c1828701051a2d0c5e48bed02b222040bc98b30d7e13b4c0a84e8a65b17dc37c87b5010e0e341b083532b9e4cb4b68d67b060a549ab3dc71f2c970a342278aaf15b21dac5735527824a4d6e321864b20514cb62fb86f90f6a021c9ac81d9071a0d84ae7809724f70a342278b452e322fba745c28d177d29ce25893271c6517de37c87b5010e4d640de81d9071a0d841a9833d0726573c04b98a90e0e16ec5dc85f72e1a0bb49ba8d630c820c1495246418e3e0c145118a39312228aa2fbc0970df2573c1c9838d06a60d849ac81d917720cf42fb92a514d6292c53f8aa90e3a056431e868d02f238dcbd3876d153629dc3d9971b265517de04b86f92b9e0e3419e835306c24d640ec8393177206f40dd82610b3a16c43838e8b05da4dd4b2d8d630bee183c91a90cb247a0f54320973a8bef1c7c0c885390bee20cc5398a4e9ac712c49938a748bef1c046b19809154a2a7c27585f726b53a2e04b86f92b9e0e341a9836126b207641c98bb9037a09842d8870724f63a2c3078449246a29d426293e7145d3a2e7458a232dd628fa745c71f1d16131451c876b14553a2ec048e8b14f52ee65538a4d15022aacc5a87232e32183ca404087b1524eec0438513860a339a0c8c71f0cb212e4b3d4087b1521ed49dd8513010e16c405f8ce703c64eec0c896d1098e0494444c4c32041064625e98d0810f339c2d8968f010e17b426281e30bb65d42043c5b119ce5a3c26288892da216ec2ce87071772549c0a1932b0bee1804c1485d304ca021c0c881fa810f1c3c386808701ba5bb25dcc28f051a5dd45dc4513b1526324289512fb06621d61458a3c8a2762a496987b50e0e144cc009527225e21d428998a919ce4eec3da85b1265a29a426397670796130cc47532da7761c7425e8659026a4cb4c628a66a65b0794bd548758f6a1c1c2899527300262a4969968f10ea44be996963890eb62a467381e72776131428985bb0f6a16742d8809710ea44bc534932b0bee1804c148a850ba6112413297a9067a20cc418876310d64d8cb628681148618f4b258a8ea25f299c2628659026a631243ac4c50e3a16ec2ce85b110ea1964534932b0bee18042e98265067a1f64c2d87d11e7629ce435863d0d0117de2fb83bb2fa921d60f384c50e021be434196f9191a21bc19e8f3b106e5c82289d8a919ce4eec3da859d0df221d4b4798b931524eec67385b10a2629cc533865b026602fc2618f468a2762a43da93bb10ea5a3c2ce85b10df21c1c28984b1097a29a498d81bd095a0f4c1e1980a8a275dcc099865b0e3a323479d85131e8e44ba43ac71d0b3a16c4c669773311621d412f85c9041e08e430083db2f1d6336bba8a72b117079c26287010df25dcc32d988b2912323419e88331e765c86b908534a65b600405880bd2659632e08e846cb19363245468305145963261808303146d566e181959ab18b02fc7a358bd851a2ceab9bd737263562ee1468bd8b1731724300841931920f3c29f588b8cb60bf4b7b57f98b063832bc7d78f098a1c1cc5e8a69228a4f9c1dd988b24364474137977aafcf5dcc539578f860e) (q (ReplayFast.packedGroup 6 0x5ff455497ed14fd054e5408aab316a5fb200bd8a919ce4eec35f808714d20c14147828d317a29c409284c30c8617acb61850f02a613dc00b8bd282a71c747ae907901ce18240a94a71a7761c74182968f30ca113ca7880e72e7529a6c5486bf19ce4eec0f1828f051a62ecc5e83511ce62204b47978d17a51db6280817c8ec312f4c3c46bfb1520f1435f98c919ce60249dd8a710ec232145348a750eda565454485eb2d86005e70d801694eb190c26187630f6621ac0a6814f14ea5b72642d8a9078a1afc3b08a7119ce63249dd871d225e1f443d9886b0986190cb6e8c85152a29d699f868094d34eec38e93ed2d1d1d865388ce731920d2c1a28a7d2bb229c41a5980927761c742f6968f30ca53bc27e93dd280e190cbd58833106206d40d68a69102221ac9b1817b090e1a0401484530c2239546be968907762a1235fd8a919ce4eec32098c90c7a602438e8a7106a2140435f817d035a130c0a696ef304e1d82538c87514851ee696d8a7c81e303c4521834914f90f16c5483c5067a29c41a983610f7233ec53a989d05f21c74146964b155e2b649c28ae7254a0a5434684b12bbe370c3e084ed2f8929d653a81e3051a2cdc5db8bc1060a6302739c305309d29d6099865b05fe078c53a4cfbb11a3a2c146813305ee2f2c5a28bef052a577cc0987c50de25ed23dcc5ed2e1a33ec3dc8a29144628ac51c871d06da196c14a868d2bbe1f143e187bb110606dcb4647b999f6130c67d970d0f7133eec468a79149a2a0455581db14ef0a54bf74a71878a0cf4c5493bb19ce534453b8f1506b629c425884c52d1e143c7394a7183c604cc17f8a71029a1d7c3db9761052a33ea78ac30d3152339c9dd94d105fe549a53bd8a914ee339a739c6f90a7d2ee6c2c94ba878b021cc5483c5271e4eec67394d1061a2ee49c78ce705fe04947a980eb20392ee6c54938f14ef60249dd94d105fe603253ac71d309929c632d82ff2dee16c409982ff2e1e57dc02f820f14e128fe9e9856c8f6b0eec25743c5810e62a437c826b078a5e9c1798e73072206f43da8a3f14ea4a942e487071e2a17acc5b4a75947e021c13583c52f4e0bcc73986f9072206f43da844f0df20e440ec808704c6090c1358a750bb60a3455795c70bd62b9a53ac71f2f4e0bcc2f684c52f5220bc9b595e9018a09d4107979b29e128fe043826b078a5e9c1798e730df20e440ec81bd0f6a06ec2e498a9147e4a9453a8a77026660140a6875f0f6e5d841498295276e29fa51fc08704d60f14bd382f31ce61be41c881bd0f6a1724c5485ed147e17ac53a861108922ee451497d514452ee6c5f836f2f1d28fe043826b078a5e9c1798e730df20e440ec81bd0f6a17242f598a90e3e5e9c1798a75147e288cbfd8a38947f2ee451f47b58b9262a4383988d0f6a610c9a78f471e2b12c49968f151c653d1e075963094eb1c1c2588a75225a3c569e986009ce70f1418697a6878b021c13598a90df216c47a3838d046e08cc78a85eb0df209ac2e48263041216c42ce8f47072206fc0de81d9071a0bcc30085db1ce60f1493d92a5316e0a34839527b8bda49ea1e2c70727ce0eec1ea84412d22049402083a3078949ee71997509ce709ac37c85c904c616c42ce8f47072206f40dd81d9071a0bcc30087010e0e44b4c02871f1ce65ae4340863d14f539ce38f886f10ce20dc3db853509da39cc12c963b2d220f2c20e4e7389da0cdca2e82931ce65d8451fd775147d3c5637c98a9010e09ac2d885851e8e0e3411b82f30bd63c52896c4b127ce29d278ad88d0f6a610c93d80e701d63be479682c1056a3d04b2d8f148f6b62345538a79149a1c8c3da4f47a7765a3c67398890e3e1314a6882ff0cb604ccb5c886f106e1d94bd495bf01de3d1c89654d1acc65f9a5acc345068e2d62a45c63d2f5a5b6a890c50928dd29c6186823e9483031c0628bda8bef603c19c4183897a56f2078c343069e2902043c0bf2f4617dc04b98a90df253440c18a7101e2021c1b0838d271e0bcc184948b2549021e0c198a90bee53440439121271e576c9c98415024a190c83f904f1c2e3f32890ca71030617dcc5497e1254929c60c198a90bee534404b97df22420e4c2a395db05e60c2425884ed2e2e28e45388a22afbf1be40c198a90bee53441b0981506120e320c1c6f9315217dc043968f2fbe62a467385f729a2025c0c18305318560ee308860f2585005ec1480170c99602e68e95bcaf4702fc2fb809731521be4a6897a330160d841c6938f07220bcc18492a503b26054a45c4c30e3a0a345a1948b1779605637c8361072207649c792a5071a0bcc53b980d8e3a6102a45c1330e021be4c10814d0c6a1d7c36d87b709da5d8415b948ab01762a404385f70df25e8cb4797df8bd65f7ac04c1e503b6290a9c2caaf15ce2b649c28ad6afc362a42fb94d1098617dc05e80b13152534418280870df21c1c146897f310e260c18492f7071a6204176826106a65a0cbf057a3b15217dca6881250c86192c833578d8a0a0494325955aae2f4e3c1a9833d07260bcc3dc5121812e4a945258aa9060a5c5a0c1d8a90bee534404b8ce73192130c673818322415e169158673245d5b4691392a70cea4a8aa68d3bb29a20d849c79843154d53469dd988d012e5344c218393271e0c24bee9784a9a329345558aa703b60e4c9c782f30612) (ReplayFast.packedGroup 6 0x633e760845d31a238421fed8cb1d823ad422e8e110a42147428f851b187230b41fe98cf31a30f543038ebeb19f00fc75384711d22044cb4993c89c7303ac6dc4c898796322471c98cd808e0ed2c65c45d08123842c58c5210a3634fc6add8b108a11176bfc8d5a82bb187c22e40818f2a0204125815d0e615fee28a97fab18b1cac1c643f58b820fd2c61c58321795e6e1e5979ab18313fc1a79496afb30324bec479d84061e72a20c1ed288162fe37c84449f1b3ef415c90029edb3db415c8f8cb17719a425658b98c5e0a9aa9dc1592a7652eac5bc6450c862882c5ac62d0c521c42c59c47921b143d623d90f48ca31c5434694bb0ca21aeac58c8090fbd62ae31186210e21602e0f4872130160e0ac4fc69d0675627634584f50d6d624617a82950fb2569419055698e3213ec322868d2ad214c2a13c0c9284d5dce2f19772b11f17c42268614a89f07a4a27588d867a4e3ac45c659097a1a0ac44c3bb27ce621e0e68444a89f513c07b587b851e56fac3cc1350e425d6c1c15759826a12f4bac5433a86656fac37c72303d6113c29c534d860e4d32036c46509d501ae036800100d52a561808a94b0cf173420258598c866162c32c0e91f0d618e0438422b0c36184147828b14a161865b9828d14ad616eafa802527f6013c14258598c8a2ed2c27cb9d051e297ac21c40508410a1e1038286b08307a4431583d87460e7c211583983d20e026afcd5f1ac1609e32284f524a95f662fa94e32fb209cac10c63b09ea115495b58158c4a119ac06c5112d015e5ebcb8ff4ae2f5c5c7fb5809889a5252c02c4f50c7641eabfdc3652fd717ac36f5703828655bc99396fd2e055f9e05f81a2afcb025c13457e1a3164612befd4dd29c65f6640087a683a3074468756578e460784b2b57d5964a0a2c5954bfb96a62fec1a48c12af8b2cac5cf834917115ee613c822aaf6b2df41458b9ca9ef15ecb52531f822a53da2e9c4ef263d169e2e985a699a7065466955b38bb656cabd8c1e330115d5634d9754aec30bfcbb057ad8cda5f62a4fc5f5293d5ea62be96a2ae7b19b4b9e56fd8b5a5bf2a6fc13d29bd56761ae959c840b0e7410255598a425562bd3c71f0a695e8eac286770cf2472abcdc40731295e5e7f584811ff95e3e20a826aabd361849935151a1d23e8c8a895e925455e362ce8600aeeb0eecab7487b90f64fd4239906eaea300dcbf2422b809e08aaba7c0492c595cee7e6847b1f853fce7f98ffcae2f3ff42418fea98f31c8c63c93beae1f033c07e479d8b8e1e74083542f8e4650bc30a4947928e2e6ab7bcac905162b0ab79c4b7174d184e39186130a6d5ab66be84c88b4f169cb564863a8a6218c9de5637810658da734c47f08ea41aa386c70f0e1a39a2b61d017205211ec80f56b98aee4b0ab5ac5770afa160c940422b8b4e08aa9e6d3cd0b02160c8ce44a5894a13aab46cee31dce11ec777567b8fe20fcab31c45520b9251e1458b7a927724ec14589469e8b11cc2408f44a257011c022912aac9718c4c6554eb8b8601f4a7580a0ab6715ec9bd539da73a56caa1ec725287a51525a5c2ff30412ac65588b4aab676224c3d4ab1860e2ac2897d5b3225d4126835847b209132de0ad84f3196d58c67c091c1214e44e4af4c5772e5956fe3928382a32b4654bfc90a6ab6762c41839838a77b1c9430a4ff3a77a3fcaac2d175238219d48e254378e4650daaa4c1ed0e4e14e49a8944aaa4f0fe4220545d9f2e132224bc659092d4fb61d0839f07bd4e76c4481e503be2af29c2c0b9083d4d3e126816506b20ce299fc68d02b24cb6bdc86bc96972d2c17d8abea58f02e46b752a5822618ca93dd4c5273a52ea897d8ab12092d3e8978343069e2d3a897cb6d06823022896c58b2cb53e5e2d2974e9e8f0d149a595492b293cee3d98e289e2b3cac0738f989d171c7cb794e558c7a358e38f84b92d6a2c4a67dc36704d53386544986706a262f2646c70f0e1a174c12c989f011a075a3e4c36b0cb60be414a88870f7e1f24642d68d035a0c8a5a0c267065209aa544c28f317529fe31d84bf09f655aa534c63d14d256e253ad41d274d29c625789d294d334743404a499a3a5b6a440cf9701ce3c7a3dcc20904c51dae1a88a8e878b4dd46be42178092085a043d63b04cd005e00b8153002e60fcc5486f9002e573c673808727760f14b4746bfb0de09021e2c4c503c61be4ae7828f089e62ecbd48833106221ac42b83052fd5021e00b808702a70d9438086f90a2a5c6a043c087002e62a437c95cf277663240a994172d1d054e37c95cf0c82339c0a9833d2f61054e37c95cf19ce054ca688641078a1ee41a397b0878b1be4ae792d30e020594ad98253066e08242e9829d053e09ac2f4856d258e618a0a9c6f92b9e190438e87010cb6130c64696db10ce1edc79d9760802f62a438086f90e0e0f1400b8309071a4d641c9833d06a60d840ec81bb037a0bb4149937502a61afcc46967b25491afe35f9585051a2d0c5a38305098a5f0427684f109ce2d0235fc6bf051a0c143b58bed179218f467095de8ed70c1438e84c5089e5e5a35fd843051a1c8c2278bcb0ed62fba0a9cd6302a662345118a2b14724a9431e868d09fe55aa0a9c153149a293c52583052f8213b427884e71491054e0a9871d060a1afc27684e714d22aa44408aa094d3606c2798aa48d7f))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c99086828a330ff428e851f0a3614646328c390a1e30f4633c63b18753196290851f0a3614141fc8c2698b330a431d8c2a989f0f241e78e0708f63a2228cc51915230ff428e851b098e20263218c44900b0bcc3f8c2ff26562fda28cc3fd0a42146c282850b07f2191461a445d801e008409143f7801636721f8c59f0cca15b21dacc2f0c7630c2106c60707fa15cc10683b51c161204750848308f63abc6898e8d07e2127c71883b30e6611743ed8e53075200c462c43f1822611a426d8cd3083d0ed610683f1076a10441fb445d8a42147422e43f18fe2083440283f107ef0ff41fb851887e332a46f9808b0fe61f9c403880918ca0f441f848058fe208341fe840d189e380423c8dfb19da044c65485210a3e146c6678451100a1ccc1d98ded093e581c234855d07f20f445488c2703ee03fc02a83c6989f15cc2418cc300620ea43ed87dd0e66201c1d98c7b07a2389a3f8c20d07fa313c3f8840d18ce37f42418e968fe315cc20e87f1090232a46f9808b0fe61f9c40383b3101211d46f68c6519da37ec01b92ff0a1a14446644c4f883210446278c67890211fc7004c4f9bfa0fdc72247f19bfa32fc3f88e44841b332c10684170812313c65f8e4501161fcc3f38807101231dc1e68c8e989f319c40287330fca31a40458c4e98d30f5c28f8c8318d1319e1eb8c9f0fe61f9c627880907920ecc6334c4f87ae147c627960b079232b264fc3d7193d31ee661880918f5327e64f8809011631a264fc5210a36313c22880ef193d320eb0583c91c292026290851b19a908366658ea10a42146c1eb8c83079238c41d987e9101208342284ccb87fa148428d8d0308fe3abc20a84071996394c04587f30fce201c1d984511c6203a41e68c829a07105c209840907fa148428d847f1986392c04587f30fce201c1d984511c4e03a41e68c7a99e311fc6814cdf8b9a15b266ac0e908a131661f48cf087ef15cc66a825f18b20ea43ed87e507ee18446ba4c598066316266ac5730fe2184464f47f18062022c3f883a887ef148428e80830b8e0fda664c5210a3a147c28d8c39077630b264ac0a92e55323e1d98e2298ab18446da40438756010a51fc4c72d0110063228d1a8087010c2008e070b0a28fc7054c4b8b864cd2200c04307690fc61d98dec876b18446c8404387fa010c1da83f10906181c75743f18aaa148428e848118aa1f6c39987e50766100404583f1010611ec62c8c4b0582098412f8d7698b318446914c559a7e120c6a64401880218446cb44018902146462a840108f618446d24c558c2236a228cc6111b35100624f85550aa2119c9d8801507f20f1a1dac04307fa15542b783b5080200c4240847b07521f6c39987e50766022c6a08d331a6a351c26d849f08cd10061fe847b076a325420c840088bb1fa439987f50fb60fc400183a888030ff402184ed08ba0ecc240840088bb15bc290851d0fd21ccc3fa87db0752181c00183f119e110062aa86071d1a344c75096071c610ed602185b10b220ed43088419193d0ed62b78033075262c43ed80eb0fca022c2068d9a8117148428e840080870ff42aa80430116161428c87db08ba1f941da8c8307de11ec6348c7109b64f2462a43b58fba201c3ed87e50a42146c1da83ef08a203a462c8c95081e34d262cc56f1c19312e65c8c8f195a581c65f45198ade217c6418c5900664dfa22ec45d090631ea22ec7db0e661554290851f08f612042418e971d0a3424b0398cd1c4d0ed662598b1041b03bc6da408b990235542b7847b1d12155403d93c91a1901ee290851d09b6394442f87db0fca0fbc1f88ebb00fe1064664404387fa01ec2ed859101160144021807b0a42147c241847b041a1f6c39983b508ba3872106cd3f26fe353466a8d410062334c64a408b8a32022c01b85bb00f1022e03d860f19bd01ee625847b1a7e1f6c3f187e50f121ccc6a985851d1a356c68985590aae148428e80370226009403d83f11ca6022c0498ccb041a361a6adc5210a3e010c02883b51c61354e6258d3f0fb61ccc290851f1a1a354c0218051076a38b26a9c47b1d1234fc3ed87e51aa635562418eaa9aa715642ab85550a42147401b81132792009426d807b07e23942625cc4b1aa5146606f851900860144290851f0a3662c422888050e660ed4699451981be1554290851f0a36120423d85193162114440288070e661f749bf8001076a34cc66a8d412c0e351a28cc0df0ade148428d85191ab60ea2678ceaf1996103c729451980661464625c5851aa9146601880270ab2155c28c8c4b1992343407d80f926265262667c0eb1b2132260458024947f183c6c8445dac0a33c21fec3fd1a2d0fbe290851d0b820fba1d9c5210a3e0eca200c07f07e10ff651f8ec108ba38441fe8e5908022014290851b08a2105c71c8cce947f11747088a3f1d7e0ff472c85210a3a147c2e083ef0fe61f9c1ec8c88947f18446dc44018a4214743f283ef07e2170403f8ec1082e333a1fec45d1c22101c1fe43ff822600921fed8cb1d6a1174708803f073e148428f851b07fa10041ff83f92eda27c461392f9319e3a9c2388e9108be0e7c1d58a3eb1a31cccb05576d9d821174708803f31a25db2c69c3072ddd5db629f96810a821bd497f976c87fb3ad422e8e11007e0ff4c698ea72d024bfc2388e90984b131c61258d3b196) (q (ReplayFast.packedGroup 6 0x129454d8c70900b07d41c547f180f612941da851d0a36147c61c82f30df21bdc1dd85191632592c3f843b5894a0ed403d86f9008618d4378851d035606dc373851f0a362c4461c83bb153611142588b1901a219fcba18aa1100a21c407786470fae0e0c3958c1a9623129428f807b0a3a2c443968c150876010c602858b0b0e3112602c07b0e520ed45b1c647008510ee02186350de206ac37386070c1e10ea252c4a50a3a147c61d44a5894a2c4603d84c7153528360fb8540876b01ec37c86f7008618d43138625076a30b4394872d162212c450686f10a3a06ac373851f187a305461d8b6318e2338a588c07b185a1cb439483b5187e2c425b1c51d0a3e0cf41a7834316c64b7c6024b118a3e147461d8c15187a010c31a86f10dce2c446388c550b6219f443887d72b71315626180430c6a1bc40d586e71d3619fc3088d26987f01ec02186250df21bdc5064c2d876a010c312807b0df21bdc28e851f0a3630e4506c3bb0a310ed6021862500f61be437a83f9087e0ed43c945198a321112201c3f90776333a03dc07b141a30fca398c2d187e2834287807b0806283461f8c5518cd31c628e851f182a0c1c5884c67abb614740db86e70a3e386c60a97e31621315628e851f0962130c29f85071621311662a8eba987f192c0214c2d8a3a147c70d8b6297ef188c3129684941b010c325851d0a36147c03d8c390086142c28e851b0a3e30e434d83f92ebe18946654a0182e21a9c19b440380f6100c73048098c1e181c6d8440380f6100a21ec30130e1100e28e851f1c3630ea106c34f2a8101ee03d81bf0806083421e84a58a3a146c622420d8a361b9c0db81ab0a3a1bc40218403094a0eec40280430de214740d581b70dce146c58c820d19fa35f2402c6350b1e161c1ee83e10962017c58c83052e85129603d81bf087b131c98d443b8706347433e440388060fe4a8d44038e0e01ec0e6843d095e11840218625074a10ec66780d901aa071c6ea946707fa191c012858f0b0e107c01a83e080f701ec1dd952687fb15642b5864680f75164201807b0962010c31a86f10a3a06ac0db86e70a360e8c26383bb07fa28346228b19088a592c70f858f0b0e0f8402f88052e85100e03d80430de214740d581b70dce146c31283fd898e0eec58c8c451afa08365fb82ff309901ee021807b2a3e083431283bf87762022106c70707765d9208bc3a30b16337a03dd2f30e0201ec0e283f9094a110203dc70727cd010e03d8117077e5dbc50083bf022e01ec106804307fa1bdc37a97d3187e5a042a081bb037a13a427393d3095a0f0c6168403079611746864c3f822e14141df4a9b8df21bdcc444a01877e045c290851f1402386c6144a01877e045c03d83fd0a42147c500863b153614fc98d8507037e4bcc6154a9b87fa18ec1df81170a42147c3948c8294030efc08b807b0df25dba1dfc3fd0a3e146c64f83bf0776190c61f43bf993e0ff403d8117077e30b428f851b087e110438381cd27ce335468143bf80f608341fe83bf15360f6463343bf808601ec08b8c9f07f231ec10683bf1a1a0f2c21f84410e0e073406a80d927ce327c1cf81170086147c28d8a011c3e11941d68024877f0fe41cf851f0a3600fc0898c71199e0eec1df8a01004a1a8caae4c71822600fc286812895370ff403d8117193e0fe4106851f0a36332c20a8c8118ee11d47448a9b18e131de64f807b041a147c28d8e9b18ee2a6e1e5979b01d2202454d4c81997211d465f4c7b993e045c1de85fb07f210fa633ce9b08ea3a22632c16b0049100e230845f09b615b42018025007e33c46844c2d985a120423f84751c02136c6fd4c2d9bfa11ec2418e8109b63a5a1dac1c7087213aa08bc07b0a42147428f851b022e0ed461c8c2d1992202625484a7039a1c1c22243b58a3a147c1da880918ce30f2404c3b500f608341fe8809077631921dac07b18b1045e03d851d0a3e045c1da8c7b18b230f263dc51f0a3a0ed4633cc6707f90ed603d8117041a0ff4290851d10120eec1da807b022e3166394850f0a7d20262a385210a3a20240de81bf095a1c1c2228c0d185e2c242618c7a90134c6c37b86f90e5212b4c438c64822f01ec021851b0a3a14846168cc90a3e30e450683a52d22202408b92f908da0eb41ef92c917592026c5d93e70e0e199421f83fb0ad901ee1fe851d0a36316403d8808989f10fc22087070a330734257407b8a3208341fe8ca900f6313c21f84410e02071c275407b9952146403d843f0a3232a403d8ccf0a1633b203dc20d07fa0f3c1e483d11c0e32042bf848300f63aaa676cca918b2010c1fe851f0a3633b4681c645188133b61d2845f1c3e285c31d8a1a99ab142c667c43f08821c04a9b4ccb89c613943809554998702dc20e4cad82e25272654cc59193f0ff428d85210c8630ca647c50b09c5320e70d8c2a98b3131c1fe851d0a3e31643218c3a98b3131c28c83fd144e386c290851f18b1289e3948a2698cb148428e83b4944f141c51397548d471a7c351856c952308d4082451995220fe428f8c650a42146428d8c272bb6302c258820d18522c1c63dc3071905319663d8a9107f2148428d84c718652a4628c8a9118c9320e37881ab036e1b9c7074c7b8c860ff2634c0d10889319628f851d0a3630e4aed8c150962083461d851d0a3e1bc40db86e71622) (ReplayFast.packedGroup 6 0x2c8c6538c608cc317fc586844919522afc3308a37051e2c0ca8198ae8cc32b4c2ff8b0d089232a455f8cb92d66531441d87d71062215c9b1882f03c21c8c29085ed04da240c10c8aef0cc22bdca818c85160519863e084ff0d1a0564a5d83492bf257cc9b095cd0cbe19849a94cb98486093493d8af6995317fc58684490e4614ac38086f92b9e4d3c5818af71cce32a41a1868d0a6e2b4ca20882f106220ec17987c110ae1f5c9cc8c85056654cc121832098c32c7c6308153157d31862ff8b0d08921c8c0f08537105e20ec3e087d7197228dc1478b0315a6540c416836115ee2bbc14a83450bd6318265cc7071c4a2c0c1a598a317e22b4c17982192a660bac121824d05262bdc655c159063d329658f85ff161a11242f68e672886218c6558b1f0bb63292654cb1f195232ae27d8b2299532c7c653c5eb194b1c0437c84ed0dba0d9427e8abe993f2c7c107821915de0a5419f8e670e4e4bb4c48837f0dd21f443dd82d499130934a818b030bb6099c14780b9146d32161bc8bf12bf5320e0a1866d26560bc410c831299034c4c0934c7d808e166c0338cab2b210ffe01b83fe98f70db4099877898ef11fc7fe480f8a6a1224407883098e3031cc044c678cce319618982ee98c714dca8584d898c305649c19449105e025c3e0826904860c7a62ac361318931362a88fda988b0d1c3784c3f973e2cd4145834116fe09345c94c3b851a17cc391986f089e585257fd64b1af92bf657e8aff30422c1261cc4552b9530c6383822b05dd30be0f29878985b32946494c298dfe12ba613c41d30ce1092612cf8d209d306e25a84c3162d30562ad85530b792ac62148ab0981b157c2ab85bc981715842ac85bc850f08241434b5da64e4bd2404d56f2dfa5cf23f8c721026a4c84c454247a9fe066a114cd8f013a30346058c63008a08a46df87f11c1220246bc85c316ba34bc2be802b217a1e043ca878b048e0a541094c0d9b1e1fc470486091c09302e6c7880916ba0dcc1bb8c0d046e302c5b84c0d9a5e08a46df82b11bb1302e40482291b7e363c5ae837506ee0a545b74b6381ce0282404cd2f1b1e20246538c0b01ce318c60687f11c120274bd487810c121e2c7028e2f16c530366c7828d18172024653837706e658ec6f887f11c1234bcbd48c05805e5aec3c348099a5e096c6b98de08fe31fc46b98d2e8fe3363c04e8de104ba35e45ae87f118c601141308ca7189a202469747f19b1e3784602825d013a09846538d2f2c9e00bc3f84c059bc238141308ca71a5e00bc6ab87870ea617ac653964f06e60dc46db83668fe31fc40248b6387a637aa3f8cd79013a1fc45aec09d04de35e25a9c1e503d228d2588c09708491d3e6a78e6d0e9e2c44758474faff2380c20b874e9623183c6d6474f998a1d3c63e8b111c060f6404f4b118e9e31f46628b111d6e4d047438473013e0f6c74c4b1188f6342ca358e86960f54ac42f474f998a00bc6d680e71622393403f80a1160e1d3a588d6711b065cb42c1857d1c0610247584b0984de2022583c5270a5201140238d6c956359ec69f48658e360c0c43287d12f6e1f3a549c719260d2036809847b2011202603e87f18fe2152c2a4878d8f1a09223f8d0bd0f5e1e042a6879504911f162bb969f29ae36523d7cc6121791bc617c82950d1a18f437887af1c511bc63db87c119091bb614a95df1e761f12373c4ff03c255aa372d86f26a261ea371c4f510e5141e27b9538894b115432284f5090e21cc40f880c887713dcaca948710e508360de9358836f1b9437184550936135c0d9c821102d06aec15814c80f73b2476b82b91d8d010e290804300f614740d984a50a3e3092021c1b30962129403d80430c6a1bc429081ab036e1b9c28f85052bb6131c6058c2931a62c1a0d9c4a5008620240d985050a0e163c2a081bb2c421fc20d9c043094a01ec37685210a3a06cc0d586e70876151c60686350a1e0832404c4a50a8e01ec02186350dda148428e81b303561b9c4048c0d08762a4c106cc310a2208345ae4a938a1e129221dc52100f614742528547181a010c31a86ed03561b9c2a096810a7e07dc5848b5d0e522a4c6178c31051e0c1c1a7843b0705202625280431012155c2ac858b0b0e2ac45a981bb037a301429f87f10dee1bd42748b6308c212b421283e707862c42602c50509492d4e5a984a4956312945588b538a0a1502558c0431012161c03d8521094a30541f3805f0a8e2d4c28f8b5b0c6a1bc40d581b70dce06ec55b8c05264e2ac45b084c32e85301628f84a5182a01ec2908b5b08c2141402188090b0e12941ee83e700a2162c2ac85570a7e1bd42748b1108492d8e25285070a8e01ec02186350dda14840d981ab0dce147c605820d185510ee21d96669013129460a85070a8e01ec02186ed0a4206cc0d586e70a3e20245b18c0b180a2d6a60ac5092d013016615863504192d8e02186210c4a188c25284ab038a6092404c4a516c6141e39485070a7d1fc627386f50a7d129628f851b0a4201ec61384a500861bc40d581b70dce30cc32686350c4e2c2c3f8880897eb142c325416f82de3192588c0351911202626196ee8fe30bcc17f932b17e91296021858b0b0e3114021858710110ed6aa586ba80f70ed403d80432aae1b2432543b580f61fc439683b5094a2c442638c70962301ec3f8872d076a))) (q (ReplayFast.packedGroup 6 0x462c9254d0b96ee0a2c5cb4d0996ee0a3452d4d0396fa0a3452f4d018e56367a678d26d0c1e4a02676c6ab0c9533ae01883a92a5200c4671c0eb2c8131862b18c6099bf06fc1424cd5a23a09bc8a2446387420f0409e84ab08c615b2667c625022d332e135808904c93326018807d01421d343aa87950fc609242a583a8998b489c65fc611246532f6874861121f532e625e813526665d62654c0cf0509141e3478506994f07842798536994b18ec91b4c9f8cda5e7a644cdf92d31321626d964a98eb57fc6d74c6184a2223a625c5951cdd2d760a38dc088b3011c1ce87330e621164b054b4d96ba4ff258dc2b905824002584d03d056a404a219c0c703be0da4290987b2c6a1f54c2984328fef12d434144338fa621743ea88010eb60a3c39281e9311e17c40638571086603d42e080990bc21fdc1fa477582661dd4bb04af782b20d240bf466189f25c921e2c3c526550846530828f173d07260e48e9f1cc6183c6d341c99a8a072411486611bce02741308cbd005e084402480451c420f3463a4aef84de5a5a548cb5116b22d32330cd010cc2351236dc0bf034119861b983752ae20ad46e44211813a09746bf8b091b4d07260e48e9f042219841308cbc8cc3072474f821104ba35fc33086d11a8a00cc1b9837106ce05d46af98c2842335141088dc9056a379a330c6611d490a5e0cb960c84230dcc1ba95711a0107261b983750cc23a940e4961b1b9107260e48d448403136cb0041c98402025c1d38199039235fc019857b06e60dc415a8de703260d9c3558c4b217908060e48d7f0b8615ec1cb809d197a00c403e821102ea3584100874c842307246bf8cbd1a8a0ad46f3807d0062170c2bd8397013a1b6c100c7951b5e5a5c1008299052e20f410887308db70dcc1b8884d0db334b43558366839307246f382b51a8907261bb83732c7634043308ea50e0a072467584e91d2a580423b8e7e8cc335141b9837505723404ab88dc886430d841c842d58faa200422685f1018e52ac063844d0faa1f4c3ad885d01ea623c04b85db084107460e885eb06410746190866103a20b5436c8a37051e2c0c56993892a0620b462a8361157e2bdc57782a707220d1414a91e1037e1824142823323bd1b660e883210cc2033c14286d929fa2c0c569821929222bbc57b826b061a2fc415380b530d20a548e746d98642389433080cf050a0c84569821915de0cf4141824316061c94a48836515ee2fc455f829530660564ad2831e85ab0c8433082d483a30c8433081d105ab1cac3948b03051e28dc56980cf29220a141418af70486327a0e8c3210d2e19841bb81d1146e0a3c581836107221b6c36c41d186ee19841908697019e0a14141824303a21b645698a910e220b54581949104b62bdc08181f7193d2a460e195a283a3083c2aa98ab03a2070c54893da85ab0cf433080cf0506090c142832127125afc1ab8abf15ee056416a41d183a262aa58ac52729c90b56179820f0ca60b8c5778295063e572416a46db838662aa190c32116061b6c1478a368db71b6ca3d8abe8db72c8c1908b03069e1b6c58f84ff0cc2033c14182430e32524465c8af70c1e2ee2190c6db064228dc5918b1f0cc2033c141824303ea524457b834727462afc3ddc4ff297605643e381030ee2025c658432196461b6c58f81eb2a062bdc190883126c61eec55f84ff14ef0d249f847bbaa062bdc346866106be4e84179834715a620b457782d3852a0b4a190cb230db62c7c27d938285a720cc41787bb0f820c8c19081ad04860b4c10782808db71b6c5fb8a371646322457b828f16062b4c9c7835f105a2afc577829503ba5fba36dcbf7146e2c8c38b828f16062b4c9c7835306be20b419e8af7157e2bbc14a95df0f8221dc28095f28cc3198458f8bf70db5240e09297168db7240c58186db06be28dc55f81dd12062c0c36d835306c22b4c57b8b23105a29dc57749038db60cf43308b1f0bfe2c3437c85ed0e4a240c51b828f089a07a40638c713072218c04b87d50fa6176c3ad87cb1002217407b8dd70866185c02f83af07d216c4a0b8abf08420f942878505098e2c8c58d94311629240e3308bf7163d218e147844d10c51b6e3308b1f0db62c0c5fb8a37051e240a5fbc0cf258d240e4818b2317ee2afc36d8b03069e17fc586844d23092fde330983f163d240e3308b1f0a1e1c0437c971a8db719849c78b1e8cc317fc58687010bda14ac39184490cc21b6c5918bf7120613b427f95b1157e059ca3795e507d228dc063843310061fec3ae88592a0a185404b86b5034232940f88b0297ef1b6c59186610bfe2c34224852b0df20cf46528b0306a6573c57b9713157d240e33085ff161a112439186f90bda240ca1785370bb620d441d92fb0fae31845fb8b0298c31b6c59186610e02514ca638343157e4d3c57b4bf78db62c8c33085ff161a112437c95cf27022afc51b8cb92fca5412481c1e103da2afc9ff8b028db719842ff8b0d089217b463086db1206176ca1781eb03da28dca7e8b029207240c55f8c612b411b6e6308903157e1c0437c8905120213b436e86db0b1617e45fb84ef163531864818abf0cc214ac19e8363194a2c0a481c1e10cc217fc58684490e46329c29b883b0fae240c581834b28a5240e2ff8b0d089207843918ca70a6e20c49b19503300e2bda330c52b0cc2) (q (ReplayFast.packedGroup 6 0x2fc39181eb0be211340638895072a0e7c1d1841f083a176c2f584ed0a1a279c29b96890c26275c41788310b261a2c3fd88570d6e51b431c863b0ae60fac2a74db18a12365a6d6c3492be536a60f188ee991f0e8c1d2869b191d369e2868d969b3f17fc6cf4da593661a2c65689d69b3f0e841d180db088d3676959927908f64aea6cdc0bf0845365e0b395629b230a3c9de4d8faa0a5294a6e46e181b61b826c3d2df27fd360e1cf83a3083935fe16090b89af3008c0088127034513368179037099a40ca6bbd66b26ea04640954d478d1650c438a863b103e5fda69ac62d08cd342e1a18a7e9a1348bc87882bb249d337e307927a998b0a3c5cd4cb999720b045844cb99f9a0adc7db44df8e22137cc5a846c969b58ec2114a5982da629a363c1e109e64faa2f3c9390516250a2d5c4ff2e5e0d3cbbf87ce8b4b29741468b7a8b17079c2c541d18b92172c3884117aed228ea042c0852f8d02a60548d47022e07442d296b304be4e2a2d2c11703a207d42d283910dea20140398d4701720e842d582628bc70d4473945ab8412097cb4e8103011a0334b268337053a0c3a2d2c1d100e6045c0548d47079a0f441e9805f067a07d42a383710bb63894130825d06a60d7cb4e981702063a8c2d28bb517662e9456a871d0892131418294f08b4b16945c88b29158e39cc5c745a581be16ac2d28b7d164a39cc56145ab875e0e845d88ad112a62cc437881db060a03345c28cb91ada2e9a2d2c5a516662ab459684c5089245422d2c68d09fe07845dc947704de184489497f9211507461e881170a8e351c2ed85a51a06178c0e8833d06a60d7c2d58a6114ba28ec7398a248b570a345bf8b7b16e25b2c59241d18b4a340c1e881170a8e0dc42f3839107161bec17980a900a2017c1d78079001600d4131964d0d825e4c0e883bb0b561b1c52c8c9f02865d4a363c28d16ea2dec2268dd70ffe5b4a360cac3051a28922f3c5e30b4a02a468183d1022e151c6a383d300a2017c1d781d9037606f40e180790016003c01a82632c9a173c2f386c10dee1bd41c4833705de44b49a384ab1c6635e40e846c1875e0e841c694e105e607441e08c9483a3074468445e7875e1be47cb838d1a120bcc0e8ccb903a20a3456145e38bd6351a2d2c1170152351c1e886c10e56557c0288c550bce178c1b08391037e0a1438385a5312e57a418746c187a2045c05486c10d8e35b49938c9f0c62540c1554a5994b2294c52e974b1449202666f83908d8f01441e9811700f200dc0069503054a192cbc546c18152557c08b83711a8e0f4c0289897078e0a14140855d0b52071c0df81d5039a0934a8c86c12b260a9cbc546c185e234d415541178152202408b830b0d820f341e986c70c224bbc549d2132ff24322360c0a91012351c6bb85e90d812026bda8a9306265bdc1e883d31012342c25e830519892a4eb7b97b507a20f4c977831109863312363d84f1a8e0f341e883d325de3314907922b08fa19cc9149611245d1b06aaf83d100a20e8403997cb2d66033c1278285004a1c1c2319896822f0144189811689c30f0433695e8822f557cb9e9897078e0a142d4952e8153351c1e883d300a20e84103962b0b5a02a4b7e92f526fa045c36085e70bc65dcc74786670626613c27093fd0bfe50a4388825d0e521b1c9f18d791989138627093268d830f4cb7e811700a202a403c803527b2351c2d6937d25ea58ac549978b0e561b4436098c505c61c4413c826295271cac16d83610719162e32284c11525045e08b80a927b2351c1e883d3169a162c2d6820707425e2c3188c948b17162cb104afda0ea3f1415c900a822f351cb7e942904ba192cb7e94611a8e110c20683bb00a202a403c800d07a24f6423483d315fa151c08b93e31af233149b8978a9af332f4664c2bf0576494a57ec313309e0844b588afd060a629264ac5e90bca15b261fc517184d07465128cb914b5045eb7e83d10a8e014403c81d1006a045c2608bb0822f0f449ec811714bd2a4e27d8a9289c35f4464144dd89ba138420e4117a0be03ac7ad40a980a2081c1e683d30742037c03980772dfa033c05c80a9004a093c64a96fd04da045c7ab904319923f8208bc6111ebe3f8c664904a815301dcb7e80b9302e4e2c10385ad25ea351c1e88d79169a110c05481170cce189c18982ec815301dc1e88d7925ea4c9c6a396fd1afe513412e80cf0172040c0fb938b07a602a41898e33198a434c15f9252815301dc97a8d791a8e5bf46bf944d00e6033ca4780b9302e5a749c583a100a2081cb1585ad26fa02a40928d7700ee081c08f82a10ada179c61f4d799a8e01dcb7e801b0742014410385ad07a60ffc08e8d790886333cbc54d79840e351c03b96fd25ea35dc1e893fd0cda35e26bfc0772dfa081c6a38d7707a21c1c2ff93fd1af317a423140a9a9fe07bc0eb810301524bda6bbc5c90b9e51325dcc71909fe2ee26bac27904cd32560128c95024535ce34e92c49adb327c08e93269ab7150429f81bf0df20a0a6aad2ef2e09354e36984249a9f12ccbd94d4d944a0a3c5644d47879a0f4c6a04d4586be4e826a0d1052d6a3834678ccf10c225b9a69ac00d00f134ceb478ce709762a1a697c2f7177d349e81a902b090240f2691c37701a602440eb4d1d86a22ffa689cb31166613145564c3f987e2a441a797c49a1b) (ReplayFast.packedGroup 6 0xb2c15681751c1a27ec6df89ca9c1b07742768e0d136e1484063835105ee383c0ad89bf0a0a61744e14e0f82660db4a42958a9c1b077427698ac876b540c45284ed1c1a239c416801911d6056448483490d1a07740ba85690046155c00882ab0242241432487150c7a37d41da80e71ff93836a81890911d60d2437889049c171c1c1404e078dee12ba47dc8fb195a23aa6e1c39f0746107a456c1530e560d841c881bd18aa0bcca8184cd0a1e22940ee84ed1b3e15a42ab85650abe0e841d28e07012e142c705851b089e22b429988fb11d632ec34a87230be24e0c1b58dc28a6713042994e0b83ba27cc4e188ff0a42031c1b581591bfa3826a42817a9c0f054c700c3610bd609aa6fec3a1074a04cc09a8dd9934e35f45014dc391ee20bc2578653107d22b61d083a5136e27cc4f788f3197613044f597bd1afa2672452c8ad119a4e3c19e872d2b9e540c1b088a9117223540ac8dc30e2e379c0ed88a4915b234439184ed115a22a40f08d9f1182112429b88370be214841d083a52a0622e41b58dc3108a196c32c88b5916a35f44624dc387460e94343868d0d2a2354464872b06c2603c27548ad9b3e230429083a3074a22b445a836d11a21c7c32d85f1089236e4417883f0d0e3744464868b0a2a2352456c82d1159255e0f397c0899b054c26689569b735b4c452495792ae23442b480230aae004432681272ef1255e4ab95db1199255e27e84ef1152365c46444cd82a6255c2664db58e3a1c8c50c4d79988a269a67acc4511cd0d8e0f8836327652bde4e589fb142a288448489af0be21c741b5815f0a42031c34a81e32db1255e05f835f1af113360a98d9f1b06025ca818e07099a576c7048af712ae258c2b485570bd60d8432686de92af36d44ab4af79bfa096c700495783ba255c57b893e92af4d8c41894c512ad1336a8180970ad2008c2ab882d099a4e3c1c98dc3067a096c1b092cd05e619242588e01111a056467a89092eba26ba67ac15903ba367c136839519ea5d746f0899c99eb23ecc028904911b265447589c7308a272a266c82d03ba540c04b8d9f1c12133444689b7132a031c67a89cb1be636e427989be99eb146ca62883110764d8c67a833d1bfa23ac4df815b18f533d6ae68cf51bb136e64759763138d22366cf8e092a06008c2b4882d055a0774b898345111a13cc67a876926c61f04418956d0a6e1c7c4d5488d8a3622346dc89ae911b37cc62a89a311f60bccb758a10899b20b40ee9503012e270c4d384cd143a223457b87690f820a54aef44cd80460e8c1d28df306c24b34507834509993826227844d13e5381ea818d9f1246246c488882d122e3824497844b1c0d38269c7833d06c224cc37889369c0f20b448b892f1266235c702c2ff2dd5380e48b8d7d124d38061d183a52ac6138c0e38701050537f61d183a52ac6138c0dd86f507212ee61a48bb89bf73db47d64df99f0e3dd415c8f629be70e8c1d28de29bb326fc0aa95629b9317c4a1b4dbf8a4236e614a893700460044484812102660bdcc098fe49b6f1cac1ab980f276d2236a81888c9b6b36d427c84ff141d36d649784f112552236416888d1236245c6228932911b13fc4e189a7188a2862249c50109f624ba0a9c39f074636d420e88bd111a1be43808db502a6247c24989db03ba0e941d184e313ae025c65889e70e2e13e46db85db2afe098412f948103760ce44d94db7874636d41cf841a99630e7c1d18a718bd6106a249c3a50746138c4eb815b03ba367c4e7844d0e4613cc29b883126c6360c04b849319625c844f344938e4613cc0ee8d9f139e11340ad853710624d8c1a895cc82a70e941d1888d0e0236d427189d7117a367c4e7844d0bda1c1c063839f017e4d3c0a984231366279c2ed836b0d2a057c38b8a7113b607ac2494a71b07e2232249c52107420e94aea84f12a465704417833d103e20fc97384d7092629c26dac88d117a1c043838d9f139e031c29083a1074a13b46da89db03d64e0c417883b103e36dc48f850d269e275c4d9836b02be21cc6e487789b6f22f42768db513b64e0c418936303d636e44f3850b0bd6275c0ad8db7012e05ea398c7310e8601a26dbd595300e0cf46db4db9917a13b46da89db270620c442b93630e4607ac1cf83a31b7e0d446dc89d72b12176c20f4dbf883236fa6dacd9f139e11342878dd9073e0e8c6da841e9be351b4a7a88389bdb0e841d2865b0cb226646be89d29bd7025c20f4da9817e107a446c8bd1b5222326f3c6452a8137861a481590d1a0dac38b85f1089a031c290850115ee52041da87690bbe37826d4cd9f139e11341cf83a31b52106c20f850f1bb137863e087fb107e18e4a5d946d1bae165c3ce4dd993ce15a401185572c26193caa94da99b52176c2f589e70e2e36d404b8419017e097c130891f0506071c0df95630a8a275ca6084f9290226ca6dac5eb13ce1c5c2ed8da9073e0e8c20e84ed0a0a14444eb891f02b61a2c1a8932c911b22f46cf89cf089a276c0f58db5123e22344f394c510624d8c6df85db06a236e4ae089d69bab5fe48754dbf89fe0e7c1d183a51b7e107a446c7231b3e273c226839f074617ac20d841f09da142c04b89d702b622326e4c12d14e136fe04b8af7136632b44eb835119e936e61d183a5195a26cc0ac876c9b6b367c6da89ce9b6f09a412689b29b6b)))) (q (q (ReplayFast.packedGroup 6 0xe7c00883a5278a3f14094819721f1216e1d283a321ca0e7c2b4802310b61e6c9cb8315055642e418b90d3278a43e47e2802300225a5242dc3a321ca171c04183a121c61cf4406c3f3085243a235ec2b92389141e2f985f113ee367c4c543b1a6ee01a210bc59b042d0d761cf83a527ea41d20dbc9af1afa282a0d3c6bd13b6146c28381a713ce054c4b8836f073e0e8c3dd89cf01920d741d88839123e07842f581b7083e274c04b880d1c1120e6647801f073e145405b8c26836f0ec441c882f036d0ec60d389e7003e141c3dd8c8f13ae1af44ed839f09da13cc1d88c26836f1af44ed88ef097604d41ae81a713ce323c4eb81b70a6920e628387bb06ba054c4b889cf01921af44ed851b06de244439f435d834e279c64789d70a0e05540ad815f123e26cc28a835d2bc91eee1d083a331291af628381a7294e279a283c1a713ce0e7c1d18a710a0e025c45e815312e213b435e8def13b5141e0d389e70a0e276c2878d828d7b069c28789e68a0f22f40a989710d7a13b46f781a713ce141c28589d68a0f22f40a992d3089e07ac4b885f309da50bc2839383034e587c2b88d1b105e4dac3a08595271a170c40f89e7112a0e5428a932f123e1a3c41c46bd834e279c6f9983d13ae176c277888c8a0f22f422781eb0e46054c4b885f325a603140d389e7112a0e54276942f2706587cb44882f106a15c42c9936b0ff6207c97d938d28da03dc03e85c700524cbc2f085150a16213448f89d708b2141a1dac4b110f5069e1da891f017e069c2ed8dc2876302dc48f41a78d7a276c45284ed111a0ec40a989710be61c641da891f0f7614344eb893b0c2a50bc63c886110b6069c3e5885729f124ee35e89db114a13b44468153315224ea452c6bd13b60ed448f8d9713ae13c444683b5123e0e7c1d18cc287630e841d18449076122360a989710be622f496981eb089e50ba35ec3b5123e19461cf83a30a2210c605f841c876b1eec0a9897106de0e7c1d189e31bda1c54328843113b622341a488a5107e21dc1da81dd117a02e49c2841d0bb613b435e43b5911a278c38a87bb0ca2054c4b8836f1bda10c44ed88a5110e05641da8779101a274c488c13511dd229628e852113ae386c4e7488d911a076c477488d8f760e941d189b3195a275c0ad89e30e2a37b40a9897106de194428e8887076a1de440697f513a520361d083a51afa266409988ee8f770e8c1d2868d1b4910c632889e30e2a37b40a9897106de0e8c1d2851b03c213fc2188535105e20dc42295f91b4919460a9897107420e8c2f685f5087e273a218c4c511dd0ed60a9897107420e8c06280c9117a0ec6c4a89ce830705641a4868d1bcd05f605c826282a7054c0be81830762247c1d283a3076a32b44eb815b13ce1a2c21889db0c3f1c641a881e11bcd0ed61da843197ee054a1dac15302fa060c1d889b313ce247c6cf89cf13b61124b8943b19b3e008c00883a1074a07d4a818121076a4e3c1c582f30762248c49988d7126e24bc22484cd0c7a079c6be8d63124d0ec60fa83910df2513412185690aae19249c7950308620ec450e9715143110c61a8834513950ec6a8183b11396271c73988ea876307d406787bb076228821dac011004604842b495030556367c1cf83a10c3e27dc49989c7120a0dac0ac81db076a26ac14a82f7026640142189002876b367c4fb85690aae19241cf83a1074a35f44168a07076a04d47df8c25086314842b485570c920e8c1d298b720de416c23984312a8d187e19e801100460484a8183b1099a20b448843b1b16e15a42ab86492a060e841d283b1139623ac38a84c3060a076c71b888d1afa26ea1d8c5690046540c15583b10c3e33d4484461f82b2076c80982950c3e26ba1d8c15906d615a401195030556367c13683a107460e946be8fbf07620c140ed905b1a2e19444fd8a0b183610c4c0c465183b6056430fc68d0e2a379a1d8c39f184a0e847df85690aae15941ca855f07460e9448488f311ee14044068fcd07621944837905b0c3e160c3ce44cd923624dc6228916876b0c144af41838bd6060a169c07707c1060e0a9839f07464e120bed47b02a7054c266817d03060ed416588a509da367c1d183a50a22540c6a293892b9e0bcc37a86f91ba22bdc6cf894b1432271c6039383068e0b4a4a5cc4511d626dc4e1844d2dd524fe1aa8d86915b2c6c58443b5914a0ed4179893311ae196c38e81e330a90ed61c9892f0e460ed462a8936876b0e4c49788d702660bdcb3a418382fa054c26688a509da060c1da88d71a8a540ca5988ff03d6113c9c1883110ae22b44d7899513561a341a393a6915b0bcc2b485570aca157c1d083a51afa23dc4848e5512090ed60c1938911ad060e0c183b5105a4e2448843b5a712245a0c1d50309da22941da882d127e540c27688a5076a20b44af85690aae008ca8182ab09da22941da8649105a00641d083a51afa258c18284ed068e1a3438a863d274e21f443588ad0306249a456c35f21aa3cbc0ca8b08876b245c4d7899503e252cc1af83470716269c22782f313561314be1417d82a6133445284ed03ba22b4a8183b51b7e258c4a58995068e0564346817d0ee221fc9d389aa929707746cf83a1074a35f4416895f129624fc4a68305097a1484063836b02b260624b1c9af105a258a6dfc3b52a0622946cf80230ad2) (q (ReplayFast.packedGroup 6 0x195c2e086138b6a4cba283c01930de20ec41781eb07420e9428388a1107e194c257812d0ef203140638612914317c42f98613933a367c4b84507803261bc41781eb0cb620fc2f885f30a0e054c17e86e48a0f0e841d183a5189e25ca242c3a1074a196432d8910840b184c50c839f074636d44998a1109de288441a885d138e08144c5848511a237bc6c39586840b184c50c8a21105e36d428389c7106a217497d87fb106620444998a11114200646cf815313ee08144688485b152257a102c1ed09de0a3c6c89505018e375cabc961f01ee164c1f583ed0ae200a402385b71912211c1028484938f184c50c844f138d28863098a19126628442778db5003261bc29889c791a211243dd89f69267271c6d38932938f184c50c8c8f14420e941d18cad138e36d400c839f03c20d240ac95152f22361e2ed8dea939f10a44e74d7ba0ce11ec82149cf873e0e8482a847b207d24161d083a3074a416482e842920a1184e6bd81a70c26273c2828a1102b6143c510868b0e2e361c0ed89049af7184c4e781df0a1e28841a78d7b0a0a284434584ed073e0e8c5fb93851316176c14594b89af7184c4e785051422056c2878a210d161c5c276839f074623440ee8d7b083e176c6c381a7069e0a3ca5c4d87b11a379a6bdc613139e23440ee85051422056c2878a210e2e13b404b8d7b034e623430989cf0a0a28440ad850f14421a2c38b8de69af70d3c1478d7a8c270e7c1d195db034e106c20e85eb1442223430980bf11a224cc147834f0a024622661c39f074602e46614d83802e10fa1b1c363034d358e17998c49a2f1cacb5f4cf583de02d4b874cc38bd6108a65bc1db03c622a24ccc3a1074a19644cc49e786aa22923ecc34d06061f62477c3a3074a20fcafc868b13cd1b9e00c83a3074a0bcc96b86e7120a0e4c6a28a1912661c640f3835109fe14d44189363196e29dc47746e785e6006431e8305072623fc6a288d706a21b9c346868b11f5324609a8e9c98f315a42ab85650abe0e841d286590cb623dc6be88e6981b07aca0c4b1387420e9432c865b1bb1281e28f851d13fd22361cf83a31119247e06380c5123d23ee1d183a511f526761d083a5133a35f44f548b587420e9445a49e3836a03040fa80b9268a0e2c02f9434836f0e841d28135026606da4ebc71f00320e841d2867f1626266632d81b692e30e841d289671afa25da4a6c3a1074a196432d8e02922327fc6be89a290f75e94418443d80321b9cab581e711ad006650384b107420e9421e84a9037a0064be986f70a8623fc2618a1890c74e240d34613873e0e8c20d826108390c863958320888f17c4431443d8ad2155c2b2855f1222278a00cc4470032266421e4447803210f4223809709da12c430989cf0a0a151c2878a11034e28840ad81df28620d3ca9f4613803212d421e401980321444309401989620e841d284a9039a06f4be987070dee35f4223839f129a21ec20c83dd07be303400c89d7046e523c1c88970981b01dc60649d78aca02e400c823504ca0a14b21494d89620e841d28d7d129a44bc25481cd2fa61c1c1cf83dd07be303411a8077046e0a144b8d2d312c7426cbfc916a929b12c4be986ff07460e941d084a9038a13ac2a3894d0a2d10f64b8843d2fba069a21ec9d7087a282c4b1850f140510f649385650abe155c2b488f703ca111c04b84ed0e3610f2503c4c1140d258e29585690aae15942af899912c5301e1b4836f02a6260a4f3ca0f195a270a4a6c023073e00441d285150da625324d5c26b04ce0d4c12c494d82520ed24a5c7250516185a49dc5f10be6247e4f98d9f1305111e2238911896a26aa223c9e7088e184c4a689ce8c27184c26184bf11fd184e50c84c11209111e1d084b12fa61c1c1d183a50952073422381c50dfe13ac48f836d0ca613b4488894b0c2636d449d8a19142227dc51085070a361a2c2248845106e329a49dc1db07420e8c223836d098a0bfc50789f3143a14740ad85f10d165b6441f80c90f9a24ec4c14613873e0e841d188ff11e607841ee841f0b62176c22485f10c252446287891111fe281e25f890493cf15a42ab85650abe278e47b84c3140d26ce147828d1365276e1a7958b2a0e56e24ebc5690aae15942af88f70982144450149d38a2a24ba4e7c511126526ce0a98976935712dc4824999896612dc47f49718ad2155c2b2855f1406258e26088f6929b130c28888d6929712c4be986f707420e94b9a84a89277054cb98989b0682523c4e5491f87420e946be88e7098626aa43dc2f310f5244626184c10a1e2862477c9c7195a284245ec68b0e361aea452c165066521ee1c7912e901b203443d83650ad2155c327802300222256093835c90f715a40118557002204a443d864f06b921ee1cf880d074621ec36886d3083521ee008802302520d7242dd2110562479a406c80d004600440939034901b216c40682b52ff221ea446c0b9083921ee1cf801123ce368c823485b901a10c416085690046155c00885150c9e049c83a4431873e0e8c218480d911a0e8487183a321ca0e7c86d80230022216c7b5807f10f61d343aa87e50fc60ea42a5807f101921ee0528fc502ea048242dc85b212e21ec44690d3074643941cf90db0ad2155c12f90fd0b824c8c35586b10c9243fa446c39f21b6008c00880311ed632447e2487b8046) (ReplayFast.packedGroup 6 0x12142b485570c8e008c00884cd09a611dc091907a89a7008c00883a5024641ba266c02300220e94241847b024641aa218c01f2aee26da215c431316e144421685690aae191c102801907420e8c1d2842b256a4a2c21484c90916313c266442b8a1a144421685690aae191c102842b0a0e11542e9442b8a2213b41cf83a1074610a471a9055032a107c2ed842b0892283a215c42b0086134c2718999143a1c7ca0a889889c7010c38a989d10ee20fc2248b12890b1214271850d316e15a42ab8647073e0e9493b848509c60e8c1d0925f0a0e115428885d3840a174c266c9fb133a27cc26688f28ba70e841d183a50f76313c462844f1405141e4f785110f76283c22788c889c710c4242c023073e00441d2848502464112252c7bb089e22e2242c5690aae191c242839f00460044091904e89270e841d183a50916313c4ce89fb1246612c4794485885a15a42ab8647003e0814011801107420e8c1d2863b139632b450a84551416313c4fd8123139d10b62b485570c8e0e7c1d1842d316e499a216c5690aae191c1d183a5092662dc94c8477090a14342b485570c8e0e941d198b7253211dc24284930a2215a42ab8647074662dc24983a5253211dc242905b032a0e849438e5700324a741cf841f0bb6010c10283a107460e942648d7d189e129438a84e31626283c21689f289c7081438a84e311ce268c0f3989d283a2102271c2050e2a010c00f865b099a23cc47d842d885a5084c4e44cd8cb6141a252c019143a24244d7871f03ce2d2a249c02300220e8c1d2849308f6048c82c44938ad2155c323802300220e8c091905a890b0e7c1d183a524ca4a5c23d929e887b1c7c29842fd873e0e8c1d2926108f64a42156c65b05fa19fa053c3a1074a26ec6be8994803f007c328801f0dce0814271863b0ad2155c0538647062a0064011801107420e940948347099a40f46be8367124e1294aed85051255007e373868d09c6081400f892f092618ec1a3843c803f1b8c24282050dce15a42ab80a70c8e0c54011801f0aca0e7c1d1863b09f6206c83d86bb02a60ab412c91ff22aa0c5c92a81930839141e17f9802890b13b428685d30d76081437387150d1a0dac00c83a1074a18ec371851b1036054c0d3888d0ca6196c24284af12ce057c0968c7903ce3e7429a833d106620bc3b1873f018a278c283488d89da223428d863b0e2a1a341b5839f074620fc43b86b70bb636a2446c81b02a60e841d183a5189e17c42f9897290371a340f68d0a8dc71b9c10286bb1af1174e35d86e7040a00642e98a031626283c4d3845788ae06cc37145d38dce081435d85d3188a268235dc3a1074a35f42fac019099220322e9ca070dce08141a385d30cb218ec38a868d14fe1aec0f581ed10ee23240a995f90f7625ec2fa89ee8dcf138c053820507420e9449b86e71afa282c3288a1d0ba6369c50a46e7840a0dac05384e3126e1b9c4d788a1143a36c450a881b062a14444468af711a9206e28e899900320e841d183a51b3e26442f9871d108a206c22b8c4f1415228605384e3126e1b9c102899906d6146c38f88b1142a13bc44c882f107e17c44fd8d9f114122c605384e31b4e24da450c5f31321226642081e712111b9e1d183a50d0e1a546e88a1489c7029c10280190dce138c44c8a1d0e3e07844504899840a029c37388b10e3a2262458c3a3074a1a1c34a97cd14292266102836b014e1b9c271899907420e8c1d288b113f6367c70d8991189e281c50a85f31132282a458c521040a0dac05386e709c6266400c83a1074a17c444388450ece1f2c45888d5111a141450a8873141635f44d7890905fe06dcc2348b18a42081405386e713320dac2f8815903ba031ca0781b71211138e1d183a509da13dc27e8a1509c62872373c5010dcd138eab184e303761bd42a246e78692081431d87150d1a1aec43f877110fa21ac0ac80192b161b9c63c867e814f323c053489d8cb22266bf988728d270e7c1d185eb1b35184e18381e530f5029e0538395873e0e8c2878a70814f36d4355836b040a00641ca80a7113a283c242851b0c2627bc6cf87bb12f623242f981eb089e61bc1468c3b105e50dc2d985b5107e1a44349932e8c27146c242836b003217c444c883f0d221a4c309892b03c213f4450d3dd10c720c49b198068c2711242f8889d0d5614544318613051e330c4644613803252a441a885d03da0e54a1b86170b66184a44cc449003220bc9ee94a910c624aa053cdb506d608141d083a50a3a1a540538b131276211440d8899134e35f450184552b9623fa44cc51d1b6a24ec1028b13107e1d7c00c873511fe0bfc3bcc133308d1cd64e98cb088af1154bce40a79b6a081400c84570a0e1eec3bc85f10be625cc2e984ef02a6267417e93f90e6a20cc30280a68ef336d422b85070ef211243dd86950a3a0dac102801909de14c44178831107e4d8c41c894d03c2601a169c39f07420b4a3bcc7bb06d6081400c85d3133a196cb5e88391245141e34a851d06d608141d083a3074a174c46288b50cb6141c41f882f1b72112462788c08a0f17c42f988c11b3e22c222bc15f0d2a0dac0f5844f1976081400c986f105e207c22781eb0a3a1aac2778c6309ae115c28389b311321de432d883f0be217cc4f58d9f12ed1de600c986f106a2174417844f072a228441f86152c3e))) (q (ReplayFast.packedGroup 6 0x10bc4b6834b03be1c94283837f0fa21d8c1d188e089c710bc4b6834b03be1c94283837f0faa1dc49f984ed093612143949664893710bc4c784e31226126c3ea87710aae25e4102896906ce14d22abc42f12da056c27c89db11c114d6217896d069e077c0ac8179012e1ee2283c42f12da0c0447044e3817e138c3e78857131e10bc4b6849312d20d0c28388af0a6a25fc27d94968a6b1a34217896d0686008400781f30c8a56ec9cc897909da059ca234507b15224e2271c49b131d134e05f87b8890b12141fe44cd89f222f224dc42f12da56e44704493841608241ac88a4890b124c489843106b61b444b48159085e25b4242872511c2126c252c09730ed126e217896d03be05e49b187cf2b6d124e1b28430890b10bc4b6820b04120cf49f2833f12d110be217898f06c210c610485eb04c910be2498965090a10c421789690ad6082c2ac86ab0936244c1af82950c9e478a24dc49b0926259417b88e08937124c4b28485086210bc37689688927124c18489388927082c103820d85d60ba437b820c886310c4242c42f12d20d141a38493131d05f6104817c88631214218898e890b1214249d38912251216218898f02ea00840078121090a0d847dd448584160d8458d44318c7a261a217c20b0412279c489856b0ab20d4c9f28333131e06ec0e381cb06a210bc218864f087b082c58490d488630dc40079316885f244c1a8820b0042003c09083b596363eea102c17104090ec60ed84ff2fd906ae2f881aa874b622c6b29758874712ec64843a18b0615d4855439f9fea31dc7fb4395a7ea0ed483a437d8e3657141be4363890211d493a435d88fe11f4238927685a713dc28084fd188d081610582090d4e0cea0dbc1df03ba22ea0d5c7252c65069e0f294331d39054e22794c8824713f4c0340a7818e112ca0c982c80471f94b1b401f86d2056c66d40198e3214d2008c20505a6007c0088307034d00461d283a3003e32b405382d302a6079c102871f036e0064008894d076239e44204011803e048cace81b7003215a4011855700220e841d2864d024e0aa4b56835c803f029c169815303ce0814091801f0032246c1ca8c8f137e13bc42088330ec605341698123040a0bcc1838362814f08140a9871f05a6048c00f801903564f746478833137e20641ca940705fe30e4053439585a6007c0998135014d06ae10282d3072a0c1c0d54395834e06ae10281530e3e0b4c0db8019073e0e841d293dd106621aca0394ef025a017c9f684c9095e194caf18682834f048c0d383571ac5054e16981b70246081400c8c071bfa323c5078153119a078c48f8395060a06aa1cac1b70e6a048a0d5c51d0355054e0db812305a637f400f89c3040a00649d6892f02a61c84bf14153836e048c6478a0f003e270c9d6892f02b60b4c0ed87bb13e614746fe8c070032054c0d389830e560d5c0fa80c9071e0bccaa342d3836e23fc1ca842f0b620b4c46f442f840a0e5409187bb1072235c0f081b7191e0ec463c8643263910ae321830330150e5609183950a2a1a4a1cac123191e06dc1ca83b1876213bc27e892a876324bc27b8a0e872b06dc102839511fe006438f884127ba07ac4544395803e23ac419886b036e048c10280190ad2155c2b2855f07420e941ca88ff0e3e23dc63c8d7d076219fc179912f06ae63121d8c64304090e5624581b70be90bf601683b0836f0e54091c42b05fa06dc2b485570c8e008c1cf8011024635ec482442b887a10ac3288a1c8857081431d8715087a0bf429081b70ad2155c323801907420e8c21884850856301c58989a711fe0bfcb6d8867252a4a2421788ee885710c4263842a890b0e841d28d7d08560e841d296ac887b006410281b7090a13ec21e883b0fae20cc43598b7003e15a401183a3074a1f640d384930552126c4ca8cad1346579c49f89168937196c17c96da892714ac1d083a51afa15a42ab86470032008c00884c911291216c5b81b7003e081400c83a3074a272c6568a1509de10f4419886b13ae0c14484443180322032216c455093606b4a1142fd885a06dc2b485570c8e007c1028019073e0e8c1d282fd24e24a849538477255635ec2188715090a26dc4f98cad087a27bc28b8831032a215c20f85db313912161d083a3074a313c264443187420e8c1d289cb13f632b46278a1508aa282a17ec42d036e007c10283a107460e9431d863f05fa272c4fd8a1d195a367c3dd843f142a264446a85ed09de0a346f781eb1a3650ba216c20507420e8c1d2842b189e124c0f98511086110ae0db801f040a008c00883a3074a10ac31d89cb141632b43288a150246598a215c1b70ad2155c3238023073e00441d29271254211dc6bd92ab0a22048a0dbc5690aae191c102842d0856133427681b7090a129428284d30852124c38e801f040a0e841d184e313de27fc47d9895196e5eaa271c5690aae15942af83a10746115450589eb124e23dcc4a8cb706a25eea269c02300220e8426944a5836e1334215842d0ad2155c323801f004600441d083a3074a145c65689c3094a26dc21484d382464152242c1b70ad2155c323842b09a506de21582050c7624dc1d283a3003e272c6568a1502b6121423d8023002206dc0918904836f24dc02183a10746124c4fd8a0b1b3e6254220899111aa03041b781dd121206dc6c244cd8856) (q (ReplayFast.packedGroup 6 0x159618387608abf076c3b64557860e5be22a1c6673101141e180971c89c70d44c0d44d383b65c6224ac3052db9124e101960e88af0cfc5ac443d81b24522218c1df306d0bee17d95f6876b50a4b88438f884a1434202432581820a34c6380c0863b030450b8c3b119d0c6e39494ca8633512c9b68272803b10c400e42c389f2562a143c6870d161a344d8424586460914192401d803a0c74010800f050e134c49a834b02420e3a143c7b9017e0bcc1a6831b03be1c6c1618319041209943dc80c10416081c14392dd0572424c1379084850f5cc43e7885703be1c6c2ed85ab050e1ae21c7c0c1040e08247f48fdd04de3f4218dc34d018215ac2ac82070412192418d8930850f025c10582090d0e1a3419a89c1137a02e470d88b718e226d200ec287003a2794060856b0ab2081c10489df0c920c6e31e918f224609bc8a543198182082c1038209227a45641379118850f0074143801d13ca124c1a8891c850f134cb4d42258ef614da0bec0311ac100760be820b041208944f380c104da00741b6422586320894143831b0e2e22cc0608209122a07743dc938f04ca025c4d285db02a508962ac856b0c920304136820b00420074104800f044a32e409089e706db02fcb264225863215642b5864901820894146820b04120db44f3838f0c7a463a1c7c20b2ac227121b6c20b0042003c09083b50879089610580210412003c11288cf0de218f445b843d13ce048218cc2870636234c18c89ac863b15ac1058559303d0c6e105820706120bac17486f7037a0e3a18cc907143e0bfc9c78a1b089e5baa17ac0bf059f07c4a7d4287a71e254c06082091156258414681eb0be6113c143893d05ea24340f883191bde0b3ca17431989da13c44a781670db50bd63468209069213fc0ac941f28920b3e2ed97e4850f113c44980c1041607f410489e7026e531448642498a0a576a122c2450c3908961058209068e0d4445b89e7114d04e637c81bf26b1036e05f98768183092406097cb0929030609c824901b6082c10382092f9657d413f87070bda1be438080c1038e06fcac7833b116608949ac82f311465bac46742258e4622ec0f688b71166146c1128287059e234c17a84fb28810b3e1b288a705ea13f4a20428786da082c103820923b6451c167911e844b0cf4269845681b7089409c82490416081c10495f504fe1be438081c7037e0cec06d893d12860e44ae78361121a5c4c4b040db849204e411280db2bea1c1cac78209040e09fc0df86f9050e265c391935905e623944d496d3105e1fec6eb83190ad6082c0108559040e003cbbd90870c9a049ca164319898a0c5e09a97ce850f092409c82252bea1c1cac78287061a081c11c805f11da52b44ef4287abea0824103827f037e1be41c886f90ad6082c0108559001e573c1b081210c925e1a06dd5f50e0e563c104820704fe06fc37c80db139a266c9ac82f311e25bac4fa4225827207ac06f851b0492036c10382090e4e08941478317088e512c14395f504fe1c1c2f680c12b1e0c644cd4317844a0a3c105820922be0c5c89b4225849204e439381eb01b6082c14782252886512c14389b5040a27b427984f1124256744fc428789da0a3c16a422581b6082419e8287136a1ee413280970bb6089209cc1390492036c4f885f10a42082c10382092f9657d413f88cb092a1c1c37c87010182071c0df958f067626944e0836d063227641c8833d11fa285c0f1871d0f920a548a0831d0ee90c661b6820b040e0824147872503d2457c89b9111059f0c64166c31b059a0b3ca07449b897e5dc224ac1390492036c24a843b8876232a24ac1390492036c242c44f089a27c222bc8bb116e0d044534447a92e510c21dc449117d10be28892e2874722ec45388d3119e22dca2a8501296a4e92143c20b04120ccc19a81c70e020a1a1bfc1e9088d036e06d85ff050d04e612495f50df2505c12495f5040e082413f81bf0df2151412497cb2bea081caaf820904fe03040df87072b1e082c0e3870106761be42f684ed263612c4a388505098e10ec242837f012e1064132833d027228244dc889b092a249209cc2492bea081c104827f0e0e563c10581c70e020cec2f68139137a115c48c41398a420924afa8207041209fc06087072b1e17b41b583a3126a26b450981dd02b21134217866302721a54072860d281d0e8e12495f50e0e563c1d1889f125212560ee8de0874721cc1d1815f104e24543b995f0890b234c45988b7118e0e8c461443b93f2266c4f489b5074627b21bfc37f0876245448c8929074624d221dc43b137a115e4c989c906da198c38b97f488770824c3b85db04c60cf4217c1dd085e10ec509442f82b20dac0ee85210d1a1c5c6d6887f10ee20040dc883f092a375a1d1c66308ad0dfe50489b9124a27f434583490e2e05640ee8de6863f0c1cc3c42c38412099413185db012e1982124c48509360924bfd8912849310bc4b6834b03be1c94283837f0fa621743e687c10fa21ecc24d853512d2056435583a330d60c8c16182c5063e1a1c37585c50b0200bc03e84e3049225fc3cd87950ea62134b208d2d089e364229ac20b04120d6c9f243a3885e25b41a581df0e4a141c1bf87d50ee2126c105820727e60a542768965074625fc39484e30dfe0bc409681bd0a86238425897e28747082c1038c9f12ea) (ReplayFast.packedGroup 6 0xe6c062828d03fa029c9c188c11bde35ac4178029008e15c42c9881f0bc24cbc426868f0102116426b40a78182111c0f5828d09e6133c26880a72a0a039497d88352ead029e1cd81eb0182031414687230a3617cc00e833d06de0a6461d9757014e15c44178029008e4dac3e0883f18ea09141394299875e1c8c28d80c10be60dbc10582070962117430b931110c22164329848f2c5e4dac096829904e511762b88593262a2134429884f0e661d4c39b8d610b6e000425c83b8888f0fb40f580c5051a1c8c2f9938d1b1e1e9c9b588370eb6216465380f72b0e185c01485712ca90ff625883af01820a342f9836f0416081c3cf861529e62184329848f2c5e04b414cc2d105e212b44cf40e583d60304062828d0e46146c2f9836f2a0a03943ab849126d620fc13982d1092d06de06d815307ea50fc06480c1051a1c8c2f982990f4e21849c695870c2e15c40db43f587ea007214cc0c1003a0a641fac9f906c2273214cc1eb018a0a343ad80f501ee1c8c41b986f287e375c03f84b3018a0a342f9829910b24dac9c682732c4e4c349a14299851a17ccac3861707ea4c34b0541b7ac4e1f9498541538192030400e833d02a606dc14584fb088d06de45d8485114e1b1cb8988b682a703240db81eb0e4603041fe8153018a0a342f9861510c21d6c07b802910b24dac400942f09fe007419e95c1286e235c14c43fd87fa176c06084ff094a37ba1fec0c1051a17cc062872305320ff4a2f80c1051a03142f981eb07fa1e9c139938d0bba177c391851b040e16c42cc88030eba03dc07a805f008a117411e88928b33030414680c50be60ff43d38273271a17742ef87230a360dbc0fe943f1bae0e6c04180490b321174a828def0eae13c4356883f299e197c32e84968b3303043d3938d287e020c1cd828d018a17cc13985950bba177c391851b06de07f446084f10d5a589ca6788450fe61954424445d8f8e007419e80c106de07f40148c751ac21a343a68845010209121fec5dd03d620dc3ad88012baa03dc07a8029287e01fc9924299803a24841af89cc836f030414685f301920314391851b003a0cf41b798c130825254223954928960c642ef86ad0faa1f343e9883f0eb64dac42e859905124e343bd802900fa19c4a5840c987fa00741b080c9003a0a640db836512410a6600e8365125906de06080db018a0a3406485f3003a0cf4a39891d0e4a6104a4a98390bb6025c3ea8801287e0fa4287842081b7032400e88a701b60d9446940db890a0c9445d80c10be606dc3e9885d277a176c06d41b7ab72228a064c0c90c3622fc45b8521036e234c38b80c10be60a64433845d11663114467445d8416081c64f88c31146233c1c0c4bd0cb20c14b6d42998416081c3e095f92bbe0a544598c9f1186196446741b782b222440ba80c10be6007419e820b03fa1aac1b08325036e22ec22e943d0e4a52341c085710faa1f343b8880126d605e4a71949f29ba171c2c994eb265e00bc14c8fb68c370304146817508ba3fc22cbc20b0a6b3ff47f282b91f690a1e0908ffc8193007419e80c101920a1c14683530a6a1c9c4f2872530721f543b884308927627c0dd9470850f00741ad88d281931c5c1028315018217cc00e833d06de0d4c19281b7050e22fc46388bb0a4203240ad868b09f242cc1c08df10bbe1f543e687cb10024dac41f9423293e53742cb8492850f1c5c102801d067a0a1c27684f913aa27b416a9838850f1c5c1028315003a0cf43cd89d5050e056c6f344938c36124a3cdc0c1018a1c5c2f9801d067a07f4c2094953072177404c809b0faa1f343b8875b10024daca4d8289271a09cc022939b0f361cec1cc8dd7112d1c9e102853514251b1e10288c702b6007419e835311761c9c36348d7a9c6527ca6e94272c4e1fe43f9874b0fce370425d9342890b0d7c00e43fd87fa082c010800f024e5e1a21dc4850875016602c953491ab22340ce48d1914a0672466c0d9004905460da8150919307ac53f40b7816e5aaa462c15b03c2318a460c44f03d6506a45cc44d2e111fb6253956f0cca0aa207fc301096e04d4bad837a815b02b407f44d5807e580a24bc7ed042d06ce24b81b309a922d61818a492bf500460088c9491630044ab248af802231821ffc01107fd1a8e00886a287e300441f8416f802205ba123c011048d22a6008985a914b0044a7f48a180225282009c0110025227e0088e1e91370044a904899802258e244ac0112a79033600880cc911f0044af745f9802217e2446c0112a3920e6008888e8d33004434c482780224bda40dc01125f1009600880248adb00442b64095ad3a0252406d1630572472a3e4c2b9222d1e6628287988f770eec613438f871e107a3dcc4e7184d17d60f085f48b570bfc2d544cd869e1332091c1e102450d8e23f83628ef717cc4a54773867a32e2372c1ed0dc9159639085648a8715ac2a1476d83da2d4a3b0c1e930f501b60b5806c8087010c67c473580863682395c0431bed1bc60218c6e8ddb010c73846eb808639aa373c0431b891b8e0218d3a8d77010c65a4693808639d2343c0431c7d1a0e0218e5e8cc7010c73d466180863862328c0431cc918fe008826d01824fea30ec7152f0118361a4933e8beb1c64a8a45ed89f25eea2e9c2f92911052e0f0814a8b8b079cbb145ab898a5dda2b4c2f32f45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328a267c4cf08ba070c3a7852318be189c62b81112c263144a89809e8a470754291845d03861d3c04f845b2786372cc1a8cc08a4707542ac81d51a1e35a42bb85230b6e212c293c7892d3d148e291852727c507560ea84cf0b0e1174acb93c31b95133e22e81c30e9e156c2678d5d1ba6346408893c31d52584c6688d7119161664094817508e6384c2098ec31cfa15f407497288b3300fc2398e12899f148c29384cf0b3213246f4459988ea156a267c55b0582166426745e1846638aa2ccc2c119ae11746948597822259822adc55b1a863a4c1608de48ab7114c9a0946b05a5117622e82b5278607546a4455983861d3c22d809f1a7a325a294ca35146212e451b445d8526070c3a785290ab24e4c22e4559838659e43a745298a46149c9e18e331bd114960888d7089af00dc6d144d18b0e565a144c45b05123392267c47b1a6112962d083c6892f00dc09044938ab651e2247c48d26851216bfc8dfe889703a458342d38a4a149c22e8d5919fd075629185271c65072e2dc856c8387070c0e5847103aa0b4c1ea81251a090b4e0e1812508b507560e5847708e24f0c6ff41cb83964d040e1812519fd072e37d870309da59940e185230a4a0b4c0e584ef09ea2daa0e5c5250a460b4c5b384fb16c9070e0ea84ed0386072c05f819c83ab123c1b2946b089613d40ea85230a4e121424984c91d05124e29385230923310425a8c488897075424783650a4a148c6238645089503960f280e48897148c2938525259e192c2648ea883ab123c29284fb09de112c0ea836506be3072225c5270a4a0d9461e41d5891e0d9425984ef09f6123c19e852503aa534c1808b1c83ab07549d1844a891f13b40e181cb0db5121629185270a4a310422a8c46889713bc292852908de112c721446f89f62a9222ec46f1a3111665d9863d1761111e25f93dc88770c14534434395e62acc1a18ab4885b21fc3e5887d103210b21fec3432d810fd6c498fca8747002ca05437b806a545a192c4bf09822b9218ec31d097e1304569431d95a2130c5d84319adfa55ba166c4c3098230ca161c7ed027a12a2144c5872cb50a1e34d9700848b1d346b041fdad3e1e043c58d9905960c32072c1351a3d03260ad82c2814f029c45581fd014e233c38e8207048a039445d8287047a017c18682f3003a0cf41058207193e230c06488a2850f029c12281fd05e6007419e88cf01ca22ecb0487d110d61c7410582070b620c3464f88c33116228a072c01d061222cc072836111a50396072820b0042003c622863d116e24fc143424583fa029c467801d064a0c24459836106a6234c62288b683fb029c46780e50182081c10488ab30623b7c1ed88a3060a07f466a8325098a0e4c46540a7840e082c18c80a71352327c122895b06120e4c76f8e330b620c72122c0a7040e082c18c89a9193e281448081e307fa007419e80ff13bd029e1fe80e50416081c1448447014e081664f830c814f0ff4072801d04160084104800f014e0dec10282451f6a04840c982cd01d20e8a1bdc0a701ca0ff4144844705e6017c38e81e306f65eac4e8437b803a0cf41bd87d10ec60a66261814e819312f4a5140a781ca0ff4144844705e610ec06080c5014e007419e836f0416081c10488ed11ea17cc38e81e906f6147c32c87cd0fa620fc42e80c9047a017ca2783f51c3623e43458695120e124c47440c9818217cc07280c90b6208dc30b820501d2011414c444783fa0c0c18288ec88770a241fe80e50626236c18281fc85130a241fec28d01810c66060828d06320a2600e835f05110fd622788fc8513039414443a384160c7e8af91b90572429218cc2cb01ca0c945f8830d03f90b361058df88533039406480a7084e0074105802105323d8c99c8fb4853300ac03487430e961ccc3f1967f1a7e0a6415c915d0796456a14cd1a507964672064c20b040e0322144c021001e04842cb4245848a049c7fe424580c60ae42c091311fca04840c981751eea357c85e42058416036a0fec20b036f45f484d82b922ad054e0f580f481cb15ac2ac864c81b73bc4ac08efe8193442c3e49082814f029c21d80c901b6234c2878c5928e2228caed84b1098e0764467832511760c7c46140db919e036c45d83250c760394453851111465a040f283070986131cc3c88c281cb22ec19287170d56007419e8175298e0e8c3e7820510ae56ec46340db803a0cf4aed854709da144428284c7114e231c4678d4711850326060801d067a0a3422680c913f21c5c06d89cd2bb61444282892113da27d431d81dd0bd9036e00e833d03d260e43e8886b11e2036c26189f481b703244fc89f5060e082c10398790c7627a41568c9f133503262878c5928e223c4aed84b1098e07644fa89cd063e27a2053c01d067a03041b785f30192146c391815301b60a3406281eb01ca029cc20949528960c643ea87cd0fa61d6c9b5885d05124e343bd8029008a170c2b885950bc22134429884f0f2a1e2c3a487530e6e36bc6cc80691ac216dc0ac82cd0ee903960f580c5051a1c8c28d85f310061fec3d4875d10b24e3413980f701ea561c30b80450052170c2b885e1109a214c3ca878b0e921d4c6d78d9900d235840ac8c7a814f054c06d83f5019207ac060828d0e46146c2f9943f1bae06dc053942f286e133c26883fc814f030422383eb07da) (ReplayFast.packedGroup 6 0x5fe44b849df881a231e46387b893b7468489c91b12352171c88949d9892e043c31449d794be2894bc18a6092bf426c7bb916b22da45c4899916f00fa257a4eac2c12051274e06e81d6854700940b4c169054527468a79263224e496c2e3926892e3425c4b890e8939f42848519083214a171c84749cd9c6626844929153139a5fe4b7149cd8c1e49a24e5ce33232926fe4a9901c9317189c4c549bd937a0d344df494d929a081c17449c9a4a2491c3089186812b00940668094938f099c5a0825887632b2c5c583b1165927165cd89c397620c1c56849c1a44e48cc3089174937f0d445aa49bd96d60d2c61049bb976a2b5459a871f2ff926e65988bb315a261fc5c748a1b0022282151c01d05460ce208cc11903ad26de15891f2936b02a41ee49b3970a2ecc5d88c45171d26c6a6c9034935f2fb45de8beb188a2f224d6c7150c7a19f24d4cbb306a22cc2151c25505460cda22bc4571a39269e40d84aa811f023c12c47f78cb21fda231c02108c523de460969d11ed269640d849f00b9268e38c887b0a6d2686908899faff24312483c9070ab517d61a485f490cb0d34432499dae9a0a924c5c625023d226e264851708c235f20c8c1e7032102deb4e806f03de262c05b889b0a1a4f24b5683dc93374b647f449998e3e190cbff8446932f1ab4a8946dd8e021b723bac1db0ee92656b25848508d9176637f85d88eaf0dd43ab4993abfa0f442d74991993e5bf46be43198632327a07fc1e501fd1c6e38d86b9296a56e24c7d135230a443c8c085c72305089e113829d0049262e00e81a1034600dc45243c387820f0c477489b803a104c44d4987aeb22e5a4c1c46b072925fe1ba8827004a075c08c82f092f704ccc0e497989fa13ec59a4977976a2b545cf8bab060e30ba482c669120925d684f919d0572456a4b9cacb17460c1c5ca4091812205bc2024971a112438c87285c78b8e020c21496511a6d25b6022986c92d32eccaa48b9e92cf2b241818ad292cb2b541828bb492c30d0c560495f8b8e2ac24adc3d50839254e7e082bf20cd253e0f18a4a929b23c417648f78c5e23da4a5c1cd26320a124a1c505290524f610c83db047124ee20f842512731414b37493791e20bc2492c925060a34ba492c92515c924d6ab78e3292675a4c23194de92632b8c8398bea921b24f44b089530bea2432497c57f0b0656cc88446a586761a8435246498d5a1922496d365030124ae1ec841e925309e411c49278b4262ea2ecc5d907e1248e37f8922924b0be456b49238bb223c2490c6a72dfd247e3569592923b58a411e491b89920f9248cc3090481245eb1483e0922b07bc0ce42a9ac8a0aa2489c8f10ab5244613b82f092134d1c16145cb8b961a842b64907962a19a42b64905878216ba237c4ef08dd24060f38a2c8d4b1a942b6406b81ce01aa47fc6a3305d23f626d966e8237046c9d848fb9eaa3d8423d8f5891f34f3c20d48f78d8e047a47ac483204523ce5b684fb16d123c633586670ad914a671e852891df1a8c0b784e8816702cc01246cd81ce3d3a362caab154e138c52641d38d8a1b342ad41058382074c082408d811a0372476c38b071a23ae0df94d48d3316bc34c48e987c2128c1f348e79cba5aaa472cf9b01d6039c79648e183a25f420cfc1c7037e067a3cdc79b10bd0856077821491bf08cc9ed42a3854615b210ac045005a019c3a1874b0f161f8c10a854910bd236e0fa810291af0b6cb1448d5b0522262469c1110049233e025977c9197163cb1048c78d461752461c563054d23060e081d3020522fe05884210d6b024c133417382e6075a359c6b50d664ac245dd21f219a3e64456c4290a9722cc2a588ac916f15f42c09080916703ac0179727114d22b6075807f18da229a455c81b0951229e0178ddc87e70fcc2a590bc914743a444bd2a7057247ca449c62f055117562ea840491234dd4a2d8d5882db05b4012488d85823ff243fc55b0dae0dcc1b3487da03a0ac4803486182065a7408f80cc90a700a45b1484f8a8214fc0de95ec909b13ec95d484bada64d449a64849915a3eea422c4c127d1095e12b816d2979207e19493748fdb015c02981d68f93112451a47a9823a18c46c6444b805a112a3cfc57326011e6e2ca8cae827b12ac09e81268ef71dec3cd906f090641123cdc47708f2413a3bdd04920f51dd6261814c82cb07c40b2835503351d5e33681432e0635b401280cd02da075a04fcfc51db2051c7dc4059813e01623a7c09f2a2d0dee04f837a8e4f027c46a4711813e62e2381c09f1a45021604f808483a3027c0e844df813e137a37dc09f19011b6e04f92ea8d8f027cc5a46ad813e62aa317c09f0c5d1a3e04f95a68ce3027cada411b813e046a32fc09f111918a604f95188c37027ca094615813e4c5a2ccc09f2625156e04f871083af027c0eb455989862d2a291c52309825bca291cacd09662b42267c09f030a4c5a242c55d0c520bc4c50947888bb15341f9445b809e08d4a3a42d3889e2e82011c0230f010a261ef85a10b7907562aa85bc83870d6c28b419586be0c4a04fd3c3032a027c0e1874f03aa59e416941d5813e070c3a7967903aa065423a8d1883ab027c22e81c30e9e372c6a48d05032e0444094803f0909065604f81c30e9e1b4c635845d0511027e22e81c30e9e133c0ea845b013e35c40888125032a)) (q (ReplayFast.packedGroup 6 0x9744af40cd83ee040c1eb8095061e033420e9679016d033618780950206236c9c5807303ee0f441eb841d2c2210749e68feb13fe0ea43ed87e5019a097436a985913a10336065801d0ab2033414e964c816f4e2cc0b83d1099235f424288db00e6007405b94fd11360332081c1f707ae040c20f48858fb61cccb3f88848207025408195db19de4e3c36a961111ed29a64e7892baff23faa47bd8591ff9040e0fb83d707a202541698441119e10fcad6841d037e01e437c822b19de0e440139393279a3fac1d487db0e662c1a04ac1f707b6089c04a40cf99de410cbfc8fc0812b29a40fb83d7125607dc258805f062623dc04a8a7f19de04940f78103083a033c2768b1294ff0494288841c93fb044485848f7a41e48ac70b90c0812b0c4c49585e7015207dc04a84c713fa605c03998951ade033c06685eb083a1414325853b2d86119cc1488f693fb613c2f5935a812b0c4c4958a7f0bd6192c04a9789268e5b0a04ac1f7099201cc037892b0bce02a43368d7d26560f142f5964b023a1cbc9a489fd01292c6e15b82c1216d2c4e4a396f70e46079ca024a7f96366182534ce3b03ed27067f9846b0a6924ae0fb83d71255259e235855892570c4c113916b21363ddc8b789ff00fe34fc3f187551256252606f80a092570c4c113909b22d645c469f87db0e6645bc0fb83d122da34dc442d10d27b23f9a113c96706020c145ce41f794d22304b4e9817110a07dc6b795d1301a151c30d80cb019e1bdc3948949138224ac054831307ba00e41358367044e0bbc6aa49c194d22214ae886f7302e252405484ad0e522834c0689c107b20754ac9850508ce04941ca49c194d222144a480a9141a104c1ee4949929224ac4a48a69110a151c18995d10e521bdc6b780cf01965a7446081f70c366034c0b89c1007233ec11382ef25de2882113c2072bfa089c17649c1883e25264428a692ba21ca4c0689c107b20754ac98948938329a44428a0d0826221453495d10a8e0c4c37b981713820bbc9778962938329a44428d6f019e29fa4b8c24d06cd1af685386bd22c125260929796915b044c24b488594d2037c44280a912920f6418e88ad254643a47d19293180a355a456ccbd0c224a3494d88ad1f55213618989c1138a4af42f584130c962594322884c929329a444280a912920f740398b1303aa302cc0b841f2822167c2f5959316a628745aa830f12e209744024b55b176575c088898296a7605c18989a105de4bba589c3dd302e2d4c20f4973aff249a24a4c94927b6161420f4949936a22165348b13079a00e4c4a8885063a46c48538f81234246a488981ff005e01fc1cc8429009234dc4b989490fde28740848006910b29a458983cd312a0eac44291b1234246a42148973271651e42ae864d238a190c5d14973a35246c48d08429062625cc8ba4885926a22125a9d411317638ca589c31d23291d5e3ab8b098416327a534cb0916260f645a985471a9a613c189830514d227025a9cb13007201e44678cef063a0b4c82f4b13961202a41ee8b130a8e33bc6a6841f18b20754c2795932de92c6e22182d28f931f245174b15888210fcad681bf039a3232589cb0901520f744f980a700be075420f8585282233bc9ed859f0bd62c4cab784ad039a280c2d5c5ab1a052c4e0ea959314092c2658483d9007201e44678b1319de15a62a3831318b2192c2b48a5f174611344df4b13961200e403c8a0b919e0c745054b09883e2c241ee8cef0b0a075432697969613014403c80372f2e584420e4b079fda3fbc69b8fce95ef148c8ca49bd937a113c2248bbb15092bce7198ff495834644bfc90a4956301e4027804d014e0c446338a1292270dd44894aa58e0e284253fd6fd07b927fe01989fe94e324e41334a699a9a130cc2748858072013c4428078949310946b780cb128528868bd91710c0e45e2500ca012c75287ec0b95ed2701287606688da9437470c8e0860723612806500966e91fb107c47e842483ab15740ea4a1988ee4ad250bc633002128562bb97288bcf27a42f34a13b0c217e4508c3a313e622a4c304a0f84120474b0e82530049282e16991b094130c74b1848b9966222e45994a07889e113460045698ad256148bc867322f916ae36085a50b56294c1468b6e940b4ec41ca48b9965a2c9cba58aac85a75c2c45c82d2940717e414249ff80623d8a4fec7072f72605c177460d83b6140430649fb993e13224fcc45f187d2216c0b95fd110a033c6b78e3293ef23c4450464785d6199c32349f5a64e592c18c49f3801a4f1a4f8c56d0bfa16ba4f7d6fd13b316b41da4935879a24d2462d039056a403a083c1072612589a314c9d9030e18a2424d7ad099115663b988488977076c2ac431789760c5a3cec4f3118910ae25a842a885b13d4216401f83be007a101c7150405091e00e82468e4307943ce4299860a0a62242c63109090ab639082ac815b032c05648b1abea22c2457c553115d1fc618387f0911f27a4447483993d220e24f6c1e12795095e11993ee81a7034c12b44478e3e111a4f5c44d287d01b634f806c93d35f2c05349e780ea01c403b80a7004910ce226843285ff00b4583401f8a3a007a101c2ff3091020610180808f3b12d4c3c44e189c255ba1cdc39b0f391fc625e87f093cb0d1cab449e3869254ea4e8d1ad275e58dc89d497193a2) (q (ReplayFast.packedGroup 6 0xe3c0fb80a9016e040c04a807303f256b41d189f307f231546a28861092e0754a0094110b3e5d942344073871e07dc05480b70a8e040c04a81c3302e4e2c40296bf1a2e236c037807308b6158460586f72802032c45084ad087210344e64439b02e02a408196bf0dee12b446d80cb0dea5a742a387b907fe38cc44d438f936a07de05b838f03f207dc1e995ad0746025443081d503f20f4c4f983a3014e151c1b89411113211140e381bf039a197c4938af283ef0f7402880b7012a0e3c21c88db00f200dc1dd81f6871f02dc2a383710206070cb4e9817100a5afc0fa88db0dee1bd430d80cb071e302c1e984ad15e60ffc393438f816e070c0818095271620142b080df0a8e28220e1c0b70a8e0b4a068c1d52a2502de1c788c1302e5a7405b8ea303de514404a895301a202a4ad683f9084a099c13581c32c75254e1c780b701a202a42f38c6907ba075444c40d1871e02dcc0b945101a2515c57b40b7844e254c05483dd12be0e3c0818c15134229244a9838f302e38cc05480b70951257e4a980a907ba0e3c08180950b0a605ca0893db2fe2249c65489a1182e10345064953871e040c04a822722ea45ac7bb803112a645ec9bf87e30eaa45ac7bb803101be590489988fd08e645ca4abd6412265254e2068952871f0e3c2ea8cef129324ac7da438f874602544a4893530c2255c21282670bae59bc126838f0a1633ea4abd861012a161420682d30a7e150437c81bf27b60a1249ac10319de24d24a9c47d22ed252608183dd00a202a403c80371269250e4038fe6926b089c7f3486184ce175c4d545d5815256b4c3045678812099a2b0c3532c750a76c1486ac82070c4c1b88095061e040c05485612d3a605c03981f511b63a8c065829d0ba2576c9c7872d2cf21e642ea84052ce6156c2b1856705be371c43045d1812a02a40398371302e5a740fa8ea3053a236c065938b0ba2302c1ed83d903aa305422d8a1d080a38cca89889b024a0444286957d05e1226e4c18afc8ba30254054807306e2605cb4e81f51d460a7426480a9012a0f7449a840925791586081856107b21742234c46907291746054830f07b655bc4f98cef0ba11f761af82ce8ba307549d895130729158608180a9062602543ee95ad0ba2576c9c783532c7615822e8c1030fba0c4c1878095015256b41fc83fb13e60e8c05385d1135617a447883b18992050c1d845d1815256b41d1809507ba00e403c804b088a174420489aa8fbb0c4c3abc09505a6576c49c8561881a099a081c30f06260dc40818c0b07b60f4c1ec85472ade1584b4e981700de01cc9c581f511b6287422d8ea301962bcc1ff811105e21bdc37f83910e4f59e43dc456187b60c3cab7831307b633bc0fb4493830e1c9a0fbc54715e5040e18981f7020607e606888da8207040c1e881f72b5a0c4c04a83a303f2576c1fd840d135507e64f981f702060f44187809507f213240a1866d076107de08183d107ae0c3c1898371012a124caed938f0e5a07e4bb393932cf207dcc0b807311b6032c206850512861754b3985630ace156c23382df10c107de18995db271e59e404a89f303ee3fca249c10307a20c3c189809505a601cc264829d91b6032c9c598170cda12bc14e8a1d040e2c2214ec461023a10142498c9e82070c3c18980950a8e0a740818547079a0eec4e5429d8a8e0254169938b03ea236c065829d02070c741ee91c10812040a14ec07300de605c06f8095079a5bf43ab8d390ac2575c012829d2c76282226dc2a105e112161ec9796876356b44ca84ae83ef136c23441038c0e470a05bc8fd04cd025605b81f7012a040c1eb83b1100a10749c99679137d0ec605b809503ee0f5c4a480b703ee0f5c02f841f083a0bcc24240cda10e5fe489240b783ee02541ed80cd0152040cc4a83d7016e0bcc4028d1705e60e4c4b2841d1a8a0d4c27693932cf218449cf8293137211241d840b783ee0f6c06683d7016e184454940b783ee0f5c04a83db019a02dcaed938f2726143cc2c861125065fe488340b783ee02541ed80cd0152040cc4a8e250fba0f5c20e84ed083e176c2f285e9302e12c418780b7067a0d4c1af890d11e20bc414989b9089226ec56584e316591f760fb83d7083a107c04a8103271601cc1ed80cd0152081cafe8a1d11360d7c05b410383ee0f5c08187dd083e1074677961112a51f7608181f707ae02543ee8949abb64e3c9c995db0a1e616436a47dd820607dc1eb805f083e1074242c5db0bd6192c24284590dab49c4bfc90f0890b13b42588723277e20cc418886b10ae13b4258848515a6522c56a4485896253c2081c1f7012a0f6c06680a902060bcc242410383ee0f5c20f81f707ae02541ed80cd0962017c2ed81032bb64e3c9c986d5067a61644eb80eb1f425fe47b8410383ee02541ed80cd07ae02a425882d3087e1be422081bf07220d8419e95cf2b5a340c20e85a50d8213b44ab89ba819b07dc1eb8103012a033417981f707ae1f74402841d11ef4e4cb3c88079f6a0afc7fe47dd812a033417981f707a2121609c845187260b4a09cc441027210fa066c1f707ae0334081d1b51efe46448d3857500620ea403f87e30eaa25246778ff0819b07dc1eb841f0206025406f81f707ae0f4424280cd0a56576c9c796112cf24f347f589ff07521f7440384511fde10a47f64485900a) (ReplayFast.packedGroup 6 0x7bc813860f203903ce0378035016e0c3c0c28c551a8a0e4c03c804b009e014404b805f07ba12c4197838b071a23b40ec86f9088a0ea41c8970d124a031407992fb106a61bc4d4439185a645c2197c06f006a01e41878d4526de31541c9896306a65c344d9844f1fe1061605b830f044e0614037803500f2013c025986104fe097cb824185844e02dc1878962816f01bc05c818500de00d41d18079009e0e4405b832f11421bdc1c6432f80de061405480a713e600d403c8391016e02fc9b783dd09264e3c027837504ca0cbc1c483b105be10e414f83310ab6159c3ac850b0b232bfc26445678c96029c2c8889f0ac30b4c24bd06720620b047e043b1872201bc01a83b100f1124e9c7804f04be17a42f288f12dae10e414f80110b5e1be438085f68873212415540b780de00d41d189f300f2013c0c2839106a610e405480b707b910e61069575114102de037803500f20e441af804f0096096c13f83530746029c41389f301520dd41c380b72a4e1144124843888a30aacc1486da887301bc01a8079009e27ea1c8c3130099061603780b906ea01bc01a80a7074627cc03c8827009e06141c882e911421bdc383838d06a61b6a1d8c04f271e27ea1c8c18508a201bc01a8079271e27cc05f936f009601441ee839105be3fc4169844107f20ec21c8c18500de00d403c938f017e4dbc0278c9f08710cbe037803500f227cc1d1837506f60e4437b86f92dae22a419782ab0ac6023a228c18500de00d403c804b014e0e8c41389f306ea096c1c2836106be0d4c1c3837b0c5202dc027804b04fe0144228804b009e0144b6b8707088a124c20795db05a63fc2249c9cf0c96116ebfc8c2488a30aac99b855d0ac6549c300418580de00d403c83750626089c0c2936f1fcd061603781851fcd10e671984c91fe9046640d84ab07a212ba08ac1150231109e303917a87530b4c8c24185806a06140c5874e809b01bc01a8079009e013455282ee874302fc03741f9ad9a08320bbc17715a107de5688bb316622eb438b81db0bd905de0bb8aac838735341138889309d05de563971315a905ce2bb8c7281bf099c4b8826a819f516c9ba40cb85ee2e1a05bc371070a0d4c0b94095ad0a0d9a039d7b10bd901be04a80b70d6a01bc05b809501be01cc1eb8073019601bc04a8407141a0f6418e884c80df032c05b807300720f6404a80a7074627cc03c83d7009e012c1d5806f0a8e218450196930a464af2037c07319de0eac04a840707ae27cc1d180a7019600e40378a1114261be4b49853f0a46417a065c0cf0195037e9c58860819f0f5c03940cb80e60254203806f1efe02dc8db80cb2362283418e40cba14a0f341ec91b50aee467c01c807907ae013c8d891112f521e043c1878b0e6e085c62582cb061e45c205bc07308120252039c0cf016e236c065938b0386033c05b809511b6032c0fc98670f32103406f80b72716116c1ed8073015201bc04a817724b249a489281f704de45342b08a1f1c6505debfc90eb08fa43a206fc0b7012a10349c580df00de0e8493690d71f3e49ac2bb97292e5a05dc8a68561247d0e86206938b01be5fe48768f6921d615d401883a90fc61d54051964102ee42542b090d083ef5dec2458e32819f01bc06741c390c20252081c97321d102de113806f0626483cbfc90c080e72b04037c06f0206025403980b700de0f3408180950746089c1c982d3081256b4430407380e601bc1ec8103012a102497440b7844e4e2c40285610acd01ce03783d9020602541eb84091442286c1138393063901be03983db00de02dc0e181f711b6032c9c5809510c2236c06581032d7e1bd440281f91a2e605cb4e8393012a017c2e6840d0f720d4c2f49375129a18444b289b32c0a245445c84ff20ed07de0e180b700de02a4081839305a656b468181ef860a1b020e1c06f038607e44f98103016e351424b8fb92ff2184490941c3838601bc46d80cb012a4e2c4308095020601bc1c981c311b6032cb5f86f90dea1bdc9c588050ac20cf468b969d016e01cc25885db081a619c3dc85d113264d1c4908d45115a243466797888387040c228806e816f040c03780b700e607e41e881c32b5a0e8c04a8861014e0e8c4f9840d03de201c32586d1318907be1b8849703e2124c9d041c383f2109c0fb40b7820601bc05b8757100a070c47b8424838701cc03780b70eae236c06581032d7e1bd404a8d172d3a0e4c20698670f72132432584611ae2201a05bc06f020602548b58f7722f200c42ba83a90fc61d5405b80df271620142b08438816f040c4f98d711fcd01be03984b10206025402f80b711825a74c0b83a1015201bca288ea32b5a31a40f789472faa30c4b7b84690e46070c54a8b8109c511a62f5826704d60d6cb1d41c38e462a545cf406f844e040c0e180b700de040c1d085e72d3a02542ea8d6f01961034a1d86f50f720ffc23445d5812a040c1d080a9016e605cb4e8073081a11a42648d710036044c61487b888d3184481243a1844e02dc06f8103012a45ac1d089ff07521f8c3aa84391442024c104916b1fce10348bb806f07fe11dc8b9443992ae3dda05bc9f3016e17546b88948871f3facbfc93b483ef45ac7bb917922da00c42ba8885075102de1138935020602dc0e1c26704d6109447e967927265b0a05bd84f044e17ac677935a80e7)))) (q (q (ReplayFast.packedGroup 6 0x494325855894935bec542429d853a193248bcc992d3d07f619f8b2883a7040448a826307ce245c52481fd047a083c04e833d0bb60f84b7d968f11ae58a4bc382e319ce005c264858b03a60eec24241fdb0c250a41f08a8503fa09fc140849f01ae625a542c3e128524dc49fe8c8325e9292648b8263067a0f9c25885db05e604941b28313047a5becb478ce714922a142c5848494935a3c67394d30b16292248bc3e7122e14d41f08ff3093e11aa48bc26307ce04946c98187031a0c4c11e820f013a5bec54282e1122d2a164d483e094ff5fe44ba49d3a15e5fe48ce42e18fda0b844e949ef93de20e42ae83b4866b115c19a877a840b08142644a599a2225ca525c219047929265448a8e948b44b462989370619199e33380108337071c0df819a89b7382c26d4a1f961e28e41bf8b049433286429a4a1d847a0c4a0b6c5e906ce0c34970821f044205b250ccce72d1e130457e416d80221a94a49816c8657071419582f094270a0441c827f0e0e1c0431f811125492846c3980a6941b364c093882702220bc226dc83904fe073426d863e940b0d445024a0b875e375a011c0232179115e5488b5108ad2826224844f150928161a38b289407113460749ff8f92113458549658afe25924fdc4850c7a2a5a4f9c485152e26f431e895683ef11640fb49d795aa2b3c2788ad0919b03544664993892e5a0c476493b92765fe44c949d1889229124e7d27108e64a824e6c8cf095526ee879847b21fd26e603682a491db23b4c41418f831e06240eb41fd9fae1a8cb4681fd099d26d626797f90b8d251e2648c9f128e35f24d5c95f07cd26a61dd84c8932b16543d748ff899223fc28b4993a19e476415c924492e7209c17849718d3634d24b2c07d089525862268c1291ff17a425083c111fe00424abd0d52ff24912493c43d004922e645c892712ad257ea0885a107bd0d8e36393b886bb0d741b14957b166438245cd10321ea4372078c0f1153d18b6994968486bb0d743168483117118b61ae8a1924f90cd6972964b06690d8e6ce836324fe11cc95b4335866a0ccc316974689cb059c27249538dfe1c1c4834947928e592a4a6c1a327525a0a4a4d0ff2ff249f24a3d2e526e924ee15a82c1126b5fe48f54927890611dc87b4923ac965a2c9ba49158bd6192a2e3d0431fa63f7c82085c7207d23f647e890d9f765fe481548fd856a5fe480148f7a68e156247ac0311ed123b658d988491cb239415bc8ed056e35fa476d1fd056a43fa472d25323ba0ae486948db949611345af48cf8dfe1c1c3858906917311e493948ad93061562454d70717ad1a8e83f906d08f6412a275c6a309d522862808b309137239407580ef1d9922267bc918501d23c0a1a1c4250686107a442c93b04cd21ee5cd834d17651c6638c887b0031138e5308a5d09c628ea440cf5101d23fc21feca5d14ae29841fe8a548beb297451d8a610bea2952430ca5729a6297208bca5714ba045c530476b97761dac521484da02e23d48144087810e107a424c84d10922c02426c3050602307a424c303163d201e5c48347173d20160ee8a348f3b07ac0f08a228f33219c33d44678d8e119a3acd0b5056643823abc757057e0acc77947579e320ac477e4629a3a242fc15c92168bef02f4020434387f2145a1a0c34312c22c141a08af881572d3c05545ed8c52474a2f3c5f70bcd174696c85d10bda463a3a7cecb110245c2393c8f105dd1b6e5128a5f060e295a35ac8f105d512ce2598b168d330794adf465f85824822065c0cb15a60be456240cb860a032a314d22f0572430230dc5f3286d180615990988bef332486982bd21fd17b615f909c8bcf431490582c1246d175608a82aa8ba34b648b441f7935207da2d5c89f087d13765d8844f14bd02ae0558bfd0692308a04ad5e1012911b60a18d7d03ae13742364569ab5a309a2b3ca41289d133eb9d8fbc892709444784485890a2aa42268c34890b11242278a98887336ec34c44279f120ae47d043b1a50a0ae48f443a99f5e3e3c7b743a394b200921d0c4c315990e46938837b85724792197c7332cfd07be873847b21e1070e7ee8fd1205a171c817418b97f62d3c0c58961097a2d6a0c5c34f180503ee345879c81f3120423a924081572d3c5ab406f8bfe625a026c42722f100d603780b919de013401a806f012e0f640cc403580de00d405c80a6806b00d4068804c806b01bc01a80f901f601e4055818b26dd02ae03780f901f627cc02681d507b60f640558a0482373f1483a82c1206902ae0f7806f006a03ec4f9804d01560f4c1ed805f2ade1a143838a111152151c2d540f980de02ac01a80f902361664267865e823701bc05c806f006a07bc07c804d03aa02ac1e983db07b2070c08d8394838755bc34286f7061e4d640e140ab81560e8a0f7c04d07b612120c2c44f0f9103e60e380f906f502de35184e6809f181c7fd404d809a02e4037404d816e0f5c026854700de013c20b831d2579013e05b83d7009a151c037803500f2102c505404d80de00d403c804b009e0614c30827f04be07bc0268d5483df01bc01a8185016e0eac558418580de00d403c80b707ae0c4c113917507424dbc205831d119e15a2079c707124502de03780b901e601bc01a8079030a02dc1878d4526de0e4c025804f00be07bc47685aa83df096c130827f1a06) (q (ReplayFast.packedGroup 6 0x2bf46128df5028a16521e1c04106e2103428b806d0946005c36383948677192c19d95cf03e21be422c80f9927e4d1c1ef83c31c660eec07c89cf152e12fc26189fe81f303e42408475058243621e1c49f0786490a24fd7f91375116622c819b27aa0a14b2644598c96364cab88215ac9a09b4aaf88ed127627ec84690e1042a3bf219dc263014e00443258585024a010419d85cb04a605a4b498e3302350cee05380110c960cec5428437a68e0d7219dc1250c96103428b806d06570a942ac405b824a192c57e8df51bf6039c02d429f8b960cac14f833a865b0a7c52c427dac762c520c8c191099108165048a8a83a719143218acc8177009c05d83cf0bd61cbc2c284c9062608cc2dc830d040a0dd433688e11af90646bd6830c8313103428b869f08be5efc2ad405580aa037209fcafd184a03b6240818881770c4c2f5864b30e6009c2f58233017609742f280ed0e5e1614186813f06b20c3439780a703224dd416e89cd1c664654b4793bb19ce2a1c39181e72f55064664f8a191c66065c0e99194827f029c2c288f106ce0cac09f832d053e2264489413f814e16e435240ed8b0a0a042ce830d09c20ed41ef40bbb0e617ac32580bb004e17ac11982f3061a098c2e7858509c20f7c1d78e3301da465205dc02704660644186801d04c6173c2c288f1049e557c1bb85b909c20f7c9b984a5002a04fc17897d1017618b461340bb8176260a0c8c49f0bd61cbc01382630b9e0074119858505e60c342dc8011032209f420e83df2c7610dc324427d8b720c34397801d0b0a2354324845883231614270801d11e21cbc2d8840d032227cc13e8017139509f61ba862f2b1a1e4a0c8c19104fa2a6224fc5eb04c6093422cc45715490a8e00e963b01260a8a1e1d27d0582436a1cdcf4908f63d0a0c8d68f27762a1c0c88ce686c7461413ed1b9058242920e9c01705c60d740e48362819b5a3cc0893ba804f074c01394b3271e09741b080cd024a616432581d1a09e0626bfc8fcc82ef591c388827d13390516bfc86cc819b08f42a383e1098e276448e405b91a216540a28a4d15562a04c568a78804f61cc02d87bb00b6074c013836106be0d4c19e82f307ce12c41f089a90bb603345d885db019a1c740bb8b3117662e3cbc98182819b1c8c0c480cd03d614e4418885715422ed4af98b90831305dc27197932da620cc418876310d64d8c42b861d166a2e940a796c501ce372202dc1d3004e28441af8385070e09741308371061208f41f083e7123a016c2d683b5285223a4250849f024a074402085e9031210740488703118d07de5268aab2e262a02013d873004e074c05f839b003a0bcc3dd83e7096202fc04b85eb09c607dc5698bb51666134c5d841f787c202fc20880bd083217a42f585db0e3a16442e28ad1166207dc0ed83c308b1171631e83e7096207ac74586e912f2268a2c8c5eb017e025c56a8bb3166a25e42e2439b87ce0f8418481250b21009e1cd80270f7511665d384591c6d1eee1f383e102c313241dd82d2804f0f9c1f08027003a074c18487bb2b9e5f9c0f881650dee1bd4b08816109920a941e0849f142d1eee0e9830907ce0f8401385918bd6007432584c9093e1dec0c4c4c90782004424f85eb081a145c656818889c7138c51240cf9afa033c2c8479b9c0e241a362ce4129be0a922cac4c311a115ce41c94df094718fc13f427984f222521cdc0270bd6192c24b42cf83e2091a0c4c64b11fe26e428b40cd8d8a28da02cd06320863f847ea8ff120ae16542ba826f0735009e0e9802704c6107404983e1019a01643dd40cd89920f9a02cc2cf0249009e2f5801d03a60dc41f083e709620494ae781f10312364c37b86f500b2192c264849f09460f041dd818f0022037431995032cbe55c4013830905b60b4c0668adf0ae6429444482c1237115ce44d85731df20b047a0457381ce3e947cf8fa90ae61e6a56fca5514c2279452e4aa1976a2ec427f8b3293df2aa427a8aa091e723cc27e850118912476184891c91a328a451b8a2b188a28e240ec4b9098a2b7a33fc71f0cfd0b8e9dd84b5150d087e9b9828483a717ac32581d282db0974130830d02da087c0f988d083a727bc40e85eb1422074c18983e107ce131c12e8261047a4ff4b1488d70b5a016c1718011159e01040b68af383e614444684acf9c36049498793910c6527be2f4881d04ba27bc0e943a384ba0984288840d06ce524c31f83a293df50a41f384c707c24ff411e89ee91f75a3407388fa959b308c1478aaa903b20741894a9583e61444abb481d952a08f2076cce727762a1c32c8135093a207440a876710ce0a640a68e9d2db603b45474ac5824a2ac4c2f93ba956333843b54a95922a2a52047c1f3011d2a5656280bf03a62b140f98a951562098a562d2e1024a1562558c5cf011f14440474aa5824a349a54cd17f231e12048c3408f83424ea40474a95adf60c4a524d4df002128768c9919d08f2465a17fc02d1db1082600282fe83a7082450e83e703a6173ca2e83e0943b08240e98279143919262e5891284132a4c1f085eb06261cbc2f481d30b9e097c12e8209047a58ac2d688d72c52192400889130d422924b264a9386265bec11e4a499b26156205dc18f26dd02be05780bb0049074e0e980bf14912a4616d9646949328740e985eb04c229241f088d7150b) (ReplayFast.packedGroup 6 0x2414524406f83220464013803500ea01c420c806f06be0b3a037c02706da17ac01a819106e2046403a8071046201dc14f83870c96029c03784c70a0a119c26783912ff2410a14fc0a7271e01ba0c8c02700ee029c028836d006a08c42f485e5061a23c42d780110bd6192c08c807500e2064414f80bf15e50a7e03b80a7002217a42f288f100ea01c41ca86f50a760a7c151825f08220a045628a6885470a8c20e429f84ba0a7c1b342a384c60a8c04988b1104e0a84c50439580ee029c1ba89130c5e172c1b3855887233fcc30886a280df10342f484c90a2e2414008845f00dd0466013836d006a01d403b80a707220494ae794b32c06364c37b81188723009c01a8075046217942f48077014e0cea1c4c72f0992254c257436d80a20f721a0c0371ae2580c088863286770c3419cc8f114190ade45c97f91439046608c84c880a3009c1e88050843f0e4486b416fad1e339c047897b29a101460138077043e17243838027006a08c42f480511f2e118c19a4051922a0142037c16f09d5014610f802700a201bc0138035002e46547198547056d0cd603a89e70657093c251421f804e01dc2f5864b004e00d41958309043e0cd4bcb8395268e5e2a19ac027024a364c6b8835f2b9e044496f836c8657087c15bc027006a01d41188389061a029c506866b0ccd087e013803504620a0412e80a7115e093403a88b10656151c40483090dee17a4231821f1c6615744e482a7056d0cae013803504620a140e680751162029c1868d6d043e16a4aeb8a0d1305091e8cc97f9215508562ff801d0e0217ec13182a308822c540b488cc83df01d42b994df049e279a07cc1bf263501de03b803481e32dfc1468a6081cb4eec31e808f9512190202dc8392926128a020c0e71dc9009ec39802700b603c4020808f03e61444abb80bf296617ac131833d062608cc25885b10bb60bcc26394170c961c4c37c828101f2274c32186451646310c0728c2281f32a1c9dd8ce70fee074cbd587f110d2078c42b8a7d2f322a3a047c511017e179412e808f2a1e093c1e785688083010412e82610bca029c01380f10bd6016c2c283cf024a07bc39683532bb6103428280f9061e5044bf886a9122503e639683710c9617940538585046616e4534801101f209b400b86c7136903e61bc864b042a03e4bc3863111f5085632592cb052226d42e387ad2fa25fe47d987532f0e338c7a741ef84ba17942c2830d062623c411985b907860042020c02701e217ac02d804104c6104405e8419271e16141e7830d0c96049418983350466263c26d8ac48083097c02d938f0bca029c01385eb0b0a0c34325812506260b2c47892cb008208cc2dc8011065a115c2ac863105423fa40f788b10429062e2268c3681e303c4c06805a81e361cc2f5864b014e17ac02d80270b0a16c4179895f046616e4123825f04c24e3c2f28419016202f4208801107be14fc2a0833b03360ebc38986f50df206ec0df832b06721e4c54c8ac1232a0d04055818b097a113407843f181de33ca123c05b0a8e091a1d2c5492d921d0a123c02700b617ac4af85b90466029c2c2824704ba179400883a50a7e1bdc1e1c367053e0c321d2c3df12be16e411985852cf2010419d8389af2e0d8e9dd96f519cd0cee14084a3076a1c1c231432b99ce4eec1d28a86848f17ac1318247049a08548ca8a99158250943b580e91f0e12047bd421595620852123c457153208560e9895683ef06fc2a241ef9fe63f5cb468017008a09b410987910e92019c0778496817712d4518405b80b602fc02d826104be009c0f793ef2822168405d83de83df016c01385eb03de02f405885e504c200742c283090b7200440fb83cf09920fc4a6f881b095e4b3432588f683ef00740cd81250c9622b20f7c05b0bd6009c130801d04be1614397830d06260dd411985b90bca02c405e801111e2136c196882705e20a84493845083370fc4499405bb0e6016a0c4c1f7154d05164988be3103a2b9207cc0ef01d63b1cbfc8ece8177251c187405b804e03e42f5805b282231342cf81d50b0a5fc49f783cf01760dc418784c91afa327cb25846126ea0d4c9a4838908da0514aa2894c828b029c0928041119a158207cc02712be016e05380bb06e217ac013858505e60c2411985b90c96016c1e784c901f209741a9838706be049402085730bca00441f894df03120a9429a864b002e1b1c3bd40f989920f3c258864b014e16142d882630b9e15b41f894df01f205d4ae786f9028a24fca6d8293268e13b428c819b06c627ec4e9419b8c96066c4fd8a970d0221bc43488130f621224bfc82c68337066cbfc81ee83373cc486b8f9f24e216040739728828b573c37a81f10992192c05382a50c66066c6c981450675066e020819b27aa269412341458c96364c10a40f9814e098c2e7856d29be049402080f904a6206c01284af087a27e207cc1250c960caa02dc0bb0bd6192c01385b90612029c2c285e50022016c8ca8e3307e203e41a9835f024a01044998c5d0a6903e601385eb01760c242f280a70b0a016c8ca8e3307e216e4008864b0466098c54c8145024a364c07c957106775934aaf831f13f624ec85741459c660104499801b04a60a943b9405b814e009c2dc85eb01760c24008864b04660cec12e8353070e0d7c09283c3086e0494325805b11e6))) (q (ReplayFast.packedGroup 6 0xa9210ec74f0ed6405210dc3c70792029c264821b00b3598426a810d29be0164257421b878e132420483ad07aa0f241eb8417043608742f485e5014e0c241b88263047a156411186c5189e540c198931f0b4e1e6a10ec363078d086e1e383d507ae05bc11f84132fce4e7420483ad0792105c2f485eb014e0a9419d832d2b5a087410d901d0e9e23bc4de8485152e1f24aad982704062d22217c10d095d0f1e2f58027078e10bc228822730b20d02217c3c7004e10f40928d93017e10bc288950f282e309c37c844507a30f441e78240887b0f1c013843d08a34e84092443d878e10f42f5872f004e1744858838902220d0407289fb06ee0cb42ff8892887b009c053833b066a174221bc925051a5c32208d16b1eee44cc780917d12ca45c21ffc34d24190f1e01382bc878708cc11883e6877b079c3ce43a3851a29f2152c2a513350d0686697f9242d0af61d183411f760af47e643a3a02a27547dc433b844e0cec5f843a18dee233a152c33505490e261c48d09057a0afc8684395940a2e4c1a28b3486db5b441b6978487234f6c0ea88388713342432f90c086db19dc33c92ae85130a241f3433b867654ccbca954f0dfe1c1c2e785bb12250d8e1ea83d704810d0615d82bf20790ceea998219049e08e41778075104d0cd628993ba865b24f4bca42a5afd24eea08ac11505490c66270956f11ae0c62170c2e1175212dc56942e1896a0e820fbc43f08821be40fb429f877a17ec21f422f81de03ac76241efa0ce11e482e41c3851e62f20c8cb31166612e4597416f80da0c4a0b6c43f0882014c117406d82da009c1d685e50bd6104c20b840902de029c2c695ab032209740e1823707aa16e4008806d06c60e7a036c4a30ae60a0403686f90a7e38cc14f41c3875a08f41eb839f061a138426d82e08323009c0b6841302de06440e183d5073d070e11e83d7073d0646013841702de104cbf3816d2b560eb42f285eb014e16342ed8191046e0f542dc92cb00220c3456282cb11e20cb4ad6833b08ae07bcaad81c28323098cad580a7047a0c3456288f1049e0cd441398a1054227c20b6c341004e0eb42f5841302de029c2ed836d02da0cf4186821903210db6bf3830d04322b121a0c16f25c214d214fcf09053e41c219dced11fb23ba463e9052867312f432c81351ace1272170d3bb19ce039454384bd254e184495f42a3894e12a437b97348447283c11197d0842b03aca4041c38386130c55a8a2306fe2ada0f7cacd0986287a0e1ca4d16ae0dfc5b0416f86261794013816f014e1634119803f067505be013803f2cbe009c26a816f0bca17ac01f80a70b1a049c08681c307ae0f2411e820f013a0e24107809d024a06340c38d93014e131c18688f1043208841708acf0ad9070e013803f024e00540b781250b1a135412e833d0bca17ac20b8409014e176cc0681c3032207bc118833a83df0f9411e9629264e38cc78496308387110c5098231043a0f942b68215078d06460478ce70b165a3a0b7c02709aa05bc2f285eb004e105c20484130b1a00fc0538125024e05d4971810f034207cc0f783d7079211040c884850c8a070a0f7c125007e049c08781a103e64b8c6c982a3047a0f340f788ab1c650a8e11883e50b5a15b410a93fd08861e4cb26870102d105be2f285eb004e105c20484130b1a13540b74279843609e2115c4fb101d05be115823d007e029c179812507ae4b8cc0682a3067205ba151c88f05460a12167c21b112908ae107809d007e029c092812725c64b9c2cc81f304560f241c4429f88de27ba115c23107ca16b42b6821527fa110c00b8792842b199409e41efa38a46fc23c91ba83873c3c8e58f87215e03a450a4191a37246cc23c91ae82333c3cc3291b8811b044c45540518a7e23ac2a04027804e0144037c23700690166334801080a317ac3258027006a0164037808d002e1be4ae78903004e0164037808d002e274c2f481190bd6014403b822b00e201d47f8840d0832070c10a938f13f50166013803500de17f40138077014e004430c8051046217a40f7808d06120f7437c95cf024a13249c795db04ba10345348059053e5e22046c027006a009c046806f032208ac2f48077014e01442f58075061a2914ac988272d2260a2046c027006a06440378017004e0144115808d04be02fc208812514d10236013806f0322023400b85e92e2e01c43808077014e364c4f383ff0546043c44f87b8845708c4115408d804e01441ee8035032201bc00b8ac113a601d40388231083210342f480770bd6070c10a8263305202344fd84c70a2214f438697511fe5070e12e967914d106462f5864b0322009c01a8231066a006c03a80710bd201bc03b80a70bf217fc2fe85c90e021c1c02885eb0682070c20880912ce611944ef41c3883a097c13080bf2926115c0e1903085471c043838340832301441ee82a30a7a009c01a8231066a17a40378077014e17e420c807500e217ac1d18190854701441ee8027006a08c42f4806f00ee029c2fc81ef09910a7e9a383908323006c383826304f625fc186406f804e01dc053805106da00d4118819100de576c14f80b105450a7e013836d032201bc01a8119046201dc02885eb083a0b3c1c38371123e576c2f285e9014e132414f88cf09be1dea167c077014e1074aed826301260a8e4f384c9053f) (q (ReplayFast.packedGroup 6 0x3e048e290a723524684011c581005e10a4011416fa36242947bf91b922e2467c2c0802f0cee42f43c387830e921cdc5ae8f0707b236548da406d8942033c0b680752b521024130816f0312093c1af83930272104c092806c8313062445d92228313074c1c9813913f505be25080cf02da01d4ad4801104c20624127835f06a60e4c10a816f1c6643c41b282b123f5085695382bf21d1062691385ed137e0444209803f09aa048416196811c6501d62508075279a05b4130825d1582274c4b18943057e0acc7b1908f213e426403e8e47089605d426b8ef080eb00440b684a104c209742ed818900ea093c1af8353072608844a48215285210dcbba8e32842b0f1c54b84850e3a0c144ff843d0f9214bc2968214844327ec15f9429086e5dd47198f6b21b6425c2bf8cea80eb0624008816d0682074c0b684a1019e268412e80a7072617942f489fb285238ccbba83bb074212f4b4880750d090626008816d0942098408181890daa093c1af8353072605be0b789be83130d04240920e80231284067816d06c60cec4b189d31582062419883d10962098419e85db014e2fc4c6482210022191411196910a8601d42fb82412cf204944ad835907f20adc1e2930e8447088c0c5433b8312033c0b6836303a60d04127c0a706760cd2111c6750c7619bc50f855712c22a3a0c4c16d09420e4c1a9835f019e0f441b1825d024a13241e28189285204e42068943086e21320cdd7f9202d062609289bf13f607420b7c2bf02de0acc26b90b682df0afc0b796d5031105be18282bf0c7a5b5451c416d8c9605b401384090b1a1284067825d014e05bc1af83530a8e049420982232b56093c71983652f0e14d403686110bca0eb4b4885ab03364e7a1b2d3750585093e4ed905f00da50a46c1422382da05bc2a384a106be009c0678125070e0e14184835306e20974118823302ee0f9448e9429044505b6325802707aa128406783d7047a083c04e83c9081205bc1af835306120e141c3816d02ee093c0928222849f104caed4223882613820fcc35f0249068690b82b923a1033e2f58035019d046e95390e9057e489a067c1f90236161406784a104ba06841c9839128224fbc4af824f30c21684204884f05c2276a0d0c1f90236161406784a104c2176c2f293ef03aa500420e831d034107e6250811b04ba033c1ed83d50b0a09841c881f9072661842528227082107e608d84a104ba033c2c283db03aa4fbc1c885e507aa12c4130825d0bb60684c308227272a10420d0c0a706be0d4c2fa874f019607e4393411b806a046a0b0c97911422eca08dc4a102c20d641b2835f019e09842ed82270e9e046a0b0c5eb019e12841308161044e1d3c51d8a61144a297cc2b8a5682c3033c1c981a10c9605820d0c5e9094209841278125034105862ed84a104c2033c1a98393096217d43a780cb02c20f241e2891a82c3128413080cf0bb60d4c1c984b10bea1d3c1f0816109b62b0415f96d48237298452a8a2514be295c31e868d0235033e25084df019e50040b7835f044605ba270c06d2f0d088e250802709be033c1ea854706a600d413085db0445033e25081950942137c32580270942104c0b795db024a00d4130830f019e068618e8f090341033eaed84090792033cbc5853489bf0d84368816e89b73d047d480e7237112862f584a0897b08e4b1483de82d3006c0b48258894b3134a0844a18c96016224fc7150d6d12760738f56885f049cb01842e88df1c7438b8b6c88cf0ac4903416d8dc205b2232c3070e41036606c951086af0d5c680446393d222ba1e0c07730e50c6610588d2854b155449942898e0e176210ec4bf1331046e1a6871a80db0f1caad848480b301b401a80590bd2046c20b8288834328ec52e8e5b1449046e03685e90342087402c8547054a17941878125023638cc2ac831912464c9a10ec1a10bd601b401a816f024a08720d0c3c1075a016403680350bd2093c2f5980d034210760b7831d1e121b6c5308ca514bd0f0602c806d006a26aa127c4130511088e18e8f090be9068e5d784f3176106861b881f1093901b60d0812500b2068c2a3806c834710740d0812500b2029c0d1841704c617941d6858d057a046c2ac83091c664d1c16183cb079a0f0448e8011049e18ac49941a383420494036c06d0579068620e841708c6068c02c9681075a029c26a8127002a04440d081f104460c3499384648447088c0d144659c66239220ec41d004e02fc05e8464883b107401382a4883b009c2f485eb08c610742e68059014e5a049d092e70e5e119c719846f2161119e0138466893b4b8c37d81a288df4f4cbe889cc88c7118c20980270659118e231807500da11b611182bc88cf01642f344638832098c03685eb08260164053846304720044233980d0549119e23383df0e5e58ac71990b10776169c31744679e1263244d04465857a368c85844638b720f842d6823c867318ec19c4459877a14e2228d5031a0510f650387c8878f236c22789d111b50cc664d8238865b4e84152c1250579068645281a0844727f4093421b87760f8202cc3c70826105c1e4821b00b2576c0b782a5057901662048413014e132402c82bd061e1564067c0cf09910876113821c84370f1c1eb84170826086c9c78223054b5984092810f03e60682111c16f0bd6029cbf3821d0676) (ReplayFast.packedGroup 6 0x54a04ec4b7188501b62ce97b100d9021e082817f010e027410781cf0e160ddc1b881c1047a56ac03b83d7095a339c0e484b7150d07060bf837706e206be1e09860820b021c1ec817f039e1bf40e0870b06ee0dc41e583d5095a0724082931b1a6505fe0bf96191b1505fe0bf8d8918b633720ccc263090905fe1588d20810f05fc28c808682fb196c33f4087ac32021c2d8809d041e06bc04385b1013a083c1bb8371047e4da4c304087810e14644608484804f009c135408782fa066404b88c10022066404b837306ee021a0bec5f502fa05fe2978d2082fb34940be84ed06e60ddc0bf802730c505fe1b88d2511820ddcc30817d04520274107823907b611f40e4417d82fa349462d817f1942324c15c8ccc82ff05f462d817f052e352c75982b91b990a5e1b98371052d05fe0be8d2506ba59e438283730e1e1bf4385837706e221fc6a5817502fe099cb1d8e4882fb3494114809d06e60ddc9c985e906ea352c68387810f0e1e543a9817d1d5a2bbc5a68d8082fb0dcc1b8825d0da236041b3817502f90dd6114837506e211dcb0c961717e2376a2fac2292ff235422f4cc2d1a4a06622f3c8cd088117967c280e9236d17661d089a68b9f039c0778fa68b9b12e4bd345cb808e166ca8445c987921982003c09900c2001a139d66f084101e603b807882e717cc13940018b2636540b9884700025b22152c5630549006627d801884430884067c52b019d093e0f0824e815b01dc056407386a201ca2e3c2e112ed171648e82408b5f003c50642a58ad60a921cdcf45073505deb2481768a1b143405f87dc8b5b3d94bfc8f928b17143cbf544d389822792131c26b0b16098a0a5c14b01ce134a00cc1e7098200622d4c9b309722e0c5d58c451719169e01f92fe839716ec0e5459d83b607740ef8a2c8b2b3d740e884791eb1164623c8ee68b1b3f1c7e684791f85162e03b825f020115d64b9830c89d70fdc18c41d189d607422b4c5750b1913ae2c884eb0ad23bbc1e59055008e419c7fe80ef1f9a00ac28980670a921d0c399858a8b2313ac1e5905520ce15a47778ffd1f9a011c45b85128b170edc214858a865f00ac85e8cf30f02113419744eba0fe13ac777807720ce004430390808b0b01dc00844eb9ffa41fc2758f61082e161484044eba0fe025c304908100be13aa2c6c2092d6d162e204905a8b0b181c8334411808e00ac20890bd11161f140f187810e3a38dcc6845699f9a0f64bfc904e8ac30ac40354557808e58b4b054555838e06fc0ce445d8fca1ccc023842908ba0eda2a8c81b068114f69ed8c150d6914ee2278e048a73070c521452faff208a228cc229012e5fe46594517ac7e096214dc691053654b2087c3c1002101d6087807489ef3cac15c8f10859b0b34585449f89da127a1a4c36b069113cea80886c89c70dac27b83498d2a147444e406b869201ac27991ec80d701ac88d85171e32011485d802b23f6138c8f5851900ce1d0c3a287330f0634dc8f7840908164814bd48f908a33145c78c91fb01de459a28bc4e307b247aa289c0ef11150d26901834922cd01ae8b3806b0692480a035d1670a263e4428b806b1e31144e2898f190a2f08d401a4513a2ce42ec27991ed008e144c90284171269144e85d857d111603bc8fd44f3a1760f2c49a43a5891a011c44583a500cd138ebfc90ba885f10bc48d42578ea64cc2035d0bb126a095c271920501ce42ec03587470ea2229c20491ee89d70404008425789c6481407384eb23d60f548fe814704ae475a275d0bb0b065ca40ba81252025138e07390bb005615f4bd487870ea60284270c00511150d2630891fa814b01f4981875110a236bc05283491a59137e7f4888d1f69136e03f96a110aa533225ec8a906060c0457244afa88a4e32252d6d3098a5ffa250c0f502a60882242c01104d5112e022841080270c340098312835f08ec01a417f805e588cb5140e3835e038c0bf443da68e5784abd40f9887a131c1dd8a9b01f211120d8c6590d161154ae588171032208442181b1284510f61dd86f90e0e131cb9b41f5a8fe112a010c0350202336401081f506e21bec0e3843d2bca0492234c7230e3a2ec2225c035020110f669e803526a9008601d80370201003e0078021024d10e6b9c812485d7600417586270ad9092e2e1824a886f16042c192168847005c4b1426f8b3609ba20ec6f90db908c6118803485bf156c16f8710882300ac99e404b8096037208fc1c7023d10361af826a855315442aa82a883df07bc83043f5b1321322137c26f00921e321e8c6d727ae10e21e3cd0d2fc10f1623a8f328347068c59943658bd611a4211436387ea42021aec92f26f50d061d084ae867723147e443318b02222a161cf171df60ae47a642b3a5860ae490042619682230c4e340cf8eda033a110c76d0442078c545411f839a047c466424f83b62012111cb71051a2952110c76d019e2c0210ad60306b90816ab7890883a70ad47f241898432557a0b7c205089e280a0b6c6e9093d033e0f5890080eb061c09040118bd60042036ce771569008e43e8fc08023192c2508261019e05b400880752b5201b40b7840904ba0624011917d1f0e4ebc89d91ad215e4694b1b802f0ff21d2c3c48b5d104a3c3c1ec91ca8047008c4a182bf056600fcb2f909880473ddc899916d2136008c8b74189a272))))) (q (q (q (ReplayFast.packedGroup 6 0xd402b822d05ca04ec98c81cd037a42c40db85ff267259e40438125025200fc0ba8629086e120c78a97291f31061e0c3818d03ad0bfe01982fe8a9713849dd440985820742166c2bf0ac10a262618a9684fb0a243424257ab5a09f20fbc6af249103de06280f72856538a0cdd01d0336405c12b8f5303ee102c80d41f78336405c2c5858904ae3d4c01e83e90812408c20b83d5204e40841e5852d203210a40fb82cd18b2152c35781d12c4211c480f454b961e130c61b41f7b12a0364b48843f03ee029c012889f29be38ca204c19b202e095c20a8f5284af162c12b8ee103360f6480b42579f7216348128fe70336405c12b857d204e102480d854b08520f2c80c42579fce066c80b88b32036102412b90268b1b16c42c5d8a51fcd066e1d3819b1f71151607794b68a67192c293d859024a0742290c64503a1147e27e8532806300c401680331d8d147676c84851dc1095e074857d2d46222c3c3800504ad146e1828c108a2f567c3254515a5521ac49554503826a5daa0edc1db060a05321dbc3b708521024910449d83d6077455e445d807e189c6d1851518fd0fce6ba801685cf07a467442df84d6099c1ac819716990aae0158ee2854f173c2f2420b910203bc24e41fd8fde1fa43c487f507e5070e0e1887483634d8c22e416f82de2cac1a28b8882df0d2c0fe404b913e012a00ac3c10da2566400a8d5281e70fec2d540c1957e0c0c55a4085952e0c0c0b7401586b6567c31382ab06c2096c153813b002a5ccc10581b10b1e102c00980f3052e227c06081fb010906c6313836104b61b4c15393752cda1b2c36181b1052e0b7c17382810a0661841c741b18c4e0aac12d83610da6106c6bb801b054e04ec00a93752cda1c1cb3994290362005c1c74503aa2608ea0b1d2fd30dd030613680c10bf1002e005816283630c4c2df95428087010c0d844f3808631ea070c04301c111d6021884288bb010c3bb41b9808606e220cc0430e7d104e02186f28803010c44343ef8086220a1d9c043107d0a5e36586c309e5074e7f481d31f69067613b851682bb14d416d8942825348e486382b923a9022e7d286091f4d010e0218d2501165fe437141098a12059c0f9819c8117010c35d808b0e560f341e583c90de21bb432881090dd61b8c09281750802149c41541098826101c349868707de1fe43c4969f0dc5022e33082970a3a146c39584190dda0ecc3f587e90e7220a43fa808b0d0e101c375810902ea33b42814109807e147428f85a71b4604a434186e70212057220cc3d507b21944378845d0fd61fa441487f501161a1c20386eb080205d42d384710d05100614b851d0a36140c23886ab11961a0a14bc4010cc61aec14b84190d06334c021441988f6105439542978dd60a5c3498663090611fc395865107aa1bb430487348803198c14b869308021bac371804308fe1944241872b0b92106434184830e5611d423f865088eb14841ea96050dda245c37844018cc60a5c34984190d061b8c20084750d0d1006290840088eb0ae42a2441988f61cac20c868708f2101c375441988f61cac2908dcf0fe61f9c23a865107aa1bb41e483b30cc110062bc8400852f106414b4545990a1b9a20cc6630832105c39584830dd51176290851f319908263a7820922f63c0484d89630afa0f2c445804722d9082610483cb07aa1174860860f2195117622e8f290c1e3c7a22ec45d246a48740238255066248c467e923c88bb00ac2be888b217a001402387872432095c7ca42098b5a117410497f9242a183c9074209a17e432c2bd820930d9144e023851288bb3c741e8d7f91de90a0e03f845c8257375cb1a93e1075e16c402f83e4820317ac1ec80d10202029c11985892b2e0eb41358361034a1b4c45f857480271ca428785fd0a1e17ac0958729075614fc3268545037a06eca398125131606fca539465014e0f241d681a507ae0a0c00988bf00490a0e326862705da2fc43268627024a409c0118607204904ae28787290bfa04aa0f7c5f51cd20742095c50f0e5214fc263812b12e25992095d473024a143ca3881bb07561ca429f83d7079206fca53946500da029c2f595d90b161b5c6dd83d10d2e07bc205812a83df16340e8842104b60a0c32182bf0bf64eec7208fe6825704942c685950b2204ac0f780e903a2190c15c8a4d15023d1c55145ff9f72074415c8ffe8bfb0f5429f459183a2164477545fba73e37d43e28fbe8beb41c40e8847920d117a60928258810f021c37d42df810e0b7a14ec087053904560438114831f021c0c745d5810e265a2cec0870ba9166604387ec8b07021c3884085810e02122b6c0870d59156e043868e8a5f021c30a4519810e1662279c0870ab5075e04381d6804300d401088e689c3190c0e844ad8562400a242c2bf03a111f60438ebd01ba1bea195c00b065511de2bb8994874b0d641bbc24d04c9073e1ac81ce86eb0c1cc4d4373868a5b12195c01b06550b3e16788b086e326fcb0d8022829713fc1a8814b13da03ac49643338c6a0d5a157c30918a9098e205826684b340c4131903b0c1e3fa20b4c0e909c24cc200ec01d0ada09643508168852f07d40084263921a004403b968684ab00ac1d2422985760abc7db405b849a016a0e7c24d0666071c27941c9849a0954bc641c18afa15dc8e4417f8b0642b2082c28d018a) (q (ReplayFast.packedGroup 6 0x2b428b85872b2e04944d84101815a02242c395130c9606943128c5914e638cc18684ab037a4e1a056c0ad01a30d8432540b98bca14ba056c5870a920c341898233015a02c405c80bd014e25cc37b87070ba902b6189823300de0c342c385490a2e4e4c092810f30ee161c325810106ca17dc231832b11e225ca044c18d023e071c2c380ad014e03441e78089038a189c2b19745061a192c22881bd28e1071e0688587015a029c1e78089038a158cb4883db2c2e0f540e3411f8b0e02b405380d1079e02240e285632d220f6cb0b83d5023e5d140e3c5f70aa2132208fc587015a029c06883cf0112071431396912b5a0f6cb0b83d50bee047c2a1844517e2108a0e2c0f303950226a898089017e02f405881c501a202b405386270c4211242a18bf1076d022604483d5021e10949c98268838b0224087864b06c20992048ca9701fa0c140cd40898c96022404885870d920a72044c0912c2e0f541e7810f015a029c2c381c5083e022405e82510aa2192c28784c8838b02445fa966e81230f6cb0b83d501a20f3c08780ad014e161c1a084250836158c31186270112096c500840509ce02f40e281c72fae024230fc6b517e1186606385f126be51b22b5d861063d0d062dc88f8815b192ca5383cf0b0e1934a8684c90ad61894a6f8341037a02b230ad65b0c8d17ee1e88f1d07aa019c2fd8f25033613542388f208bf70f4478e85fb27263c6a2fdc19b0bdb117478882b51de917a61ad94e88b9b13b46b9440d889e0c7a008c3c100221032112c1eb044901060208f56845b1aac11645c986a20962127c24f077a253a105c20b1db916a61ad93b68b3b11349f0457583e202fc9d445578c8a1a341a38f9c8a7305d4299408b9e7a039c04541c3838614e229ec5f10e4655e2249d531092654ca281c9292a650c2e632830a89f35ba418f41878b52007a0a0c57d2d7102ce0c3936e815b0504c0b80ad01651376263980c89a712c4c0644b98bda1724b67434387960d0a138c7412a4a09c223ac86b08e90c46977831100cd114611985bb126d11261198574878b4a9c87482c1248d0e6e1cd83c4811b006c04643ff897256f49ef85cc87330d7c05a437584ca064c13342ab8c8a13ec75c86e90e310a961e5969081930d44064428b896e140a082c44f0209077e33282a4806700cc15541a383ca0dd2039c17500e506861cc8556826f302c29e404389ea010a071c2cd034100860de81cd0b39007e07185330042007ca598bb081c7007c5d8946500432e74010828b16fa613c00f8bf71761008601080e3044e03fe18983b681c7007c5d88ad3067a2e74113831301fe066c5d49679147d00865ce801f17620084a39822706262ed4325985907fd00865ce8b33069617a200fc0e3176a007c5c8868d00422ccc0ac861e803f0084071801f06a625644ae80210a56038c550813716fa0f042fd8a5e83031794b2f413781c60084a81801e81c714ac0c084dd08922e7407181df00420d6c09b968b03462ccc1a59442826f038c0c08a5f06b60084599895d12b22df409b84fd270511260c08a5f01c60d6c34e895d12b2540c5be8137270613b4b7641df88a2613a0c0ce25173a2b4c01088451665038e0108b3303c213f45c880e314be218c9c140e3972200845998e2515a64fdc5ce402181c60c7c0c0802103be340a05ac0bf033100861af80b50041077eacf8bb52a062e4407184d315a506065ce984f05162df401a8cf481c714ac26e844928c62e8a03bc83310621d8c9b1814d035a05ea00fc615176a2ccc00f8615173a01dc071828b26ba2df2071cbb5173a2ccca6387d50ee201dc5da8b9d16660d3c2808180803f613c18f8b9d298e1f543b88ad3069e077c30c8a5f089a2e8c07c8e1b17522ebc09a84f901c6007a30cc501173a0d3ca6380770faa1dc40c0d367030118565998b9d176a2ec4c6083c114bd13ae9b785e509d501e601c80788b0316042be92b08c030c041818b228bff0afc7e543c59e6a0f1479c45fd875e375c58745fb826e4e0a2fccabf06022d5a2fac5c12d5d06de0db82cd0c0242ba2f3c1cd12211796087803b007e173e13596790849172616685ec8b5b16b4019802f1f3d16b647a90d68b57625405385e6806300c468a8ef700523d9a2d3c1252b3e314a0d3c135034d04a6094883c86471a3414a834706451656099865b052a560c3bc459186aa4bc414992de8b1b05747e74585837e62fa2b0c5850ac1162e692826a8ac309ac69282588a93189c00a864e89ef567c092431f9fe242940c691b9063e00fc8c88483236659e4160918488f7163c67e431fac063fc427b91b9235e11ec27b8597063d11ee23d919089ef06347f8443798aa192a1dbc12503350b9685682b922c908b63258520830b04dcc37404b814e17e40254067a2ea489c65f80671e46267c1ec921080cf0614919805f00ce26820c2c10f246a181c91341298caa1a2431b871507665a9a033d2271e460f2c90d8047218a00ac8ba80ef0a26019c2a4857d0e8648d439983b681fb06144ff4087810e06f411a81cd025203f498c82078b760044104413b89ee3bd2094c129263204340cd412980ae4c6410380af259a066a043c13b0b46015c11682e5263207340de8437010e0634866803f0c5242c4b3c8483025110de98c819a82774c6409d819b031b145c092413b8b46) (ReplayFast.packedGroup 6 0x174204ecc1b013a2c8a076c36b01d902ee08f80ba84530fa4a73421384a209620fbc303003d07d653a94c28253177409441df83be043c92b41df8bb60f1a0d2d7f9000506460878424830f3da4bfc8f571f3e003c7cd85971f160ad47b4414184b208a40cd4131a34659fc88a412184c2099c1298c5c823704bc098873a81af337c5dc40d3a97e073c06980d7043e55ca076c15903710336b69883110ae20cc4358305098a0d1c31e861d0c12129205bc0ed1f8902ce31d95ba80cb15742d1965880af0d9c22b825880a3124426084b280930144001800f021e015c676804903ee493a02bd24d21de01242c786ab0c9e189c15a91f880a3000c007826880931acc28a400580ca0014429400f80060124007805100ae043c05992bd063d02ce0c683c90b2e08c408782f300a202cc7a0928921e24abc0a084108167043c05b90ed016643ba05bc2b923ee47e4059c609063d015e001804900a601442cb84b90b1e06941e483d7007e192c009842e80a7000c00780530b1e15248f9800f00ce0ac487440538006003c08d405180a2015c02980b280a3003c1ea90e900a202b42f0889680a3003c1ea806721d216240288549136d01461ea82bf254d003e00784d50962049405b8a7306be0c32007c00f007e014409340b7832e5a02028c1110971003e26a858f007e12c409296790b4e003c6c996810bb238ca024c00300a20124087818d09f1014600184d50b2e59e402890e708f243aa028c4d500a20ae48f8405188f20ae48fa404980920f5405b83d919b2014403381f51e122894182801e80a3012405b8cd92cf213540fa80a7019a09740288121024a169c6c9987c824300fc18f9861097235146d1405187aa00fc028832b079622ac29140cd821e099a05bc3d9047201261ea803f021e02b41ec831f009243a42c088a31b464cec0ba8ed12e523e8a024c049063e13541e580ad07b261cc053803f07aa162403a85b92cf202dc0c380cd0a8e0a8c17140cd814e38cc066808d070e573c0904187821e284cad6825b04e501262c4804907b213541ea803f0796129cc3980a7009202b40ea831f06260d4c1b0835f0a8e5a0c0c380f10b4a088c45197130321061e1958973030e228a024c59f0b79000e2a08003079e49a4087831f03be02a4798804904da16849ab90d724e24de401590bd003e1e0433b878b241e08dc89280452b86084a11bc54100060f3c93481df0b424d5c93890d7003e19dc907937106f5087e2f2831883bf08dc00185410092087c907823308c60cac1e080a70396077c2f29042846f01241368541043e483c1199125021e02b49bc90d7063e000c1e98f31005601143d7854d2c7a1e14428927124de16841da888b01ce3e7c12d880b247d077e1e781de8093012410fd0d7043e1502024d20f0a82012411b8f3121ae0c7c08780ad26f208cc892904319e6039c21c4049a41e043c2a080ad26f2435c00183c1063e02a4b7e8f31224a012422584b119e6039c7cf80bf30c2151c14685a50a3e2c92225c54108a2000a024d0d7063e043c2a080ad26f2000c0548f312dfa112c8924003863e043c678804903aa0f04001831f1a0611f41ef808924e26184087863d01e20d841ab899288fb012401a421f85760afc158923f24e247942c385488093012418f80030782339c11090428093012418f821f241e043c23e44399a4a3e7a10fd0d7057e410c21c92708093043c93792591e62011c18f90d70afa0124073888a8093043c93790d70afa0c7c798802b217a1e1c3a487810f160f8492c8f9f0092096c8a685cb224a08cc29f920e8093435c1f0923f0576483c05682c124e1000e10f90d704da0c7c087926f0afa000c907804908fb08dc6784049a4b23cc41f0963d04661e04ba091248007435c00182bb247d000e86b810f24de15f410f84ab04da496418f825b229a170c23e8f310a8208d4892859b009209bc00187ae8a83043c937831f0c1249b223ec2f321ae017c12083df2086022499d82cc843f435c10f920f006a0f8423e83de843f0c4c1369259063e435c01a8f31021e49bc2be963d0f021e2c71786092a0649b4056912527b636ac10f44aba1ae3e7c2d684ab021e49bc1369259063e5ea43c087870f161d2471791250a8208cc6784541a4b20c7c01a8d2b1e6112ae86b831f1f3e49642a08f31008e039c255888a8a8300d486b831f241e16b47cf92590a82043c6784541863e09b41e084ab217a1e043c2878b0f5638bc892823504323cc4073959b052112ae2be84aa8a7f2d7423e92688957043c937447d81120afc9384451879e49a2224c9eb0ffe4e0a222d7051441108e29f85850a81101629f85410dee61421dbc30316190e8e1a68ad481db03b47de4365a8d222f2110c1251b2617941b281d9044211f428883a286cb0494acf808f27761c541b282032f56534454393271afa043c05f83c905bd0a5ec30822d011e567c0e193bb002e0cd42a5819b021e0c3414b83410bd25a3c1db821c852f567c03681c3068a096414b866d150e1c74bd543b7821e5a3c27e860920f10e8eacf808f045a02fc6c9810f08420fecc3e43658bca580a1a0d2db07462f0a14ec24d124109a6087978e84a334940cc41c792864cec0db40c181820c142fc40bb817628da0e2d65b18a6187a08fc4b709862a72080cac318762892056c0890202))) (q (ReplayFast.packedGroup 6 0x5d3c247404d87421872000c081011a0004040808d07b2043c307804c80030f5c03383d9245643042b8819b001e0f3490c811b0002122c2468389190e489208dc36d014b163cacb92d4811b020408783d9247648b4308917a81033c7c1e88f1d01023c9405283d5011a019c23f8f2a814b043c79486071e4d02060cd80812cf2084a040c3d11e3a17b40cd83d11e3a00fcb2f813a80fb1c5432c828b008610b4c4e88150c061e62034c5f3018a0dbc0f59757024e186c61d814b105e20ec030806326d64e343a085c300fa029404080690489029627984191b32046c3c84069818a0292022c04500d102960ac815704e101a62e1807d005201a439887430e8e1e5441e80a50536092a13ac2970c41097e7fd8feb2d523fba111c4db2a09081e38f83fe8317062c22b41b5821e0d5a046c0ad0bf50036006808c835f142417a40f38aa603ca00bc01700ed00761038240800f018c003401b803600720b1c2f90b2904ee3ab813a80871c5402141218c5e0baa079c56301e5045613381150241054e05f84248297113c0b18152824f113c606986e81e3179409340d7aff2412a054d6df009f013c7fc404180ee03c4126804104be096c1ca80a928020f1a054c4eb00ee03c412683950082096c12f903b0c1e125a020c07701e2093406b80a9021e0754b41814b004601020a5c27b06860b4a054c0f101ae01dc0a5827b0c1e184407780a9021e3d2a0a5c0f101ae043c01a808a81af01dc12682430972161423e80d70aa103c603b942905a6043c13380f10c9601dca14801f0c860b4c36a40f1882a192cc2c8161255501de25181af271e18c42ba810f0b4a193c03b959f093e03c431e864b307501de25181af271e1694318864f098a01dc14685f308d20dcc08782f30b0a052c23e93870376173422c94f12f9e0c5c419882f036a168c3d9936b061e09641a2822327560d5c2d482430c6a0a4cacb8275058e15bc679430f86e60c3c2f285831b4626422e6c575021e0494b70414b8c9e128c0d7938f029616922bac4a3035e4e3c318857506e616c417980770b4a0a3410e85848aeb128c05a437380ee0a34251801f035e0de49c78d4506e616942c285e30c9d0dce23e8c550b01052e2f1863080ef007c3308b7b035e1684227864f060a1314b69883310621d8c9b1849f164a01dc0a5814f01e2039c6db83730445127e00f96d31062215c419886b098a0c14251959f01e218f406696db0d02088c3748609093e15d203bc66116f61684251801f035e113c32796d310661d8c262830503d62c94275814b029e03c412c80e7021e0d1403b85cd04451986251938f035d18162ab8b428b37049411644a38b3606bc1af84a28b3705d40d783610a65128e592828d0b0904763d4811d0945160e2f292fe84f756b41694115822a09ec2c144d1998a12e2200d59f0a850dd631584b1035e007c18982270e3a100414783750422567c2c297e30aca066c09985a309d6320c2cd4401844e0c4c00f80350b02100408784d10c1e48ac0448643245d134679480ef2459100611383130b62043cb82437583ca10ec304886480470dd405684d100450dd603789be85ff23b46de849685470dd409241a383460a8cbee847908020bfc22b88710cb6190c98242a3880221c423c82ff08ae0a8c25f871f2fb5068e28a845708f209a419e81a30fa2130c0f285d28803115c19e87d7080209a40d1851488031d9c3df847905fe115c28a81332ec210043ba837a88030d5414a855c85ff0be422b404f809e0c7a019c2ff00663ef216cc65b05b21814200456b9c9e2a42200c7bf08010f06c1d96e8838b0f042b540a7814e0712048c3c1012108861e0822082030f04080434187820d0214bc3c1052d197e1e0943880ab0f0402a424f8782093a046c0a7011903961e080e48927029c249408587820212079c0a701e5012e1e0804a8a970f042a5428987820a2213ec0a704f9081e1e08206815f029c057406d878201b20e5c0a703951956053893683870f040e1421187820842250c3c1094119460538972819f0f0406742238782088a1fec3c107f911661e0845880b30f0402c433587820cd2047c3c1011d193e1e086c081e30f0407845a58782169207ec3c101f90e8605383a08c9b0f0456642e387820b8a08bc3c1022d0ef61e083bc8c930f044304647814e1a9205dc3c1017519061e086da80e70f040394637814e22aa319c0a713ed18c61e08d028c5f029c47842d387820b4a316c3c1309d18ae1e08d4c8c470f04c6446218782339a30fc3c12d1d187605386848bf30f049dd45e9814e227a2f0c3c12f25176e1e0970c8bb30f0454b45cb814e209a06ec3c101b916b61e092d083f70f040fd45a787822992012c0a70049168e1e08a5a8b430f04528459b8782294a2c2c3c1147516061e08a568abb0f045414551878229522a6c3c11455150e1e08a3c8a830f04531453f878229ba294c3c114cd148e1e08a6a8a370f045174515878228e227cc3c10a5112e61e08a5c89670f0453644ab878228d2253c3c1146112961e08a2889230f0451b447d8782298223cc3c114f5115e1e08aaa88a30f04511444b8782293221cc3c1145910be1e08a8c88230f04523437b8782293a151c3c1155109ce1e08a9e84d30f045474261878228ca053c3c1014d0976180851a846f331c851411f838e) (q (ReplayFast.packedGroup 6 0x185a0bccb570156157a0b8c6f5160604746118e1b182203dc5fe81711832131cbb741718dea10bc0638135085e078c1b5941716ae14040ac81b114ed047670d8c11085e141407b8bfd28e62d5c0ac85eb06360cf451383e913d61ff49b1842f28e62d5c0ee8013162205e207bd5d902e21a9c28284e907d20c54611811d152a06245ab892101ee0b2c21e411d87d21414af08189053a10f4087818b0c5a54cc08e80bd04cd062e2178e1b1822113418f40f7885e077438b85f917ae031470d8c11089a27ac30c80f72fb25f7c40187fb1b321d7442c878f01ea623c9818dae831310bc121824d17ae4e343d3880113d6386c608417f80be057c0cd800100ce11ccb0290c300be5fe4000410b8c22042a049c0930c65057e08783d707b6057c6a0831e82bf0f6c1eb815f021e35020afc10f03fe00a20a8c3052609052620b814907aa063405441499a4a0f540bf84172dbd04f61ed802c826302841f24045a6d61f040228172814707941c187d10ec60544a27406b814601acacf980d07aa044e050864b0261028ea59806b2b3e1444a0b980d0e26131c18f80a31c36567c089930f0c960ada089c38f302a5c5a051c18b0226028c28a844d161d044e4b08268814707941838cf708ca09cc16a8c2a813b0c0425b81a680d752ccacf815f013a12c4047864d0226179428b86012cbe190c0e7806b01460a5419f813d0cb20a3c23c8c8304e504f61738ce903ca1452089d59f0c96567c270864c813b057cacf8149013a1804186819a813b05240af959f011e08442f285112ba6180418686f70df2019c1678113027a02720a4d59f011e084410c85110656574c37b86f902920a0414285e7043e067c12d855482bf567c047821102be2fcc10c80bf0a22062408485e52c065a1437f85ae83130624acf8211011e144405f815f17e6043c10c84630656610a0afd59f04d20624609844d018e17c454a80a306d602fc2888b0503c604cc11b980d0452307434a815f2ab206e427983eb07da1f1c401843504de0a5419342298962567c582813304d2113406385f103c604242f282f72c06053427282290ebd08de582813304d22a5405181e305ee0a54c3a87bd0eca134c0a64189ab3e2a54051836b0a222c1404782110312557ca0b8e1b17e6083cb408713183a12c4326869505b221e2018c03103a1084e08796de8403043c014831f03ff181c1234141802a192a07dc717038a51842218b9907d203ea06acb31089e1612025c1fd009613dc0a0404ba8b20eec1df80d507ba0f7c21f86250b0e012a0a0c2010da6189c0a080ad03fd0806a8981ff8d9e143c71981c083fb1b4c207819883834af450d417f82fe069609880a181e242ac0508ff8803716ac07995ad053e006a0bfc4151a4a0e7a098c13101e245e415f91ca82630c7c855810f0217181c01440f1821e011c01440a397fe0a3c2ae403b8b960ba2018c6450c861932016c02d021e0f542e7402d821e00b41ea8d3d083500b601683d5021e02241ae83cf081e00ec30780312212437c241910080635fe4018403b87aa0224001803b21e2120c875403b87aa0692018cf370a264972016c0310076043c014831f079e0f5404480a304b6597c0788ef1215e427c850908f005a4dfc2e187db2d5e1f9435790a9081e08da051c031021e0f5404480a301421742051c0291de242bc84f8245005a4c8c2e090a3081e120c8544031821e00a418f83d500fe00c4778909f1ec603a49bf87e30eaa59dc05140f1836e028605083d700de043c01497f9008e4662050c10f1a4a01fa046c2b500d501fe03f8635058202346fc8f790b2e59e47bd84831f05023603f82b9005202840468597008e458a050c3d5011b01fc1608635005215f418f97a90f0e1d4c3f0808d1bbe5a940ba84eb12e902367828213090659e4785407f805215f403f818d1e1e02348ce831f10be1f8c3aa96771bbd02361ea8047239501fe0c68f86808f181c18f40299ff600a40c691cc805300a47868ffb006e0282017c0291e1a470c023919b005e0f348d1402f80523c348e1804723360ebc04691cd215a03c42038415063e46ac7c28429005e01fc15f917b046207f409840f1a38602348e6847f238d02368e180f1237a023423891c6811b03c48de80291e1a011c8cd8ffb079a468c85681ff080e105422e91ab1f0a4594017807f0216023488a8231056245ea078c047233613547fd404780523c347fd960508e646f2014c0471f0a00a485681c123925a7c3c3875302d20c7a026c1fb0a5d011e6928ffa805301341e791a30052011a050d65f05c901360148ffb009a3494212404da38600a48cd8ffb009a05fc20f404d9a7a3fea014c3cb23460c7c0268415080e3e1415391ab00520a0c03f874d014101367fd83d5238600fc8e3804d301a4bfc100404d863e3fec1ea91c304e20134078847f239901362c4811307960f5401f85ab07f20fec152804d261d09c68e1820188e246f20bfc48108e6473410091bc808f011c8cd817f239a15fcb5b90ad1ff60b941608111231a4ce4153417f808e02b4044917b2386051c0bf82fc84bb12142ff91088497224457e4245a15a427435890ae82af031c06295671482212c56e413b84ba0edc57d40f181fa0a24056808900ce03f418285d8801b003407840018002046e087921522d6183c001408d873a) (ReplayFast.packedGroup 6 0x2e6404ac5090026043c05f9417084a543c08486f509aa0252061c0411736010c5648013173e007cc0684b1098e18ec03e8b9680872cac00f804309862b22021c10f00822e6c0218b97098e007c0098b9f0c7603849538c4d26ae0702021c0fb173201045cd80e101862e542f88013173e007c0218ac8818701045cd81c500262e7c34580c3003e055407c8443075e2e5c1f48455096a06ca070c01f00822e6c0098b9f0c7603ec5cc871d0b0211345ca80f9172e1964a1884b501c103ee0208b9b0186160470d8505172a11346ea8041173614142c08e1b172a11340618013173e012483040c380822e6c0098b9f0186140459540c38b0201045cd8ac903c6007c38e980d098e5eac5cb40418a56010406180fb173e13fc2788b2b1732059c40340fb818613f4acf8b2a8187030c595959f0b024e0c4198819089e007c0b583e908922e5456480fb02a905ae5cf80c3165602fc00f8ac9098a160408781eb0e3a18ecaa8822a818701040ba80c302dd03ee1d783bb130d030e020833d021e030c13240418082043c2c0801f04ca030c5c481790082043c13280c317121604595815909fa512404b81988187090c00f8581049a2dcc25f81428083160422781eb0a56007c4a0894502d60d641ad8b2b173e18f4ae384ff0bc6579c2ef81f517321a2407d8b950892030c03b8041053905ae5c48581003e05ac0bcd59f173e1a34464416b9712007cb8f8b2a82cf2e6c3538ac90b0252bcbd78b9507d2130429e4155ab5a07120a1c4af30dd04ce09781a081c718a40718758820f09740cd40fd899e034e204825880970fe41dd80f32d22313c21f845f08c217a40e589e72e7d002e005804b0b36145202ac50b021e0152067c50b0026043c07e8055aaae041a025c01300961242005c4910016012e02584aa801752cc02a80130a2a10e41a680d30c8a002c13084f50c460df202ac0130a2a10e41a6862100160984067805509ea19142a688bd10ee1f04ab6934b094a0a4c641400b8026002c28a40d380261454346854d0d1609840678355035d002e2488055019e153462284a51c3659f405f816703e6050c0eb85090212002c75e96831906037202ac0cf0a9a1a3402a843906d21c5c25384910c76196406982611c36146c31185f108ea04ca069c4f506ca21ca067c35901a62a543108055087212ac27d93d1097e124202ac34d0871012e25f8643009605e402a80cf108220cc417883b102221ac3fd87d7090e0554229816b02f614543ec843882f705ec3ec8aeb0cda050c6be83af1bae1ed457d417b82f62bc20b5c04b00aa05ac25f852b0992190c325844f254d05ae28a84390c46353c25340558c86012c32581d1024a14ac25f816b00aa1324253850d04c24c3cb914055809605ac28a81790c86192c0e88125097e1c7c02a84a50bb6311432d817d2de2153443381a90f6e164416b4055824a07c46c98143030a14c44f288330a9a2044338848708a635f4a8183bb00a906160a1866d0a5603f4bba87b502be135401683f482d7190c25f817903d62104419886b02aa1c7c4078397089e06244f2818b11c62ba41a9818502d5062e0bc844f0c8612fc0f58841106620442438453105e1fec025864b03a2364c092852b25564a9c264866d028635f40c787b5075e01546eb882d159506262278643097e05e40f5884110662044243845310d6055441787fb0096192c0e8812515e24aac0cb817b162e081c179832c82f719b40a18d7d0f6a17f20bcc6430096192c0e88125097e13ec28a80c107322c12060c3030dc9012e0ad84bf009613b4277959f08a22aec34d96ed156a0304372404b8c8612fc0ad804b0e3e14c441a92fb10662044244817b2b3e0e9c355852b021e1144092905f20c2419404481fd02f25b7c82b8223156d05ee0e896692555012e0bd804b09ee07420bdd59f0779012e29580fd097e1c7c40783a702f213dc025907082b712fc38f852b0c8605d40f084fd088e04940e8880f1062192c1d3936302e203f40ad907102f313240af80890435056e0fe81e1021e142c20f809702f6056c227826082e3192c0ba8125045a043c82f906120ca057c0fe8ee50bea415a0b5d50315ad055617c817c826b004c29941338cb212d4b6d40c7818e17c4392828f03d20da43ea87cd0fa61d6c400885d0b3a10d4c4780610b26177c2ee854f0b6e1a2442383b30e6619741dc40c38bba04cc391877f0efa1d2c39e8135281a08940618db2826b4e0c41a92fb105e1fec0f5809b2cba375c6e0859c826716cc2f79656823b1c8cbd0851e820f0fe4a3382870a16378c0b584032ca503de0bf808081c310b4411989d10d6181c33d40ab80260e4c9c7833d06a61384179822d08ae30245918b6d01c2149c099830917f1004e62c84c728e60494009850f021e10940558c5928ca1ca412d80f7011216fc0af83e1076a09d410040f78dae25c43bd40ab8a1e1ca4a3981250bd6107436f85d50151020e07b8bfd0a0a05c4041815502b2139c5ab80bf021213540c84083885e2c0c0f180f717fa047470d8c110be2031c226836b010627acaac87fd026a4d8c60c84dd02f2308a041c171085e2c0c08e8c231c36304407b8bfd099627844ee83e922422d5c05580c7089a17c40f1868d0e2e140430695410abe278c2ee85df0c721da43b78083020e1fec42e828d299e)))) (q (q (ReplayFast.packedGroup 6 0x2f02043c4c5010b0c140124065ab3e019403dc15b155d019e1a2947c80cb00bcacf82af124a1c7c02e81eb002e043c2628065024a190c27e94ef089e04740e8880f00c63fdc0fe83a704bd019629d8b3680bb005c259853f00ba14a4ba4840080bb190c25f871d005e017415785411696002a00bc01709660194294805d0fb21f5441b849a80cb002c1cc85e30a8501760f081ed0a860e6429440178b360e64192801715ca2f5c18086e4802f1034227828f00ce20cc418886b10ae019430484bf00f61884355852b0e5e005c07280cd00ba05441a084f10ca64d245e9407b8b36019c419886b00ca12fc0f586091a8a0bcc155406783d6126a032c4bf0b361aac03280e500ca12f434040658c7a1a041798d4480bb18f40b6815080a715649a380fc807b07ac0f3800a806b0c4c0108444805f168401e8b25005e00d40e28227017e0c4c765403d807a0104017c02f16f6007c0098b7f04925f245bc8b7715860b84021403d86f2071403b802f16f6004c5bf94c70faa1f2c2d0844d16ea03e470d8b7728622de2017c077005e01042d0844f003e212c561402f9586168422781eb0e460e6459284fd0a6e20c49b1883310221304092812316e20d4c2e48b7f036a18d40b88488804b019c035819a803717c43cb400d803600941ea83cb074e00342a38353005e014c82f8e332ade0dc2017c3cb07aa009400d800d1a8a0d4c2a3810f005e04e412b8262805f0494048400d87aa0f2c006802f0c460cd418f844d089e04ec09e8848805f0034010801b004a0f5408783cb07b2019c040802f04b608e401e808708f612a417182a31fcd00be012802107b20072006c021003600941ea810f0b120f640178bf100ce0204006801d007b0e9c12d811f017a03bc00582a300c9003601283d500420f642c4802f17e2019c00d83cb08f64e4c006825b0472356c04384a91c650036033819b0e9e003405d402f8a06124a010c02507aa043c1e5858907b200f49ed839100ee0c7c0178021008207dc040909b22da44342be832e8043162401e839100ee07542de801b004a31541a98c4d004206da01ec58907b2009400d85bd04b6043c10481d5019604dc19480208037043c135802507aa0f2c2c4803d086e006a01ec03d08d9006e0878ccb007a11ec31b864b021e0174132803d0026102c00d8e33010a019a02ec3a7014a02f2012c0ad00f600941288496804b01ec07480ad07aa0f2c1d3800f004a56b402e4025874e01ec00780e9015a0f541e5802500bb0c7c0b39787040a0b8a012c58911be01ec056810f004a06f40e6894b04fe1be40e4825b00ba0b7408a405d874e003cbc3402581b6162446f846303960cac07483cb07b20464142805d0e0e0c3417882a1075a009208cc58911be036c23181cb023218bc17882a1075a18fa08cc0e90619036e2c488df01d201ec0e285bd0b3e036c0e6830a81d301ec05683d5021e0f2c07483a702ce151c0079787040a38ca074c2ff04d5036e46f93c080fb18bc328407b8b120f2c1ea80ad00f6349401e810f07b2105420580b100fa081413e825b0ab101f60f7846b049601f429a80ef017501ee06d803f01b60f641e583d5015a162446f807b01d202b41ea83cb2cbe003405d86bc81d301ec087860f2cbe0b0c89580e9001a13e40098547301a037c17140e9a1fa0cc496040db87b20f2c1ea80ad0b12237c03d810f01b603a43078eec81d3043c133826b0c1e0d8c40f80e925824a3c95c8255221103a689583311f95036e05683d5021e0f6401781d11dba3f3c2bc8cf31f6901ee087816b00f600bc08c857901b603a47b18f7d065e3dca06dc03f2cbe036a03dc16b01de03ac0c0807a82d708bc1054167878a003c82f413d8846101c220843f037e57aa032c147033500862cf802100c902f605e8388826b14fc1a68528822727ac5d040ab97aa2fac2158be081170ac4789406b80d601fe6928011024901ae035807f02be04f4120406b82be01ac09e8a9300b101fe1ba806b81e2057c087813d215601fc0a4820080b308843104031818e58d2016c03102be022c01680ab00b201ac05080eb021e03bc76a86071da5022e02c810f0026192c0d283c10c86191422b406b872604d43a7402d821e00c40af831f030e01ac00580e70116057c0168ee480d702ac087803102be044c179839300d6107c2128167079e56b449c953317e1059e179813597e2086411f4113822601ae1d38013026a01ac32580490a4104d61ea831f021e5b92089c10f0062131c0af80130962107c2128113026a0f3cad68a70826b000c0c3831f021e09b409a808b05221eb43f094f7255a15a479f413587c20ebc18f810f084a13b41478725026a141c208833906f504d61bc864d3046112a089c511084902f600789be81570164009805b02260104087862d0c560c1c189970480b752cc09a4059821e00c41ea83cf2b5a2212018c0130c96349402c815f00624e3c54982bc80b300c49c78149098e057c044802d00b2125c15e831306ba0af411989671fe6133cb4683f11fad00c6009864b00620524263872d282e049405589c08063057c00980bf0c96049401883670c9604940e3853506262a4c97080bd0b76016a084c04129a619246eb8ba081f718b4262862a81c3110c0e240c38776055203ec8911be9010e31d807c808301045cd80430186) (q (ReplayFast.packedGroup 6 0x384061815507f22e9c1d784991759006e32480410e4a028c031954912a225540f294530fa621743ea880106d204245d0804b06fe31c400d85f12c4a177c06385930061012e08984b8808b090c126938d000d00f6005803d00820c04acf80fe807b567c087801f18aa049432181d1015a02a200bc585121e242c06a806880170114568801f0016056c556400b8096005cacf8ad52a062b1c346801f00160114568844f007a14344eb834703e9012e02580410746007c0258041008a2b44005834b0182567c689404b8c560104005804515a2113c18e9548808b016c022801f00262b5408782270c7a0c4c009917d28021112022c05b0c5500be0b09382802f005c003800b018a00bc03b8ad111b223742f9803d089e007c18e810130de049c0a58143286e15c42d98045105d00c6094874c805f005c003802f006206640038017005e002c146833d06a60d7c206804b00160a342f980c506de2c8455e8af50e2e1a340ac805502e6083c02e87c70f8603b41f7812d0ca60b44576830905dd017619195dd15da0a4c184820c80ab056434687a70f421e9407687c3082604b419195dd0ca62bb4149830905d9012e24e800a8063002c05f803106a61274005828d063e043c014800b089e182c5908abd03062bd2018c0bf012e002c146810f04ca090c9c687a70eb604145908b1f157a18f41a8864b231d00be00b810f06c2099412198c505e6567c157800b000e0a349c680290f461e8443587c3005e113c067810b0c162c7c5768abd1632196c033867d06662bd2017c10f06c20994121800700164e343d3875b051a0c840ec80c501ea025c7004017800e1cb400985470492576ca0b84c709da005c2cd8b23163a2c5caa6871d0be6138c57c401780262afc2378abb157255342f983491565001e00380172a9a021a00bc031000e005c258980d1676004c5ec871715b6130c0418bd30c8a01ca00bc0070062004c5ec8529002e03e42638bcf089a417c02483a70205005e018800700262f645e8801716762b6c04a8bd700862f4a00bc03117a2001c0098bd90e2e14a40ee8adb2f562f5a003c02f002e00bc018804b000e2f62025c02f00ca02aa017c10f006200bc5ea80870096017405583570e3a2b8c31a959f09862d0c25d80851779012e0188bd50a4600bc0258ae3061202ac0f182031779012e0188bd5010e0d4c087826504a63514c62838b071a2d0c5f681bb0dea172419b85e526de0c62018c72506f201b405d8031051e187c2d6801301ca023c09a95b90f9e215c02581c3152a01ec34686b90c12197c21d404b80620de403680bb0c3e004c04798570b5900c6036830103ca1a643e887d510d61d6c40080310096004c02a8543168a2d1c1c08b3f098e03e459e844d02550156025801300da603432584c700d602742908be4809700c403683010d321f443b180bb01562d0c14c804b0faa20043e8805500c202ec29184b1028a5dd4052956e80c302f403680bb015625f44c087b3060207941b488b50876219437786570b6a04a43c0969f0929015603680bb0156148c1bc886b0f660c041868bbd01ee567c32d82fb00c601845f689ad08ee18f4164404b869a02f2018c03100da02ec18086990faa1dc406580310136017403680bb015615944be852306021a643ea88010eb60794392837900aa012c0ab8bdb0ace06ac25084330132375a04dc06d30ae02aa018c06d06021a643ea87710026026c259898513122fbc0648be91c362f7422680308137004c036834b06021a643ea88010eb607942b280b30a7e26345f280f917be113463884331bae4f84b1a80998132026c09940b3b0ae01b63928379016601b455784bd0016188457280bb19ee2b8c3e7801310ae2b9c31e84cd15c2386c28282d515b902ae05d8bea80970de430f8523005e11345ed804b0155032e2188be6817b567c02ec05d17d902ce1bc84bd00161d843e7885701762b8c0098ae7069a02ec571801315ce2b941bc809501662b8205dc00700b902961d78dd717b502460359252810f01ec04380a480bb024402e40a5817a00bc57380a515ca2b8c1c98309017502f600980a515c502ee6228ad6810f01ec04380a501762fbc5f6802f29662d1c1c9830917825f740b140bb814a01ec0178013021e2fac1578361177a567c13282951686090cbb083452b9232aa052c065000e0172043c0870d56029400b80bb1a89029603d8087049e029430240bb805e0c244d7408586120212052c07b0e2e060a043c07b0e2e021c25981e32966060c5a240878e2e01ec01794b307260c246228541166e078c0c1407b979601ec0488bc9010e2ce4a598bcb00f602445e4808716722b645e6980d012a12c42638bc700862f12043cad900f62f340438bc330ae2f2a043cbcb00f602445e48bcd0e3a00bc56c8393061218f425d8bb680f72f2c2d38013179201940438bc280bb005c5f74007805e001c25e82af1249001e03d80a500ba07ac05d871f00ca25ac4b78adb098a5b4c41987632b3e2cec0ed814f025e190c10e84fd0a3e16d440780070fc6217a05dc72300f62f5c57280a5005e0abc5df83252d8d01ee03d959f168a2114572407bab3e017403d84c5060e1b92052c44f00b90246032805d002e2f64043c4bf0181019600b806515ce017400b8065089e07ac01784c52da620cc04383090ba6) (ReplayFast.packedGroup 6 0x1061368620807f0004882403d84da037201cc001215500d60008fbc806700047d8403180023f2a017c001213d00ae00090a6804f0004865401f8002424200cc0011f69005600090a88027000484d401180023b62007c001215d00260008ec6800b086400340039f82000600580010006090400680052ff2002415a8466801300248ec82bb23a10016000800304820034017810f001e001412d97f9001a002400080130022022c04040138012485415891e880230034009802b011200442be90bd0f0a214400a82b1228634b43078048802b00ac2be90bd0f0a2144006800923a244fc0a38d2d0a8a0122002c089001a005415897f900023454004801100263c4c8f48f892f5200143c340158b0e000410440058ea61d248e88f89028e039c00240138012456c158916a8023002442d400f8002000c120800d2ff2009c004900280070024001800f00220034056893a8023002419d81df031a0052007c10f0022004c035818d001e00c400f80188063000464e839a803f043c0088013031a0d7401590bd0f0e1f8442f8013031a0044004801f12e90066bfc80090761003e009801100d606342f28001001e580c1cd400f821e0044009818d06ba5fe40008d15217a1e1c3a9801902d2003a00cc009084d004e00880090026000c06b4013815a116a008c003021e0e9c0068011031a004c00c801f8c1e003a00cc0090565004e004880c80230034001810f1ff241f430790628007000c087858b0025000e001810f00220064035818d1a4a0de42d880090002345400f882507c61e142e287ab04da0a4430483a901ce0b0a008c003000216c448c823d003234941c2803f00ea1664087801106a6099c05c83f70339006600180d10031000e00185b1021e00c40c68015078d00c6001810f002700cc009803080670ad412c403180124042009c0090c12074a001c0010b62000c00983e6803f002453f4013803e349400f803f000216c411e8031021e099c13b82790ab6146406f801303f500c6087801f00b20e9c0148607001d008608780a8803f16c410980f08033043c0104003806201ac0019393000200cc412878510a21e1c3f08577021e064412d801f2d32006476d822d1a59007e00f8fea806301ac00085b1047a043c0a480210c9653b4365856d07920fcc098402180120082017c0092ff2038a013c2b1033500660008eec802b0024160808c8013002c00a8009001a0004120823d1232566400c80311b7a034a00cc199002a0024006800104822464018823c802b002c004800d00021afa004c00b002a002400c810f004e02b40008a4b06ee586a013c019002a034c0888709004d00260058019021e0054004802f000208f40568053006a137a004c7a905b60aa4acb80fd0222597c004856a806b0c242a5402f82221c2413540198032005405a4019802a049400c819a802b06040a08003aff200547f58035001600bc087835d0786000c1f88fd2806b043c1ae97f9005e3fac01a83cf0006144c307925c80630e141c3835302ed00be0008ee2802b12140cd4001800234940184001806200bc000801502be26c401c856108f6105415a900d08e2402201cc00111fa00be29280392b3200ba01cc001003200bc02f80f7015a00d606b892b0c12043cbfc904c8063043c000826a805f149400ac00108121582000c015031a005466c8001002a017c01782cd01ee59e4118810f04ce0eac21081251ae2175c1af810d0caa0c32017c0392cbd008629a860906c50056000810f001a5b7c087800d009d00060af8001006e0634b3c82148003057c0878001002a04fc056892b2ff20082000c0152ff2000200ac5252ff200bc00a810f00de008200ac05f01ee121400a86272812043c826802f0c12412a017c52512550086825801f8c124132000c05f095a000200dc07109ae044405740198576096200bc0130c29002e00c83990062002c00d8021003e1314017800700ee005a017c02f0016006401080312a06155c59440318032008400d8b31005e00f4005801f06be130c31d8031171e192c1a380910a4100c600f9503098617842868031175a010c1018ba713ea2e12018c0bf00d60592017c03d00422cd41cc8018804300f429c401b80b6006600d803d08fa002c020801f0032615c2c240198016010400f83070042006200dc00b0082007c1838019003600860878511017e00d4212401b803e002c02086130faa20043e8886b051e006401e801b166a18ec2618465055a2cbc59380f92ece282c596401b803e002c0209857003e002c02086130faa20041478019007a171c26184c701f20c445d28a0b2ecd0066010803d0016006c00c8bb300822cc4a6387d50ee20d3c4e180c9175a00bc0928056805f1f349b587d10f6612e4022892105261914162401980820c0402081e52b7e1f5441b802f003211f2010c01b008200f414784d101f6190408b401b821e010401e801b00ee0a3c26880fb044e0c4c1d2970507fa00342768152803700f400d887b063e006c020803d089e0d3423e401b808200f4005801b0042113cad7847c80430c7400d80bf05a6271425c803d1766010400581e528a61f543e587d10ec6043c01880d9083e008403c8f0901421d3a018c3e907f22eb434584f509b206b40a6401b8082002c0f294530fa220640ba803d044e0c74aa489690036))) (q (ReplayFast.packedGroup 4 0x15240158013002a0c7c2968bf1080a2122003c00900020034035800680130064000800300120224022862b008208e4002819a80130064001851d137e03bc311819a800700040378002800f00ac0178481001d000e0038251000e07e4001400780060004056800d000e4e3c26f803d079e125c004830900a5002602e805a800f000c000800d06c200f41e7800b061208cc2dd802d0032002401c825b000e17dc02484c880070004037800304a2000c008810f0002003405f85e5032a0c3411985bb0302015c02a804300f90046092800380020c4c119800d021e006401a8031002200cc00180ef12d900f600080ad0043003402c400180020e640928020807301741848361051a00b611681a280534dbc1fb803d00990006000802d0096043c0148047007100b600082f3005a0016113800517e100fe31684c30c5500b611d800a80030004087803e8003004c189830d00320494acf80bf021e00a4325802d0332049403596790bca580cc06802b00024c9c028402d80720b2c0ae858d001e08f40af802b0ce61e7c423878b042e5e5c1e68fec8013013c07780eb0011001e016800680030004a01405d84da01da02dc27b000d016600080b680af09b416f40558656001a027c0012da9012e1368334809315cc00340458002027a021c463000d) (q (ReplayFast.packedGroup 3 0xc21b8000800b001403f8000800b000c4a1810f020e183c4df40018002000c00283d302fe001c2c38009006e089c2dc823517e2029c09080172b3e010c0798028801300040038587000600140bf8023044e08d43118bf1089e005c4244007800600140bf8001000e00dc11385bb046a2fc400480b1003600ea004c00100060034087841f04ce175c0494007800a00041ed8020800b00141288008800b001c001800f0096002c0028238801f00242f2807500060004006810f01ee009c08d857b10be1f7c428800f0b7216ec00e819304b64cec00f86470db1003e0038003007e0092003c0010006001c04485872726) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38902 : (runProg 6 (evenMask 217) (s38902,get4 s38902 0) p38902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h42 h56 h76 h82 h86 h88 h90 h100 h102 h104 h106 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R Z7096 u10 10),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4678,Z7630,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1906 102),Z5683,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2855 u120 120),Z6555,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z211 1),Z3879,(R Z7172 u10 10),(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),(R Z4847 u124 124),Z7766,(R Z1177 u88 88)⟩,⟨(R u42 Z2150 42),Z6019,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3095,Z6655,Z3095,Z3095⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4114 u76 76) u124 124),(R Z7288 u82 82),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1406 26),(R Z5008 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u42 Z2367 42),(R Z6150 u10 10),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3254 127),(R Z6794 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z696 u10 10),Z4355,(R Z7513 u88 88),(R Z696 u10 10)⟩,⟨Z1630,(R Z5236 u20 20),Z1630,Z1630⟩,⟨(R u49 Z2550 49),Z6334,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R Z6954 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7113 u10 10),(R u65 Z31 65)⟩,⟨Z952,(R Z4732 u124 124),Z7662,Z952⟩,⟨(R (R u102 Z1974 102) u104 104),Z5749,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2940 113),Z6582,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3966 u124 124),(R (R Z7206 u82 82) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1277,Z4894,(R Z7822 u104 104),Z1277⟩,⟨Z2223,Z6050,Z2223,Z2223⟩,⟨(R u127 Z3163 127),Z6683,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4158,Z7348,(R (R Z506 u76 76) u90 90)⟩,⟨Z1469,(R Z5053 u76 76),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6178 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),Z6823,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z721,Z4448,(R Z7534 u88 88),Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5288 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3538,Z7000,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3769,(R Z7129 u10 10),(R Z87 u82 82)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4756,Z7691,(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2025 u104 104),Z5859,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2980 26),(R Z6604 u104 104),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z300,Z4020,(R (R Z7231 u82 82) u104 104),Z300⟩,⟨(R u26 Z1306 26),(R Z4920 u76 76),Z7848,(R u26 Z1306 26)⟩,⟨(R u42 Z2255 42),Z6084,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3208,Z6711,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z556 79),(R Z4209 u20 20),(R Z7416 u104 104),(R u79 Z556 79)⟩,⟨Z1503,Z5097,Z1503,Z1503⟩,⟨(R Z2502 u104 104),(R Z6211 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3328,(R Z6868 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z745 79),Z4498,(R Z7558 u88 88),(R u79 Z745 79)⟩,⟨(R u100 Z1799 100),Z5442,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2706 49),Z6414,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R (R (R Z7046 u10 10) u82 82) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z146,Z3831,(R (R Z7154 u10 10) u104 104),Z146⟩,⟨(R u86 Z1122 86),(R Z4783 u20 20),(R Z7741 u104 104),(R u86 Z1122 86)⟩,⟨Z2122,Z5982,Z2122,Z2122⟩,⟨(R u63 Z3036 63),(R Z6632 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z356,(R Z4062 u76 76),(R Z7256 u82 82),Z356⟩,⟨Z1375,(R Z4961 u76 76),Z1375,Z1375⟩,⟨Z2339,(R (R Z6116 u10 10) u88 88),Z2339,Z2339⟩,⟨Z3229,(R Z6736 u10 10),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z645 79),(R Z4250 u20 20),(R Z7496 u88 88),(R u79 Z645 79)⟩,⟨(R u86 Z1541 86),(R Z5170 u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2533 113),Z6246,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3433,(R Z6900 u10 10),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z762 15),(R Z4547 u124 124),Z7586,(R u15 Z762 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5495,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6494,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3639,(R (R Z7075 u10 10) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7101 u10 10),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4690,(R Z7636 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1956 102),(R Z5707 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2872 56),Z6562,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R Z7183 u82 82),(R u65 Z226 65)⟩,⟨Z1190,Z4854,(R Z7781 u104 104),Z1190⟩,⟨(R u42 (R Z2162 u10 10) 42),Z6027,(R u42 (R Z2162 u10 10) 42),(R u42 (R Z2162 u10 10) 42)⟩,⟨(R u63 Z3125 63),Z6663,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,(R Z4120 u76 76),(R Z7292 u82 82),Z406⟩,⟨Z1425,(R Z5031 u76 76),Z1425,Z1425⟩,⟨Z2378,(R Z6155 u10 10),Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R Z6801 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,(R Z4363 u124 124),(R Z7518 u88 88),Z704⟩,⟨Z1651,(R Z5247 u20 20),Z1651,Z1651⟩,⟨(R u113 Z2570 113),(R Z6350 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,Z6961,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R Z7117 u10 10),(R u1 Z36 1)⟩,⟨Z965,(R Z4738 u76 76),(R Z7669 u104 104),Z965⟩,⟨Z1978,(R Z5826 u124 124),Z1978,Z1978⟩,⟨(R u113 Z2952 113),Z6588,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z275,Z3980,(R (R Z7211 u82 82) u88 88),Z275⟩,⟨(R Z1285 u90 90),Z4900,(R Z7828 u104 104),(R Z1285 u90 90)⟩,⟨Z2237,Z6063,Z2237,Z2237⟩,⟨Z3175,Z6688,Z3175,Z3175⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4170,Z7359,(R (R Z510 u90 90) u106 106)⟩,⟨Z1478,(R Z5061 u20 20),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z6827,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4462 u124 124),(R Z7541 u88 88),(R u15 Z727 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5301 u20 20) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z6383 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,(R Z7021 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z7133 u10 10),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),Z4763,(R Z7714 u104 104),(R Z1046 u22 22)⟩,⟨(R u56 Z2038 56),(R Z5871 u124 124),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6614,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4032,(R Z7235 u82 82),(R u15 Z320 15)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R (R Z4926 u20 20) u76 76),(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6091,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3215,Z6718,Z3215,Z3215⟩⟩,⟨⟨(R Z586 u10 10),(R Z4222 u20 20),Z7439,(R Z586 u10 10)⟩,⟨Z1510,Z5122,Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R Z6216 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,Z6877,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),Z4510,(R Z7564 u88 88),(R u79 Z749 79)⟩,⟨(R u100 Z1846 100),Z5450,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2727 113),Z6430,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,(R (R Z7050 u10 10) u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3859,(R Z7158 u10 10),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4807,(R Z7749 u104 104),(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2131 u106 106),Z5999,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6638 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z366,(R Z4074 u76 76),(R (R Z7273 u82 82) u104 104),Z366⟩,⟨Z1388,(R Z4979 u76 76),Z1388,Z1388⟩,⟨Z2345,(R Z6126 u10 10),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R Z6743 u10 10),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4322,(R Z7501 u88 88),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5188 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R (R Z6910 u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z766 15),Z4626,Z7595,(R u15 Z766 15)⟩,⟨Z1871,(R Z5501 u124 124),Z1871,Z1871⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6516,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3645,(R (R Z7084 u10 10) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7105 u10 10),(R u65 Z23 65)⟩,⟨Z936,(R Z4704 u124 124),Z7647,Z936⟩,⟨(R u102 Z1960 102),(R Z5730 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u56 Z2878 56),Z6567,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u65 Z238 65),Z3895,(R Z7190 u82 82),(R u65 Z238 65)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4877,(R Z7797 u104 104),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2198,(R Z6032 u10 10),Z2198,Z2198⟩,⟨(R u63 Z3137 63),Z6671,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4124 u20 20),(R (R Z7313 u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5042 u76 76),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u102 Z2389 102),(R Z6162 u10 10),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3263 127),Z6806,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z711,Z4368,(R (R Z7524 u88 88) u104 104),Z711⟩,⟨(R Z1656 u88 88),(R (R Z5256 u20 20) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2593 u82 82),(R Z6363 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3505,Z6970,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R (R Z7121 u10 10) u104 104),(R u1 Z42 1)⟩,⟨Z1004,(R Z4745 u76 76),Z7676,Z1004⟩,⟨Z1990,Z5831,Z1990,Z1990⟩,⟨(R u113 Z2958 113),Z6595,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3992,(R Z7215 u82 82),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1290 26),(R Z4908 u76 76),(R Z7832 u104 104),(R u26 Z1290 26)⟩,⟨Z2242,Z6072,Z2242,Z2242⟩,⟨Z3195,Z6696,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z517 15),(R Z4182 u124 124),(R Z7398 u88 88),(R u15 Z517 15)⟩,⟨Z1491,(R Z5069 u20 20),Z1491,Z1491⟩,⟨Z2475,(R Z6196 u82 82),Z2475,Z2475⟩,⟨Z3317,(R Z6841 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z733 15),Z4470,(R (R Z7547 u88 88) u104 104),(R u15 Z733 15)⟩,⟨Z1782,(R (R Z5308 u20 20) u124 124),Z1782,Z1782⟩,⟨Z2647,(R Z6391 u88 88),Z2647,Z2647⟩,⟨Z3564,(R (R Z7037 u10 10) u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R Z7139 u10 10),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),(R Z4769 u20 20),Z7724,(R u86 Z1053 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5956,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6619,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4044 u124 124),(R (R Z7241 u82 82) u104 104),(R u79 Z335 79)⟩,⟨Z1361,(R (R Z4933 u20 20) u76 76),Z1361,Z1361⟩,⟨Z2304,Z6100,Z2304,Z2304⟩,⟨Z3221,Z6726,Z3221,Z3221⟩⟩,⟨⟨Z590,(R Z4237 u20 20),(R Z7469 u104 104),Z590⟩,⟨(R u26 Z1519 26),Z5137,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2525 113),(R Z6222 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R (R Z6887 u10 10) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),Z4530,Z7568,(R u79 Z753 79)⟩,⟨(R u100 Z1853 100),Z5458,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2738 113),Z6446,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,(R Z7057 u10 10),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3864,(R Z7163 u10 10),(R u100 Z177 100)⟩,⟨Z1153,Z4826,(R Z7753 u104 104),Z1153⟩,⟨(R u42 Z2137 42),Z6007,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3079,(R Z6643 u104 104),Z3079,Z3079⟩⟩,⟨⟨Z373,(R Z4090 u76 76),(R (R Z7277 u82 82) u104 104),Z373⟩,⟨Z1393,(R Z4990 u76 76),Z1393,Z1393⟩,⟨Z2351,(R Z6135 u10 10),Z2351,Z2351⟩,⟨(R u63 Z3242 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4328,(R (R Z7505 u88 88) u104 104),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5210 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6292,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z6916 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z787 79),Z4634,(R Z7612 u104 104),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),(R Z5606 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6538,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3661,(R (R (R Z7088 u10 10) u88 88) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7109 u10 10),(R u65 Z27 65)⟩,⟨Z948,(R Z4716 u124 124),(R Z7653 u104 104),Z948⟩,⟨(R u102 Z1970 102),(R Z5741 u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2912,(R Z6575 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z249,Z3950,(R (R Z7202 u82 82) u88 88),Z249⟩,⟨(R u26 Z1242 26),Z4882,Z7807,(R u26 Z1242 26)⟩,⟨Z2211,Z6040,Z2211,Z2211⟩,⟨(R u127 Z3152 127),Z6676,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4142,Z7321,(R u65 Z449 65)⟩,⟨Z1464,(R Z5047 u76 76),Z1464,Z1464⟩,⟨Z2401,(R Z6168 u10 10),Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z6817,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z717,Z4428,(R Z7528 u88 88),Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5263 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6370 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,Z6981,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7125 u10 10),(R u65 Z65 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4750 u76 76),Z7684,(R (R Z1017 u82 82) u88 88)⟩,⟨Z2016,Z5853,Z2016,Z2016⟩,⟨(R u42 Z2971 42),Z6599,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4004,(R Z7222 u82 82),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1297 26),(R Z4915 u76 76),Z7842,(R u26 Z1297 26)⟩,⟨Z2248,Z6079,Z2248,Z2248⟩,⟨Z3199,Z6702,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),(R Z4194 u20 20),(R Z7406 u88 88),(R u15 Z531 15)⟩,⟨Z1497,Z5090,Z1497,Z1497⟩,⟨Z2479,(R (R Z6206 u82 82) u104 104),Z2479,Z2479⟩,⟨Z3324,Z6847,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),Z4490,(R (R Z7551 u88 88) u104 104),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),Z5432,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2683 100),(R Z6399 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3574,(R (R Z7041 u10 10) u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R Z7146 u10 10),(R u65 Z129 65)⟩,⟨Z1075,(R Z4776 u20 20),(R Z7734 u104 104),Z1075⟩,⟨Z2099,(R Z5963 u82 82),Z2099,Z2099⟩,⟨(R u63 Z3024 63),Z6627,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4053 u20 20) u76 76),(R Z7251 u82 82),(R u79 Z344 79)⟩,⟨Z1366,(R Z4954 u76 76),Z1366,Z1366⟩,⟨Z2319,(R Z6106 u10 10),Z2319,Z2319⟩,⟨Z3225,(R (R Z6731 u10 10) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4245 u20 20) u124 124),(R Z7490 u88 88),(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),Z5147,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2529 113),(R Z6230 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z6895 u10 10),Z3395,Z3395⟩⟩,⟨⟨Z758,Z4538,Z7578,Z758⟩,⟨(R u100 Z1860 100),Z5463,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2750,Z6454,Z2750,Z2750⟩,⟨Z3620,(R Z7063 u10 10),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3874,(R Z7168 u10 10),(R Z188 u76 76)⟩,⟨Z1168,(R Z4836 u124 124),Z7759,Z1168⟩,⟨(R u42 Z2142 42),Z6012,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3091,(R Z6650 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z380,(R Z4102 u76 76),(R Z7283 u82 82),Z380⟩,⟨(R u26 Z1398 26),(R Z5001 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2358,(R (R Z6143 u10 10) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z692 u10 10),Z4350,(R Z7509 u88 88),(R Z692 u10 10)⟩,⟨Z1606,(R Z5217 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6310,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R Z6948 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z794 79),Z4646,(R Z7616 u104 104),(R u79 Z794 79)⟩,⟨(R u102 Z1899 102),(R Z5652 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),(R Z6544 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,(R (R Z7092 u10 10) u88 88),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R Z7097 u10 10),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4680,Z7631,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,Z5686,Z1917,Z1917⟩,⟨(R u56 Z2860 56),Z6556,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R (R Z7174 u82 82) u88 88),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),Z4848,Z7767,(R Z1179 u88 88)⟩,⟨(R u42 Z2153 42),Z6023,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3096,Z6656,Z3096,Z3096⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4115 u76 76) u124 124),(R Z7289 u82 82),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1407 26),(R (R Z5010 u76 76) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2372 u38 38),(R Z6151 u10 10),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3255 127),(R Z6795 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z697 u10 10),Z4356,(R Z7514 u88 88),(R Z697 u10 10)⟩,⟨Z1631,(R Z5241 u20 20),Z1631,Z1631⟩,⟨(R u49 Z2551 49),Z6336,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R Z6955 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7114 u10 10),(R u65 Z32 65)⟩,⟨Z953,(R Z4733 u76 76),Z7666,Z953⟩,⟨(R u102 Z1975 102),(R Z5752 u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2943 113),Z6583,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3974 u76 76),(R (R Z7207 u82 82) u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1280,(R Z4896 u124 124),(R Z7824 u104 104),Z1280⟩,⟨Z2224,Z6052,Z2224,Z2224⟩,⟨(R u127 Z3164 127),Z6684,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4160,Z7352,(R (R Z507 u76 76) u106 106)⟩,⟨Z1470,(R (R Z5056 u76 76) u124 124),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6179 u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u56 Z3272 56) 63),Z6824,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z722,Z4452,(R Z7537 u88 88),Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5290 u20 20) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3539,(R Z7017 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R (R Z7130 u10 10) u104 104),Z88⟩,⟨Z1023,Z4757,Z7692,Z1023⟩,⟨(R Z2027 u104 104),(R Z5862 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z6608,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R u15 Z302 15),Z4026,(R Z7232 u82 82),(R u15 Z302 15)⟩,⟨(R u26 (R Z1309 u10 10) 26),(R (R Z4922 u20 20) u76 76),Z7852,(R u26 (R Z1309 u10 10) 26)⟩,⟨(R u42 Z2258 42),Z6087,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3210,Z6712,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),(R Z4210 u20 20),Z7424,(R u79 Z557 79)⟩,⟨Z1504,Z5098,Z1504,Z1504⟩,⟨Z2503,(R Z6212 u82 82),Z2503,Z2503⟩,⟨Z3351,Z6869,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),Z4500,(R Z7559 u88 88),(R u79 Z746 79)⟩,⟨(R u100 Z1800 100),Z5443,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2707 49),(R Z6422 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R (R Z7047 u10 10) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z152,Z3832,(R (R Z7155 u10 10) u104 104),Z152⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4800,Z7743,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2125,Z5990,Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R Z6634 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z357,(R Z4069 u76 76),(R Z7260 u82 82),Z357⟩,⟨Z1376,(R Z4962 u76 76),Z1376,Z1376⟩,⟨Z2342,(R Z6118 u10 10),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R Z6738 u10 10),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4252 u20 20),(R Z7498 u88 88),(R u79 Z646 79)⟩,⟨Z1542,Z5178,Z1542,Z1542⟩,⟨(R u113 Z2534 113),Z6256,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R (R Z6903 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z763 15),(R Z4548 u124 124),Z7587,(R u15 Z763 15)⟩,⟨(R u100 Z1868 100),(R Z5497 u124 124),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u86 Z2788 86),(R Z6506 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3641,(R Z7079 u10 10),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R Z7102 u10 10),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4692,Z7638,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1957 102),Z5726,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2873 56),Z6563,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R Z7185 u82 82),(R u65 Z227 65)⟩,⟨(R u56 Z1191 56),Z4855,Z7786,(R u56 Z1191 56)⟩,⟨Z2189,Z6028,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6664,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4121 u20 20),(R Z7307 u88 88),(R u1 Z426 1)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5032 u76 76),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u102 Z2382 102),(R Z6156 u10 10),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3259 127),(R Z6802 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,(R Z4364 u124 124),(R Z7519 u88 88),Z708⟩,⟨(R Z1653 u88 88),(R Z5250 u20 20),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2572 113),(R Z6354 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,(R Z6964 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3749,(R Z7118 u10 10),(R u1 Z38 1)⟩,⟨Z966,(R Z4739 u76 76),(R Z7670 u104 104),Z966⟩,⟨Z1980,Z5827,Z1980,Z1980⟩,⟨(R u113 Z2953 113),Z6590,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3982 u20 20),(R (R Z7212 u82 82) u88 88),(R u86 Z276 86)⟩,⟨(R Z1286 u90 90),(R Z4903 u124 124),(R Z7829 u104 104),(R Z1286 u90 90)⟩,⟨Z2238,Z6064,Z2238,Z2238⟩,⟨Z3177,Z6691,Z3177,Z3177⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4172,Z7368,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1479,(R Z5062 u20 20),Z1479,Z1479⟩,⟨Z2454,(R Z6186 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3294 127),Z6828,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4464 u124 124),(R Z7544 u88 88),(R u15 Z730 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5302 u20 20),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2635 113),(R Z6386 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3547,Z7028,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R Z7134 u10 10),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),Z4764,(R Z7715 u104 104),(R Z1048 u22 22)⟩,⟨Z2039,Z5943,Z2039,Z2039⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6615,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R Z7236 u82 82),(R u79 Z328 79)⟩,⟨Z1341,(R (R Z4929 u20 20) u76 76),Z1341,Z1341⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨Z3216,Z6719,Z3216,Z3216⟩⟩,⟨⟨(R Z587 u10 10),(R Z4224 u20 20),Z7443,(R Z587 u10 10)⟩,⟨(R u26 Z1512 26),(R Z5125 u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2510 49),(R Z6218 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,Z6881,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),Z4512,(R Z7565 u88 88),(R u79 Z750 79)⟩,⟨(R u100 Z1847 100),(R Z5452 u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2731 113),Z6432,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R (R Z7051 u10 10) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3860,(R Z7159 u10 10),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4809,(R Z7750 u104 104),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R Z2133 u106 106),Z6000,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6639 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z369,(R Z4076 u76 76),(R (R Z7274 u82 82) u104 104),Z369⟩,⟨Z1389,(R Z4980 u76 76),Z1389,Z1389⟩,⟨Z2347,(R Z6130 u10 10),Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z6744 u10 10),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4325,(R Z7502 u88 88),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5189,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6276,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z6912 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),Z4628,Z7596,(R u15 Z767 15)⟩,⟨Z1885,(R Z5504 u124 124),Z1885,Z1885⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6534,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3647,(R (R Z7085 u10 10) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R Z7106 u10 10),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z4706,Z7649,(R Z938 u20 20)⟩,⟨(R u102 Z1967 102),Z5731,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u56 Z2880 56),Z6568,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3907 u20 20),(R Z7191 u82 82),(R u65 Z239 65)⟩,⟨Z1235,Z4878,(R Z7798 u104 104),Z1235⟩,⟨Z2203,(R Z6034 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3139 63),Z6672,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R Z7315 u88 88),(R u65 Z441 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5043 u76 76),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2390,(R Z6163 u10 10),Z2390,Z2390⟩,⟨Z3264,Z6808,Z3264,Z3264⟩⟩,⟨⟨Z714,Z4422,(R Z7525 u88 88),Z714⟩,⟨(R Z1657 u88 88),(R Z5257 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),(R Z6364 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,Z6972,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R Z7122 u10 10),(R u1 Z45 1)⟩,⟨Z1005,(R Z4746 u76 76),Z7679,Z1005⟩,⟨Z2001,(R Z5833 u124 124),Z2001,Z2001⟩,⟨Z2961,Z6596,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z286 102),Z3998,(R Z7216 u82 82),(R u102 Z286 102)⟩,⟨(R u26 Z1292 26),(R Z4909 u76 76),Z7833,(R u26 Z1292 26)⟩,⟨(R u42 Z2243 42),(R Z6074 u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3196,Z6698,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),(R Z4184 u124 124),(R Z7399 u88 88),(R u15 Z518 15)⟩,⟨Z1494,(R (R Z5071 u20 20) u124 124),Z1494,Z1494⟩,⟨Z2476,(R Z6199 u82 82),Z2476,Z2476⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),Z4472,(R (R Z7548 u88 88) u104 104),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),(R Z5309 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2652 56),(R Z6394 u88 88),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3566,(R (R Z7038 u10 10) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R Z7140 u10 10),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),(R Z4771 u20 20),Z7726,(R u86 Z1057 86)⟩,⟨Z2083,(R Z5958 u10 10),Z2083,Z2083⟩,⟨Z3018,Z6623,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4046,(R Z7243 u82 82),(R u79 Z340 79)⟩,⟨Z1362,(R (R (R Z4935 u20 20) u76 76) u124 124),Z1362,Z1362⟩,⟨Z2312,(R (R Z6102 u10 10) u82 82),Z2312,Z2312⟩,⟨Z3222,Z6728,Z3222,Z3222⟩⟩,⟨⟨(R Z591 u10 10),(R Z4238 u20 20),Z7481,(R Z591 u10 10)⟩,⟨(R u86 Z1528 86),Z5140,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2526 113),(R Z6223 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z6889 u10 10),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z4532,(R Z7571 u104 104),(R u79 Z754 79)⟩,⟨(R u100 Z1854 100),Z5459,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2739 113),Z6448,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,(R Z7058 u10 10),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3866,(R Z7165 u10 10),(R u100 Z180 100)⟩,⟨Z1154,Z4827,Z7754,Z1154⟩,⟨(R u42 Z2138 42),Z6008,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3085,(R Z6646 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z374,(R Z4092 u76 76),(R Z7278 u82 82),Z374⟩,⟨Z1394,(R Z4991 u76 76),Z1394,Z1394⟩,⟨Z2352,(R Z6136 u10 10),Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z6751 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,Z4340,(R Z7506 u88 88),Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5211 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6294 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z6918 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z788 79),Z4636,(R Z7613 u104 104),(R u79 Z788 79)⟩,⟨(R Z1894 u38 38),Z5607,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6539,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3663,(R (R Z7089 u10 10) u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R Z7110 u10 10),(R u65 Z28 65)⟩,⟨Z949,Z4718,Z7655,Z949⟩,⟨(R (R u102 Z1971 102) u104 104),Z5743,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2926 49),(R Z6576 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z258,Z3951,(R (R Z7203 u82 82) u88 88),Z258⟩,⟨Z1254,Z4890,Z7809,Z1254⟩,⟨Z2212,Z6042,Z2212,Z2212⟩,⟨(R u127 Z3153 127),Z6679,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4144,Z7331,(R u65 Z450 65)⟩,⟨Z1465,(R (R Z5049 u76 76) u124 124),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z6818,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z718,Z4438,(R Z7529 u88 88),Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5264 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6371 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z6985 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R Z7126 u10 10),(R u65 Z66 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4751 u20 20),Z7685,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2019,(R Z5855 u124 124),Z2019,Z2019⟩,⟨(R u42 Z2977 42),Z6600,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u86 Z290 86),Z4006,(R Z7226 u82 82),(R u86 Z290 86)⟩,⟨(R u26 Z1299 26),(R Z4916 u76 76),Z7845,(R u26 Z1299 26)⟩,⟨Z2249,Z6080,Z2249,Z2249⟩,⟨Z3200,Z6703,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),(R Z4196 u20 20),(R Z7410 u88 88),(R u79 Z550 79)⟩,⟨Z1499,Z5091,Z1499,Z1499⟩,⟨Z2492,(R (R Z6207 u82 82) u104 104),Z2492,Z2492⟩,⟨Z3325,(R Z6864 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4492,(R Z7552 u88 88),(R u79 Z742 79)⟩,⟨(R u100 Z1796 100),Z5437,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2689 100),Z6404,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3575,(R (R Z7042 u10 10) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R Z7151 u10 10),(R u65 Z130 65)⟩,⟨(R u86 Z1110 86),(R Z4778 u20 20),Z7736,(R u86 Z1110 86)⟩,⟨Z2102,Z5970,Z2102,Z2102⟩,⟨(R u63 Z3025 63),Z6628,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4054 u20 20) u76 76),(R Z7252 u82 82),(R u79 Z346 79)⟩,⟨Z1369,(R Z4955 u76 76),Z1369,Z1369⟩,⟨Z2326,(R Z6110 u10 10),Z2326,Z2326⟩,⟨Z3226,(R Z6733 u10 10),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4246 u20 20) u124 124),(R Z7491 u88 88),(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),Z5166,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2530 113),(R Z6231 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R Z6896 u10 10),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z759 15),Z4540,(R Z7581 u104 104),(R u15 Z759 15)⟩,⟨(R u100 Z1864 100),Z5484,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2753,Z6470,Z2753,Z2753⟩,⟨Z3632,(R Z7067 u10 10),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3875,(R Z7169 u10 10),Z194⟩,⟨Z1171,Z4837,Z7761,Z1171⟩,⟨(R u42 Z2144 42),Z6015,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3092,(R Z6651 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z390,(R Z4104 u76 76),(R Z7284 u82 82),Z390⟩,⟨Z1400,(R Z5004 u76 76),Z1400,Z1400⟩,⟨(R u42 Z2360 42),(R (R Z6144 u10 10) u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3251 127),(R Z6762 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4352,(R Z7510 u88 88),(R Z693 u10 10)⟩,⟨Z1627,(R Z5218 u20 20),Z1627,Z1627⟩,⟨(R u49 Z2547 49),Z6314,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,(R Z6949 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z810 u76 76),Z4648,(R Z7617 u104 104),(R Z810 u76 76)⟩,⟨(R u102 Z1900 102),Z5655,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),Z6547,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R (R Z7093 u10 10) u88 88),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R Z7098 u10 10),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4686 u124 124),Z7632,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5693,Z1923,Z1923⟩,⟨(R u56 Z2866 56),Z6558,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R Z7177 u82 82),(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),Z4851,Z7768,(R Z1180 u88 88)⟩,⟨(R u42 (R Z2158 u10 10) 42),Z6024,(R u42 (R Z2158 u10 10) 42),(R u42 (R Z2158 u10 10) 42)⟩,⟨Z3097,Z6659,Z3097,Z3097⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4116 u76 76) u124 124),(R Z7290 u82 82),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1410 26),(R Z5011 u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2376 102),(R Z6152 u10 10),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3256 127),(R Z6796 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,(R Z4361 u124 124),(R (R Z7515 u88 88) u104 104),Z702⟩,⟨Z1644,(R Z5243 u20 20),Z1644,Z1644⟩,⟨(R u113 Z2568 113),Z6338,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3491,(R Z6957 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7115 u10 10),(R u65 Z34 65)⟩,⟨Z960,(R (R Z4734 u20 20) u76 76),(R Z7667 u104 104),Z960⟩,⟨(R (R u102 Z1976 102) u104 104),Z5823,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2946 113),Z6584,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3976 u76 76),(R (R (R Z7208 u82 82) u88 88) u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),Z4897,(R Z7825 u104 104),(R Z1282 u90 90)⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z6686,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4166,(R Z7355 u104 104),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1471,(R Z5058 u20 20),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6180 u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u56 Z3273 56) 63),Z6825,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z723,Z4454,(R Z7538 u88 88),Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5291 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6379 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,(R Z7019 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7131 u10 10),(R u1 Z91 1)⟩,⟨Z1038,Z4760,Z7696,Z1038⟩,⟨(R Z2028 u104 104),(R Z5864 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6611,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R u15 Z308 15),Z4028,(R Z7233 u82 82),(R u15 Z308 15)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R (R Z4924 u20 20) u76 76),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2261,Z6088,Z2261,Z2261⟩,⟨Z3212,(R Z6713 u10 10),Z3212,Z3212⟩⟩,⟨⟨Z583,(R Z4211 u20 20),Z7429,Z583⟩,⟨(R u26 Z1506 26),(R Z5100 u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2504 u104 104),(R Z6214 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3352,Z6873,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),(R Z4506 u124 124),(R Z7560 u88 88),(R u79 Z747 79)⟩,⟨Z1809,Z5448,Z1809,Z1809⟩,⟨(R u49 Z2718 49),(R Z6423 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3593,(R (R Z7048 u10 10) u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R (R Z7156 u10 10) u104 104),(R Z162 u20 20)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4801,Z7744,(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2128,Z5991,Z2128,Z2128⟩,⟨(R u127 Z3056 127),(R Z6635 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z359,(R Z4070 u76 76),(R Z7267 u82 82),Z359⟩,⟨Z1381,(R (R Z4964 u76 76) u124 124),Z1381,Z1381⟩,⟨Z2343,(R Z6120 u10 10),Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R (R Z6741 u10 10) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4318,(R Z7499 u88 88),(R u79 Z647 79)⟩,⟨(R u86 Z1546 86),Z5183,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2535 113),Z6260,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R Z6905 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z764 15),Z4550,(R Z7590 u104 104),(R u15 Z764 15)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5498,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6512,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3642,(R (R Z7082 u10 10) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z7103 u10 10),(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4694,Z7642,(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1958 102),Z5727,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u56 Z2874 56),Z6564,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7187 u82 82),(R u65 Z232 65)⟩,⟨(R u56 Z1192 56),(R Z4857 u124 124),Z7788,(R u56 Z1192 56)⟩,⟨Z2191,(R Z6030 u10 10),Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z6667,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4122 u20 20),(R Z7308 u88 88),(R u65 Z434 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5034 u76 76) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u102 Z2383 102),(R Z6159 u10 10),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3260 127),(R Z6804 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z709,Z4365,(R Z7520 u88 88),Z709⟩,⟨(R Z1654 u88 88),(R Z5252 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2573 113),(R Z6358 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3500,Z6967,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7119 u10 10),(R u1 Z39 1)⟩,⟨Z967,(R Z4740 u76 76),(R Z7671 u104 104),Z967⟩,⟨Z1983,Z5828,Z1983,Z1983⟩,⟨(R u113 Z2955 113),Z6591,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z277 102),(R Z3984 u20 20),(R (R Z7213 u82 82) u88 88),(R u102 Z277 102)⟩,⟨Z1287,(R (R Z4904 u20 20) u76 76),(R Z7830 u104 104),Z1287⟩,⟨Z2240,Z6067,Z2240,Z2240⟩,⟨Z3185,Z6694,Z3185,Z3185⟩⟩,⟨⟨Z512,Z4174,(R Z7378 u104 104),Z512⟩,⟨Z1480,(R Z5065 u20 20),Z1480,Z1480⟩,⟨Z2465,(R Z6190 u82 82),Z2465,Z2465⟩,⟨(R u127 Z3300 127),(R Z6832 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4466,(R Z7545 u88 88),(R u15 Z731 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5303 u20 20),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2636 113),(R Z6388 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3550,Z7033,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R Z7135 u10 10),(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),(R Z4766 u124 124),(R Z7716 u104 104),(R u86 Z1051 86)⟩,⟨(R u56 Z2040 56),Z5954,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6616,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4036,(R Z7237 u82 82),(R u79 Z331 79)⟩,⟨Z1355,(R (R Z4931 u20 20) u76 76),Z1355,Z1355⟩,⟨Z2300,Z6098,Z2300,Z2300⟩,⟨Z3218,Z6720,Z3218,Z3218⟩⟩,⟨⟨(R Z588 u10 10),(R Z4232 u20 20),(R Z7446 u104 104),(R Z588 u10 10)⟩,⟨(R u26 Z1513 26),Z5127,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2514 49),(R Z6219 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,Z6883,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4522,(R Z7566 u88 88),(R u79 Z751 79)⟩,⟨(R u100 Z1848 100),Z5453,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2732 113),Z6434,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,(R (R Z7052 u10 10) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3861,(R Z7160 u10 10),(R (R Z167 u20 20) u36 36)⟩,⟨Z1129,(R Z4811 u124 124),(R Z7751 u104 104),Z1129⟩,⟨(R Z2134 u106 106),(R Z6002 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6640 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z370,(R Z4078 u76 76),(R (R Z7275 u82 82) u104 104),Z370⟩,⟨Z1390,(R Z4987 u76 76),Z1390,Z1390⟩,⟨Z2348,(R Z6131 u10 10),Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z6746 u10 10),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4326,(R Z7503 u88 88),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5192 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,(R Z6913 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z768 15),Z4630,Z7604,(R u15 Z768 15)⟩,⟨Z1886,Z5505,Z1886,Z1886⟩,⟨Z2806,Z6535,Z2806,Z2806⟩,⟨Z3649,(R (R Z7086 u10 10) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7107 u10 10),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z4708,Z7650,(R Z940 u20 20)⟩,⟨(R u102 Z1968 102),Z5738,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 Z2883 56),Z6571,(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨Z244,Z3930,(R (R Z7195 u82 82) u104 104),Z244⟩,⟨(R u26 Z1236 26),Z4879,(R Z7802 u104 104),(R u26 Z1236 26)⟩,⟨Z2209,(R Z6035 u82 82),Z2209,Z2209⟩,⟨(R u63 Z3140 63),Z6674,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R Z7318 u88 88),(R u65 Z446 65)⟩,⟨Z1447,(R (R Z5045 u76 76) u124 124),Z1447,Z1447⟩,⟨(R u102 Z2394 102),(R Z6166 u10 10),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3265 63),(R Z6811 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,Z4424,(R Z7526 u88 88),Z715⟩,⟨Z1659,(R Z5260 u20 20),Z1659,Z1659⟩,⟨(R u49 Z2598 49),(R Z6366 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z6973,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7123 u10 10),(R u65 Z62 65)⟩,⟨Z1006,(R Z4747 u76 76),Z7680,Z1006⟩,⟨Z2002,Z5834,Z2002,Z2002⟩,⟨Z2965,Z6597,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z287 86),Z4000,(R Z7217 u82 82),(R u86 Z287 86)⟩,⟨(R u26 Z1293 26),(R Z4910 u76 76),Z7836,(R u26 Z1293 26)⟩,⟨(R u42 Z2245 42),(R Z6075 u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3197,Z6699,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z519 15),Z4186,(R Z7400 u88 88),(R u15 Z519 15)⟩,⟨Z1495,(R Z5072 u20 20),Z1495,Z1495⟩,⟨Z2477,(R Z6203 u82 82),Z2477,Z2477⟩,⟨Z3319,Z6843,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z735 15),Z4482,(R (R Z7549 u88 88) u104 104),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),(R (R Z5312 u20 20) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2658 56),(R Z6395 u88 88),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3570,(R (R (R Z7039 u10 10) u82 82) u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R Z7144 u10 10),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),(R Z4772 u20 20),Z7729,(R u86 Z1058 86)⟩,⟨(R u42 Z2084 42),(R Z5959 u10 10),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3019 63),Z6624,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4048,(R Z7247 u82 82),(R u79 Z341 79)⟩,⟨Z1363,(R (R Z4936 u20 20) u76 76),Z1363,Z1363⟩,⟨Z2316,(R (R Z6103 u10 10) u82 82),Z2316,Z2316⟩,⟨Z3223,Z6729,Z3223,Z3223⟩⟩,⟨⟨Z618,(R Z4239 u20 20),Z7485,Z618⟩,⟨Z1529,Z5144,Z1529,Z1529⟩,⟨(R u113 Z2527 113),(R Z6227 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z6891 u10 10),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),Z4534,Z7574,(R u79 Z755 79)⟩,⟨(R u100 Z1858 100),Z5460,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2743 113),Z6450,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R (R Z7061 u10 10) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3868,(R Z7166 u10 10),(R u100 Z183 100)⟩,⟨Z1155,Z4832,Z7755,Z1155⟩,⟨(R u42 Z2139 42),Z6010,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3086,(R Z6647 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z377,(R Z4098 u76 76),(R Z7279 u82 82),Z377⟩,⟨(R u26 Z1395 26),(R Z4998 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u42 Z2354 42),(R Z6140 u10 10),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3248 127),(R Z6752 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4346,(R Z7507 u88 88),Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5214 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6295 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R Z6946 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z792 79),(R Z4642 u124 124),(R Z7614 u104 104),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),Z5628,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6542 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R (R Z7090 u10 10) u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R (R Z7111 u10 10) u104 104),(R u65 Z29 65)⟩,⟨Z950,Z4720,Z7658,Z950⟩,⟨(R (R u102 Z1972 102) u104 104),Z5746,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2927 49),Z6579,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3954,(R (R Z7204 u82 82) u88 88),(R Z268 u22 22)⟩,⟨Z1273,(R Z4892 u124 124),Z7811,Z1273⟩,⟨Z2214,(R Z6046 u88 88),Z2214,Z2214⟩,⟨(R u127 Z3154 127),Z6680,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4146,Z7338,(R u65 Z452 65)⟩,⟨Z1467,(R Z5050 u76 76),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u56 Z3269 56) 63),Z6819,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z719,Z4440,(R Z7530 u88 88),Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5266 u20 20) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6372 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3525,Z6991,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R Z7127 u10 10),(R u65 Z68 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4753,Z7687,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2022,Z5856,Z2022,Z2022⟩,⟨(R u26 Z2978 26),(R Z6602 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4008,(R Z7227 u82 82),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1301 26),(R Z4917 u76 76),Z7846,(R u26 Z1301 26)⟩,⟨Z2252,Z6082,Z2252,Z2252⟩,⟨Z3201,Z6706,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),(R Z4206 u20 20),Z7412,(R u79 Z551 79)⟩,⟨Z1500,Z5094,Z1500,Z1500⟩,⟨Z2493,(R (R Z6208 u82 82) u104 104),Z2493,Z2493⟩,⟨Z3326,(R Z6866 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),Z4494,(R Z7555 u88 88),(R u79 Z743 79)⟩,⟨(R u100 Z1797 100),Z5439,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2695 u120 120) u124 124),Z6408,(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩,⟨Z3578,(R (R Z7043 u10 10) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3829,(R (R Z7152 u10 10) u104 104),Z139⟩,⟨(R u86 Z1111 86),(R Z4780 u20 20),Z7739,(R u86 Z1111 86)⟩,⟨Z2109,(R Z5974 u88 88),Z2109,Z2109⟩,⟨(R u63 Z3030 63),(R Z6630 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z349,(R (R Z4055 u20 20) u76 76),(R Z7253 u82 82),Z349⟩,⟨Z1370,(R Z4958 u76 76),Z1370,Z1370⟩,⟨Z2328,(R (R Z6114 u10 10) u88 88),Z2328,Z2328⟩,⟨Z3227,(R (R Z6734 u10 10) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4247 u20 20) u124 124),(R Z7492 u88 88),(R u15 Z630 15)⟩,⟨Z1536,Z5167,Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R Z6232 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R Z6897 u10 10),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),(R Z4545 u124 124),Z7583,(R u15 Z760 15)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5486 u124 124),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u56 Z2755 56),Z6482,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3633,(R Z7071 u10 10),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3876,(R Z7170 u10 10),(R u1 Z200 1)⟩,⟨Z1174,Z4838,Z7762,Z1174⟩,⟨(R u42 Z2147 42),Z6016,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3093,(R Z6652 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R Z400 u88 88),(R Z4106 u76 76),(R Z7285 u82 82),(R Z400 u88 88)⟩,⟨Z1401,(R Z5006 u76 76),Z1401,Z1401⟩,⟨(R u42 Z2361 42),(R Z6146 u10 10),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3252 127),(R Z6763 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4353,(R Z7511 u88 88),(R Z694 u10 10)⟩,⟨Z1628,(R (R Z5220 u20 20) u124 124),Z1628,Z1628⟩,⟨(R u49 Z2548 49),(R Z6322 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R Z6950 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z811,Z4674,Z7626,Z811⟩,⟨(R u102 Z1901 102),(R Z5661 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2850 127),Z6551,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3682,(R (R Z7094 u10 10) u88 88),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R (R Z7100 u10 10) u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4688 u124 124),Z7633,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1955 102),(R Z5700 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u56 Z2871 56),Z6559,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R (R Z7181 u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z1181,Z4853,Z7775,Z1181⟩,⟨(R u42 (R Z2159 u10 10) 42),Z6026,(R u42 (R Z2159 u10 10) 42),(R u42 (R Z2159 u10 10) 42)⟩,⟨Z3124,Z6660,Z3124,Z3124⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4118 u76 76),(R Z7291 u82 82),(R (R Z405 u88 88) u104 104)⟩,⟨Z1413,(R Z5030 u76 76),Z1413,Z1413⟩,⟨Z2377,(R Z6154 u10 10),Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,(R Z4362 u124 124),(R Z7517 u88 88),Z703⟩,⟨Z1645,(R (R Z5245 u20 20) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2569 113),Z6343,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,(R Z6958 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R Z7116 u10 10),Z35⟩,⟨Z964,(R Z4736 u76 76),(R Z7668 u104 104),Z964⟩,⟨Z1977,Z5824,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6587,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3978,(R (R Z7210 u82 82) u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1283 u90 90),(R Z4899 u124 124),(R Z7826 u104 104),(R Z1283 u90 90)⟩,⟨Z2236,Z6062,Z2236,Z2236⟩,⟨(R u127 Z3166 127),Z6687,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4168,Z7357,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1473,(R Z5060 u20 20),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z6826,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4456,(R (R Z7539 u88 88) u104 104),(R u15 Z726 15)⟩,⟨Z1712,(R Z5299 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6382 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R Z7020 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R Z7132 u10 10),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),Z4762,(R Z7713 u104 104),(R Z1045 u22 22)⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨(R (R Z3012 u106 106) u124 124),Z6612,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4030,(R Z7234 u82 82),(R u15 Z309 15)⟩,⟨(R u26 (R Z1312 u10 10) 26),(R (R Z4925 u20 20) u76 76),(R u26 (R Z1312 u10 10) 26),(R u26 (R Z1312 u10 10) 26)⟩,⟨(R u100 Z2273 100),Z6090,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3214,(R Z6714 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z585,(R Z4212 u20 20),(R Z7437 u104 104),Z585⟩,⟨(R u26 Z1507 26),Z5101,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2505 u104 104),(R Z6215 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3353,Z6876,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),(R Z4508 u124 124),(R Z7562 u88 88),(R u79 Z748 79)⟩,⟨Z1817,Z5449,Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6426,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R (R Z7049 u10 10) u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3858,(R (R Z7157 u10 10) u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4802,Z7747,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2130 u106 106),Z5995,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6636 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z365,(R Z4072 u76 76),(R (R Z7272 u82 82) u104 104),Z365⟩,⟨Z1382,(R Z4965 u76 76),Z1382,Z1382⟩,⟨Z2344,(R Z6122 u10 10),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z6742 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4320,(R Z7500 u88 88),(R u79 Z648 79)⟩,⟨(R Z1549 u90 90),Z5186,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2536 113),(R Z6268 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3439,(R Z6907 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z765 15),Z4552,Z7592,(R u15 Z765 15)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5499,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u86 Z2797 86),Z6514,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3644,(R (R Z7083 u10 10) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7104 u10 10),(R u65 Z22 65)⟩,⟨Z917,Z4696,(R Z7645 u104 104),Z917⟩,⟨(R u102 Z1959 102),Z5728,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u56 Z2875 56),Z6566,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R (R Z7188 u82 82) u88 88),(R u65 Z237 65)⟩,⟨(R u56 Z1202 56),Z4858,Z7796,(R u56 Z1202 56)⟩,⟨Z2197,(R Z6031 u10 10),Z2197,Z2197⟩,⟨(R u63 Z3136 63),Z6668,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4123 u20 20),(R Z7309 u88 88),(R u65 Z437 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5035 u76 76),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u102 Z2388 102),(R Z6160 u10 10),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3261 127),(R Z6805 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,Z4366,(R Z7521 u88 88),Z710⟩,⟨Z1655,(R Z5254 u20 20),Z1655,Z1655⟩,⟨(R u113 Z2575 113),(R Z6362 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3501,Z6969,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R Z7120 u10 10),(R u1 Z41 1)⟩,⟨Z969,(R Z4743 u76 76),(R Z7672 u104 104),Z969⟩,⟨Z1989,(R Z5830 u124 124),Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z6594,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3990,(R (R Z7214 u82 82) u88 88),(R u86 Z281 86)⟩,⟨(R u26 Z1289 26),(R Z4906 u76 76),(R Z7831 u104 104),(R u26 Z1289 26)⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨Z3194,Z6695,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z513 15),Z4176,Z7390,(R u15 Z513 15)⟩,⟨Z1490,(R Z5067 u20 20),Z1490,Z1490⟩,⟨Z2472,(R Z6194 u82 82),Z2472,Z2472⟩,⟨(R (R Z3316 u120 120) u124 124),Z6838,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u15 Z732 15),Z4468,(R (R Z7546 u88 88) u104 104),(R u15 Z732 15)⟩,⟨Z1765,(R (R Z5305 u20 20) u124 124),Z1765,Z1765⟩,⟨Z2645,(R Z6390 u88 88),Z2645,Z2645⟩,⟨Z3563,Z7036,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R Z7136 u10 10),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),Z4767,(R Z7717 u104 104),(R u86 Z1052 86)⟩,⟨(R u56 Z2050 56),Z5955,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6618,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4042 u124 124),(R Z7238 u82 82),(R u79 Z334 79)⟩,⟨Z1356,(R (R Z4932 u20 20) u76 76),Z1356,Z1356⟩,⟨Z2303,Z6099,Z2303,Z2303⟩,⟨Z3220,Z6721,Z3220,Z3220⟩⟩,⟨⟨(R Z589 u10 10),(R Z4234 u20 20),Z7448,(R Z589 u10 10)⟩,⟨Z1516,(R Z5136 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z6220 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R (R Z6884 u10 10) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z752 79),Z4524,Z7567,(R u79 Z752 79)⟩,⟨(R u100 Z1852 100),Z5456,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2733 113),Z6438,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,(R (R Z7054 u10 10) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3863,(R Z7162 u10 10),(R u100 Z174 100)⟩,⟨Z1130,Z4812,(R Z7752 u104 104),Z1130⟩,⟨Z2135,(R Z6003 u104 104),Z2135,Z2135⟩,⟨Z3075,(R Z6642 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z372,(R Z4080 u76 76),(R (R Z7276 u82 82) u104 104),Z372⟩,⟨Z1392,(R (R Z4989 u76 76) u124 124),Z1392,Z1392⟩,⟨(R u42 Z2349 42),(R Z6132 u10 10),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3241 63),(R Z6747 u10 10),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4327,(R Z7504 u88 88),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5209 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6288,Z2541,Z2541⟩,⟨Z3455,(R Z6915 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z786 79),Z4632,Z7611,(R u79 Z786 79)⟩,⟨(R Z1892 u38 38),(R Z5508 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6536,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3651,(R (R Z7087 u10 10) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R Z7108 u10 10),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z4714 u124 124),Z7651,(R Z941 u20 20)⟩,⟨(R u102 Z1969 102),Z5739,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 Z2884 56),(R Z6574 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z247,Z3943,(R Z7197 u82 82),Z247⟩,⟨(R u26 Z1241 26),(R Z4881 u124 124),Z7804,(R u26 Z1241 26)⟩,⟨Z2210,(R Z6036 u82 82),Z2210,Z2210⟩,⟨(R u127 Z3151 127),Z6675,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R Z7319 u88 88),(R u65 Z447 65)⟩,⟨Z1452,(R Z5046 u76 76),Z1452,Z1452⟩,⟨(R Z2397 u106 106),(R Z6167 u10 10),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 (R u56 Z3266 56) 63),Z6816,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨Z716,Z4426,(R Z7527 u88 88),Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5262 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6367 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3519,(R Z6975 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7124 u10 10),(R u65 Z63 65)⟩,⟨Z1016,(R (R Z4749 u76 76) u124 124),Z7681,Z1016⟩,⟨Z2015,(R Z5837 u124 124),Z2015,Z2015⟩,⟨Z2966,Z6598,Z2966,Z2966⟩⟩,⟨⟨(R u102 Z288 102),Z4002,(R (R Z7220 u82 82) u104 104),(R u102 Z288 102)⟩,⟨(R u26 Z1295 26),(R Z4913 u76 76),Z7839,(R u26 Z1295 26)⟩,⟨(R u42 Z2246 42),(R Z6076 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3198,Z6700,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),Z4188,(R (R Z7404 u88 88) u104 104),(R u15 Z524 15)⟩,⟨Z1496,Z5089,Z1496,Z1496⟩,⟨Z2478,(R Z6204 u82 82),Z2478,Z2478⟩,⟨Z3320,Z6846,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),Z4484,(R (R Z7550 u88 88) u104 104),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),Z5431,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6396 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3572,(R (R Z7040 u10 10) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R (R Z7145 u10 10) u104 104),(R u65 Z128 65)⟩,⟨Z1063,(R Z4773 u20 20),Z7730,Z1063⟩,⟨(R u42 Z2089 42),(R Z5960 u10 10),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3023 63),Z6625,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4052 u76 76),(R (R Z7250 u82 82) u104 104),(R u79 Z343 79)⟩,⟨Z1364,(R Z4953 u76 76),Z1364,Z1364⟩,⟨Z2318,(R (R Z6104 u10 10) u82 82),Z2318,Z2318⟩,⟨Z3224,Z6730,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z619 15),(R Z4240 u20 20),(R Z7489 u88 88),(R u15 Z619 15)⟩,⟨Z1530,(R Z5146 u124 124),Z1530,Z1530⟩,⟨(R u113 Z2528 113),(R Z6228 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R (R Z6894 u10 10) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),Z4536,Z7577,(R u79 Z757 79)⟩,⟨(R u100 Z1859 100),(R Z5462 u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2745 113),Z6452,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7062 u10 10),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3873,(R Z7167 u10 10),(R u100 Z186 100)⟩,⟨Z1167,Z4834,Z7758,Z1167⟩,⟨(R u42 Z2141 42),Z6011,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3087,(R Z6648 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z378,(R Z4100 u76 76),(R Z7282 u82 82),Z378⟩,⟨(R u26 Z1397 26),(R (R Z5000 u76 76) u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u42 Z2355 42),(R (R Z6142 u10 10) u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3249 127),(R Z6754 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,Z4348,(R Z7508 u88 88),Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5216 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6307,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,(R Z6947 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z793 79),(R Z4644 u124 124),(R Z7615 u104 104),(R u79 Z793 79)⟩,⟨Z1897,Z5643,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6543 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3668,(R (R Z7091 u10 10) u88 88),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7112 u10 10),(R u65 Z30 65)⟩,⟨Z951,(R Z4730 u124 124),Z7659,Z951⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5748 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2932 49),Z6580,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3955,(R (R Z7205 u82 82) u88 88),(R Z269 u38 38)⟩,⟨Z1274,Z4893,Z7814,Z1274⟩,⟨Z2217,(R Z6047 u88 88),Z2217,Z2217⟩,⟨(R u127 Z3162 127),Z6682,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,Z4148,(R Z7346 u104 104),Z455⟩,⟨Z1468,(R (R Z5052 u76 76) u124 124),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6822 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,Z4446,(R (R Z7532 u88 88) u104 104),Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5267 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3536,(R Z6994 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R Z7128 u10 10),(R u65 Z70 65)⟩,⟨(R Z1021 u88 88),Z4755,(R Z7690 u104 104),(R Z1021 u88 88)⟩,⟨(R Z2024 u104 104),(R Z5858 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u42 Z2979 42),(R Z6603 u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4018,(R Z7228 u82 82),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1303 26),(R (R Z4919 u76 76) u124 124),Z7847,(R u26 Z1303 26)⟩,⟨(R u42 Z2254 42),Z6083,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3203,Z6707,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z555 79),(R Z4208 u20 20),Z7413,(R u79 Z555 79)⟩,⟨(R u26 Z1501 26),Z5096,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2501 u104 104),(R Z6210 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3327,(R Z6867 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),Z4496,(R Z7557 u88 88),(R u79 Z744 79)⟩,⟨(R u100 Z1798 100),(R Z5441 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,Z6410,Z2700,Z2700⟩,⟨Z3579,(R (R Z7044 u10 10) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R (R Z7153 u10 10) u104 104),Z141⟩,⟨(R u86 Z1112 86),(R (R Z4782 u20 20) u124 124),Z7740,(R u86 Z1112 86)⟩,⟨Z2121,Z5980,Z2121,Z2121⟩,⟨(R u63 Z3031 63),(R Z6631 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,(R (R Z4056 u20 20) u76 76),(R Z7255 u82 82),Z353⟩,⟨Z1371,(R Z4960 u76 76),Z1371,Z1371⟩,⟨Z2338,(R (R Z6115 u10 10) u88 88),Z2338,Z2338⟩,⟨Z3228,(R Z6735 u10 10),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4248 u20 20) u124 124),(R (R Z7494 u88 88) u104 104),(R u15 Z634 15)⟩,⟨(R u86 Z1540 86),Z5168,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2532 113),Z6242,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,(R Z6898 u10 10),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z761 15),(R Z4546 u124 124),Z7585,(R u15 Z761 15)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5487,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u56 Z2764 56),Z6490,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3635,(R Z7072 u10 10),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3878,(R Z7171 u10 10),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),Z4845,Z7765,(R Z1176 u88 88)⟩,⟨(R u42 Z2148 42),Z6018,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3094,Z6654,Z3094,Z3094⟩⟩,⟨⟨(R Z401 u104 104),(R Z4108 u76 76),(R Z7286 u82 82),(R Z401 u104 104)⟩,⟨Z1404,(R Z5007 u76 76),Z1404,Z1404⟩,⟨Z2364,(R Z6148 u10 10),Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R Z6793 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4354,(R Z7512 u88 88),Z695⟩,⟨Z1629,(R Z5221 u20 20),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6330,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R (R Z6952 u88 88) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4676,Z7629,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1905 102),Z5662,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2852 127),Z6552,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3684,(R Z7095 u10 10),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38902 ok38902)

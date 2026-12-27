import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s37118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 7305712375291212873748) (lf 57349)) (node (lf 10805813393) (lf 756683904919994384) (lf 909834882237677636) (lf 10805813393)) (node (lf 40136939708425) (lf 9297996778346138517550) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1098976173398679602) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79791760605869320014209028) (lf 3539327) (lf 882803388063301668) (lf 79791760605869320014209028)) (node (lf 11745452171) (lf 8043708236831480463376) (lf 11745452171) (lf 11745452171)) (node (lf 101553901350691461298454544) (lf 1008926169741606984) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577896691) (lf 1098999263142862940) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 963877533110681628) (lf 9003056034351061729318) (lf 720655664502898824)) (node (lf 7852040213) (lf 119852807815192) (lf 7852040213) (lf 7852040213)) (node (lf 15101255893) (lf 630578720997998600) (lf 15101255893) (lf 15101255893)) (node (lf 16980599029) (lf 8560117987306438590472) (lf 16980599029) (lf 16980599029))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 882803388868755506) (lf 1286173)) (node (lf 138001260109979) (lf 954848890963263516) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 1044940126843371540) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 1098955282677366796) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3359067) (lf 7453331363877431509012) (lf 1204363)) (node (lf 100617059377319) (lf 7600761199080276983824) (lf 8117477228414757322822) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 8265105211006091182126) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960491) (lf 103360469008444) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 954852740864573456) (lf 990895278289027108) (lf 13624254603)) (node (lf 11142328842871013457934) (lf 8265123208911926280208) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 133605361344659) (lf 8043744299713359953998) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576213) (lf 6936642379230459625480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 92369916461096) (lf 882803388063301680) (lf 14161207443)) (node (lf 135802102669491) (lf 1135023662652096536) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 74773166686216) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 7748524298456525225992) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730843) (lf 10939727944) (lf 8560136028093227171896) (lf 121508719730843)) (node (lf 8389107741) (lf 783718702192640040) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 111057050353700) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 7748515293456293724172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 9002920916466635718676) (lf 4630814725)) (node (lf 57727112241189) (lf 9297915697060171284496) (lf 1044956066809086032) (lf 57727112241189)) (node (lf 100949364644900102929465414) (lf 8265123229802647207990) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2072805) (lf 1044942878508122180) (lf 2072805) (lf 2072805))) (node (node (lf 10537246853) (lf 92369915805720) (lf 120952453726244) (lf 10537246853)) (node (lf 11216124826914795094032) (lf 85769960259608) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327135043605) (lf 8265123246295321624660) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 74772159692808) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558232961156) (lf 1008913530592428078) (lf 1098981670956531760) (lf 116558232961156)) (node (lf 8120639543) (lf 8043537106642709839900) (lf 8120639543) (lf 8120639543)) (node (lf 51133398294557) (lf 882782499154460684) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445859000902036996286) (lf 6789068428839538032652) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 963886881576763476) (lf 945857082321141816) (lf 270359)) (node (lf 565315) (lf 1008898681950765096) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 860288695306485802) (lf 1925283) (lf 1925283)) (node (lf 3309873) (lf 8560280119092047478796) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 1044926379994693668) (lf 11208302727)) (node (lf 57728185999369) (lf 7600896307069098344464) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 981897974504865864) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 1044946171204460618) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 131952334995480) (lf 6936777503711955402790) (lf 1187857)) (node (lf 7852204083) (lf 981880382318559256) (lf 7852204083) (lf 7852204083)) (node (lf 16443416725) (lf 1080983765390327898) (lf 16443416725) (lf 16443416725)) (node (lf 16980599019) (lf 882780298319101960) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 1080971125167358006) (lf 120952453726256) (lf 10330428896601853558792)) (node (lf 1515688) (lf 8855274910680699322396) (lf 1515688) (lf 1515688)) (node (lf 123709890977949) (lf 860280997248581652) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 990868890009763852) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 1080983768276009050) (lf 8560181066288524214332) (lf 1826971)) (node (lf 47834058006599) (lf 8265123222106065813544) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 120952655151152) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 6936723450620822208532) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 9002812830075578630164) (lf 155655)) (node (lf 303139) (lf 79169669234704) (lf 945863679390908484) (lf 303139)) (node (lf 57729796874309) (lf 1008901980485648430) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 891813887665029176) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 79174032212100) (lf 878287698908119056) (lf 990889780730806308) (lf 79174032212100)) (node (lf 102816082649227) (lf 9298086833846011674640) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 1080987063388209224) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 630578717038575624) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170760) (lf 1008913529384468508) (lf 6936777505910978658346) (lf 87970662170760)) (node (lf 1499191) (lf 138546787188760) (lf 1499191) (lf 1499191)) (node (lf 1753300) (lf 74773166325768) (lf 1753300) (lf 1753300)) (node (lf 17249050845) (lf 846751502105542664) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237020685) (lf 116559171977288) (lf 9002920932959310135346) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 8265123215508996046876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 105014500835364) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 7231952416195958210572) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3490139) (lf 9002857866071852417044) (lf 1597587)) (node (lf 127005875314855) (lf 8855139796094808195088) (lf 9003056051943247773766) (lf 127005875314855)) (node (lf 5436432397) (lf 9298140893534214635566) (lf 5436432397) (lf 5436432397)) (node (lf 1925323) (lf 1044938474623066172) (lf 1925323) (lf 1925323))) (node (node (lf 13624369291) (lf 981874338628845584) (lf 909834881834975268) (lf 13624369291)) (node (lf 855780147877691534) (lf 8855446040869469945872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 9298122896727891165262) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 138554908754132) (lf 666607517010395144) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 7748434236364146507923) (lf 837765199141748782) (lf 882806686598234160) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1008926169741606936) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 1098983321566609416) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899614) (lf 909801896888844296) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 121506840682637) (lf 954876383787122766) (lf 882806687403638840) (lf 121506840682637)) (node (lf 16980091037) (lf 8264961092519480180776) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 120959097602084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 891789697402585100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 1098959680724140052) (lf 10000375941)) (node (lf 31338833174537) (lf 7822203192758487072784) (lf 9003002015344788996178) (lf 31338833174537)) (node (lf 113813078204559) (lf 1008908577555415098) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 108864469598278) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 107214597963800) (lf 1044956066809085988) (lf 5301739535)) (node (lf 102816619585683) (lf 927833887449874456) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295916741) (lf 9298167936022699835476) (lf 14295916741) (lf 14295916741)) (node (lf 113643749955258445950943288) (lf 747672308155727880) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910023) (lf 107214061633582) (lf 945863679390810160) (lf 1677910023)) (node (lf 991289) (lf 9297915703657241051164) (lf 991289) (lf 991289)) (node (lf 6510321749) (lf 76972189941772) (lf 6510321749) (lf 6510321749)) (node (lf 8658067553) (lf 666609716033650700) (lf 8658067553) (lf 8658067553))) (node (node (lf 221199) (lf 1080980471888609364) (lf 8117513249515194957880) (lf 221199)) (node (lf 1614019) (lf 8265069178910537269288) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 990885382885965866) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 765693303332306964) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 101158828245028) (lf 11208417415)) (node (lf 128104447402121) (lf 837748703581650960) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 1135020364117164104) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323209296) (lf 120959097602128) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44531361882121) (lf 138549404860440) (lf 828753596270444582) (lf 44531361882121)) (node (lf 3422855189) (lf 1135002771930857496) (lf 3422855189) (lf 3422855189)) (node (lf 9003002017000365523092) (lf 105012756471820) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315707) (lf 1044909887320358920) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 107214866546746) (lf 1098993765584617520) (lf 3959660571)) (node (lf 32439015923739) (lf 963856087936204828) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218709) (lf 860290892853379092) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293443) (lf 747674509326467084) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627507527822) (lf 1080987066810892384) (lf 9002920938456868274236) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 8855446054063609479208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 860288695843356722) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 9002776801278559600660) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 7453313349478921994260) (lf 1138821)) (node (lf 1400995) (lf 981863889643962384) (lf 8117513256112264724548) (lf 1400995)) (node (lf 1663051) (lf 8265069182209072152622) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 945860937456959544) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92368641532036) (lf 878297594512916496) (lf 882806686598234148) (lf 92368641532036)) (node (lf 1400973) (lf 8855391997673941401616) (lf 1400973) (lf 1400973)) (node (lf 120410953392339) (lf 1135039055815114824) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 8117197971152999383048) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 107212853674012) (lf 846770193803214890) (lf 5570207763)) (node (lf 65424633258023) (lf 1008919572671741976) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 74773166424072) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 7305793433487435923464) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 119857706909768) (lf 9002956961756329164850) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 1080949680529866780) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695200) (lf 105015306240036) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440925) (lf 8560117989505461846028) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 8117450179329202356244) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 6715371526736136437776) (lf 1098989367538090058) (lf 8486322024707362447522)) (node (lf 6241787973) (lf 1080959576134516782) (lf 6241787973) (lf 6241787973)) (node (lf 16846250187) (lf 891820484734795844) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946296333) (lf 1080953530431176720) (lf 108857020432420) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 9298239956233342550032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 9298140911126400680014) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 747672307484622856) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 927848737299611694) (lf 990893079265738800) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 131949449314328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 666609717040283660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 1098953083654373384) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 1008919577168183374) (lf 9002893914660080746552) (lf 121508719730837)) (node (lf 1564847) (lf 8264979106917989695528) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 134153237332004) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 8117477196528920117260) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3457393) (lf 9003056024455457079316) (lf 1105927)) (node (lf 26940786647049) (lf 8855220860888101011472) (lf 26940786647049) (lf 26940786647049)) (node (lf 999912930287337614) (lf 954865383637680186) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 1044943972181205062) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 113260637044760) (lf 801731996492890150) (lf 11745239183)) (node (lf 837769598262853778) (lf 1008898681950502936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785941) (lf 8855419057754612645974) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710125199416) (lf 8117315064743311228936) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159251) (lf 107214598111286) (lf 108857020432432) (lf 12282159251)) (node (lf 8120639529) (lf 7822203199355556839452) (lf 8120639529) (lf 8120639529)) (node (lf 6510321693) (lf 1044940126306500620) (lf 6510321693) (lf 6510321693)) (node (lf 1056889) (lf 76969035464716) (lf 1056889) (lf 1056889))) (node (node (lf 10551960966120767406094) (lf 981902379597906006) (lf 9003056044246666379320) (lf 10551960966120767406094)) (node (lf 1613893) (lf 8265096200508301541416) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 105015977410608) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 846758097832935444) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3416479) (lf 111055640854564) (lf 1122313)) (node (lf 127554691580040) (lf 963849490866438160) (lf 127554691580040) (lf 127554691580040)) (node (lf 5436416017) (lf 1080980466318344264) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991730552880) (lf 134148203995216) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82208726765350394861289480) (lf 819744752848519196) (lf 7453367402570055188518) (lf 82208726765350394861289480)) (node (lf 4094107669) (lf 1008906378532012056) (lf 4094107669) (lf 4094107669)) (node (lf 14430134471) (lf 105015306608690) (lf 14430134471) (lf 14430134471)) (node (lf 9298289549712696230074) (lf 8117369107938839773192) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 963877535123947578) (lf 7305739413381651562546) (lf 10537361547)) (node (lf 11585104750433446281242) (lf 85769960620060) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135030266232520916) (lf 891817739512496148) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178761) (lf 828739301008605196) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 1135030262339436640) (lf 1098981670956695612) (lf 270365)) (node (lf 118211393151111) (lf 9298239969427482083368) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 891817741525762098) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 882786895388868628) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 8560117993903508357140) (lf 1138823)) (node (lf 56627600613383) (lf 1134986279256260624) (lf 9003002007648207601732) (lf 56627600613383)) (node (lf 120410416439435) (lf 8265096203806836424750) (lf 120410416439435) (lf 120410416439435)) (node (lf 128108541542568) (lf 882810542942093372) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5033517067) (lf 89619861930000) (lf 1098979471933243428) (lf 5033517067)) (node (lf 26941189349415) (lf 8265105194513416765456) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410819158163) (lf 8265096221399022469198) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 6272559592575707807752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 107213658587176) (lf 1098971775352045610) (lf 10403094675)) (node (lf 11437512781245968695318) (lf 981901273039798296) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 67626072629275) (lf 882780300131205128) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056887) (lf 8560172030501967134728) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 131948912115747) (lf 7231970454783723536440) (lf 86322065875085)) (node (lf 68723570860061) (lf 783718698971414568) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 107758515421220) (lf 15101304993) (lf 15101304993)) (node (lf 3440927) (lf 8117414146134136815628) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8560181044298291658772) (lf 2483134469)) (node (lf 1384489) (lf 8043537100045640073232) (lf 9003002010946742485066) (lf 1384489)) (node (lf 1495245659191148556) (lf 1008906378532159542) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 2072811) (lf 107758515519556) (lf 2072811) (lf 2072811))) (node (node (lf 10537246859) (lf 1134996725959720976) (lf 990902974870536228) (lf 10537246859)) (node (lf 62125695688721) (lf 85766739034136) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158293) (lf 1080977168320561230) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 846751500763168776) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 963877534318641198) (lf 891816085010481200) (lf 117108525670533)) (node (lf 3825655833) (lf 756690504137375772) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057755) (lf 860285394758287372) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 9003001974662858768392) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 113260637388878) (lf 909828285167910968) (lf 8117414157133615939724)) (node (lf 1441222253529727024) (lf 927833887450136616) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1892547) (lf 91265841102886) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 990868890010124300) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 882796790993436708) (lf 2617434119)) (node (lf 57727112224777) (lf 8264961079325340647440) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465225) (lf 1008908579166224442) (lf 5436465225) (lf 5436465225)) (node (lf 16040943791) (lf 111057050402890) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 117658683621400) (lf 91264834207782) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 837765192095219736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482325) (lf 9298167937122211463254) (lf 16443482325) (lf 16443482325)) (node (lf 8389615707) (lf 9002776794681489833992) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 981891933365026870) (lf 945866977925742640) (lf 14429905047)) (node (lf 12416630952) (lf 9297942725255005323292) (lf 12416630952) (lf 12416630952)) (node (lf 68725718556701) (lf 105013292859412) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 882782497342259212) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 117660831383638) (lf 8117450201319434911804) (lf 1564833)) (node (lf 116561454579844) (lf 8265105207707556298792) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443580645) (lf 108858027065392) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 81369229459476) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 127550328537124) (lf 79790579942186610048679940)) (node (lf 10994520702000933650442) (lf 79172890853392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192777) (lf 1008923970718318664) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541480) (lf 1098993765584724050) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82209907429036952849072136) (lf 107212853280796) (lf 909818389563260966) (lf 82209907429036952849072136)) (node (lf 7852204053) (lf 927843783054671896) (lf 7852204053) (lf 7852204053)) (node (lf 14430036119) (lf 115461539487826) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658288700) (lf 7231952413996934955016) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 846774591849726002) (lf 14698111123)) (node (lf 138001394393267) (lf 8265069172313467502620) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232471708) (lf 81370236452884) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3326217) (lf 76971183046668) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 1135039058432458864) (lf 7453376426261984362564) (lf 6509830169)) (node (lf 1035945575395639430) (lf 837765193034842158) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 945860937054306354) (lf 16577781927) (lf 16577781927)) (node (lf 3490125) (lf 990873288056373268) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 801722102901522452) (lf 155653)) (node (lf 15100813469) (lf 783705503086870544) (lf 8117477227315245695044) (lf 15100813469)) (node (lf 57729796874311) (lf 954858784151896110) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 860290895269298232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92918464454791) (lf 89619861536784) (lf 891810587452260388) (lf 92918464454791)) (node (lf 15772016811) (lf 8265069165716397735952) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 1080983764853276744) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1099005865245966440) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 981874339434151964) (lf 846770192460939306) (lf 720655664502898824)) (node (lf 11363716799950966112276) (lf 123151745351704) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 15034138836) (lf 860268901815189512) (lf 15034138836) (lf 15034138836)) (node (lf 16980599005) (lf 9002839845076273135624) (lf 16980599005) (lf 16980599005))) (node (node (lf 15944730714125) (lf 1135014320964337722) (lf 8560172053591711318066) (lf 15944730714125)) (node (lf 7010609527555859234970) (lf 9298113862040845713436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 1044916484390510612) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 801717704855011340) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3391835) (lf 846758099175309332) (lf 1335435)) (node (lf 96218610196615) (lf 7822122127965194256400) (lf 990900775847329862) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 8855401021365870575662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 945860937725395004) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 954870333050617872) (lf 1044938474622779428) (lf 11476787339)) (node (lf 11142328842871013425166) (lf 8855419019271705673744) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8929206034056162730178) (lf 8265105228598277226574) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 7231790284410349322248) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013756563) (lf 107213658980392) (lf 97861903990832) (lf 12013756563)) (node (lf 101717107859607) (lf 981902372551442456) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 945830694914506760) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 8117459179931387346952) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 13087211592) (lf 9002857885863061717048) (lf 88521223348365)) (node (lf 12685107357) (lf 9297942731852075089960) (lf 12685107357) (lf 12685107357)) (node (lf 827459) (lf 12818448420) (lf 827459) (lf 827459)) (node (lf 3227941) (lf 8117450174931155845132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 945837291111841812) (lf 9463472261)) (node (lf 31339370061863) (lf 6715398548333900709904) (lf 1098999263142838352) (lf 31339370061863)) (node (lf 100949364644900102929465358) (lf 8855446061760190873654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573144292) (lf 1044942872669577284) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 702640716170477700) (lf 95668450738200) (lf 127550328799268) (lf 702640716170477700)) (node (lf 1466419) (lf 783718697226534936) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 8855419056655101018196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1112522164304265398) (lf 990866690986508296) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954848892909928580) (lf 1080959579020197934) (lf 891820483057057840) (lf 954848892909928580)) (node (lf 66524279136281) (lf 8264898035527627112476) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 891789698409218060) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 6936642381429482881036) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 981901280086278228) (lf 990893079265935416) (lf 270351)) (node (lf 581699) (lf 1080956277062434856) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 882810541734133802) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 9003001976861882023948) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3473785) (lf 93461709930532) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 7896044212248988041232) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 62127843434569) (lf 1008919572671742024) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 1098989372571549770) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854093) (lf 131954482479128) (lf 9002812839971183280166) (lf 26939175854093)) (node (lf 4094058533) (lf 1008901980485435416) (lf 4094058533) (lf 4094058533)) (node (lf 134705007206597) (lf 1080987063925211232) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599003) (lf 891787497708060680) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 100066497855542) (lf 127550328799280) (lf 10330428900450345598984)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 105013292957716) (lf 139103053766869) (lf 139103053766869)) (node (lf 3187075) (lf 1098955282677268492) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 1080983770423492698) (lf 9002902924058358759484) (lf 1237135)) (node (lf 56630687883271) (lf 8855419032465845207080) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 127550328922160) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 9002758786880050085908) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 6936804515414115024916) (lf 155659)) (node (lf 319523) (lf 927820693310210064) (lf 990899676335702084) (lf 319523)) (node (lf 44535120437257) (lf 1080959575597318190) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 909832140437930040) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 756683911430455428) (lf 756694357259911184) (lf 1044932977064558628) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 7896161305839299887120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 123153356161096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662154376) (lf 1080953531236483100) (lf 9002812842170206535722) (lf 87970662154376)) (node (lf 31339772796967) (lf 954876376337989656) (lf 31339772796967) (lf 31339772796967)) (node (lf 1835222) (lf 747672311309844488) (lf 1835222) (lf 1835222)) (node (lf 17249050813) (lf 8117414143935113560072) (lf 17249050813) (lf 17249050813))) (node (node (lf 51131384569877) (lf 116561319460936) (lf 990889780731052082) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 9298140883638609985564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 105014769303588) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 7453313345080875483148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7453367392674450538516) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 702640714760290320) (lf 945866977925791818) (lf 100617059360903)) (node (lf 6241738821) (lf 8855446057362144362542) (lf 6241738821) (lf 6241738821)) (node (lf 1925291) (lf 1098983325056270396) (lf 1925291) (lf 1925291))) (node (node (lf 13624500363) (lf 981891930814890000) (lf 107757508788260) (lf 13624500363)) (node (lf 1071961176664260774) (lf 1008885489422041104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 8265123242996786741326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134706416615636) (lf 8117233999950018412552) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1220629) (lf 878304193596047406) (lf 891813885987192880) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1080983764853276696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1098953083654496264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 9002920909869565952008) (lf 2105595) (lf 2105595))) (node (node (lf 121508719763613) (lf 963883580894396494) (lf 7748515317645549535288) (lf 121508719763613)) (node (lf 138551150198940) (lf 8855256902879259574312) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892581) (lf 120952655151140) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 9002902897670079692812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 8117513229723985657876) (lf 13221601413)) (node (lf 57728185999399) (lf 7895990169053459496976) (lf 9003056058540317540434) (lf 57728185999399)) (node (lf 131405532717199) (lf 1080966172667084858) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960527) (lf 108858027147334) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 107214866432024) (lf 1098999263142838308) (lf 5301985295)) (node (lf 133603213631667) (lf 954855485616750616) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443416787) (lf 1080980466855444564) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259515448) (lf 6789149491433807593480) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 1135002774548742190) (lf 990899676335603760) (lf 3691192343)) (node (lf 3825541145) (lf 6862972507520915324956) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 945832893937762316) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056893) (lf 7748299120674179547148) (lf 1056893) (lf 1056893))) (node (node (lf 778267) (lf 116559172272212) (lf 8560235107285029503032) (lf 778267)) (node (lf 1630403) (lf 8855364989270316662824) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1098983323848310826) (lf 7852597349) (lf 7852597349)) (node (lf 3522871) (lf 81367081975828) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 103358119936036) (lf 13355901063)) (node (lf 128105521160329) (lf 9297996761853464100880) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434513) (lf 963886874261880904) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323209264) (lf 120952655151184) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 26940249612301) (lf 138551552344088) (lf 8560118003799113007142) (lf 26940249612301)) (node (lf 7852154917) (lf 100060390408216) (lf 7852154917) (lf 7852154917)) (node (lf 1761367) (lf 105013293342740) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 1098953083654111240) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 927843788759089210) (lf 1098999263142838320) (lf 6107144219)) (node (lf 67623924949035) (lf 981870486714122268) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890928797) (lf 846758100181942292) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326211) (lf 9002758782482003574796) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 1080987068958376032) (lf 945859281344397372) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 1008898683561574440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 860290894866645042) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 801722100888240148) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 828743700665794580) (lf 1204357)) (node (lf 1466531) (lf 1008885487810838544) (lf 8560235113882099269700) (lf 1466531)) (node (lf 6107553867) (lf 8855364992568851546158) (lf 6107553867) (lf 6107553867)) (node (lf 131957033582820) (lf 990896933730746424) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1138699) (lf 819744752043212816) (lf 891813885987192868) (lf 1138699)) (node (lf 1548429) (lf 954842293893496848) (lf 1548429) (lf 1548429)) (node (lf 133605092925651) (lf 138546787582024) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 9002641686692668473352) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 1134996726765027356) (lf 9002857878166480322602) (lf 5570256915)) (node (lf 65424633159703) (lf 1080977167783411736) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 860285394489851912) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980353213) (lf 882780299124572168) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127663781805736280076) (lf 119859854393416) (lf 8560280139982768406578) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 9298239962830412316700) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471084095471648) (lf 105015708942372) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490077) (lf 9002839847275296391180) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 8560172037099036901396) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 756683907067609104) (lf 8117513259410799607882) (lf 8486285992611741450374)) (node (lf 5436383245) (lf 9298239972726016966702) (lf 5436383245) (lf 5436383245)) (node (lf 15772246187) (lf 909834889686761540) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 1080971122617221136) (lf 1044943972181000228) (lf 9887580933094851559428)) (node (lf 3288719401) (lf 1134986279257047056) (lf 3288719401) (lf 3288719401)) (node (lf 51132995624981) (lf 8855446074954330406990) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 74770012209160) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704458261) (lf 954858789453594670) (lf 1044936275599491120) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 1135039055815114776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 105012755988492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 8117513223126915891208) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 1008919579315667022) (lf 891813886658396216) (lf 6936696433977169445004)) (node (lf 4094107697) (lf 8855274917277769089064) (lf 4094107697) (lf 4094107697)) (node (lf 1876131) (lf 134148203995172) (lf 1876131) (lf 1876131)) (node (lf 3424553) (lf 8560199054298754662412) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 91262686642212) (lf 2617319431)) (node (lf 57727649128485) (lf 783705508053106704) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770998050958) (lf 9298113878533520130106) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 1098987173548294214) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 113262784528408) (lf 828753594659766310) (lf 13892722831)) (node (lf 1089973376620322978) (lf 1080956277062172696) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470319301) (lf 981902374564741206) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056315) (lf 8560036922513145774088) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 927848737836482614) (lf 1044943972181000240) (lf 14429642899)) (node (lf 8120639513) (lf 8264925057125391384604) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 1044912086343999500) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 801717702841630732) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319067) (lf 1008923975214694486) (lf 7305793462074738245692) (lf 1319067)) (node (lf 5704851525) (lf 8855392010868080934952) (lf 5704851525) (lf 5704851525)) (node (lf 7852564517) (lf 103360468844592) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 882786895388770324) (lf 3522875) (lf 3522875)))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 5369102372) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 981863889644355600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7584096337) (lf 116556286296136) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161131920359472) (lf 990907373118521426) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907356971112272592904) (lf 878301993364799516) (lf 882796791798988838) (lf 82209907356971112272592904)) (node (lf 7852236857) (lf 1080963973643681816) (lf 7852236857) (lf 7852236857)) (node (lf 16577650899) (lf 105015709261880) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 8560090965708674318344) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 981891933633462330) (lf 828760193340211250) (lf 12550643867)) (node (lf 11585104750433446215706) (lf 1134992876326420508) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1008927827197329564) (lf 909832138022010900) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211529) (lf 846753699786522636) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 1135030264486920288) (lf 8117513251714218213436) (lf 6509830173)) (node (lf 1035945575865442498) (lf 1134999473396580392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 909832140035276850) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 909808493555744788) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 9002839851673342902292) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 6198808649475800924176) (lf 9003056050843736145988) (lf 88858040197222780681601030)) (node (lf 1053962173398212802) (lf 8855392014166615818286) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131957033582760) (lf 882808887433527356) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9597722763) (lf 107212047974416) (lf 882808885621522468) (lf 9597722763)) (node (lf 61026184060971) (lf 8855401004873196158992) (lf 61026184060971) (lf 61026184060971)) (node (lf 133604958691475) (lf 8855392031758801862734) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389599349) (lf 666607514862911496) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 954870334661230632) (lf 9003056036550084984874) (lf 12013707411)) (node (lf 11437512781245968597014) (lf 1008922871206674456) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357961242) (lf 891817738707189768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 9002893888271801679880) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186389) (lf 131952334995528) (lf 7305757431078695960632) (lf 103914386186389)) (node (lf 499741) (lf 7822203205952626606120) (lf 499741) (lf 499741)) (node (lf 1153045214564941984) (lf 108864469516324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 9002857861673805905932) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 9002902902068126203924) (lf 4630618117)) (node (lf 26940786663461) (lf 8264898028930557345808) (lf 990907372917112912) (lf 26940786663461)) (node (lf 1695823) (lf 1080963973643829302) (lf 1695823) (lf 1695823)) (node (lf 16980517093) (lf 945863686705791044) (lf 16980517093) (lf 16980517093))) (node (node (lf 86321394720901) (lf 1135014318145765392) (lf 1044946171204288548) (lf 86321394720901)) (node (lf 3288670225) (lf 954848888546885656) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045637) (lf 9298239990318203011150) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 882780298319003656) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 981880387217866798) (lf 909830483788398640) (lf 85771907383428)) (node (lf 8120639543) (lf 7600815248872875294748) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 860288693293219852) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 9003056017858387312648) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 113262784872526) (lf 8117477220718175928376) (lf 8117414155484147122316)) (node (lf 1441222253529727008) (lf 954855485617012776) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1892515) (lf 990883183862710310) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 1044912086343876620) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 909818389160312868) (lf 4765048839)) (node (lf 31339370061833) (lf 8855256889685120040976) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223439) (lf 9298167921729048674362) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 945866978798223434) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 117660831105048) (lf 990883183661023270) (lf 13892706439)) (node (lf 4094107699) (lf 95662343831576) (lf 4094107699) (lf 4094107699)) (node (lf 14832803989) (lf 8855446081551400173658) (lf 14832803989) (lf 14832803989)) (node (lf 8389615675) (lf 801715503818473480) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 990902974870536240) (lf 31337759285257)) (node (lf 1515702) (lf 819740898920677404) (lf 1515702) (lf 1515702)) (node (lf 8389369885) (lf 81370236092436) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 909804095509135372) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269911) (lf 1135024766928781398) (lf 8560172059089269456956) (lf 1269911)) (node (lf 125357547602052) (lf 8855401018067335692328) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241477) (lf 12818448432) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 990873288056274964) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 134148203610148) (lf 79791760605864921497911300)) (node (lf 10994736874783047434250) (lf 1134986279256653840) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750363153) (lf 1080981565829988424) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 1044956072647655516) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849055752) (lf 927831143905607708) (lf 8560199068592405823526) (lf 82209907429036952849055752)) (node (lf 4093943829) (lf 113254932742168) (lf 4093943829) (lf 4093943829)) (node (lf 16577650839) (lf 127556167467103) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025499227422780) (lf 7305739390291907379208) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627467) (lf 1080971125435793466) (lf 8117414167024857743410) (lf 12550627467)) (node (lf 138001394393243) (lf 8855364982673246896156) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 945860935041040404) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 945832893065068556) (lf 3244301) (lf 3244301))) (node (node (lf 270353) (lf 1135039060579942512) (lf 891820483728162884) (lf 270353)) (node (lf 8486466157489704943750) (lf 8264979110216524578862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 990896933328093234) (lf 15503777959) (lf 15503777959)) (node (lf 3359055) (lf 1098959680723877908) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 7748434233061047418900) (lf 286725)) (node (lf 15100813457) (lf 819734300642705424) (lf 8560199085085080240196) (lf 15100813457)) (node (lf 44535120453641) (lf 963865983540854830) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 882810542673657912) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92918464454789) (lf 107212047581200) (lf 909824986230177828) (lf 92918464454789)) (node (lf 12550758539) (lf 8855364976076177129488) (lf 12550758539) (lf 12550758539)) (node (lf 50033618231379) (lf 119854821228616) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 1099005860212703327) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 981891931620196380) (lf 93463857463338) (lf 79724123619464)) (node (lf 11363716797751540088852) (lf 131948912115736) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 15034138836) (lf 666607518017028104) (lf 15034138836) (lf 15034138836)) (node (lf 16980598973) (lf 7231970428395444469768) (lf 16980598973) (lf 16980598973))) (node (node (lf 51129237069845) (lf 113260637044808) (lf 9002893911361545863218) (lf 51129237069845)) (node (lf 9224227824150620029098) (lf 8043744272225569259548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 1098983322371915796) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 9002812825677532119052) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3440987) (lf 8117414150532183326740) (lf 1597579)) (node (lf 127005338443943) (lf 7895909104260166680592) (lf 1044943972181082182) (lf 127005338443943)) (node (lf 5436432453) (lf 8265123225404600696878) (lf 5436432453) (lf 5436432453)) (node (lf 1958123) (lf 945859282216828988) (lf 1958123) (lf 1958123))) (node (node (lf 13624270987) (lf 963859940119330832) (lf 1098981670956531748) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 981863891657768976) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8043744303020015894674) (lf 8855401038958056620110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135041812513980628) (lf 7305577260705321746440) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161240211) (lf 1135014319756378152) (lf 1098976173398310960) (lf 14161240211)) (node (lf 135802102669479) (lf 1080981565829988376) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1044940126038065160) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 8560181037701221892104) (lf 974959) (lf 974959))) (node (node (lf 103914654638229) (lf 138549404860488) (lf 7305793459875714990136) (lf 103914654638229)) (node (lf 16980091067) (lf 819747495990444072) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 6375997476) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 8560172032700990390284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 990873288056635412) (lf 10000343173)) (node (lf 26940786663433) (lf 6862972500923845558288) (lf 1099005860212703312) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 1008906380142968886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1098986074036666436) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 107214061027352) (lf 134148203872292) (lf 1171471)) (node (lf 3959873587) (lf 819747494782369816) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262509764628) (lf 981901275053113428) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528306077753) (lf 1044909887320260616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558702747780) (lf 1080971124630487086) (lf 909834881834975280) (lf 116558702747780)) (node (lf 466985) (lf 8855193845887406506012) (lf 466985) (lf 466985)) (node (lf 6241869853) (lf 909804096918732812) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 7231790286609372577804) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 1008922875703066708) (lf 1044936275599687736) (lf 778273)) (node (lf 614467) (lf 92367030386728) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 882798991828877354) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 9003056020057410568204) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 846770192460890148) (lf 11208351879)) (node (lf 101716168335497) (lf 8264979093723850162192) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523123217) (lf 1080977167783411784) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926084153393) (lf 1098989367538212938) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 26939175854089) (lf 10939727896) (lf 6936804525309719674918) (lf 26939175854089)) (node (lf 4094058517) (lf 1080959575597105176) (lf 4094058517) (lf 4094058517)) (node (lf 134705007206549) (lf 9298240000213807661152) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980598971) (lf 74772159791112) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345582600) (lf 107214598504502) (lf 134148203872304) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 927827290380369948) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 860285395295158292) (lf 121510733455517) (lf 121510733455517)) (node (lf 3219847) (lf 6789149493632830849036) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 119859854639194) (lf 909830484191166524) (lf 1564823)) (node (lf 98531217821735768226848834) (lf 981877085797302312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 134153237332016) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 6936741465019331723284) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227987) (lf 7231952420594004721684) (lf 77978150488493595035746308)) (node (lf 352291) (lf 954842291477086224) (lf 1044942872669454404) (lf 352291)) (node (lf 57729259970569) (lf 95665565270062) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 105015709139000) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 92368171745412) (lf 878294295977984016) (lf 1098976173398310948) (lf 92368171745412)) (node (lf 12684976269) (lf 8043735258429244735504) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020455122562727954) (lf 1135030259721961544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 7231754255613330292744) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 1080971123422527516) (lf 6936804527508742930474) (lf 1204243)) (node (lf 65424767508519) (lf 963883575726948376) (lf 65424767508519) (lf 65424767508519)) (node (lf 1835220) (lf 765686709819359240) (lf 1835220) (lf 1835220)) (node (lf 16980549853) (lf 8560136001704948105224) (lf 16980549853) (lf 16980549853))) (node (node (lf 51131384569869) (lf 117658683621448) (lf 1044932977064804402) (lf 51131384569869)) (node (lf 1548349) (lf 8855446047466539712540) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 12818186276) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 828739302619283468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3318163) (lf 882786896194338836) (lf 1089541)) (node (lf 127005875364007) (lf 9297861653864642740240) (lf 990902974870585418) (lf 127005875364007)) (node (lf 5033730061) (lf 1008901982096457774) (lf 5033730061) (lf 5033730061)) (node (lf 16040943819) (lf 1098981670956818492) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 1008895936393117712) (lf 1044942872669356068) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 9298167898639304491024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 8855419053356566134862) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 8559955857719852957704) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15944596496389) (lf 95668450951214) (lf 909828284765110320) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 1080987063388209176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 1099000913752653832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 990866690986868744) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 963883583041880142) (lf 8117450199120411656248) (lf 103914386137229)) (node (lf 1564859) (lf 819747499211669544) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 127556167467044) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 909804095912099852) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 9002956945263654748180) (lf 13221666949)) (node (lf 57727112241161) (lf 8043564121643404345360) (lf 9003056064037875679324) (lf 57727112241161)) (node (lf 131405532684431) (lf 1135009369000837178) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 945864779774967878) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 10939334680) (lf 1099005860212703268) (lf 9731956875)) (node (lf 133602945163411) (lf 963862685005709336) (lf 133602945163411) (lf 133602945163411)) (node (lf 14295916693) (lf 9298239993616737894484) (lf 14295916693) (lf 14295916693)) (node (lf 13872496543863466164280) (lf 6936723444023752441864) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 1044942872669356080) (lf 5838675991)) (node (lf 8120639513) (lf 783712101901647900) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 990896930777956364) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034801) (lf 8559955859918876213260) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 116561319755860) (lf 9002956965054864048184) (lf 188431)) (node (lf 1663171) (lf 927833890268758056) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 105015306240048) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 801722100888141844) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 107756703318052) (lf 13356032135)) (node (lf 101166412513416) (lf 927820693310603280) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223433) (lf 981901273039798344) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488242360368) (lf 127550328922192) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44533509398541) (lf 783715955829489692) (lf 8560136018197622521894) (lf 44533509398541)) (node (lf 7852154901) (lf 927841584031383576) (lf 7852154901) (lf 7852154901)) (node (lf 12618104422856248672278) (lf 12818571300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 7231925392399170682888) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 927848738104918074) (lf 1099005860212703280) (lf 6107389979)) (node (lf 11584825526706189451290) (lf 1008892084880998428) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139103322218653) (lf 882810540257738772) (lf 139103322218653) (lf 139103322218653)) (node (lf 3350935) (lf 9002776796880513089548) (lf 3350935) (lf 3350935))) (node (node (lf 2214830105) (lf 123156242038880) (lf 990895278289190972) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 9298167911833444024360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 882810542271004722) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 828743699055116308) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 7748461254658811691028) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1080943082922508304) (lf 9002956971651933814852) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 927837188803641390) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461608) (lf 1044940129259290680) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885787659) (lf 878301992559493136) (lf 101160438923300) (lf 2885787659)) (node (lf 12617859212) (lf 9298113855443775946768) (lf 12617859212) (lf 12617859212)) (node (lf 118211795902611) (lf 7896161339924160348238) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 666607514057605128) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 7305793452179133595690) (lf 5570453523)) (node (lf 11437233557518980268054) (lf 113257751363608) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 67626072694859) (lf 860288693024784392) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 7748515291257270468616) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663780156267462668) (lf 123156241842248) (lf 9003001997752602951730) (lf 85837127663780156267462668)) (node (lf 4094124061) (lf 6715398561528040243240) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450596896) (lf 105015977410596) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3522845) (lf 7231970430594467725324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 9002893894868871446548) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 7822176171160722800656) (lf 9002956974950468698186) (lf 8486322021408760414342)) (node (lf 6241787917) (lf 1135002771931463726) (lf 6241787917) (lf 6241787917)) (node (lf 16980517099) (lf 909834883244310596) (lf 16980517099) (lf 16980517099))) (node (node (lf 86321394720907) (lf 89619862323216) (lf 1098987168514752548) (lf 86321394720907)) (node (lf 3288719377) (lf 756690501989793816) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158341) (lf 1008919574282502222) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 801715503818375176) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704491029) (lf 954870335063883822) (lf 1098979471933243440) (lf 5704491029)) (node (lf 1515577) (lf 6420223628153316507676) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 76972189581324) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 9002956938666584981512) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 1080977171206242382) (lf 8560181064089500958776) (lf 8117288054694580748428)) (node (lf 3825606689) (lf 837761897721184296) (lf 3825606689) (lf 3825606689)) (node (lf 1925351) (lf 860285396503117862) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 9002920912068589207564) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 828753594659684388) (lf 4764803079)) (node (lf 31338833158153) (lf 9297942718657935556624) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998018190) (lf 8043744288718243676218) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 1098987168514957382) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 116559171977240) (lf 846767993437683750) (lf 11745222795)) (node (lf 1089971177395601554) (lf 92367030124568) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319253) (lf 9298140915524447191126) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615731) (lf 9002758780282980319240) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 954863187500105782) (lf 1098987168514752560) (lf 12282159239)) (node (lf 66524279021593) (lf 8855220867485170778140) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369941) (lf 1098983321835044876) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 828739301008506892) (lf 1056881) (lf 1056881))) (node (node (lf 1319063) (lf 1008923977362178134) (lf 7453367414664683094076) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 954855488033030184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 107764957872176) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 891794094777729044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 115454224236580) (lf 40133852274697)) (node (lf 127555698237576) (lf 1008885487811231760) (lf 127555698237576) (lf 127555698237576)) (node (lf 6510223377) (lf 1135023662652096584) (lf 6510223377) (lf 6510223377)) (node (lf 16175194345) (lf 1044950569250971730) (lf 16175194345) (lf 16175194345))) (node (node (lf 82209907429028706310520840) (lf 837759151358033948) (lf 8560172046994641551398) (lf 82209907429028706310520840)) (node (lf 3825508373) (lf 100063611633688) (lf 3825508373) (lf 3825508373)) (node (lf 14430134423) (lf 105015977697340) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227619420) (lf 9002812823478508863496) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698127515) (lf 1008908582051905594) (lf 9002839868166017318962) (lf 14698127515)) (node (lf 103916399648939) (lf 7822347314543632957468) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 909808494965243924) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3227913) (lf 882782497342357516) (lf 3227913) (lf 3227913))) (node (node (lf 2214797329) (lf 131952335061104) (lf 9002956967253887303740) (lf 2214797329)) (node (lf 963883583311200390) (lf 8855256906177794457646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 105015306485810) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 81369229557780) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 7231970434992514236436) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 6420169578360718196752) (lf 909835981749305414) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 954858786567913518) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957033566376) (lf 909830485197799484) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 10403029131) (lf 927831143100301328) (lf 909830483788398628) (lf 10403029131)) (node (lf 25841409253391) (lf 963849493148254224) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 954876378753957966) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131093) (lf 6567707497755597504520) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161191059) (lf 1008898686447255592) (lf 828760191729549360) (lf 14161191059)) (node (lf 101717107957927) (lf 1080980466318344216) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 891787499385962504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 7453376393276635529224) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 131948912115779) (lf 7453331383668640809016) (lf 121506572230805)) (node (lf 1024061) (lf 8264925063722461151272) (lf 1024061) (lf 1024061)) (node (lf 843877) (lf 108858027065380) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 7453367388276404027404) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 909808493958610964) (lf 2483200005)) (node (lf 31338833174565) (lf 8855193839290336739344) (lf 1044950569250865232) (lf 31338833174565)) (node (lf 44535523139655) (lf 100063611781174) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974501) (lf 945863680263340100) (lf 1974501) (lf 1974501))) (node (node (lf 9731940485) (lf 89620666875928) (lf 1098989367538040868) (lf 9731940485)) (node (lf 7583703081) (lf 1008892084880637976) (lf 7583703081) (lf 7583703081)) (node (lf 51132995510293) (lf 8265105231896812109908) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 891787497707962376) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 981891932828155950) (lf 103359462211632) (lf 954848892909928580)) (node (lf 3825655849) (lf 7822176177757792567324) (lf 3825655849) (lf 3825655849)) (node (lf 6241869909) (lf 860290892316508172) (lf 6241869909) (lf 6241869909)) (node (lf 1958111) (lf 666609713080860684) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615890572) (lf 1135020366734786638) (lf 8560199078488010473528) (lf 8117414157133615890572)) (node (lf 1441222253529661472) (lf 963862685005971496) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1990891) (lf 1098983323579875366) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 1098955282677628940) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3408249) (lf 91264834125860) (lf 9597689991)) (node (lf 57728186064937) (lf 819734305072136208) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965263) (lf 954876376337989704) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 990902981514461258) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 119859854393368) (lf 1044926379994775590) (lf 13892968591)) (node (lf 3825623077) (lf 927837185984806936) (lf 3825623077) (lf 3825623077)) (node (lf 16443416773) (lf 1008926171352268890) (lf 16443416773) (lf 16443416773)) (node (lf 8255135803) (lf 828737101985349640) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 1008913531129298998) (lf 1098989367538040880) (lf 84626873552489231146975240)) (node (lf 12416630952) (lf 837755297430192156) (lf 12416630952) (lf 12416630952)) (node (lf 123709890978005) (lf 860278798225293332) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248952545) (lf 76971182948364) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 1008926174237950042) (lf 9002893916859104002108) (lf 1269903)) (node (lf 1026937276495052932) (lf 963862687287787560) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007269) (lf 6375997488) (lf 2007269) (lf 2007269)) (node (lf 3473729) (lf 1044916484390027284) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 828760191729549348) (lf 79791760605869319544422404)) (node (lf 10994736881380117200906) (lf 7822347307946563190800) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843385361) (lf 117655797940296) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679251) (lf 1044956066809110620) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 927848736091652124) (lf 1044926379995037734) (lf 79724190736521)) (node (lf 7852236837) (lf 116553870278680) (lf 7852236837) (lf 7852236837)) (node (lf 118211661586583) (lf 134153237332063) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675216444) (lf 828737103596027912) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698111115) (lf 102265521111098) (lf 8560136024794692288562) (lf 14698111115)) (node (lf 102816351084699) (lf 8265096193911231774748) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 945837291984273428) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 990868890009862156) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 138551552344184) (lf 8560181070686570725444) (lf 6509830161)) (node (lf 44535120453701) (lf 8855274920576303972398) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1044940128856637490) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408207) (lf 6789203541226405904404) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 8560090972305744085012) (lf 548869)) (node (lf 123156108116112) (lf 837748699420622864) (lf 9002920942854914785348) (lf 123156108116112)) (node (lf 57729259986953) (lf 981880382318772270) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 891817741928415288) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 756683911430455428) (lf 734172510832263184) (lf 97861903990820) (lf 756683911430455428)) (node (lf 15772115115) (lf 927820696129224720) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222141603906) (lf 1135026961187029064) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 5460866824533992112136) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170764) (lf 1008895937198424092) (lf 1098971775351783466) (lf 87970662170764)) (node (lf 11363716799950965997588) (lf 8053653528) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 15034138836) (lf 105012487553032) (lf 15034138836) (lf 15034138836)) (node (lf 17249050869) (lf 7305757404690416893960) (lf 17249050869) (lf 17249050869))) (node (node (lf 33537050976269) (lf 113262784528456) (lf 9002902918560800620594) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 8265105201110486532124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 1098959680724262932) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 6936804511016068513804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3473755) (lf 8560136008302017871892) (lf 1335443)) (node (lf 100616656707719) (lf 8264843985735028801552) (lf 1098987168514834502) (lf 100616656707719)) (node (lf 6241787979) (lf 981880384332185646) (lf 6241787979) (lf 6241787979)) (node (lf 2056427) (lf 990895278490615868) (lf 2056427) (lf 2056427))) (node (node (lf 11476885643) (lf 963877532305375248) (lf 891820483057057828) (lf 11476885643)) (node (lf 131403384971431) (lf 9298140877041540218896) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 963883578008715342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 138554908754148) (lf 7453151213295266594824) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161436819) (lf 878301994572759086) (lf 846777889042399280) (lf 14161436819)) (node (lf 100617327796375) (lf 117655797940248) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 1044909887320743944) (lf 138003542139035) (lf 138003542139035)) (node (lf 974943) (lf 9002902895471056437256) (lf 974943) (lf 974943))) (node (node (lf 121506840682645) (lf 138551552344136) (lf 7453367412465659838520) (lf 121506840682645)) (node (lf 139100906021021) (lf 7600878305864728363048) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 115455096930340) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 9002893890470824935436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 1044916484390387732) (lf 13221568645)) (node (lf 57727649128487) (lf 783705504831881232) (lf 8560280157574954451026) (lf 57727649128487)) (node (lf 131405532717255) (lf 963872580610621498) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 1098986069003329604) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 100066497314840) (lf 990907372917112868) (lf 3154255887)) (node (lf 3959840787) (lf 92363808899096) (lf 3959840787) (lf 3959840787)) (node (lf 14832804051) (lf 8855446078252865290324) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259515496) (lf 1098953083654012936) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1237015) (lf 95668451344430) (lf 107757508788272) (lf 1237015)) (node (lf 466969) (lf 756690507358601244) (lf 466969) (lf 466969)) (node (lf 68725718605853) (lf 105012756348940) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 7453151215494289850380) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 1008922877850550356) (lf 1098979471933440056) (lf 221207)) (node (lf 680003) (lf 1134999473396187176) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 105014769614890) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 747678904554389524) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 97859890708516) (lf 13355835527)) (node (lf 128105521160359) (lf 8855274904083629555728) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192783) (lf 113257751363656) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 115455096930384) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175837705) (lf 13087211544) (lf 7231952430489609371686) (lf 26939175837705)) (node (lf 7852236851) (lf 95665565057048) (lf 7852236851) (lf 7852236851)) (node (lf 134704470204565) (lf 105012488036360) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315739) (lf 990866690986606600) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 990907372917112880) (lf 1269787)) (node (lf 67624059232299) (lf 954848888547246108) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053766813) (lf 860288693830090772) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 7231871351402665394188) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 1135026965952036954) (lf 8117477222917199183932) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 9298140890235679752232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 134148203995184) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 7231889370199221420052) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 7305739396888977145876) (lf 1106053)) (node (lf 1368227) (lf 963849490866044944) (lf 1098986069003206724) (lf 1368227)) (node (lf 57729796874249) (lf 1135002771931070510) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 101161445752888) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92368641532038) (lf 783715955024183312) (lf 846777889042399268) (lf 92368641532038)) (node (lf 1548459) (lf 8265096187314162008080) (lf 1548459) (lf 1548459)) (node (lf 102158438020456222074355730) (lf 131949449314376) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 630578719991365640) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 89620667629596) (lf 7231952432688632627242) (lf 3422724115)) (node (lf 30239992635415) (lf 981897974504865816) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 105012487651336) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 9002857859474782650376) (lf 16980549821) (lf 16980549821))) (node (node (lf 85835946946058649289785356) (lf 117660831105096) (lf 1098976173398556722) (lf 85835946946058649289785356)) (node (lf 499771) (lf 9298167905236374257692) (lf 499771) (lf 499771)) (node (lf 12987084341976450695248) (lf 6375735332) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3391773) (lf 8117396131735627300876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3375457) (lf 7748515297854340235284) (lf 872488965)) (node (lf 6715398561535624495238) (lf 6420223621556246741008) (lf 1044946171204337738) (lf 6715398561535624495238)) (node (lf 6241738765) (lf 9298167915131978907694) (lf 6241738765) (lf 6241738765)) (node (lf 16040943787) (lf 891820491177246788) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 1008913528579162128) (lf 1098986069003108388) (lf 1155085)) (node (lf 1071961176664227982) (lf 1080943083460100112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 981897976518230094) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554908639444) (lf 9002677715489687502856) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1946361877) (lf 107214061240366) (lf 101160438923312) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 123153356161048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 860268902083624972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 1044909887320621064) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 981897981551394894) (lf 8560172056890246201400) (lf 121506572181645)) (node (lf 1564855) (lf 837761894499958824) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 127550328922148) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 7748542315054057996300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882786900221427845) (lf 3441009) (lf 9003001981259928535060) (lf 882786900221427845)) (node (lf 31339370061861) (lf 8264925050528321617936) (lf 31339370061861) (lf 31339370061861)) (node (lf 1071978770998051014) (lf 8265096210403906191418) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 990900776048754758) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 13086818328) (lf 7231889380094826070054) (lf 9731956871)) (node (lf 133603213598867) (lf 981877083783626776) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206611) (lf 8265123247394833252438) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259417144) (lf 747672310303211528) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838921751) (lf 878304194132918326) (lf 1098986069003108400) (lf 5838921751)) (node (lf 3825541145) (lf 7600842270470639566876) (lf 3825541145) (lf 3825541145)) (node (lf 8389402717) (lf 990868890211549196) (lf 8389402717) (lf 8389402717)) (node (lf 8658034785) (lf 9002677717688710758412) (lf 8658034785) (lf 8658034785))) (node (node (lf 778263) (lf 1135023667417153620) (lf 9003002001051137835064) (lf 778263)) (node (lf 1728707) (lf 8043735271623384268840) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 105015708942384) (lf 7047258149) (lf 7047258149)) (node (lf 3440955) (lf 828743699055018004) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 108856349163556) (lf 7305658333200028598407)) (node (lf 127555698237606) (lf 954842291477479440) (lf 127555698237606) (lf 127555698237606)) (node (lf 7583965257) (lf 1008922871206674504) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132323012656) (lf 134153237332048) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 44533509398537) (lf 878297595318222876) (lf 9002857875967457067046) (lf 44533509398537)) (node (lf 4094107685) (lf 981884780365135896) (lf 4094107685) (lf 4094107685)) (node (lf 12618104422856248573974) (lf 105014769737770) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 801715505831755784) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 954870335869190202) (lf 6936804531906789441586) (lf 10537361555)) (node (lf 11585104750433446281258) (lf 1080949679992668188) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053717661) (lf 882786897200971796) (lf 139103053717661) (lf 139103053717661)) (node (lf 3482023) (lf 801717702841729036) (lf 3482023) (lf 3482023))) (node (node (lf 2214830097) (lf 123158389522528) (lf 1044938474622943292) (lf 2214830097)) (node (lf 127008023109831) (lf 1080956277599633448) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 882803389875388466) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 846758097833033748) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 8117396136133673811988) (lf 1597573)) (node (lf 1368103) (lf 79172890460176) (lf 8560280149878373056580) (lf 1368103)) (node (lf 129207314800843) (lf 9298086850338686091310) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 1098983324787834936) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033271307) (lf 837759150552727568) (lf 1044936275599491108) (lf 5033271307)) (node (lf 1433647) (lf 8043744265628499492880) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 8043735292514105196622) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867123) (lf 6124985639985762959368) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 783718705078321192) (lf 882798990822244394) (lf 10134659219)) (node (lf 11437512781245968695334) (lf 1135020364117164056) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 67626072694811) (lf 882810539452432392) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056891) (lf 8117450172732132589576) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 123158389325896) (lf 9003056040948131495986) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 6862972514117985091624) (lf 8389107771) (lf 8389107771)) (node (lf 17248821469) (lf 107764957872164) (lf 17248821469) (lf 17248821469)) (node (lf 3359007) (lf 846753701128798220) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 891794095449096212) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7895963147455695224848) (lf 8560280153176907939914) (lf 8486322024707295297670)) (node (lf 6241689613) (lf 981884780365283382) (lf 6241689613) (lf 6241689613)) (node (lf 1974507) (lf 107764957970500) (lf 1974507) (lf 1974507))) (node (node (lf 9731940491) (lf 107212048367632) (lf 111056043720740) (lf 9731940491)) (node (lf 7583703087) (lf 783712100156669976) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 9298167932724164952142) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 828737101985251336) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 963865988708352046) (lf 882808885621522480) (lf 117108525670547)) (node (lf 466999) (lf 6862945485923151052828) (lf 466999) (lf 466999)) (node (lf 6510321755) (lf 76972189679628) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 8560280116893024223240) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 1080977173353726030) (lf 9002902921859335503928) (lf 8117414157133615939732)) (node (lf 1441184869865881632) (lf 9297996775047603634216) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1990887) (lf 860288695038050342) (lf 1990887) (lf 1990887)) (node (lf 3195179) (lf 945832893065330700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617368583) (lf 3539313) (lf 846767993437601828) (lf 2617368583)) (node (lf 57728185999397) (lf 819734301850910736) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 9298140900131284402234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 111063492853834) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 116561319460888) (lf 882796790993518630) (lf 13892706443)) (node (lf 1089973376418857106) (lf 1134999473395925016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832804037) (lf 8855446079352376918102) (lf 14832804037) (lf 14832804037)) (node (lf 8389615723) (lf 8117333079141820743688) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 954870335600754742) (lf 111056043720752) (lf 14429642887)) (node (lf 12416630952) (lf 783712105122873372) (lf 12416630952) (lf 12416630952)) (node (lf 6241820701) (lf 1098955282677751820) (lf 6241820701) (lf 6241820701)) (node (lf 1056865) (lf 846753699786424332) (lf 1056865) (lf 1056865))) (node (node (lf 1319055) (lf 1080981571400237142) (lf 882808886426894396) (lf 1319055)) (node (lf 125358554259650) (lf 9298113868637915480104) (lf 125358554259650) (lf 125358554259650)) (node (lf 1908965) (lf 107758515421232) (lf 1908965) (lf 1908965)) (node (lf 3375425) (lf 909808493555646484) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 120952453464100) (lf 40134926082057)) (node (lf 1400875) (lf 1080943082922901520) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 981902372551442504) (lf 7583965201) (lf 7583965201)) (node (lf 17248952553) (lf 1098993770618060882) (lf 17248952553) (lf 17248952553))) (node (node (lf 82209907429036952849072140) (lf 89620667236380) (lf 8560181054193896308774) (lf 82209907429036952849072140)) (node (lf 7852204069) (lf 102259413696536) (lf 7852204069) (lf 7852204069)) (node (lf 16577650887) (lf 107764958093380) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227619388) (lf 6936804508817045258248) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 7231970451485188653106) (lf 12550627475)) (node (lf 103916399648923) (lf 8043708243428550230044) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135028616763703452) (lf 105013293219860) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293449) (lf 909804095509233676) (lf 3293449) (lf 3293449))) (node (node (lf 270361) (lf 131954482544752) (lf 9003002003250161090620) (lf 270361)) (node (lf 1035941177349128326) (lf 819750797746552878) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 97862910869554) (lf 16577781959) (lf 16577781959)) (node (lf 3244363) (lf 945837291111579668) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 7305757411287486660628) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 702640711539064848) (lf 7748542346939895201862) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 9298113871936450363438) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 105015977574460) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 927848735286345744) (lf 103359462211620) (lf 11476770955)) (node (lf 61026049810471) (lf 9298122862643030704144) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 9298113889528636407886) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389566549) (lf 6789068426640514777096) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 846774590507466800) (lf 12013723795)) (node (lf 101717107957911) (lf 116556286296088) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 105012487913480) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 891787498379329544) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 131954482479176) (lf 846777890384609336) (lf 121506572230797)) (node (lf 8389107741) (lf 8855220874082240544808) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 111063492804644) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 882782498147827724) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 7748542319452104507412) (lf 4630683653)) (node (lf 22542605918217) (lf 756683910288834576) (lf 1098993765584617552) (lf 22542605918217)) (node (lf 61028331806791) (lf 8265069186607118663734) (lf 61028331806791) (lf 61028331806791)) (node (lf 2072817) (lf 990899676537126980) (lf 2072817) (lf 2072817))) (node (node (lf 10537279629) (lf 107212852920344) (lf 115454224498724) (lf 10537279629)) (node (lf 7583703057) (lf 1080949679992307736) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045589) (lf 8855401042256591503444) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 909801896485879816) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558702747794) (lf 1008901984982138926) (lf 1044938474622779440) (lf 116558702747794)) (node (lf 3825655833) (lf 7895963154052764991516) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605909) (lf 882810539720867852) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 666609713886167052) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 1135020368882270286) (lf 9002920936257845018680) (lf 270363)) (node (lf 1441222253261226016) (lf 981877083783888936) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1925315) (lf 1098969576328912934) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 9002956940865608237068) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 990883183660941348) (lf 10134560903)) (node (lf 57727649128457) (lf 837748700360425488) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465169) (lf 963883575726948424) (lf 5436465169) (lf 5436465169)) (node (lf 16040714415) (lf 990902975072010314) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 123158389325848) (lf 1098969576328527910) (lf 7600842263877932630150)) (node (lf 3825623061) (lf 954858784151683096) (lf 3825623061) (lf 3825623061)) (node (lf 14295802005) (lf 9298167939321234718810) (lf 14295802005) (lf 14295802005)) (node (lf 16980599027) (lf 846751500763267080) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 1080963977066709046) (lf 115454224498736) (lf 10330428900450345598996)) (node (lf 12416630952) (lf 8264979100320919928860) (lf 12416630952) (lf 12416630952)) (node (lf 139103322218715) (lf 747678908379611156) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304157569248) (lf 945832893064970252) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1564827) (lf 1008926176385433690) (lf 891816085681651772) (lf 1564827)) (node (lf 1630279) (lf 9298122875837170237480) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 115461539381296) (lf 1876165) (lf 1876165)) (node (lf 3506497) (lf 1098959680723779604) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 846774590507466788) (lf 79791760605869320014209030)) (node (lf 12550791339) (lf 7896134284241535614992) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 1135024762163740744) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 1098999268176199772) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 954870333855924252) (lf 8560280133385698639910) (lf 88520417976457)) (node (lf 7852236821) (lf 117653516124184) (lf 7852236821) (lf 7852236821)) (node (lf 9076798001593970114710) (lf 860264503768612872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824769596) (lf 8117396129536604045320) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698373275) (lf 107214866939962) (lf 9002857882564526833714) (lf 14698373275)) (node (lf 138001260109995) (lf 8855392004271011168284) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 990873288258060308) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 1044912086343614476) (lf 3457297) (lf 3457297))) (node (node (lf 794657) (lf 702640708586242064) (lf 9002902928456405270596) (lf 794657)) (node (lf 57729259987013) (lf 837765196256067630) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1098983324385181746) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 6936777493816350752788) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p37118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5a145c21105150fee1e583fa87ef0f2c1fb43f387960fca1fac3cb07e9107e1e6841e88430f3421044a9879e12a2299c5870a6514be2c3852e8a5b161c29645318b0e14c293dc3cd24f5166e2c2859aa59b084c96652b9875e4ae29bec04b25394aa610792a889cf0134273537b8caa19e29bcc10900ca08ca9bbc15f26eb20cc3c3c8610f0d4dce08e81428a4314840f45371807e0f529b7c4e10d514db62db86a68f6721843d9481d907220723e3c8610f8d4dae03281e8a6d309fc1c1536782e606ca9b2c4db01214d8e31a863b0b8d4d860be813e8dbf084c37286df05b14d7e06c80d500550f561e083d4a6bb15f43ab8590a4e705ec939532ba6562b1c19f8ba4a6570d3c995535b8dc6159c38a44a7879e129a9acc3b101a24aaa9abc1f1072205a40c85355897248429a9c17d26a303340f4534f8bae18629a6c1f3269720ec0c887958fc61e5299cc1ff26714d260b686dd090a146a9a3c6e5070916562be859487bb011c1ee53458be218629a1c6510c9e171a9a0c83310bf218442f533f8afa07cc2a68590a67b413c90c84b72491129e34884a6a67705c405c81b2a3eb40a48fa84b723b945a68a78ffb096e45a2253c127094d4ce62be87570b224b5c1de5337879a18cc2e34387875a0e1a3ddc7d50f754cd608e84a8a66717e42fa874098a309fc1c24b8197020e446285331879e0474253532f8dca0e1a996c3cf094d4cae19e8aea908f211c3bbc82d0eed45761988155011945561e585ef07ed10f68aa915d087a45927d5cfab1f6a10f47de5329a3fe481c21e920ea64f083c2f88230a64b031c1514389875a0e22991c3ad0dca0e22990c17303714c7e3a2869b0df14c7610080bf020d0abe1d882aea63717343064279841a025413c53198556196632e86590b8d4c5e106809504f94c5620685cd07a94c4e21a84330852480a988cc0d056a29e2987d30f1dba03a47b8530f81da03bc745530d875a1a0c343838aa617083404c827c8fd720b43f553098bba1c3c35353078e224c1626c86a89e2f3ccc79c84b51e2d4c0e2da85b70de14a262fd9288a60304d40c844538b0a034c22942a18c920ae406382a0909b21bc438884ca5ff034408352fd8e960eea97dc57d0ea611fc2c952f9817e02e43f9806500554b9e10292e68217026413d41058216075c08252f781a6040a3b9c7730fcd4bd618e9288a5e700ac94882cd065d4bc60ba817108394bbe2c49293005605bc0f452ed8fae1ef643d87bca5d707640f38102a5d320c43c7c8710f1d1b8637086df0b8d4b9e0688108a5cb41cc86c823f1dc908ce1078232a5c7028420f5289841e4a22970c6e70b8d4a7e2c580dd253d4b7e0508420a5bb1b9c24b852ea5b7034408252d98afa07fc96a859325af1f7c41bc839106d4b560ff83bea5a71b740b68370a5a30eb4376864f0e814b3e2c383ad0dde1d021edc04d07b54b36348812705a906f634086aa837706ec0e981bca59717a402d83eaa59308fc963c215258b01ec961c7a10ee721ac3b952c1903221ec3c252bf84b2085295ec7630fc94aee1298214a5731b040ac832ea56f19dc33a8740a56b1a3c37782d6a56707cc0e885910f2e21ec41752b182c61b3c957c78910722192956c4e101214aae32a82ae828b052c35a831b0d9e1f1443d885a827f1b8c2974091828a004c09f408f8122003c04752a5879a4a92954c5f104ce0c8c0348234a54f4a8409d52a58c6602ac20f52a38b8e19843418740a543046408b81e8a53f197c22942ad87620ab2929c58b0cbe115a3f9c199034602e40f48117041e030c01581990346494a3d8c58b08a51db63b687b08fdf20b43f947638ec61fba002c0050002179c10e480f8fde21a442144e78792139a3dac8690f691d9e3b3880e800f001c00088458bca0fa23b2c76510891fc63b287f0901b0f2426f83d88fef1fdc42c880c8f5721ac3d544e78bc2139a94ec3c90bb60f6a273c4e707b90aa61d882a8a5371eac43587b6a533137c94bc3c907b91ea643487a8a52b0f241ed477f906a214c3bf529382a6055c015529182aa0544015528f8dc605d4297528d818e0ad407c528b8bae19e2944c06d04694a1e3e6887b10d94a1632484730ea615fc0fe85930edf20d43b788510cdd4a0e08d82d48d5f020c042802a8d531abc2d786a8975b0d2419b834517594a061a48337068e2bd293fc1d503b606e293ed27d235a10b48dd527d885e10dc8d3527b82e205d4210527983ae07740dc5277897612bc8e65275863a0d6a10ac209042949be10785b7059608da8b7d26724de45ba92cd25924ea0b6c1779086a4eb45e416e909ea4df49bc85282dd22fd49ce398872b050a0e22933d26705e60b6c177908ca4cb499417982ef20f549c6398872b02e60e1a937c2e105ee41fa92bd257128a0ad4459526da0d60bac88f526b879a0f248ee91e9085647da8b7d26722dd49a608d802b0b860b5a933d26705ce0bf483e5267a1320b8c8ba4a45856e0afc5225265a0d20bf489a516fa11e45bc17591a2a4c7496c92f9261991211d453b525f88da11c422c8a82a4bb0d1c1a488e6a4b711bc239845d18c549668b9909505c6467a92bc2b7057e224292ac06524a701a40f45251856e0afc5294e898092050a01bc0371d1200bc0198f3c9d1300dc74a80391d0d00de0188037007a3a22927c1ff0775) (ReplayFast.packedGroup 6 0xf62a41c7870fb60efaa40c205277151fe0ba856103714eb60ff93aca8fb046c0a0547b82fe0e1aa3cc3d3026240b2a31c28528c551de7978ec104823b3aa3ac823106151ce3ea851ca8e30ef4a37c19328db1e4c3ef546b8c8e03243c1546987a6475aa33c73527c9519640c882f0b29518e164802aa8c305bc0b886aea8bf09fc99152ef81764bbaa2ec16f02e200aaa2dc7530ede164aa2cc32705a91ff641187fca8af212c337545582e64c8aa29c16f026e06daa28c59526ea0592a27c6db07261beaa26c11d099a0502a25cf7d1eea10ac7bb54498d721d02a23c413288b193422154438dd20e1ca20c68b0e8150fe306943d8eca1e82a1dc063011150e6a1c8437085e4512a1cd14b085a456aa1bc6ed071150d613f93e503ba4c8aa19c1690722064aa18c39f0e960ef2a17c0c70c921e0aa16c5530e92164aa15c27f0e561cbc1c481dd27c950a69f294278e6a0e22a12c75d0b35508e1e99200a84307fc3ab8594a83f1d2ca0ed4190779506e42c87d8a8334e143ec541784d23a3aa0ac2210662078c95554138aca140aa08c81b09dd4e7e3ad939ea81f07f403a940d8b2a4dd40b1540b8eb60814a04c7130b35501e02583d8839307249f654058f4e1fb2a01c3d308264802a00c6dd082614729ffc085017a04129fec3bb2742058a9fdd29106614fe60658444a7ef1bbc29953f5852604129f9c63d0b8d4fc605e80b700554fbe02480c2a7db0ef49db80f6a7d31ba49f453eb819e04229f4c177059e0e2a9f1c649056e4f8a9f3c0d127cb09fc15653e3a7864f8642b866ea7bf1bec3cac79510ed4f7610293db81a604229ecc6db0df54f5e0b6851ca7ab034498e53d380c208ca9e8c5f104654f3e2ef83d6a79b05340b153958ca6034c33c928b272a11529e5c1750a614f263238442a78f17ec1fc53c583ba040a42ac6d90a391c6e3ea88748ce72154337466d8ce61c6c33653c383e24eea9e0d3b3277f1f7c41b8594a77b07cc2a893aca7771d541de53b981a6041a9dbc7810fbd4ed606882aca73f15b49cf53b38eae0ef29d8d2e903254ebe0689398a75b1d5c1de93aba5ae164a9d4c5d90c314e9e4288670a74b452c2198f7c90af1f8442b53a3840a166a42ac8550b294e863c487dea73f080c2cd539d88260f8490e4855906e21529cdc0d104fe4e6632a82aca72f197c15642a38c9a0a8a9cac5ef0c314e4e2ed83d6a7231d9c3f4538f8db2146a9c6c42d21554e2e9c086fb271321644185387849a41e29c2c8590df54e0e3ef9369906e4d723ddc6d90df51e6e3dd879aa6a7017402f81e8a693175c30a531983a220fa3c1c0f70cde1e0c42b53158ca6115297cc019010d4bce3298678a59341b42e8907aa5771d24959c55327014a3625a8ff0a50b19541555269824e1a4416b515d801e006c0a14c5190b21bfa440c0af020921fe02492f890fb0ebc979487b8afa4aca43cc537250921c61d7915c90df0ec498c486b80664b222c8c74f0b2105161a1814490d3084c9344861875a4da2429c58726a521162bf9348907300d498a482d87623142085c623021520a61e18844882b173c95d427d841a09f213dc20d04f50f161e284148fc707ec94645938afa164a1f2c3c307c90fae1e183ea843f082c10f421d8416087210dc20b0435122e1e3848a87cf0f0c1f343e987860fa21f6c3c307d9121e1e38486891f0f1c2474489878e122228ec57f0a39110e2c184428f331f8c3cc47e18fc61f823e9c7e30fa51f2e3f187ca8f171f8c3c547838fc61e0a0e8c83903a1205e41c88168f2720e43c947f990721fe2401c83910051f5641c88288f0320e43c0478990721e22006c7d500191e9e3ea87a68ef31f543bc4769905a1da23bec82d0ef92046416881090a3214c428480190a6200240ac86110291f0e43087c29037218440d485990e221ba411c871104520f643d883c8ed721ec3b5482190f6208240cc87b10311fee43d87fa8f9b21ec3e647c590f61f12403c859100d1efe42c87be8ef721643bd480590d620123cec8690f391d864348760901321a4404472991021ca2420c87d0e5120fe43f8728907b21e439445a9907e16a23cec83d0b511e6e42085a883a31e6c0e847998f3a07423cbc79903a11dae3cb81d0801b1dac00647698ed200323b0c7610019146e2bf851a89db160427644ef8b0213ba220c583088111162c18444891b0f1c24653818afa16422c7c57d0b1d4d862c39360a6bb07fc9ae5347875a4d1a1eec3c907b904fe2c3813ea66f084499b532f875a4cba99ac3cf26694bd62fd92f4a5f707f497d52d58eae4b52985c62326154bc61e692f0a5bf0f3496f52b584264ad2971c3cd25c54b2e1e192ca87b70f241ed52dd8b0e4b72955c3b125554dfe0259294a533176c94c528f8ace4a3a406c04d10190aae1d882aa85630ec415844578b16115a295c5870a550f661e483d887af0f241eb4423879a108a20ec3cd0839106e1e6841aa507084c94144518b161142227c58b089d11562c58454865b0ebc1964331875e0cc2199c3af0665128e1e784a287170eb41c54385875a0e121c1c3ad070508d610782348463083c1184237841e08da168c21305a10b5610982d489570f3c25544a5879e1292117c20f045d0fe61e583f889ff162427f432b875e0caa197c3af065d0b6610982d885a7084c16942d78426)) (q (ReplayFast.packedGroup 6 0xb8c17482dd1a1e1f9c2ee8df91be20a3c14982150f4a1df43f58e531a4a018411b85b726113496abe8d251a36340c1ff8e17095a0f52729c3ad0756060472981b12ab2384e70984371a75394e6978d611ac6039c04a80b29c2f0ebc1d886ad0b6e08dc701c00f003605026fcc70f1be355647014d9b84ca55023f3cd0f008255f47298e831c56361470b85e507fe56041328d2900aa1f9c1ea84ad012206c40d68e7f086e3552687c2392a8208e41d78d0f06ae3852687c25304b2343a689d2c32afa37fc6cd8dfd1be208e412c95411a2537c6020821507fe17743d287eb07aa12b435586a90d0a1c346fc84af1bf537a602092c32afa0bac17b8de91be237f41ff9581047208543d287a10fd61d941ea869d263556061d78358aaff365c1758deca5870eb41d783b11be70b4c16885b7003608da6cdc3ad075e366a6cfc3ad075e39146c48dec9b3737c46c48e529ae3027c1454d07875a0ec4502c63301560a2a3f3c3af0fda1f9c3bc876500fa18341a6835b1c2d043e2ef8d5d1be60f5c087929489574b0c10a43eb8b06032c0e8422f86822812087d57d075a0ebc1d8800f0022004c016804d008e012c1178237047216d42db85e30be20b64ac2810f1ae2366c1748df0821f35dc1d683af05b2043c68382e91a25043e1d683af05b255fc2108d9f085e025cac4810f080e135c73d410f841201541e183ad075e0b64ac087630ec20fac088810f09d612ac6fc558989ae36a2ac3c79f0ec620a2ac1c095022a560c10a481190221e92ac0c79f042a0ba42e78dfc9be756041eb4d9f9ae6367c1748df2ab0b34bc69c82e91a65560e3b487a4ab03079c39f957d08aa1cc40ec9295008e012c975925f29a7135c2cd525fa9a6497c631845f14e9134e39b81df09a6138c297557f8e6e077c26484d70a5d55f61d783b12af717ec0368236aaf318a496f5577811255d600c80c287cb17941f255738a3e4b7aab8c4f12adf018c1fc556d8bc20f5aab5c4d707b155a634286a4aacf0eb41d781270d220b62ab2c6290c85558e2ed9542a533013494c4d898d0e0b4a6aecd5d1b1155862728db7835e02426dac021028135766ae8db505ba55646db555f895a0f5aaaec5d90d55556e0229546aab30ebc1ad5557835e3a22aaac7130755554e1389551808e553e2ef9294aa9b101c2f2805507d54c6e1ff85e526354cc62789330aa9713c42f783f8aa9319fc08a848aaa8f04740a04dbd8bc213741ee4d5d875a0ebc16994b50d0e35741808dbcaa8b16dc9a75543808e4a52aa0c3af076254fe030822ea9871924a61553d873a4bf2a9dc6db107954e63e287d6a7db1d540fd82bf27d95016a028214aa6f16dc1fb9532aa6b084410782aaaa67127c27f5531890a104c29e9232a8831a3ca20552f8d6a0b1419d8316aa5b404c8e383012129525e015935f292d21e615c8878aa5702c40f78192aa5317849bf55278eba4e8aa92c6a10d461962a91c2ad055e0a0c11285c6aa4318ac321544581965112a8fc6b3029a13ba9c4c5390db21d240f9942d07424e22a8ec17f0dde14baa59c7492965546e06680cf005554669db83beaa2f05a4a8ac6db06e14c8e1d29322aa271afc19955118a6e104c22d922caa1f1d5c0fe847b0b2954360a686b309d9542e3e387ceaa13156c9ef550784aa41e2a82c5d507a94f7e1cc93deaa07540ca82909704a244caa82c25f04b241a2a81cedd1e02094c75b5501906620d442f885129ff1b3c3928668a9fb165418d87cb10754ec69d89380a9e70d0ca79431b8686052c35a831aa9f718045f954f982b213faa7bc1f902c553d635986caa9e7052ca0654f182de06ca092c125024207a2a77c4910a152e2e2a785510a6e2e2aa76c045027953ae2a785510a922e0aa74c01100320232a06c74f03f25032a73c1f7073a1d2ca72c347077550763a586d90a865072a71c3ad02e607a2a70c5610b35537e0b98388a9bb5374a6f8c8f08d6319aa6fc46508fa32e2a6ecaaf150e118c53c54db8e561ba4376928b0b8d51669379458a9b3197c06e8454a94f053ca5354d7a96a45baa2ac3a728a94ece0ff93b2a9ab534c55584711915534e22d847508da29b2997c173265d534634386aaa8d715b41019320854307ec15087550f7a1f5c1df545f82d615049805457907a515a30dc61b0b56187207bc77f01ed1f260b9945e8f2f1d4c0fe946a8f23053c35b81d10f920c62071c16903de1e440c780e301ce1e5c3c3815c8f231e443c687870ed603940ae54cf8bba1a9aa55c65f2955533615481e30665532e03a8162a9930644a63c1c702b9531609781ed0321530e15c866ea93352640c854c185d63baaa5fc045011152f60a8832aa977200441a54b982de04dc0da54b7858a0dc2a58c14f296152d608d82d0a9674e049c4d3890df152c62c086b7058a0c643e5872886bb12ac274422b855e088c115835ca95f4d7c15754ad879e0f3429654ab81ba0abaa54c6872611529e35b8318a823006c09d47ffa8221ffaa52c87d0b8d528e0bc81e8a9431cac397949f8a6252760ee87b0a9371e540c954998f261f429efc1690db64f7c0c9549785020ab228dc16b0a3552560ee8530a927088415582a90e72078c198549184fe4e5e06e9396a91f080ca12548da5420502a21c3ad2885522e0229353005552269c49380a90f07740845485808e) (q (ReplayFast.packedGroup 6 0x14c126821ca57f173c95f559f8b9e0852acec3c7096a20e29c1c1ff0eae4e0c1df559b9006110aaccc0610119565e02683d8ab2b1a1cac9c11b05ad35c66b883baab2316242c58e96ab1f177c9bf55898bbe51c626b83d6a89702ac3198422a8731a1c16b540f88e62c4a9e3c85f0d9d4f1642c86f6a74f506c37b52b5809a137c0a04f398eaa0ee2795d3a70fb93b660ff87570db214e41ce953d1d7f506c37c4eb5805e039c755c4ab01013a9e14c821c9d4b1c3427286a89d3b1c342b84e9b8b0a16242854e998c52106a74bc06307e93a563a486fe8393156c23b80b103de1d1c1cf82bf039251c2746c6b3029a1d441a983bf0fb61e1c40d885f02c634b627784070d9d34a6377817f07111ee6a1c944a8f37153c365934127011da6107826e8c3f01b49e345a78afa152c34c8591091b4d04365437583a64f12104c047279e082426b8ec3086a3b02104c5a70602082210cc05b043908262d38047009a18742d38047009a082417b8e9e8413004402680470412187c2d385d30cfa4f3c256802d0026003c10c82150f3e2024246850f08423a9c2888374843308e43b4940f04311da62db82d5063a086610c8e968c3f4f3c02680470222135c75584351d510f8ea8e852f02ea0eaa104d3cf008e0134314820902223a9c217837589ae3aaa10cc23b1d3508269e785a70c5216f430f867d095a011c026802d0026003c1e38d291d2a3a9c10485d3012e0f8c3cf861d05fa0bdc16b82d51d423a7c1b18375063a3a6474b9317042a1e6c3dc82190ed10f8e2da861f078e20243ce8761091613ac1f18ea49a53169c9e78301008e18a475f842f09ae3b0a30ec61d05d60bb474a461d9d3a0c0475a45a7808e3a347958ec7009a3abc08893cf095a004c00886290842143c30e87b5101212346b385a70cf63bd417d8f0f051e3b6498b836305ad18769e78011008e3a3479586290842143c7638209009a3abc0888d291a5a12b42ef802d002a004c00783c9078e1e7c17482fb1dea3c3c95a828f2b12187476c8f3b0b4202542468813001a563c2e3868b1dab4adc3094e8d808e4f3c2178f388c3b0ba477a8d291a5a562410a8f3b0472187433a867728823bac746823b1da93ce626b8f38ab1f17c42f78ed500b63c9a752c3f91d495636371852aab171af42e355898b9e085417482f50472090477a8f031daa0c7474685b704695616314841eaaef16d411955678c661082a5ad43d042951ae0ba853287d31794203805507d1503e18e82348c1b1794203860c9d1b0bd416a831d1e0539de18e82d49c571b04a7c4ded8032107a6f5c3a728d536c601c80331d19367e142817b07051eb610e82c10f7e1eb26c8cd3905ba36426cac23b04293646aac8d3a9b17147c99a4d7b88da503a6bbc3bb1ae71e443654d2f8e1e1aa2692cd25043600241498d3905d234ba6b8c76b0fad35b634286aa9ad307c4a384d67822a19fc2464d25843600246928deb05d235a26b2c2e31a71349610d80091a4935860048d5985c637b2692c2fb05c63592681c5dd0d592fde3a886cb077e1e463f088668437002410d8d2485b71d441df421b9b2234cc028830b075e0ec416d8d95051a362c6c6829906922fda004c0091a660eb41d794b505a61a1c1498db11ab20bfc6ca420b8f520872004c2c3001217542e98d9e801335dc6e58d6d001239dc6b68dcb1aee00241808d2e8013002418082fb1b120a4c7154113808655da072c0130042030a004c3ad075e360416995671af656146c48d850cfa12d41618d630b7a35c46b085af0b6e359c675804100a2082c11d8299042a1e7c3d187b50f5220243df810b1ae64b7c30986190a1e198c135848d090e0b046818009022607ec0728791043556161498d690766358a961c1e703b2041a73bcd891aa9398e20592c29b130eb41d78d889b970eb41d794b49ae30eb41d88d709aef0eb41d794b51ada559c1d683af1b9635ec6bb84b51b1236126bbc0411aee0f543f687a7082a358a6bbc4091aed372e6b6804100a2179cab383ad075e0ec418082d105a60434010867b0b7a1a1c1458d551b9639dc25b8e63082a3792731c3c100a2082c3cf88090f3a1234311850f2af2398a6b6c2c3075a0ebca5a8d9f060235b2ac1c3ad076218ac6b8557f8bca55fa423c07b108e182aabfc4032a83199c3054cff99fe00d40178d3e99ff345c01d8cfe9abb179430543c38d0a4cb2087c3ad076239fa028cd5d021e01441e14c3d867e0d4c61e405180a20ebc940530b812a025c6e18d071c653926200840b1c914b0e01a83d50ee601ea73fc2950c560a2a729c7132ac901461d783b1264e099c70283af07624c9c1338dcf04d234546c98041047255f470384010be208dc02885d5042a1e943bb807b01de38323cdc6230f364c2a1e1c10f0786391672285cf0b9a365a722ce410baa36b21e1c10f0786357271dc5b50c85385e2ee86a51bf316f43214df1829a53d46f4d2af02bd366e31492e29a27177438686a49a1f138435647e78b7a1a9a1e1d57d075a4b0c3f38e2f1b2e37b4abf83c304120b8c17482dd1c8a38646878d6d1c0a17743878d9b1c2e0eac68b84d5035a0a3c01980551c7634fcac18dc28fcf1f9c9618d911a263496aac8d929a270eb417082df05b636c46ac8d950e1e0eac0d881ad1b5210dc69947e7875e0ec40208de91a26) (ReplayFast.packedGroup 6 0x3cbab4bc60103fe5a5ab58c7572756493ab57c3e10d6613bab56c85910b95aae0fc94fcad531d4c2ca50018ea6163a7ead0011fa95a9e2af8530ad4b09c4110835b04e95a8e1cd963ca14f103420390a6ad433b04855840d21855a7e3009696ad3b1184b1e569b86fa07a2b4cc6b506861b3ab4bc753106a1652b4ac5550dfd3aae0198eaaab5307dc097839b2b520582b47c0fd010a020c2d985b10b5a16ac39f873d0e72198411b968f0d5e4a441979693824607a2b47c0d32d1d5a4662887d8ad1f0274050858b2cb61142b46d68104e153bea77850c87db17a41f6477f8efe0852b45c033257e101c02a92c4ad13058c95786caad0f056419856858f0e0582ad8c4db2b61082e105879eac4f006c044477fac4e1e7a079c1fd0b2a1dfc07942198bd20862b41c2d5070d5a06110835aacff46a477e8401236559f60f8839f25f9526e1b091ae8c3b208c3ec41c182d6526c3dd41bf8c3a3abc1748ef4832b06540df819682cb00f410a416182ca07040b054c983de154ca1692e9106620c407387870f1e5322b3dc1c703214ba62a9942d25d2065ab3cc3f701b20aa2b3bd66300da197caf0567589d6142a85ac5ad0b564bfc85a56738a1a142c26384feace305dc3574a5d84ba090c83043398ea2420a117c339069a08ba19cca5d0672285ab37c35317dd59b6b368f01048e3b2ab36c25f048a43aab1cc33717554ff612d82431d6142d6b1c8106a10707dc9fe4fd5a16a3f541769082acd7017c27f5669958e04bc59c5667992232245b785532c6d59960bf838aacc701b411956619d62091c76255b7ab6e2f0a763c61d1d8d0c6e3a881f70635597e0fb93c6a1633b0485890aaacbb1a6ca7a4f279e4e3cec1ff8f1aacb701ac27c83f8acb30ddc16b565783f21ad40a5874f0b2a20ccb2ac7870f8e217cb2a55b5806256d2b2ad5fb02be0bb4365430782661a7418356538e8a1a6c365565180c2017c19952cb9eba039c760529b8e9e07e42ca5093a18a0b8484347efa122424c75b421da53608723d7c7af0fde4b2ab27c06d07ed593610381e8ac370044b0d55399d8e100485a50b1880242c218dc31b2a720eea849c4012125592e2648e2a9cc703bc73153c787764f1c3ed564983ee58d2b23c7e1077559169bb8594ac8707fc2079634ac83057cb1fc1c7031d58f60ff9634ac4f1ed40854863ac4e218ab1dc1e3020158e60698660ac6f4d7496b924eac6b1d5c9df924eac67088419856318b160344330562f89b21432b16c6b50d9d58ae0319154a6834d042ca484f90be213ab14c0d1055120d641a962790a219a2b12c349068e2cc2b11cbef06a62b4ab10c69b0692468ab0fc2a70cc158761008108ac37006404455b580a65684ada807aac3308040d9561780c60fdab0ac2b90c1521fe107887ea83b1d2ca0e5497aa6a525aa91c6592a4551460fc9450a9b71cd4a6d422b81b208aaa17c2b9285d21f62e1887c9e3f07ec78f4d918012364275ac2511d69169e3a285a6a8b301a4a2c479788d61e5a9f1c75527c557962f595e4abab07ccaea40f783fa03da9b8c5cd26e10a8615f82a0a88f032ca23540182da50022c8c57d0b2157fe13495fea3fb05548fe54f98d8253e295fc033257d36c60208db0aa671ae4a9955178732545a998c4cd26611f261d287c8a9c3080ca70543183e250c2a3fc20328fd50b60f9942c90730f0441c410b841a042a927c757249d584e0699314a51f161c947561183a60774083560f88be03240fd92fd276e03cab06c4030812429ab05c8cd08b22342b04c1730715581ea81824f04ba3b12b02c51f0841580e9508142ac0301140a055ff8bb24d12afec5eb0bda1d02af9c5652be557ee35a8318abf30e8cafbc27f1a5157d62b0948eabe71244af8c1750a5d57be39c87350d264d0aaf6c5b90b62184aaf5c06b07e957a60ed81d5036954de00d81532a6d579e3168422abcb18942eb85c6abc709ac04755e18be60fdaa83c06703d14bb6236847108de2aa28fec22706613c9612d82612a0d3c7e15a83b725da4c9278cc201019e07a2788cf111e3247f42038f249e333c4478f8f1308063c62788cf1123fa57847924f119e3e3c42af0d1fd081e47ea792cf25241947f620591fcabbf0ffc20490b0abbb57741ff83fd248957769148409244d489691282e90602463a912d04905d6400a800d00105d60ba481d5001a0020c048c351fd881a10049124f25881e10148fe4f1f9e4a3cbc1ff8f1e9e4b10241fe8f24abb7510416b458b8b16034c0f455d983ee057aaebc20f079617ec37054f9899653e2aeac53b2701574e46c88db0b8d57460f881fb03ee27faae7c6330156159c21055cd8cf209c43288236ab97411486083012485572632b85c6a5f7166c0e981d70a621cd43d840f78572031c23f80f725f54b663ab92d8ab8f02a42928420a947161ca515473840a041aa0ec5430db21eeca0e8875037e51caa19c1f1286557161a0833f165d570e3a794f4ab834d7415e883b0fc24b52a32c74f03f25194a86537187fe4dc2adfc6870d4d5016a0283d4ab7b09fc99155bb88ba2f22adcc31d250556de5f48461179556d63d487708ef31de43fa55b3863a0b4aaa0c5cf04a65502ad8c1b1012156be3b192caab5b0d1cad5c15f2b534e841dd55a78042050a435c05310d5569608d813aab4700e420a55a18bce)))) (q (q (ReplayFast.packedGroup 6 0x16b433057c1856e2d4abd9c5332f655efe4d98459132d58861ce9620af7b07c41cd96bb28da063aa37c1f1073651bcb5d4b6187360e3c5b0574f8b725d3a5c9cb93056e5eee1cd839d16b12e4e1cd839d17255ea639f87350e7a1cbcbd457b98c5a107abdbcce3056e30b2bdac2b718115ece2ba84e8aa2f1ce4a8b57b18e7e1cf4bd7c09d013607a2bd6c00f0022037abd5c06707ed13b624184eca94f0b14a535647ac8e207abd4d333046d5baeb7587d6a90f074ca4357a786b609cab9cc35b04ca38ac0ac973906655e9610286510ca61ce4a399611020a078c06696172a2f13fc1e786530e7e1cf439c9343252654dca8b57a389b2131caf757a183ba0e2abadc3532eb55e7e0388880af3b17fcb6c579b8ad6549abccc5692a4d5d4e0ea9752af2f0d4c696579586a65d9a943d28727b15e4e24e95eeaf2304bc0f687450d365d92bc7c14706655e363508692aa17542c1b647958db2151c0b58794af1720743ef4de98d6605346f486cea9631b6c3a294b0af13157424b951caf0f119c57d5733ae6613faadac45b18c953f60fc96e71066217c3a7814b29fa56d4a795785866a0cb2ba0c5652e8159560a586b52ca95e0e29a84e8a99b0844107821329995e06107821306655dfe22c9478a8bf0e6ca2f577d8e7247f495c81592bc25ce427f577ba9ce511cbbcc8030fbd3b3e767825120b93f5623083e11faa1652a5dc5eb0c2d3f56a5d93f8837f48940df84051fa95aee0f8839b07755776aee96baaeef083c1365775893a1a4abb9c1fd08d21652b89c54b2e25508e22c9422aee316dc2de8660aedf07dc3a8953d0aaa0e74ba887d90e3e216498f576d825e0e6cb3d4d2d829a1acc0fb8751073e4bf484187db1036217c69648238b06500436e8822acf707b4b3d83baaed714cc952838aaed3056428453018aae07dc1cd95ab0776071c3ef879326015d9e09881f7073e156497e967b8fb61f7c3c387932cf51e560c88795263d5d960a586b52dd95d8e1a4953c8a9b1d5c1a3854caec3158c96e575f8322063c21a842f28895d7624e928eaeb71544b1b57598ab64d5ababc6a722dd0556197832d02aa08cab84c39d2e115d560f18108aea7078c083575186a6539c34d8d728a9b0e6c2a6479b8e8a1e6a431c74d0d36218c364479b83e61e6aba7c5bf0cc14dd69ba9380ae9b012409d574b841e084c196479b87421e6aba4c1ed270220cc41887870f1e59eeb3d815e8f37154c34d879a9047208c4205517aa3607a2a4cc3f71c554ddea8b839902d252629a5c5eb0c254cfe0a48601258b00cc96292be8a9b07e409793770a9a4cfc0e3934aab93196cae445198a32110ab57c1f52d5d5d1e3a286990d9558b60ac962d1c555d1639f873d2c055d0e1a395aaae83125caf852afa55e5762b9fd5370d5d5cf609a80b11e9d56ae0fb95aaae7704cc34e96ecac5b1a4419955ab825e0e6cad555b5ab6a58b2b9cc213079e1a442e35737808602329bbc1f902624ddc99f5465829a5194a7a84b92c895cd6859840121595cce249850c8da3084410796288d9b1b4438c86cc8e231c4435457318d661b3ab03d60704b6540ab97c3930db65cb634c86f8ae57037c0f4448d8e9e1a742a4848ca757153c1ce93ab25f95ca638f931ea22f0f4c8798299222d31d6649869d18e91ff6a0087fd288d5c9e29981db09fd5c960998b3c964f2c9c22c86b78196053e0a786b6ae47104c8f257218d361a7c60e56f18e8a5bc4368571f88b611b457d571d88225112b8dc21704dd5c6636d836eada7116c2368bb8a91352249ec55cd8212033cae64e958d363a52b24c7db0fb2217c42c96d28fff0d4cb2446b787c21adc3ff5717898e14cab8ac7c706315c2634d9708ae0f142cb83850cae270e74b1b571184a608ec769570f873e0ce2b86c74529ce0e7434d9690ae1747148d983ff23515c1626484feabbb577490d840323fd1236246858eae075c0cb8257098e8a153c0fc879ba9661c7c3cd5707892238aab82d0c3047643f274ac7451d294de69e993789d2b153c0fc8e94ae07094c123905cae03097c122825120c1593e788964f04e15a563a286992d295b4e34d96d2adff02c41cf960eadfb018404456f98eae07dcb7c56fb82620652b7cc54f0b2620ecb7bc7e129cd5bd62b393caad5f01d4b5756f3950e116453c56f1ad5a1bfa530ca6508b62982b77ca2708b62882b76cde90d955bae35a953aadd311d422f8c10adcf1d3c2ca43158f8a0c52b72c1b124490c563e6831505320dba974c1f5025e02c497456e382b20ccab70c533098e15e2974c3a125d13a56a448e94adbf053c27656dd825e04cc5bf56db8d364912adad5b52c895b660388270a69b4d342c956d7844209bab6ac74f17dd489691290c51fb20bb48434ec780aa55343bcc77900f506fe0df8ec6ada71bdc38f86ca9d1f3a3c7dd840d1f3d213e334884f0da15b461fe90acad9f11e4b4f56cd8f5e0862b65c7490a964e02b64c59b03a614ba3ffc7ff08895afeb5f8714ad8f577c86156c58402162ab57c14d2d5e4b069608162ad87154c1cf9636a81b1b14a0656c182961ad419c81630f0a1e243e288652bf60b9c36556bf8ad21422b5ec5350a615aeeaee920eabbf577c85556b985fe4312b57c14d2d5d5aceb59825f04a63b02b5bc14b2bf55ad6298852b02f24cb2b59d0c304a2) (q (ReplayFast.packedGroup 6 0x2c261a088c892c733940a380830e6a1cfc39e8739256e2c322b3c33f12c90c7e19f8962828f339404186450c4a051c18f8201017e42d49a895e12ee25d3cbe1978d28c25024a588b090e9e52945828ae516265fb40ff969d1faa0e341ce8b25037206cc5998e2b09a2159c99a54a5a9622c24a5297872d2d4d46bdb831f99ca189404280832d9e081485a93512ee25d3cbc686610bea5b6cb4f97c7040a1cbc18f980b052a5964a8d859b059255529a8d35104ca5a3ab67c1470c8a2c24a5881ff2d9e2c14bf6846d303258f2b67d6cf29495e1ebe2978716055f1623c846316215026321856d075206e20a3cce5028e42d4a04969f8c4a5f14b47d7c90ed2081404280830e7252049a8969f016e5a3c43e95c8a81333940a390b504ca4d44be1872f040a189432194092fe9596639f873d0e720ccc0f496932cb15fd63128ce5028e42d41329351040a5e34ba796db0cc25dc40428083052a602cbe3d7532a254d4610286250e5e034ca4093512d3e166c05b85b30c8615a4bb49820adb7021405b80fd252260829a8c2050c4a0214397865b01a65204b4f859b016e5b6cc1047ad80b61eb20a3cce52f9218940a380bf216a4d443b4975304020214041873f0e7a1ce419797c501a6162ca71969302e221f416b5351a16a33940a380bf2ea6099405f8625010a020c39f873926a20ccc14a821307525f1cbe18642af8f08042c586430b62518285acce52f92020c586c35b303d051ebe38ce5216a5f243128085010601c439f87350e7a1cbc39c87512fda5fe43209825302e601c3b498272fea2d8419c8147029a0cbc19897c526666034c1183cb161a275ac06d69f2fc55fd6be48769010a020c39c83a52fea5d4c197980d0529609e041981faf5209bac03c35b04ca19043128085010601c439c981f16c2601c19c9753029a0cccc1183cb0b725ce44eb5825ab525f52c11d26900e25d4c5b0873906720534c1195e109fe5a746525823a4d2084c32095432b921a1c166813b30461c4c274850cb0472d8439a872f0e2a14d4b1b580780e202dc07f80fd2d3e601cc10c73f0e7a1ce419997cd03d1607e04280830e720e94bfa82952ea60844199980dad3e518abfccce5216a5fb4be3875100e22e4cbfc981708da1ffabfcd7f92fa95fd639a80b705225a7c99197cd07095f1e85a8ce51722338c03887572fda56a2a44c55329115a16300846f238942d685a96850c4a5f14bdbc0d326395a16bf69684a16b33940428083066a0994b428201017e0d6c85a83a9052a4d440ed81512fea49fa9a8c21104021cfc39c833326a205cca31858b2e9d42d605f82010c4a42d4321568599ca01c432297b70e9a605c0ff96cf303e5a14bea57b7af6e6034be3581f88e65b9ac0ec5dd0c855a4e39f873d023e5a4abfac1b30ade05029a8c73f0e7a5fd4c079350ace305ecb38581b84ca0d6c9488332b0330e6c55f5685825e5a144195817ab525f02c0ac32f04ca0ccac07c0a72fe960363a995a8b00f051c19c57c5af8a19842fa826eaf9b084c09186aeaf1b16ec2e08660ae931d441dd56dba526596c28484510aba4b7ab4fc3cb300d599e8f895cda31e0b8c8625179a13e45e417591f0aa2f132c2974ce5820a1cfc39a873d0e5e1ce405f80bd016e5d54a438ce50ca6194431f863d256e4dfc13a82712c9e0cd41078b172fc2549c10285352a2e5734284831d2f46233cbf288f899cb0a4c39a8291290e0e24baa80bf0c4a1cfcbe697c90b1609d413881eb040a083c285850d2d3e190cb3385b10bbe1774bdb97b51e2249d422383f109e214cc9f8812902565b6c5c68ce519b62d843ca56dbb01a180423796daad3f083c32d86250c822c341e583f12b925ea4bf1978d27e1599ea43873f2eaa1894be6858b040a5f2413a833503d60a4c39a8291071202fc322969f16c2599c236963cad3f5a7cbea94a5302a2e4cbad569f88f25a7cc079748b02b324cb618b70b0270e4c5ae581180520b5a1fdc5f307f5603e1cd97c6b01b0adc6175749af6e52c4be3812f0aa25d22c05d4632fe25fd2c04c68705a9601e1e6974f300b034c22853c78ea24f1a037c0cf00dd5e3639a873909365e32c01c3a32b25600614c8218afdb0d24bf657ff80aa5ff601992c6acbf1d44b2f57fb80d25ea2bfcd667073e3242bfbc35b0ed15fd6317828aafe717649a557f180420b5aba4c7532e915fbe2f983f2ac770754b1d57ed868e52c6a588b30af8716acbe1573389d21422a58c2b715cd529615b8ada962f01b4af04b0d8e722c32584cb0916592c3627f9733079e5722584c2b715c52bfe8fe887c95f34a0492e91fd29492bb63228aed160e116458a4aed95ee116458b8af915da52c45864af796122bfc57b94b115d55fae4dd845913455fa622c88fd135a34b44df57e7919e1164469414f9192236c467814f11a526e622c89b8afcb5f944fe874b2ed95f963a8976cafc7084c2e382cd27e12d8e1c7839b073a2d8abf0d7df0a155d560ea9754afbf1ce427f9733079e4d0abeec38f18b60e845af57db829a56aabecc13b09d15f3633097c52f995ed6bda8c88afaf1d443aa8c8eafab2dbc15b8b4cafa731c415b8c02afa30e6cb5d946da8da065abe7c5eb2f9b17d413857cb981a0adc64757c98bae4d2abe3cb57056e2e42be0d7c117195f1639f87350e7a1cbcafe934b2f87) (ReplayFast.packedGroup 6 0x171c0b781290936127c28340f381e6194c328864f0b1a52c439c863d162e585cb9c850a962f0d6c329858d04e2083c1918b172fc15a4e9289617003a017cbf0563f8c022bda079d787028e2b94079963e97fb0afc15a9635071e2ff2079c34d015e03cab1fd4b12d261da40a3925715ca5e1c39c963f018202e4b9397a52f7e2bfc948833104525f1e31297c58c82171abe1d635071e291453357bfa9625d72b1fc14715ca07e4bc3874f015e5c9cb1f575d84ea09bc03097a8ad27051c5729787015e0cd40799693028e2b94bc38735066a5e941d481f924ae1d3c39797bf071e5d243ff96370fb6445c29a885f266a0adc38a86410d2a116c29b94f5150a2a8c57c975d2b915efe1d487352f865efc53357c387521cd452297bf8522537abd2d70921695a4e19a9787028e2b9405780f32d2530c615f82b518622d525fac2bf17e95a4e0a380af2f0e0cd457281f90e9e58fe6498aed856e2bb451487df025e56ac1cd87932c7d5356b49802aa757163455994d503fe1d5c9d5414f8b1a2acc0a781ff0eae54f43ef883729aa164aabad575116d5e1e0a39787161a285abc3c1472f0e2bd423a96f90c7e30d29b5c73f0e7a5fec9b58236adfb09bc02196fc96af0ad45ab57878b1a051c57a865329aa5be431f8ab2986b0ad461a578182365d32bbec2bf056a306cbb78c32aecf0394ba6574fad76287615b8a1cae7f0d241a38b0c9e073c0c20091b0ae4f0d1c1a48a16ae3f42c417b970fa41e489c2008f30adb75eac27f56cf88b22a22b4fc6b506824f1ab4ec2b52dd21ffa1f6c05b07d94946021808881e703cc35b4a5ba4a2296ab4bc69b0d3a2a52b47c5092cb315aca475641873a0e6c516560b942e28ac5599767152557be15a81fb2e922adc1cf8ae8aaeb0ad44a454b18cea5f22a52c1d30b35500e45688af26854d4615a88c4a66b0adc4584bf5856a2fd2928c2b7148535ee0f6812f2c8103ce3a7807508f635ec0e680f2a22f11cc52850b594aa0adc55846b7857e1ada672c793032926e60f889b89927294450e8755186304bcad58c23838e5ef2604c39f278d292e5288a1d14961d54bed4af795ee29da554caa915f3302452549ab95f226aa554c2b515512be615f8af895530afc61149ab93562aa2604c2b715352c9e15a8c08964b0ad45714b15856a30b2586c2b515cd2be615a8c2a95ef0adc5234af595ea494415a8c3095eb494455744ab895601f2572cae5057e0adc5014aedad7628a2572ca15056a2b924dec9bd056a5eea4dec39b144d26e61cd93c693570adc5274963802a008c06148fb8e722bfc1979811268523de60482b514e9234600795748d6f0ad4605414f95562acc2a98a2a828f053c0a38ce50d6e234404186532bc2193c328863d16191ade05f80850d6e234447b863d2f4923de05f86b70106194caf0863d2ea65f7a46dc1b909b606ca468c50b2f36142235bc73f0e6a1cf439c92b72fed1486bdf845b08da261a0a7cce50106051c32995e10c9e194459295270c7a23dc0a78b0d0a12157426c84db0836148435b82132c16489235bc63d040a549c04194a512c6324a290c8d32fce233c46d939d11b9053e47b8147164a339404197a90a424a040a74521aa4e0214ab586530a02148410888c3119a2354b0591168a431404a9380852ad618f410280830ca6578432797a5016e4b8c290935111a65f9c46788dd2806235a0a7c8f7028e194c322814f11a2230c466960b118e1adc46c414f8c8a33940a38653164a23dc0a795270a125e64042956b0c7a081404195e12f464d0c4b194732a360b3c322865311f62bdc39f87350e7a1ce41ad92b715da5c2a0a7c8d3118a5f9c065814e92c726acbd148fb960e2bd45738b27162923de0a38b250c7a33943278651010a1ce44b188f7066a5d2c47d9473019a2be247dc73912c633940a38b2511ee0cd4ba5864f0ca218f404280b715f123de32986510c9e020caf0863d161a1424bcc952700e226e447d89bd11ee5e8ca5297e319270334a3948f7931a053447b49bd931e05344de48fb9372194c32795270ca2020caf0863d161a1424bcc80852ad61ce447d94732ea6033464997e92961324e32986510c9e020caf08b0d0a1214d439f87350e7a1ce495b970b04ca0ccc6498213294923ee32986510c9e020caf0863d161a142405b90b52fd2529422c88faa16b194c328864f0106578431e8b0d0a12136c26c853519265f8c9124c93afca5c3448a49b98ca6194432780832bc218f458685092f3201c44dc8b7118fa324c0a690b49373194c32795270ca2020caf0863d161a142426d84d9010a55ac39c89b928e65d4c06693352fd652c6bc094a5af464d0c16686aea66b08e439f87350e7a1ce495b95dd2d8e4cd43d083010eca40dc823931b205926e6329864f2a4e194404195e10c7a2c3428484db09b2131c042956b294a5facbf189b92bdd529639f87350e7a1ce495b82932bba5b1c18082fd2045148639f873d01fa4b8ca0484f50a41502639a87392e4d4d4632987392e7e4d0a696d1c720260bfc8cf48f791ee5c3c4d249bd934e5c3c47c49ab81fa5a4c9f848fb935623ec69689bca66b5b1c2e98301042a3d2401d902ca16b1d2c1cf90829fab5c7c581845916212c96672814712c6020c32995e10c9e19445924b3387fe3572592c63d0a162c3639c97392ef9))) (q (ReplayFast.packedGroup 6 0x7d492b8475069a595c24d8bfd075211d440a873502e6537c1c3821105960afc649834d0e9e04cc52648158e6a1cbc2b7871509c206ea262c149028e2b9457a84c5057e5df239ec07502c113160a38ae502922bd44d582bf18665fb4b84430589b614320a4c30701e6051c39e83a902920a964d582031bd615b40dc980f05290526183873d0752051c397972715ca03cc39a81f902920a9453397c3071e58dc29a8435086206ec38a84e71f290a964588a5103f20ea43978af50ea2495c39a864502e6537c1c382770586291416582a503761c5409586950bba5f1c6f8980729a10a960fc85350ade4e045488833105e1a7409987870f86205442f87bd0d9a0584182815f098a173c0e6840d10d60a92522c1f90ea2126c9669655251e20cc5518537270105260a3830701e62bd4b93873d02922b940fc84732f8505265728751148a126c1d4925704721cd40b994df070e084416182cb08e605240dd812b149b5f1ca2880712f9d05260fc96e71066217c40a87c30a6a15bcbf3869d0266131436694512c8a0c1420681492589291623996568e7b051c183972715ea1d4457290b50d362ba44d5873d071a0e8c5228a6729ce5d4436d87d90d66216457c86f90a0215545484a4595ea42d434d8751148a1b6c37b869b10e6217c535473d828e0c1c57a8ae501e65c9c57489ab216a1a6c3a8947f0e7a2a8ca73839d2ea21b643ec86b310b22be437c85010a7e2a4239ec0f3060e051c57a972715d226aca3f90b50e7a29141cb90b5149a1a6c2a1963f2de11cf60798307028e2bd4b938ae91356080c5728a5b0936495c39f87350e7a05cca6f8285070e06cc10882c90596522caf28271063a09d2574d7a515c9293615b8a4c94b7296c85a430795d2051c5728af5060e0d343a882b516aa56a40738c3095d30afc1834a4b8e8a4aca183c14715ca2bd43a89727060e28a452593011521292e0a38af515ca1d44b9397db15f2292c28089aa94970e6cbad4307828e08e45748a1d15ca5c9c57a87512e9e0adc5fa87db0f86217c525850114921a7418395ab2b524cfc3664bf5856e26ac88b963c95d30e6c50e4a6bac7e1b3252dc7450d6a5d42427c0b11f0d14c62b4871489372fd452d4197856a2ba2079c197109e194c07982032962051c24d948f2cb2067c53597690a6129ae39f873d044e4d4c1384a59856a3034b078c1494ab29545448a6b154e0e3ca2397792e9123ee5438a5315665dec552449f8ac24f2a24dc19701e6080c42786512962051c39f873d291e067c9b597a726a64942079c0f3028e126c5928a128937213c31f814701e6065c4578a5901720304b27929128de213c32786510e6a1ce4b5e8293052218f4a6f934311f6126c24f826500c658b4610449ba962065c06080b9028e03cc457964f109e18f494882930e6a0a44a6f88fb0ca619443278271044e0c7406f849aad7b03cc0a3946f0ea22ab4b939693873a5924a73564fac9e22b2610c2b5185e60346104b27949e2a0c556972729ce5dbc3ef8a8f1006511cbe48aa094b3051c4278a590c7a2c9ab27c2b5127d2c9e32986512d2522be45782b5128129660a380f3032e51bc427864f0ca64b8c32894b10e6a1914bd397a92ff60194b9c8293052218fc31e94df14b24dfcb278b2694b31d445418aad14b22a84b5e8a64afa303240638c10a8df2c54555546d87421e52628c6db14c9065e427863f032d2d3e09797d0832f213c0cb946d056a1d441a48b4f2bde2adc57487d92f76156c34d8c50969f194c057946f16b22d3c5a6839d2c1f01d4b07546f8ea25eeca3796baa8db02bc5ab8b0d186a07bca3657b18f1e1f64a7356ff856a2adc57496ff15b95af635a8543104551be3ed87df0f0e1e4c6bd4aed84ea0c8c13845318e7e1cf4bd8972a832f065c31f884e832f1cd40a380af2e4e213c327865325c660440798aed032e5af432894b1022618f49bf970d2c9e156c50f419793fe28643a895d12c825d242ad87df28de1e4c0b3816b032e284409a85310aba2832b5ec1f7145a1d44b20812f2d765ef43ef816702d61e4c55396bd032d60465158a17156607b4a36c12f0742156ca3694e695db26f45098a27155a5744a73812f0ab651b2427c84f30222bb4397814701e626ac101859b0a6a4e7c5728af52e1a42d2c08c4710d6d603634d874503f60d24a9e879129e95ca6b949652909f03cc0a38aed13564e7c42757f589fe1422427c14715ca213c07989ab2fea2bd4bbecc330e8a0d34bbe97510a021acc55457f5857e213e0a380f313562b94b938af50ea242d442797512ede1accbfa8a90909f2bd485a87510c8a58fc427580b85f64122427c69b109d5d761ad975c95db051c5728af515da02bc618c34d0ea230c2c03caf90be653e2bfcc2bf19255fde42d965298670ad46194c93856a306a576c14715ea02bcb938ae50ea22bb464957f58a022be2576d5d115d95fa654897e7856e2922bf2c6250c855f8622d8a88afbf07f4b7357bf86925efabe4c1750aca14c2bdfc1fd056a5eecb1a578783fa0ad4b1a953d071e3002b9cc73f0e6a1cf40ba8531035207a258bc1ff0b2903ce58b8147296203ccb7e4b17a96203cc13a47f383fe4efc0ff87f294c3163422d8a6107262a223f9d6352a7a0e3c535449f86b6606c01582cd0b8d126e10780b901821cfc39e802b0fe6) (q (ReplayFast.packedGroup 6 0x46a477e840d23892d4e2b4859a964f40cc2058eac964b2c94126825920b92c96861823f21f92c5658a8f0d1e0a10247844b15962a103c20691d6962b476c20591ee961b084ca6a4b0988024542527cb09149e45341fe91529613451c8a883ff22c52be6278850495e31d5479593c295d311bc22c8b7a95c3323c1a08c3a95bb1434b82850a95b35c2c204840323492af60fb8353156f1acc9e3467388e619ca535c1ff03ee2c0a533d25b191123eeae288fb06a62bc2532c1f703e22ae22b3ca550acd298682584b52061296e3aa83be94b313fc2854a5586a62c2218bc6b5062d19be3aa866e94a74a347fb4a4f880610248a14a4b87a6331a522d3bf25a90c7e18f88e4918f0d4c1a088c6945707fc50cc757278119ae3aa866a940f281c218842723a9281e8f3842523b126f60ff81f703e22af224ac50d092a142a4d5c27f02e60e8c1c448fbab8a31123d6c5e90f59159e2b388e6915f0ad4607980d1809205624b857886070e7418196ba8f871774adf454b885a46e218aca452a79065e3eb87cd032e0c52262cd732d7510e63a793412b850a96afd8197838e0dc20a7c2bf1865052634c854b296503ce0a4814f054a18fc0798439032e2c349a88745291e14d452c869b0f860e5c37f88770fc207ecbb1443981e6053c0a482a50c7e194c32782b5291e5964afa853508361aa421c970d09891c6e2099230898b305c6148c1f08be104c34e92308873053c0a482a5291e14d4afa80f3056a18fc32981472aea131440a8c2714b21c6c5ff40f3829e0524152863f0ca6051c0798a19110a282ca4795f50a6a284438d8a59140d03ce0a78149054a18fc101865301e6051c21c948f2cb257d429a88af02e60e8c52c81b3002e00a40a048afae1a0d4c0fb89bd14a91fce24e85088873053c0a482a50c7e194c0a38735098a10e440a471b8e960e4ca00871b27b110e652981f72e4e5bcca9e88fb0fbe127c401971c854b053c0a486530ca2193c31f863d0fe60a940cb89ab01922c343a293510e6a191415a81fb11862b8cb7485c70a9e164c41787fb088610442098a4f15c10a963f981490c7e051c21c946f115e0a943a88a59149510e63f981490ca60ad4b74863f087228acb4e8a59073a25323f9c1490c7a18fc0a786530ca2193c0a387350fe6286450988851406285c50588830a9e1d140ff845b0b8e164c41787fb288a511c2088a11149f51acba087f9893a141a3f9c1490c7a18fc0a78653028e1cd4b9387f90fe62ab4a01970d2ede150c547974115411fce3f981470292194c31f97270ff21d440fb97e1149e2964530953d0d365d443ec871f278929660a4863d0cea053c328864f01e61cd40b983a3070e29342e382cb2eb91fce0a381490ca6053c31f97270ff207dc31e867501e61cd43f981730746537c1c38a4d254a5d7459382cb2dce4d0c41d96f71175293e22d889e8f231a6c3c894e694971a6c15a94e7073a2fec3ec86db278928ae0fa96e710761f841a997868873051c21c47f3ae4e1cd432287f3155a293c5418b2729ce032c208959b0fbd1fce3a887f28ff34eaca374439a8de11d4b7c84c4829f053c31f81488607156cb48414f829e0c0c5868149056a28ac32989ab032e2b6c52583492bde5bfc232840d0162156c3ef87f90871292e0cb83492bde1a6c3c8c7910d9929163c8965294570ad455b49ab856a2b723e1c2b515b1053e0a3830313fe28641cf95d1142e1d140a797272a7a1a6c3ed87d910be2164b2994f50e3e283c98f85010ab228323cac08904e10c0e18181470f2a2d5c1a982b50ea25a4c5ac4795945628b4b93964129ce1d44b2444459f1a039c77e430393560c0c1a982b50ea25eecb5d87db0fbe1e1c3c995a901ce35ea181c9ab029e05240a38a4b148a1d14b20972703da194c39a979525fa1f7c3c98803088a0eac3ca83030422084c44e888f071604bc0b3975e8f2b228cbed8501114d0c0e0f692fd0fb61f0cbca87450ca2193c2e3869b025e5f6c18187950586296428086a92f262a3252cca8b2f122a5a526c211052911163a281ed25fa1f7c3c98a4d0d3604bcbed84450a025d645314a4d83da4bf43ed87c30e8a1cd434d812f2fb6111418187950a020b0ca3d8a969497051cb209727135607b40a781490ca2193c45c88bb0ea25d2409797db0fb61f7c54f87c30f2629142e385010d525a5c54a830328be0b0cbc98aa6948b18f40a449bdad9e29ea4d5c9ab2e7e26ac0a381490ca613141d080b114b126ae0a39727028e13143a5814f2fb62a74280960a902b2a1c15a8c14898b30d4559444581221aa48144307a4d238aa0a7c1490ca6051c39a814f060e2c940a381490ca61cd40a78307162a1d44152834d03ea5f4415a89bd1842539c5a98c110fb61f7cbca812f0f0e200c60c8795184a124422280ed01de531cbde44458c8a111422183df0822502210fc05b043d0c1e0a381490ca61cd40a7830708ea5efa183c1ff161a2d5c61a85530e920e840978347169e03b4a64414fae4e053c5558a130ea22ab451395d12c825d2434d97db025e5e543ed87df15321e5454787c30f262a84181849105865d64532817f2ed5053eb9381ff029e27fc50c8a0b2a7a1f7c41b845b2859053eb20875707761f7c41b814f0ffe5f8452596ee854b0ad4617414981e6051c1838af515ca052426283a9054a) (ReplayFast.packedGroup 6 0x34acba28dbf1caa01542198431084a355c7408e651bce01240d780a104a24b1a6dfcdb32eb234acba78dbf00da0f2c1078433084a355c7328049014200ac149811b1c5a0b8c7005759aeb210cc6ab5759808a33f42bd8431084a3a0473281af0c52028497180c301a603fc950974c900f120440387a2ae9f379c2ea974501de21aaba2c40f08163a1494c8e469b2b17546ca52c78066030c07092c6ae831d4c2c956b183fe5ac26fcc5dd1bf24c22b9fca050f614fce31b93f2aacf02acab3573980da5ce2b9ac75d0ca6166c0eb8454a4ab495411b50a7ab1e20340da4ebd9d7a429cb9a57398bf60fda75ecec51d760ffc75e4c7598ea1a7c34d8c72ae3b5c744e7869d13f95c7634f869b13991a3634686890e815c4635c87410d1a13fab85d585254a5c2606a82ac9f873ed47e1842b1f4d5c168aa85ef2f5601b495557038be208d2b80c6830d021d02b7fc2672689298e54f839314c50a8e06582a2adef4ebca2fc29128bd203e3ed87df103620dca8f97731aba203c41456f58bae184ab79c3bf039a1f6c3c394caa7430d3c9d056f18c725f1207cc1fb01f154660f1845481f3546407c56ef857e296ab74c6532dcf1d7433c53a180e60aeca7b93a125a9532e0fa94caad9f4e8452d56bd8ea65af2338c7250ce15af60fe847f0b293d4e79e82ed1ea55ade0118420ad6b383469d84331c0913f60da80af1a49020627e806b07f101fe250853280030204000807eab530d1cad4545f81a251ca5cfd69d173e0ad451e50ddaff25fa2125d45f21ba095c1259052ac5b58b45dd56ad87e65fbcb53c5f70e8146deafe8612989b17c41364af7873a313235bc6b715ed3c0e78191b6ad3b0afc15b8a2ead2f187c157865f2fdd492e25784bb24955a4ea9a802b26be01841575691947e0afc5f750eb8476093c8755687841e0ac2b3bc1fb1fed59ae0fd83bc989b0e3c6265663ad5a1bda81bd037208d598639c8330acab451c8b084bd1fe9593e13685f10c25590630086ceac7f16dcbd551cda39a452c8b584c11ff158c625e91488117022c02e806308a94fb623593eca8bf44cca2f906880cf0fe403387b0ac5b2f543008bd2ac3f452c8b384b71ff13afe1ce874b1d7e539ab07c6310835582e15e864708c619c2522c1ff14890cb61b0832cabf7183c30886e0a7c31d549f083b8abdf17bc30b55c5966a0adc5a24b3787262cdaaddc5df0c8540de81683ff206d30ae5d78391167130666158c18ab6f32341cf8b6c95b35c2c56c91af07fa46d2a2cc2b7174140ce08f94588c5f18bc8194c93835e324a5a9c75b16a556ae37196a6ab370d0cb5b55758d8258b29fcc64d27f154de35c9536aad71b9cba055338dc65bd2a6ac6c12d0d53262fd9662a65f054ca9943a7874e4cbaa63c0632cd552ce4388baca8f71cfcb089631020d437686e823d20f151de2fa967690e321c419880432ea5309633a8c24a8df3224641853b16dd517e12090d2a8a30d3c1a88b1ea85b10dc2188f8ca8071b148b253c58026006c04653c18862109c8a253bf93ae278c24289c8a75718b420d5387978611cc5e05117ae06445a9b0c015003a02329a8c0632bc14d062f586608cd707dc3354bfd97fa0af41598c0aa67f11bc5f4530188de331a964c46d19c54b16023956aa5670114ba251e187fa10248f04cb388de11b422c8cb29f5b17cc22396169dc701847714c4588563eb2574cae918891dbe239876ea2d312e47d04f5b9eba10947ad4f35a5fe3b8a618cf351ead294e6188a5322d14a3687f913ea4b710d421b9146a45356dc23995baa39b47347fd84bb1fe1473625f84bd229d454e15982bd1835445e83991630482436287fd06b04824352800c2b318253c361a88b2e9dd35ad4ac28021265a4d82622cb6508ba2dba19ec33d06a231123b7c7530ede4002769cf0d1dd2096411f90fe8cd719ac52d4c2b85660af46154c299da630a287ecbc506a62b1a876cad3056e2b0a5d5cb95056e2eaa866c66f14b520d63a988350b2541862649296a06717d4b0f50319dba44cc12690d2a02b0f4c30084132409215e098967a8cd7215c335410381a2040a7fbc66f27753fce5d4834117d53e1e206840124513cde303860519953a360fb8e8c8cdf215c3374f35a13610b484e4f2b897612bc79a4f0d9da23b0c1208f369dd34324126905e9da75c04b8896609d9b2e6c15b8bd29d9317448664eb1a01a406c25a901484ab0954764426184c23b347628eb104963ada766cecd04ae08f47694ecd9d9a3c02130cee904c2092412a90609dd33ba482a824d212d3ba612c823f21d53b8e2fa82329d9b09047654eb9a592174c2ea914e9ae735cc26084b7239935ce8d884b92355324e02484d126e530a66498ee918523aca649cc93270e414a649c259047e437261acee904ae3aca618cc3122d130ce7f98ff908563fc2618c4b909824522614c25904823b22613cc271e1a3ae41208ecc984f309c851824d20ad309e11f825921d92c265849147184e3b82584cb09184e0ff47714b0996123b92613c4050816450a612c5eb269130865d98391168930665f482b71739305e715850a982b30547729163081a451a60acc150812103c7704c159dd2102c8a64bffaeaa521c084858b2f552ff65cc82b717852fee5e1845d17712fd65a1839117612dee236846f13d12c96592947696af))))) (q (q (q (ReplayFast.packedGroup 6 0x106467e85c9001618a40a2851f1b56130425a8d7d1cea35146a5c4331a9535162be81af009215e431f8d5b1a8936ae67e800b028a0f442198dd71b56354c1498daf05fa38a26ebc57d075a33a4ac1800919de33c4627829306ca33d26d5c3cd0c52148c2e4857d138a34242bd92b7198f331c2378c6e9b4333f42e4800b0c520514291851f079a160c2bd857d083e4b8c01184331aa633a46a58d09096a4adc32185630abe32626cec6930b8d272eafe85c6828b148c28f8629079a002c2e48cfd0af6051425694711c8633dc71e84b91ade272c2cb8561236e35d420f86530e8234246c7c015004e04f26bac0112b4d356e5bd89949a8b0f34684929309fe34de2f786129a57172467e8d990c861c4c17e8e1a939705144aac4ad0a1905162918629079a002c2e485830af615f40a2850d09ae390c67b89551362318c68492b7196525560a2850d0ac618a42e486430b920f34314800b0a4a051428684d71c8615f44e589951a1233dc2b2857b0ca6255446a80e11a4713e4224964c9a1317b435c85c69397051428685630c521724238864312ab148c0a2850d09ae33dc0058e430c520f342e4876d8cee1db246ad5192ce51db6329857b0afa57f43a086b909ee171cb0988ac828b148c28f86290016172467e857b0a02165c1eb8e4319ee38f48db95fd1cca186440982390eda33dc72183cd0af61c7495b8dd70d721b0427b85c7266e255471889cb11aa3714c008144996332bc34c8cb09a0311c45504ced80c64942661c047287504862bf858118ed002e090800a894b189c314852a894718a42e341218b9233f40909295009a4f3c26b84819afe0c046d541218b924a54026804b19fa048421a8d3082430c0421a8d348017002c2518cfd084a330c2198431090202840908293094a20166d582fd1c4d129631495731c4a0bf46d341218b96160c2be84b51cf239940168041007e202c6d58d8f1ab620140d786670242030a240c425198618a42e585830afa353c2528d4b096a39e4732802d006a202c68087f1100a34dc1f286671a86120403180e10111129628f96050022008405280a919d215ec2638e85094a130427a8d311a5607a2661ccc308663512661c2931b420bf470e43c58982351472f8e5b192635d204cc5830afe026431183c4900f194c22944a38016201c67e412181c21202005c5c919fa15fc2c084090806103c6618e311a32018c6918d99024238f433e8ced096212e471f8d6f008a022407084a3027a06040d78d41007234243cf87a510121df4247800b0165128e08d82eb1bdd04860318cf72ae213c42db8e9709464cb40bc80130242022428282050b15348e20485c9081e330c67e8d231c7a13346b78e5519f9348e2568d9919db399440987a71a1233b46a04cc3a52a4dfcaa183d71a02082466145c98bbe1722661c4c91a45172667e85c91986175c72188079b32362c6a08dd70b0615f433395a301da201a6c5cd8b0526386a6c5c2fd1b313426ad18dd699db0bf418082eb1c3635bc6f787f5835a5e022e4ccfd1c8e33b466185af0b9210c46d580411cf239cc3fa9331060235fa3fac0411c9e0f943fa87a7082a3782676c4331b16391c67e8cc30b9234d49b984b51cf239940168035007e202c3f883e5084a16cc2d885ad0af633b46848d5b1b3a368403181af01424b8c01581171b7d4dce6c58d350b5a369cab984251b41362e67e8cc30b5e16b42e480411cf210cc21282fd0602362c712c2931c3a55cc7124d8b9a9634c46c58d449c8f33f46618e469d0b15fc6364e81896a39926c5c4d11b1539e625a8e809c8f391c25d84b50866109473c4e478b9210cc21884251c8e39e4740c3d52722399273cc5ad0bae354c73e8e612ae639d2732c57f0b0219f42434e478bae01046d74cc38b5a16ac2eb8cc3081610241fe8d271ca2585cb2d80631cca33ec2198431084a354c73e8e611c8e149496f4e65a4a210cc6a94cc38bae390c201840f1c6234640318cc31cca0222661c5d71c86100c718840f1a32330c6a085ab2ade13c471e867d2c2e018cb2d80d31cf2375c74088130f4e568c6cc4e818afe16042478487021a044425694ed1add39e667b85b30b6215ec10081e928ba39960228d6f1cab0c046cc4cc38b5655bcb0b806319ee16cc2d88cc324a2034c05a820125dd330e02185ab2c2e018cb2d8cf70b6616c42d6857b198638fc08980ff1c8e5ebc0158179084e4b7c71a4cc3808616acab784f11c7a585c031965b19ee16cc2d885ad0afe15ec2be8dbf0226034c07f8e470f62375cbd786530cce00ac08c81791ade336c25c85011985391e07f858a9b7f010c96f8449014214940f480ff018536ce18093651add361e050802a9aaf5ebc07f92509a57069c9b94cfd9b0e33f4ba78e470812175c7424cfd99fa5d3c7234cfd9b0e33f42bd840b08120ff42198431084a34ac7428e551aae3a0473285ef2c56111cab786292af213dc2918741256e1c243214d879b7e361c2bf85812e9e391c01f8433086210946ab8e811cca18a4ab98e79022212dc24487670fd20f542ea8db2ae9f177c1eb937f09ae355c21a8e808137026c05087b087cb160c2c083e4ae8b4e446f3554d895a4e4a6f3c57f0b0204442444dbf9b7e391c6f39596a58f04740154e2d8ec65532700c3532dd9379e6df84df1c8d36fe6d985d52eb2) (ReplayFast.packedGroup 6 0x1cd439f865301e646dc6f14c0986aa33f42bf857d18121a6c66e4c7d8afa15fc2c18cab01a62a8403a8ce898130d5467e85830afa302434d8cb49813172401f8355152a15f460487b1089e034c1e58c9f18ef265423888ac981317243798c9a953f1274ae44a958b0215f41aa803f0b06328c63c8a950f62034c2388a98952b16042be85831946194c67549cb8eb62a52403c425084e38fa240ce61084a390a1aac355007e160c2c08481100e157c2ae89cb192a339c64e845293972a7c67e869913952a7e2c18581194e31f464e847108a62a724e5ccfd0b06160463f8ca908e232742298a9e900f15fc2c08c770b0215fc2c18ca108de11c46688807152d12061aa857f0b02120463b846f08e23344a938a96890300fc24094a125f512066eb8355890214042e483d706aa4e7c4e54a958abe5294ad549cb807e33f44e583c5886212d421984250789272e01f8cfd1c6a109c54a8e3e86ab172428083d7090200fc0058cfd0b06272c604872f0b2e1d741aa86130bde113c23783d31976155471f4c9f889e1ec427883ef03ba1bac2994c099396172428083d7090200fc0058cfd0b0615fc1e98e431c6a10a42138d411c7e52c46048577035e35bc25c8e3d09e2113c6584c098a020f5ca708a959b6636624e5ccfd0a0231d2402d409089d1206280800b100a1202375c6e70dd6171a402c8050a0200fc00587270b0607146d5855f0ac2272c54a8b0b193e30245ba4a958b0600fc2808805001636ac4e585610abe1c9c0e28471193a114c5068a95144630261a98c08993b172464dc6532fc9272e64e846f08e2332c4038a92900b002c2808481007e17241eb800b0b92160c2378471139638a4402859b2746075c5488c978ca61ec2240c48118e5272e53e9527193522861e68daf082e20142cd93a303a607644508a911396183c970852e900b1cbc3ae8a910c26034c67c44818e4e160c0e2871d18ba2bf41a986cf192e219c03887e1077e03bc9ee8a6e807f00fc00584811cfa3894240800b0b92354c01f800b090210d473e448199fa12042188435100a4df46c548059a824a6469883011a69120601f8cfd100a4a642404805807e33f471f84331a9e0a4c4024dbb9b9236ec14c8de09c5339f4712c4311c85354e9bf8d529c3b12b42844dd78b06160462f85810afa160c651846f08e23294a938a7e93970f34294849d139536be30d86190bde5cd26d5c5010afe13ec6628b1918da0d4c64b807100ea4f745464da79ca20ff4721414580ee051265fc0d308a90d5673e84bb097e390c6c1804d252d05161aa8c96807f00fc2c1857f0b0205146be8cbf194231dc237847119a2584c54b4d7d8b0616042be8ca318f211bc2388cd72c262a6265fc03f19fa160c2c0855d0abe32fc64a8ca90d32329a65fc03f028a15742e48cfd0abe105c6be86530c8531ae635846f197d35f62c0845501a6339c54f847118fe1a6463e4a9f953e1a6454e4ce798d611c45454145807e0514673850a99d711bc66b4ce78a4a148c28f803f0016172467e857b0aba16642cb83d71afa11242238cfb2cb655bc0f48cf719d600d46734cfb8af617bc2fb8cfb0e8135f62bd83f32d5a17bc67d4145807e15fc2c08c7708e22a5c31485810afe160c65084490afa333c96f9472807f0f3400585c90afe15ec2be8629028a00fc6be841b0842004401180a5252a390c67b8d091b4e11542e88599190211bc2388cdb1542080495b87030ae9369e2bd872f0e6a194c8db4da1990236762378cda9afb05146a5c6291a4535169a5861319f317bc22a403f828a18a467c803f1a4702a42104cf98afa05142cc857f1902102c0058b2919ba33a61a68c978e4e07140e7871d25611db639c844709fd00fe0a28629083600fc278876d03ce1cfc22a476d807e13d4314857b03d20294b02403f828a18a467e857f0af600fc26d92df0836352c25a843318da33a41fe8d430ba313e422481e8807f33f40a28629007d13ee2c1857f0afa32ac2808c96807f4b7c21080a51a9610cc2e8857b1a6233a401f81e91cf213e41fe8d42828b18a40058cfd0af6147c2918525028a17446d084190eda14042cc85970ac213ec67d8e751a46002c73a8cfb079a17242bd8d8f19f24a4c0f48449089613fcb88958a99f333f42e8800b005a011473c88d58816349a27dc3cd0b9233f42bd84fb1b1e342446a802d008a33ac8db86530e8133ae2e88cf919ce102c73c48d59b1e3424949813d09fe046c2f78d9c89f733f42e883d1079a17242bd843311aa33ac260803f07aa11c469291b70ca61d0427d8d090b162282675c57b19d636bc8db48d58fca202446a8e811af923563f28809098239941808da68edb36842e48629028a148c1e68d4509b615942b188d51b561db46d7cceb0af610cc69892b709ee3424b0989628edb36ac314814519fa36846a284db0ac61db446a85650ba20f44291803f1cf210cc1fe840b1b5e584c6a181131a3936be69284f70af64ada6d5ccfd1a8a1db42b284db1b42002c31481450ba215ec67d8d239b0600fc73c843307fa102c6a98e511a4e13e46df48d58b92190a3b6cd450aca36840a285250a46147c31483cd0016172473a8dab0eda184c9a585ef11a91db61e68dab19f215ec3b680e11a4536ae2be84f71a1239341fe89949a47194c69188d48edb33e43b64d459b42)) (q (ReplayFast.packedGroup 6 0x26400586950e4e15fc2bd81c5039e1c7442e94ad08e2262423b8c710bba194c64e485d963231b46628075141d04869d1800b0d2a1c9c2bf81c5039e1c742c0885d152e2c8c0908075141e334a42ec59b03a64e8c04c8a2510b9283e1a9968890bb002c34a8727038a073c38e85811516283c2658a71153a04fca8e835314c62172512c59b03a602649d18203144a160467380b108e2002c0e2871d0b02132c09f951d18fe54246234a258b0228942388b68960315fc2c0835316452a8e3638cd6949705fc40bc6ef070d1b1e2378c788b930d1c5a7409981323872261c6e30abe1d040ec859a86ab17bcab740998afe02640698c3706aa172464243558afa15fc61b8355190230dc04c83550afe15f45254355895a002cab68aa30132075c2cd8535186e036c06981e300161a54393871d06aa17fc3638865102e2c0465884c307fa3474aff92512bc653546a18e091bb203b411744c38d2a130c68c8483011213fc1e280150d021af42514cb1881610147184b018e4e15fc0e281cf0e3a2c041a6973a86ab026461b92f306a92a8e04c81d70b36079c256800b0af61134b808d1291ab2a8c46a8e42986f02640eb84ad001630dc2cd8cad8abe1aa261bc099186e32642798c370132326439981e70af6002cb8081dd095a344c2974ca994ea11dc6444c9981a6079c0f1857b0e8232641e583ef0afa31dc65386ea993313fc294844e986f1ce404c81e3089a13fc0058685079e112c06981dd095a30dcad58ca70d4930de329857d194e3262551c409081e3462508c3432d110266256850d095a002c04c86a890bb5a24207965e8133217400584ad013255b4a7086950e4e07140e7871d0abe272c2cd93a303a604fc27884552e6a2a8c508847716de26445824a11943e28244c8c1311c01217600584ad013255b44c8885d0abe166c9d181d3027e13c422a97351546323c23b8a789323272c42ec4ad09031aa4005409995de15fc04c84810f62114432b86530796264442e8a11190921762bf885d194e11bc4f085c690bb15fc42e8b009323194c2bf857d1b4112061e68099095a002c2bf857d2ada120425484f1004e1154ae485d90fee32045808c8510bb0d3442e4481801612b404c8aef2ada15fc240899109452cae2ec86a490bb15fc642800b0d2a1c9c39181c5039e1c74b7686cb026221745b5885904064e7c2cd8c870a6a1bd2577c65b07de1152240caa308aa0fbc2404aa38016194c22397f30fef369c20484031c61120622a83f112aa1fdc204840f1c7a34642408599040a38fc04484b3008a35ba240c099095a120400547f788aa13dc04c800b0af61fdc67b8e4315461d023fbc45509ee25542568099001615ec20587f70e822a8c73a8d27096e12bc6c18e7d008a16642e892a1033a04f2551c631079a176455147f783b21206689859a8133026438e81cf038a15fc393800b090215ec3fb8b2b15de5c02595c57f0ca628462378ce08fef1c740e781c50afe1c9c00584810d0e1a542bd8a1115de5c0432987f72dda11bc59547f7869a1fda577c3af2ab24a046794a118e3a073c0e2857f0e4e002c24085bd095a143409992df290228423fbc33525720cec57744818d0e120204cc00b0d0e1c9c2bf81c5039e1c743d88653013212065808c852e760cd41a192b9186d026625685af269602642d783d70901026600586850d0e19ec20487f71c6a37bc04c84291a811fde2d7955e813315fc2c082912b1e38d471e8dc5022a123c3fb809889470f342ee84a2994f17740054c9d8dd61d043d886b9082e171a64dc179005530260ee84490a652be610092f6954b50641dd4aa3ad6e171a508c471142117262388aa486ab160c2bf835508de3184069847714e50d562c1857f195a320c0698471154500feaa18104801700fc1aa85830afe15f40058cab1902172454fc7b11497034c68045c98afa002c1aa857f0b0632ac64086531b390f1622784510e7205160f184fe80170f1401f83550016292c32983cf0b9215f40a28d7d1ab62a7a0a2c355001605142568af8949716042be87b1089e034c2788a9908e231e2005cc09078a0d5401f85c90afa326c40283cb00161ec464f81dd13e21b8c299400b878a00fc1aa8c09193620141f883cb028a12b400585c90afa1cd4329853302fa05e45258995191200ac1eb848108ee52ec9ff8a74949711bc01f83c50ca6195c1aa8b79028a12b42e4857d07ae292c6954c9b8b0215f466c8c790dc614cc0ee846f0f62194c66b4c99ab922654456847d13d131f622784510e6a52525bcc52b0a5a1cd4a4e43c599fa15f42c18355028a0f1434f8cb6952b05fc9fb43c586aa051401f85c919fa54cc3718a9518fa14cca3881790afa160c5bc84ad16220f140988e351ade10a409e80491a8131f62c1857d06aa17240a286e30b02328c279849d0b0615f44d989b1095a15ec63183d719660f4c3ac934319ee1d0254ac6e329de14aa0a2c355007e160c2c0857d1812051454a8ca3193232dc24885632b192a5663e8a94992b271463789c7193e194c9804c7d8b9200fc1aa8145181215f428694ef18fa1ec422781dd079614b464f856313e131f60a2835529de143401f800b0b9215ec39787350e7e194c29591b709ae12020a2c355007e002c2e485830afe15ec2be8cab253e32045948cdd028a31f45f087b10e5e) (q (ReplayFast.packedGroup 6 0x1e843da876504f618840838b9f145e5a7431f80eb0c122e8c1a087512dd65d22402cd07015e365c01c930b00a2079c0ec83b11baa1f1411d821d00b638bc4028e051c6e041c13580ed145d08766e180510f8a08ec10e48059a0e1f141d783b11c6e20141d98e19100e03b4521833f1405201e1498d3e900b079c0ec880504d637540838e0507660a4c70c480580c6079c0ec9737020d1fde39f81e70f611f1602882991b851d8695096008e4f1f7c41b950f0fb6217c40d878706a607fc32e874f2a3e0534b9895c3274253dc2e58055101d1c8e10680950ec11c763a583492c924bf2341c683201212d48024683898212dc8c845a58bbe55922cec095043b16942cf859d043a09ea2d2c21504161e7c2d287b504f518362e78259257e50f4306420b8416085219dcad3025e2d12152c33b058a1ad436d97f70f8a1f341524681a9920374b9c465dad7a4b5cb77454182ea080c2b081b68a3714fc42244fb809251f2240c5410a35073e1d8865d0e81072e10080bf037107169a18678813307cc9d8400b8b021c740e781c50afe160c393800b0d2a02642408ca109f62c3c65781cb13222dda0e5c583090202642bf81cb0b023284280857b0015130e2f783f28903072c24084c30a021fda261c1cb0016130c2bdd39f0d51130e24081cb0132002c2bd86830eb61b8c4e5859b27460f340e9852f0d0a0244ab685dd0e1e3ba4ac2862909e6008c05085c70e46130c340865115d2155c6bf81871a9d1a0e24081cb0016177470b86a50eba1a0c34296c88fef02646eb44818396157c2ae84808e4702642c18c5d08e229f20bec17d19351b1e0218d8683971c8c0e585810afa160c04c8ca300161a5439381c5039e1c7463197390d8e13c428684d9162232d43fb88d500e25a2419a834329aa30fa3fbc5830afe15f4655951d2e72318c4d989b12c5617bc37586130a5e14aca4397051506304450280751a1a342c14c8d108d8f1b1c26e800a8e4715f404c858318c61604651800b0d2a1c9c0e281cf0e3a2c4465a850d09ba53e46588a11187d1b1eab6800a8d03389c70d84bd1ad5134e278951c8397002c2ec85e10b5602642c1857d18c61fdcb0b88d48133002c04c81cb0bba1c1c35341cb8132134c3ad800b0d2a1a1c0e586810a021aa2340c7270afe071438e858119aa334c3408b011aed1a062bf8581071a0e7c1c98b8524e231522e8c6f928365d22271c34d2f21134e2be81cb0afe0264396872f00161a142c08ccf024232042de87310af611c42378aa119b6034c3ac87b12ace1084054930d0ba208042ba84d30a19072e34080990e561cbc0058685082e072ca8e95f109c61432340c0990e561cbc0058685082e072ca8e95f109c61d6c35444e38b5e002c35084d30eba5592269c00b0d4215f426e83ab2fba386c2188e268397002c26c81ca88972db40978b02882f113c60487b0874302c46b441cb8132165c2864121828a115204cc00b0afa026409081cb0742105c2d7844b09a6136464a444b80160e8409080990afe15f4225800b0742136400584170742048404c857d09c6194c66344e38d021a1c2bd857d2e024b3c6838cef19e2313c1b2930719e9105e1d081cb02420264005857d09c61b1c26c89c5194e572464f84170b8e1af464c8aee8d8f0f3c1e683cb1009138e1d081210132134e005857f0afa112e26c8cc08743072c090809900161c9c2bf871d0afa0e8466089dd0896138c1f784d30945138e2bf80990afa04841d08cc10396002c34a8727038a073c38e94f9188233746408b29067613746589688889704841d0857f013215f4660800b0e4e1c7422584d38d42337c66e97511651112e09083a1194e15f42bf89dd13be57242be83a1024215fc54f8c808743072c1d08b7909e231f21d0c1cb02420e840ee844b19321ccc279852e8743072c090800b0afa2bbc1d086830dc6134c108820f1ab631dc4f893af127e4c74483855b1b75134e251800a874315ec00581cb09a62bbc09080990afa128c1d089c489a71a1429781db03be1db4b8043a1839615ec248852f03b6077c3b6874109ee11520e5c1210132002c2bf857b0b0215f466789d513a632f40e583a119b21a8437186a32b92527c20b85c709c611542fb8cfb18f21d0420484d319ed138e2be85810242026465e800b074233642bf8ccf03961b8c0ee9516874304842be85810742335c2be85810d8d0e8604c81210afa160465e857f199e002c1d08b870bba55ac37986a68743002c09086f30ca6060442e94ce83970264090857d0b0232f42bf8ccf0ac6159466c8b870742002c09080990afa160465e857f199e158c2b288070ca621745c38cd909c614d44e986950e46072c0e2871d0df221d43c9952b03262a6421984292c264bcc71a85ef094521762c0857d170e33642bf8ccf0af61a04b8092cf07420eac67a4807824216042be8aa28243002c09084d9100e02642c08c6b100e02642c0885d1516034c102961325e617bcab7810890bb160404c880701c2339a403c1210016136404c885d0afe33146368b1900161a5439381c5039e1c744038daa90bb0484656800a900f0d4c20796888243026400586950e4e15fc2bd81c5039e1c749d181210a0221745468a0d152629bc1a9956d2d12201c23780710816177446a88a11c6921762cd81d702422bbc28081d903a6) (ReplayFast.packedGroup 6 0xc9c17e8182864f0c9c7ef82e71f990c9e17282ff2119011ea3b86812e72187c94480cb07620c9c3d892b900c656449cb81632e6e52040468047008a4f14a7485fb09e20df49f382d70b5e55921bed2b90a1a0df4165837f266e33ac3a0437d85ae5d845bb43278c3e4a2495c973900c65644065868128ee4e5cb9b9481011a011c02293c50762074c1be83272872576c2868cf109d133cea5595e1055d0c9e193926899df1c246774cf18e121d7a677c7030e8133ae351870909d1318e631909099d33e4421991ae98d731ac8d74cdba03246bc25b91ca98ab032c0318c11a956578415780d1011d032e065808e97930ad45cc4bab98aa19e2438c3a326cd1e163c281b28fff058c198478582e639fa065c063011a011ca7497372992032c74b836129aa2eb41afd5850a95032e0658ce918aa53243c28cd30c7e5edc33c872d0ffe0d7c2368bc72d862ce21afd4c90f0a334c62a86790e5a1ffc3a180632e6e4ee40f580cb0b2a20ec3f083bb29921ffc031808d008a21c41af901305f642523ffc33529651e160658ce919b643b45fe97b72b8a11b41cd87fe82c717dc360956e8197018c9b093c529d25cdc62a94c900e20f7c1e58ceb19d2304474b83f706c216ac2db94d5175a032c3c290ed19b6058c5d547858eba07120b1c14b0d6a07dc3a890832d121a5416a926681972eb45f58ad117922ea43a881f70b06032c32686b50296058c8418785071a1dac41e8e7f02ce1b4cb414c11a90230645f58ad106a607dcbdb863f18222d0c5f68bd9073e0d8419c94d502962ea2675c0632e6e53240388ce9173a2e8456194810ea20d4c0fb8e9706c25354b608b9499d33154a64836114b9339e0f9853b269933869079049096e48fa0a3d4810eb6166c0a3855f2af1336ea2c8bee98ab17bc9a7487186c221c2627d4e92b0929766278a5d18a93366a74841e99af10dc2168e5c99ab153c2a48bd68a5314a42744cd38ca64d42668c6250c4e1d02667c14b068653da663c88b056a245a662d7af2e5532f62d58e3a86df1b6c1b74c9d8baa327264fc2bd193d32c615d8ab0995f0eac14a4327864e5a6a55fd6dd026a2afa650cca115a532b639586929957517410081e9020e02d49484ca78c4a18ac9da4ca3a9565ee465147e78b5a1f9a5aaca29056a2d52651d2a505552bce19b8af299430aec50a4c9f94020afc5694c9d8082501264dd691057a0aec5574a9195220aec5e94c99a9564a92579c34715e53256aa0943d2b45321615982bb149131fe7ee82e5211531f663e9059048e42b263ec253047643d263ccc7904a608ec87d4c79a176091c82d4a51857a0acc15d8a5098ef034c066841e98db471421291bc98d747142198f9098c73d54219909498ab313c82a8247212d313e12990ea988f091c8744c418caa03ca61fc72d0e7219e261bc70d303930460a692c12a3d0fee32983fa972f03441574b8781a6325a5c2c47729852de636096e2899f44941748ffa8953133c2544b7788422d3cabb4b698c62148c2104b4faace4e5c20e4b318b6e16bc30944a98d0a147c2544b2385d60bf41808ffe8307060c17482fb22fd060e81482e3201103c60c180f096334edc07a4b0f8d665902580c1ef016250ba577c3912785064e0b48399032507062a381c09547194c1f88454860f0c1c95c44538b5a16f43564147840a034c229929f300a042403181472e6d2a7e12c968a953b0af415f8a4089cf139c0024a9983625552413ce9b2e0116262c49448900312b404891cc8a3b16bc3214443857e11ac7fb41c388261b740b694010a3a209c0e1880108850db60b4836c952f056436092b9066608841b04a938022553a07dc045258d03d607a81c301f519c63a687db0fba217c42886710d9d1e660a58798951b2a34596845d16212a3622d940e95171d2c0b585471ad12a0e29b84130a3929f635d8a028a3b164ca3a851c86e31c7c1b84a63849209343674a4385da41ea517c74727b10e5e2d585b70d590a961cb82a4944b08f411f8edc84ab09548694a119ae63ac2507d14f1f0210cc8b24a0386c20cc24e5c161138b07dca41499193224e3485b4991885210cc85448d58e723b8c19848a18c52108242ed1db23ae100c8e9480f8e660e1a403cd911a652016219842d1cad1f161ad87b7a502152e2a58f891f1a10947c5454b8a9646a421491a68a9710cc2a547ab8baa173c8d746658b9a3b22310c34f16610dbe1c9928706dd18562dd85b30c2918262e085b30c8510562df85b10c8509e62da85ad0c250876108968681d71d440a692af2e610166a2e81b280af0084008813a800b365c00283ad0762015c6e1862b051600846ac83ad075e0b4202bcd97071a09dc14a80af1ac100166ea80511c320a3c6e187c5000a345c0298245052634fc67f859d1b2d00166ea8e19000a0a3c028873f03ce0a4c69f8d97100a4c2c01c821d00b638bc3d8962a800b375470c828f0f8a370c028821719ee39041238005052634fc6cb826f261600e4ad18335043a1e7c3d287a300b2015c3da877d0f7e09e407582c1016619940f881691ae103ae0768e36800b38644038dd500a239041238e19051e1f146e180eb1c66042c3db87b50f561e7c6cb8005082903ae98580af1baa014472082470bce33dc1d681e703b20ebc1d88d071b861f145cb8b951b2e391401c84150f3e)))) (q (q (ReplayFast.packedGroup 6 0x3ca2367c4c50a4214044c795ed16a6007c1e480170796081467a415f898a14841e583cf19f62754715895d11be0d0c31f8cf113d625043e5890902be1e2443286cf0c02265a0afc8df03da0f2c1e78e2b12ba052c097815e8f97257445f89df0afe33ec2e1802905aa0e9c4bb86dd058a1ca43e5959a88c311846b4899e88c3118423c89b6887307fc1a48438924b0f2c1e68d5a91971d3caea48bf8ac63152262c4c52ce9218610080bf02051316262939f0a41131643088cb00520f2400b83cf027622fc27486950d6649743a884c4919713ac29085690a152186290863f0ea20d34bed81f7029a1acc275852107920f2c43086952d1201c428595ed273e3c4447c486189d6148428580290792005c1e7939f0ad25f622c8c3cb079e1acc49c45218a4227f4475834d14ba170c2d886a700520f241e787511afa07dc48a859109d204acad695d9071a0e3c3c389830fb605cc1df81cb11760afc15a82bb13f625344928c41135609fc430873305560b5493a94148b2307dc1a68a5d0a6a15ac4f996370b2220cc3c3885f02be0bfc6b94867873a0d2492745218a42170c2d885bf0b72497443388e711921d14b29885b12ca237c28095d30b02354c41e953b1195354e324864d11c6340446949659192594c42d874507960f342be879b117e35dc46e86d9107a19143268d6a90cf259492e85c30b621a9c1ce94e70fb61e1c6b888671221259692e85c30b621a9c3a58d7c91971b644654521a4ba170c2d886a70a42239c3a58d7e90cf35dc6a989e513de14e4b1b45218b8616c435387450d360e746c189570a421accc0694f52ea2221443387e12d76493c46f8965082914862e185b10b7e16e46b895d30a02148446f4d71873a1a6c3a283c9079e5d446be81f70e3e334c2e88d770a6a13a409585431ae1360e3a288c52ea21acc35a89268a430e74290963c9aff539c3ed87df0f0e20dc6be89111aa635dc4f789e50a724d726bec0290792005c1e781812eda04ecbc14d53895a0f241e78d5309d2140409589d9029a5762464c5c30b6216fc2dc83cb079e1acc35a95d31c5623226bbc5650d0133ee1e583cf0d661ad467d4d118b0215fc4e8451187960f3c79185111e41259668083cb079a5e6ca9388fd11f215742808459120a4e7448048cb879a0f3c465487b87960f3c4a98e2b13591e660f99381107615f41e583cf10f61e640a68d1112c929761e583cf029a052c52e4d738e9e0f2c1e786cb2b8624e635a8a5c924f0f2c1e789271c5624e2669c3cb079e1acc35a8cd29ae30f2c1e78df12eca35be4e88e2b12b11f3eb8a87ce8887191c2214d6b889e234a6b4c3cb079a119cc0289869ac310948964d5b81a6115a4d9c74b01f1250632386491366255c4a04d599a02190a6a9c9cd0ad624426a7c42d23d1350e1cf97b129892c0654a85748c4711dc58040cb8c920adc06540f7816203da13ec1f102d6064204bc0970c4609f26a0c1ed26ed07860f087409a7f1ea410f4d3582e60e0a698c5810afe123a2cec0390b3934ae068827f105a2c8c1544d1d8baa085268bc6490c8e26ec4ab8948843f17a410f4d119c56276252ec9671c56276a125ca5d0495343629b87fc828b051422b4d0b8de61052680c3cb079a21e2479c915054a23ca67fc55f18a92c8e11082d483072c8c0c148cb91ba2a544654cfd879a0f3c4b48a95132533ee4ae8e2b13a933e620989a899ef226c00f83c9002e0f2c67ac0891e2133c667889ef0ea627da678c74d0e9e27aa674c2a512b9334e4798e2b120131561e683cf2b19064e0588192838714dc0e14b778ac21a024e0c39927b1255e32f83cb079a037422b48d78a9214f44ef48798ca6113a340c17529590dfe2aa853d13cd059e47f8167138e0dfc31f88d686ff059c4e381eba73e10520b3c37f03d605d44e1817312de1b740ee816707960f3429b81ff0eae1a044e7863f139211cc54189a908ae191432f945b056e24d2340c3930d010dfe0f58175138605cc4b781dd02ce0dfc4e38879017e228a43cc75703fe1b7443c89a908d22a0a43cc3cb079a115c32f8653126a21e44e4437f817e07ac057817312de0774451837f07960f349cf948f08a2273c4e489a907264fb21bfc3cb079a031c064837e91af523c20a472781ba494a340c3c9079a14e47cc91d9085a479a24ec9571c5627021bfc9a924a624d20f5c1eb139e0e74014801706fe271c1018141036d0dfe2e185b103d61ab44e794ad138614e48fb87490a721b6437d90a110ee0bdc3f0924e83d707ac37294df05220dfa0f5c5c300520b5c2d885c30d562734014801707960f3c46b8141069a06dc0f5820104060c9c8b788a3138e0d6cba48e2b0e4e27021bfc029002e05040dd436fa80e565c0da40cb88e6516a023c0cb008e334c62a86810bf64e649f2836f05224d3c31e863f051e550c047931d06c22d8c1bf8253049e33a48f7437fa11e09741d990a286df011c6698bab0196011c62a8681273209dc944837f19a654d4a7493e50bf65ce4031807107961d0c3958759011e5cdc5c39611263a33c49f98b77152e0d8424e852f05861f0c29a836f15ae56a45a4436fac420dbc5da4cf18d024c743ac83aa99d70e4c0a44c11a38e431417791f086ff187ca558e96808f032c0318c11008e023a1bed2ed270d011e30f92890196011c97a8a96864f) (q (ReplayFast.packedGroup 6 0x25342c1864d107d10fe00f83cb079e5d4cbfa43a18302170c2d8801f01921a940af80250792005c1e583cd0186105468083a1114622ec44f86991f564ca4216843324610e8606484151a0202c429a81690b8616c400f80c90d4a057c1c8952b0f2621d41d089cf0e8a27021d0c3cd07920f2c1e79695137e117c7d58fb7096a3e7a1b9c34303a6166c012801703020dcc06183cb03be161c2e185b1003e032435283c90a4e1d0420a92b72e3a57745078c4111360aec48c437387960f3c0ed84ff03be07741a185870192057c2d885bf0c86549ca3985350a4e02bc3a086450ea207c4a1995090f2616444ed8581107d0a6e30193c68193032467f834283230f4c47c40c9898a0d0c3ad801f004a005c1e583cd273e0a6c2cd93a303ae030c22880c911fe23f4444853d0826117c91640c9803e151406488a3135202c422f8fb881930e442a2815f0b8616c42df85b903220dccae980c911a50dce3a8835310ad0a6e25c84810a6a0d0c9cf84c50dba15fc0af801f07960f341e7829b12ae1d4431f890d136e0644209940113ae4efc3ea86b3243e48ac21f883e8537120414d863f12890a6e240853506864e7c262815f053624346698d0111fa19343a88822853712e42408535098a057c0f88391074234040c8829b135a1ff422c898e85371d440b686dd0afe1acc422882b0faa1f843e9883f077a0a6c1b94191872207c40af875102da0f2c1e78e2b0ace0eec3ef87930faa0644a00813111a50e861c8875102da0f2c1e683a1300a26dc3fe8459133d0e864599257074112e6240801f0c7e2722240c535098a057c00f83cb079a1d34240849d09721914323844f135112760af801f07960f3c24e44b98dba15fc1e583cd107a208c42589a912ae601449a8b85114512060af874d0a6a0d0c9cf84c50dba15fc1e583cd079e120466984b9107e208c3ea88fd108a0f1448044b987960f343228647089e23f2232cf9f08ca3eda240c15f0cc614d4262816d0dba007c2e181f1072212e43898d1309021f443ef837327765d2413b82bf057a495c19a8341111a524c44a448187221b741e483cf090112e61e583cd300a0e440f88535098a057c25c80af28661e343c788210fb250044229749068221ea25cc343040a0e440af874d0a6a131436e8585003e170c1e483cf0e26344c3c493c30fbe12063c987d526ae120409584b923e91e261e683cb300a198c29a85bf0b720adcba9810728f6079c0688cef12621ac43238822898b18fc4f1834307960f349cf875b02be1d34482801f1386155c3c484c5300a26bc22e85c307920f3c3898d13072247ac8eb84b523e11316482801f1386170c01283c9002e0f3c26288aa8f1305a49d188ab057e0e441d0476b890a5b7a24ec6b30d6a1272290c6470c9221ec4ab89268a33116c686451187960f3c35986b51add057e0af8343803e14320afc01f139a0d0c0af446189823ebc0d7903e82bf057c68089bb003e27342e180290b620f2400b83cb079a0f3c23089e519fe2ddc35293292fd6482425c813d205911860af8d0113760f241e684132fd648020afc01f139a170c01283c9002e0f3c4fb815f1a1627f49cf891108c222dc262c0c308ee02c47db8f9f1a26119625a8fbc88c3342c4fe8cff13ca27dc00f89cd07920f2c1e6980513761174209920106870f4c4d1415f93ee007c4e68025002e10543ad8cff273e4e8c4f28911018622dc29e80b108ee3ee2064c3cd079e54c200fc15f08c222dc4738521117e27942628789003e27bc3ab851113760324bb9846512921f241a189108a23057c00f89ef08c222dc4ab894908ca5af4288446582be118445b82b5003e11944f7401f8a42057c4738461116e07d400f89bb134618fc4ab847113ee2bd492e8d17219913160af88e708c222dc0fa84c51376255c4a482b51a0227dc4d193bb08fa01d43ef87810fc5144668089f6898b057c23088b7003e27bc2348518803f057c23088b711ce148445f89e5003e005c1e583cd0ad214044ec89a3011201d41f085111e3911860af876b13de11842628519a4ba58f2262c15f098a27dc3b589ef0a3225249cd8788898b057c3b589ef0a32252423088e703f214842e18029098a0af4491925d2c6a0e343c4827f268e2c8cb14478982be0e3c4bf476b8a421b3e3ad8569274514660af8521117e27941e584610eae2c5c41787fb098a0adc4fb9613288e26ea262c4610eae2c5c232c83b0fc2497496a446182be0f2c1e6980508b626ea1a1c16b0a761e620afc5210c7e0f2c1e786cf1c5611940af84c50a4222fc1e695ed078a146423080e10e9e22fc1a1929b0b1e14dc46e43438e9e15f445f83c907960f341e78833105e1e1c1a18f1100e21dac46e88c911c6234c3008647247a48bc28a883c8ed722fc1e68ccf12b225843c48952868720bc3fd883310be1d3c4678951130e052c1a186b52d565a64a7987cb14c600c4a7e8ec727f114663a7857d003e0f2400b83cb0112498c4328cf71e2220bc0fe88cf133e264c4a889870ff6052c35a864701921dac28c883c828b0f2c1e683cf0e661cd40a24865a5365f7c44247cb83f259123c4c473253620bc3fd951108264f2426c922f039a503491846cf8a1611962628521117e170c00f85b10b7e16e400b83cd0a0227444c795d30d9e5e6468088a7011226b423280750826) (ReplayFast.packedGroup 6 0x1a7400f85c30b621aac1e683cf246a109491f402983d605140a1801f074226dc48680290792005c09e88e32efe267a1d0c143079e0f34064897b152a007c1d083cd079660121d0c90d004a0f2400b83cd079e030c45980b107424efc7d08faf084a3eda1d0c3cb079a0f3c1e2437f885a483a1b9c3c9079e11920cac3730aaa0e8448a4147a4fa3e3a0a1c1450192007c2e185b1028e050c20a819518aa25cc29e86ab0909065629a8143028e0514064815f07920f3c3868a5306fe0e9c2b6819512ee10fc1a09382874f007c014801702790dfe00f8029002e0f3c947813c8287051c0a1837f082a1c3420a837f06120f3c1e68a95028a007c2e183c914a6115c2b99283074d115e00f8029002e115a1bfc3cf079a2a540a2801f0b8616c424086a506fe1212240c145003e170c2d886ab0dca0f3c1e68a95090a235c3ad83a50e29050e1e783cd152a051c0a285b10b7e120424686430dca0e940a187150eb6235c242c3c9079e45ac8b384b52295050e1e48145079e294c1e68a95003e00a400b8143032b057c359814507920f341e7856d035e0654242914922b210b47bd419593be11cc0ca448d803e170c2d886aa8903007c2e185b10d5610543728521079e0f3454a8147028a007c01483c9002e0f2c52983a5091a38ac4e8853d0ede12044ea448d8a4200a400b89590a7a1dbc4ae84818eb61c5422bc56d027910fe1e583cf12e238ac4a74195869212320c8d1d9096a47ca0b3c7330e29051e1a18415019233fc0a38973028a03240af83c9079a0adc49589572bda25a480a896c828f051ca2a82911bd5051e15b82bf19fe051400f85c30b620f241e683cf0322051c455889112ae227c209845d240248ac35584b52461051e0a2801f040a051c08380d102cd06461d286e50eb6007c2e185b103221aac38a4191874a0a449a38025002e030c1028147028a057c00f85c300520f241e78d1302ce58a40a182d5063a0d245084167856e00a41e4801711de24c422e892f027a51e446241458192057c00f849d12de05144e7816713921d341d286e50b8600a40c882bf057a0adc451891b1a5624d20c8c195079e0f3454a89c303221914324943512690656237898a832315fc1e683cf22ae457c28a945682cf007c0a2863f139d05160af83cd003e0f3c064896f152a270c0a2849d0e8a170c2d886f30d4a342c68089a90826059c451845f2e3a48c20b3cd0113520f3c1e68a9513861b642bf96f7126a193441f8803288e11644c54145803e03244b7815f0e8a1bcc1e783cd152a270c2a189c70ae20514465883110b20e7c3dd41458b8616c400f86f30d4a0f3c1e680c912de2a544e185432e3a059a064c1450322007c0ca88ff087e2ddc4e18543093a057c3a286db01925c7437a887310be0d24365443f8322007c0af81450e8a0324b8e843e87330e64a27443f938e153c36d86f507334da443a416787920f3491c921902ce10b41498fc2832310fc0c8814502be0e64674443f82be03240ca8145032223cc5bb84570aaa1a643a286db0d661ad421f44578aaa1d14b97887310be2954ba341918972115c1e583cf1c5605142aa815f0d321d1436d81950b8616c400f80c90d4a13145bb89010b02120441e864507920f2c1e6844f11fa064499444c587960f3c715801f0a0512e622b814502be06546698b77073233ea22bc309028a15540af86990e8a1b6c06484570d6610fe288816d097210fc42a44b98b6216fc2098d5910f5115e0a2855502be1a642e185b1003e032435283c9079a115c91c9219085a3f0c149839324d5115e1e583cf1c5605140af801f019215c420a8d110aaa1d1436d8d0108ae26bc4e88481107a193449e96f7301a22aa240c7450901115e2aa86990e8a115c4d6940110421206436972e88af155436d851b087f208443686f487331b6c0ff8cea828b03241e583cf073238ac4ed8195122a057c00f89cf074205144f38845090a209440d950d11d50516064801f139e065448a83a107960f3c1cc8e2b13b6057c5bb814513e626fc3a7845b0b1e20cc42f88eb03fe1d3c1a99464874314d4340837e873303240ca8915087e27cc5bb89e702be007c4e7839912ce0e844df841307920f34a1189a6874315fc2c883cb079a0f3c4ab8d01129a27ec1d0874d107e20743b583c513b510fe2c68342828b03240ca891516ee0f341e7946b003e051428143a18c9a19244df8d0113f50e661e683cf0da61b74a3589e6832b0e841cc86db0192060400f81950aee0dcc2e185b10d4a057c0128017087e270c22b84810972030ca1995270f26272443a8a2e89730f3420a8fb11a0233e2240c0b1082a549c451445787420e640af8745003e271c0f99488887f1d141e483cd079e1a6491c924924321be421684b719ca21d20cac1950db60e860c085c30b62007c06486a500520f2400b83cd139e050cb8e813520924104212903486e7156c2ab89ce832b0d0c064815f003e0f2c1e683cf087e0dcc39987390a6614ac0ee853507420e4422b81952c2110fe1e683cf0e56165c295437386860f341e78373295a14cc39a83a10a6a0e4449280c902be007c21f8195815e12040ca874528661e4c43a86f9145e1a644e441958192057c00f89cf0b2226fc4fd85830e9a191c420878f026a0652240c0af124a5bdc3a881f128664f7c3c98591137e))) (q (ReplayFast.packedGroup 6 0x11a634d8467a28243bc14c911286bb0314109820f0422442488f829921c10c460058e20843b1ac4bc741c38c2a30a20c7c0230b82107c29b85510a9e2784485953313f103160c780c503861b44233831108d211ac45841c3818a063c10e85670426083c10886d12a6a4a1415487390c8a1cd445881dd299a0e2c3a9889303860cdcb1e41c3912e22741c685b90726293445c8d9b2a66070c454421d818a07f40c7821d06ba0afc50c818f018a08741ae82bf0cbb084c108912306ca44121aec7570ace0c44235835d071a0e4c1c889f912162934a9a8d9b0c8a54cc0e189e086bb54d439c94cd12be58f419f88e0843b063c062821d0426083c1089535250a0aa439a97a112f10c462b3820f04224a144da421d83fa0afc50c8567071a08744b58a4d015e1e5a062c35d031e159c4d8846b13d2191c2c18213041e08443689535055222b423387390e6a03140ee94cd0716256c4ba8213041e084415f875503f6448c88290d906d20c3e1b5830f06224c62235c20f04224a12233c35d031e159c2358467115911ae1ae818f0ace11fc23589b08b87421c84a82df1fb116fe483839112e916e644b8391110d119e233889c8b23084c10896088b0f2de4284421d842608441c1838503ba1cd410e449f8406127c2b0872b0b35161636d854308264f5a221c1fb088515b61c9966a8acf037432f821c86bb0844107818f055254d40eb872f250a166c1ae85690c110d760c7820f04224a14a9a872f0552075c2cd835d0abe18221aec18f0da2083c10892852a6a1cbc15481d706ba166c4b1857704221c4c14a435da73e18220c7c21106ba23b40f88567031e252c3a5839f052a15b4057893b082a5424494456d8422070614a80af0381159e1ae818f129623b41d58587082a24ea0c7c63f031d0d760c78567127e0d7429a948e8acf0d740c7854f0c7e252a1aec52112520d741c683a912961b6c2b387d910b24c7c4a3435d8a4224a40c78371111e07ec1ae893f0eae11d42c9883110b218fca27894a86bb16cc00a835d0ad615b4499929712960e4c496847128d10d7649680e10426007410880151186022403a8ed71e160d94778418f9286063c30485a91252164447683a90b0a0d742c2838f0b7215b449f84732d6116e610985b1a3ee4284175917a86bb063c304859111da0ea42d889330a6a250c2e280270b6600542df893f0eb616e4280935b02564a541ae45bf8c12164447683a90a6a250c0ff8537127605d40e5865d111d16e62808947118624b449b860101d516c62a4853d127e24ec3ad935a8b23164409788c28b2318242d48591125116a61098211074a4d1a2c8c39b03e2250c3aa858507761f7c3c993570aa224fc1cd81f112861d542c283bb0fbe1e4c9ab81692f7a02bc0c080270b66008c2e08015016210dc217888f2902107c94a813b2055163e37187148b0f05ac2a38d43118516161a388c2831f063c2b9c5c50b661a9a2b3d4e7118514861098211074634d20c7c70f031d146e23993bc831f1484476821304224d1c49481691286146c3aa8295015e230c0f8812f031e1e3c3ec94e48a43250c28d87550752148444782bf2cd61f7c3ee878110a2159c15f820f04220a5405784770cda5e7407a45679286223c15f87552cd61f74428820f122e43fc23b866c8a430ea41b8451b842608441c69347071e24a21b8c0bf149905760fa807302b90c661b88318882b05fc20a409d802e034c1d781590d8260542c597cd013a041a28ac2030ad606d2288c6ff0e2e1bf2281c2c90715131632f97b8897313c430f449d835e02849f7448d991a2db42a38c80890b17542e690788903075c0ee80c10369118623093c122b610948a54461a2ae4584215914688af49b48a0443f9f2e47b40c49022882b084c10886ef07150f3e4b18a4c879b29445cf43cb873a0e6c5c143c982b21b04b3943c595220afc15e8a34876f57441db43a1993e32821bfc47708ba282a1b9c5d70c850d0e0fb96cf2bb109560fe865c83d7101c8d241958402236a0afc54925b105163ab8a4482870a449d740c99df60ffc78040c3880210348da4029944a0952012c7350e29007e36b86d50b51005e06483cd079e00a40a18d01002e143c54a896d08b233f200bc1450052050c2e185b1003e07ac35281950686005c680815f079a0f3c2bb8025018610cc1b9923506fe3ed21b9c3cd079e12d423040c387920f349038699137e11644d3402583d6007c0a280290286170c2d886a51a02057c1e4842508520e8434c8fa705260e748ee4017804a0f2400b83cd26260dcca93948f084a030c7d143a7886612d47da437f896e06bc820437387920f341e79203246612d491c41438286051400f85c30b620dfc355837286ff0f241e683cf240212d49154373879a48c20a1c1450192057c00f85c30b620f241e683cf06860dcc2878a9519fe1a944c186990286483a1b9c343005234040a2815f003e170c2d881eb0d4a0e8434c8373004a005c1bf9527291e030a1bfc3c9079e15dc0d78ce086e70f241bf83728743279c20989be83d718fc014414387a633f2014c1450192007c1e683cf028625ec54a89e3005227ac0f593bf07920f2c1e683cf078a26dc22d841324020f4c4cf41eb82be05140a180c912f60f3c1e68a9513c614f4014869d003e0f240f592111d3a48520f5c15f028a) (q (ReplayFast.packedGroup 6 0x1a9c065456d81621f2a065c2130196489224fc099075215cc24f809904265b94a47449f8b82008c04c83a9083e0e8c45889b512f227e410e856d0fbe1f5424f858513c113f60ef81d909f901ae035950691a71d1c34d83490dee506c79c48cf90ae06d2465c89f0369232685282ed20fd231e06d802a829307f40a448c5818202e4415461d82d64e3c30e967c9187532494f9738917f18a42ef85ef252a003c00883f9084222ac3758ed489ab176426a8d6c86f70dec1d548bd8e8e1eea183c3072e7253520ddc3a903751ebe3d7821e917717ccb53431586920c5200bc017195522de00b94ae81f7005c07d46c7802e1b1a459c0172de11bae00b86ea9157005c684417d802e05f202cc01700b1071600b81c4914f005cb4948a3802e4bba44fc01728b9226e00b95fa912b005c9fd4891802e4fca447c0171619223600b94629113005cb384885802e518243fc0172fc521f600b95c890f7005cbd14877802e579243ac0172a4921ce00b949690df005ca8d486d802e548a32cc0170cb1219600b94da90af005ca454855802e4fc2425c01726c5211600b93429083005c437483f802e21fa370c0170dc120c600b92a2905f005c948482b802e4a4a357c0170d5d00ae00b802a8b8f005c2e343198fb61f5c3e387cd063120969528b4f27565c22411cf531ec520865219066903b02642d483a911e91fee39a867883c3077c0f047d38b6616ec30c43998e960e621e7c1fb079d15b63a5856c864f0e3419347cb873e2a2a3e4c051104d1e6611d8a248f2f1d345874795808236522dfc7510b7d11a62e2846886d3124c1b4431b8b8a0c6a281c1770a051e3e0208d1c8f1b036c55146658baa19923c4c4dd2ad905e60fd96ee80ff05e403f400b801635e23c1c00b1bb91dbe0058e388ed7002c690474f801639b237fc00b1cd51bf60058db88df3002c6fb46f58016383a36ec00b1b491b5e0058d488dab002c72c46cb8016399a355c00b1ce11a060058e4a8ce7005c14b80c526bd19760f9934c8b9332cc53345bf86a65f6a2dcc1f70b91159e1a9965e88d70d244dc44698d762bfa1b8c34d2edd0dae1a3976c86d316dca4c436788ea4ba21aed60d2bbd0ce61a9833886371aec43e430f8bea4daa14fc33f06350a761a69656849300a4829906904923aca04cc65d06e2026410ec0c5056a4cd406240998422026414a836708d20314107910321aa0a7c10e88b1053a3fdc239939f11590a7604c818108d508760fd820f06ce4354108910306ba374c057821d0eaa1d444fa421d818a0a742b3836b053e0da41b3809908d20c3c2dc895f043a4e7c4f445b988ee1e0a2b3c213042211a49a38371112e0d9c062863f12f2192415c84772ced0d9e1b3837186e20262233c0d30f61057e23a815e86cf19741b343cf856a0efa1b3c09908d24e7c1c78213042211a49a380c5112e25e44ba82b503f6192423f866f14b60d244be4365803a083c00a8794863f021c614430d918e0c7a04cc30d06ca02641ae4365861a032c2b3409981320c34062865d12160adc174906a861b084c1088469268e02641c788f4813302641e740cb804e005409d409987360264234875b27461c342334099842608442349347013216fc186839101950c36109821108d24d1c04c85bf0eae07fc2be865d0ce616e4062820f11ea242c239836506ce192415b90d128ae0c348664673813216e4109821108d24d1c062820f0b7e15f40ff87570cba19cc47a88f112160d9c32482b708e65aa4417883b107a1f84358978525a919ce109821108d24d1c04c85bf0cba1d5c0ff80c5072225e432482b70ce5026623480990d021aac478863f018a1b2c4af46ab8d02084c1088469268e1aac47a8213042211a49a380c50cba25e4365c2b70a351aae162835c8d0302642dc8213042211a49a380c5041e25d4483895b02d20d7432e89e927c607c43aa8649056e002c86a829d061d02662dc8213042211a49a380c5013225d4483865d13d2192415b875515de1f84109820f16f2274c2c0821108d24d1c4ba89ed0d661ca41b5835c813302642dc868106d20d72340c213042211a49a380cb11e90266234863f0d561a043ab8a4d015e0262340c1ff0d020312355c4690c7e03140ff85510d03242c32482b708e63fda32ec63f08d108762be8213041e1d5c9d987df0fae074410e883c8b7316e423480c5042219744838391220618fc15b89e88cbb16e42348a4d0c7e02bc06286810722242c15b84730cb91a063ab80c50422440c15b890b02d2154404c45b984260844234934711ea25d4065c1f3042608442349347018a18fc4bc8551019514e629c85530b7114e64818539120d16e62a389dc86271f5c3de87df018e07ec992831303a114863a5966b2862221a233c5b908cd11a623485c5042616ccbab4469804e0054234852112260e6c09d88e9025e159a233c0c5041e08442334521949a031429080bf130222e41c782b50b721a02234c39d149a11a40c0874b066a16e435586db0dee21dc3f0846b25f91aae52680bf0a42031444b82b50d0315cc8a045b986ba0314109820f042216e2234c335073a11a41ae8211018a084c10783030b7349b417590650532415a181c74b0605159e062820f04223fbc7f282991fc111a61ce80c50b8a16cc10782110d4e11a4487446b83f607dc44180bf1179) (ReplayFast.packedGroup 6 0x253610b805103d220bc458494b8036229a4a4c7570b71251eb5089471d76103c85649478812102c76241a98352067c0f4494592463f624a1c0632e7233ca4a0d1a30602402a49fca07127d0b3e16785c6922324448f8493fa3da10ac8f2493da3be3c2420091d692771c1c4134939a14210ac84e4937863a55ea423c0530bce211a49ad77110ed24ce17c90a492630334410c11b0055133e2678820925f24bc099813513fd24be506812f144524b63238af092570bd417c907a921b1bac486492985ea41ca493c6eb0a55249648d805f0111248e17a82f92189246e19885ed0c25133e18084ce92330ad45384917a12a44bc11d90e8922b090c127905c9227291c1598a3292230c04811490f85fa0b8c8c8490d8c62108a484cb63233d241e17d82fd1ff5241648282f505ba400a482d01305d245ca481c1770055240632994ba91ff175cab248fd9eea451c214914491f3293c9a88c14807f563c2ef803e82a3054409448c988f25082144c47b0289060e0c188c91fa1022e65f808a82f70a240bd942891d723ac12882531e7501a6034806503d123d60ee92f124f6195c22a40cb8cfa032a479c19903d123c6272955691df23bc478904d097640ba478c4af096240d2477ca61209d23b605381e891d741ec8b682591dd523a620f841d0c6214ba473c0ff01fa1f2c0f448e58e7217dc23383f680d73a6c03548bb9d3622ea467ce9b119d22fe74d88be91c73a6c66248df9d36334246ece9b19dd005e74d801691b33a6ca4641cf9d36073a46bce9b1aad1d8674d8760919b3a6c6df48c19d365c4245cce9b2bb522d674d91b68d1b3a6c34648b19d364952456ce9b2c0522a674d8f18914b3a6cafe489d9d36510244cce9b29c5049674d812490af3a6c42b48979d36510a449ce9b26a5222e74d9332907f3a6c41f48879d364ada441ce9b25a120c674d8830907b3a6c953481d9d364a823a0ce9b0e8107a674d81e88fc70cd4792960718691f563a2972c8a332ee45cc8bc1175e14645df47cb9d36066495347bb9d3601ac1fb46898b6e1a24199981527a51e46030826927a11dce2db85af0c2d1ab63d087651ab901f601995050ee600cc029823f00f919be01d83d48c9b1364356461d95ca04cc86e4615801e50422e2c4db2c0117061228e628b6734fc3cf45a9868a43f22c8c045027516162f886168ae718043028b468a73604c5b9452983fe1acc18a4521836a563c274451397da1a6c5f5449f8a9e4b62245c5230a5110e61a68790853f07dc14f969f0296085c2ff96d90671105631e81c5076f183c44843658abe4e8a1acc01125f10cb61a4831f8d360c0a189c74b0ab602c42dc42b98a9e5ac210ec2b505762e720c7c26f011d032e08884b70915009e2ec95be803b032c0138653003a063c3e98678831f00740c78213041e1cb410e832d06b1087606282970ae5007610e835b003a00541b2421d841e084c5bc821d01320e3400e8015011209c42ff82b9119a268455e898c8573063c04c838d057222d44418abd11490ae604c838d057201d447288d903f62ada15cc0c5056a0ae210ec01d002a0cd41b2408786023ff2013c01d041e005401383131116185418f4027810e23944fa821d018a031c0c783470eaa0edc1b08239004e11dc07c41c396f20d6a043c313043a063c1b08087069a0eda043c01d041e005404381c311810fae891916505d641ca1f0cf511ede0bac7c0435986b22eb41db40278132084c01385b3002a0f8483d906705da3f2c09d81ad03623d4483b83eb086e41b21f5c0990b820ea4add43e180ea0f842678141095a327426f914e87c301d417583011fd605042568c9d252a448215cc21305710ede109913520d20bac88e436581125dda189c5b30b76184c1b241ef8a8e18720c7c0990b8a4c22065c0cb03de063a15cceb329823b6a0f7c45f08e226120c9c1ef0ab6064a0c7c89d0196116444c40f78aa203da065c0c5031e0ae4065418f831e032c04c888706260ea445c43138cc6087406286490cde539c44142b98572192404c838d2ced065e7fd8feb05d63f2a0c7c0cb01320e349f180c4819702641c680c50196065c0c78313076e25d448384150b5207bc4ee89f10db20ad429c941e876f0edc04c838d018a0ad49de43b781320e3406288f5103a10544898539056a4eb2189c18f032e032c44388ad112e1054454853b02d602641c685a911721d5cb58938905f2339a0c7c363032e02641d5863f031d065e0cb80cb01320e341898a2b11590c4e04c8313076e0ea44f8431386260f8404c838d0a9e4eb21f0c099071a0314109820f1362256c3a58b792cd6274c3ef880327f20f844ca431381320e3406283b713621d2c2c1864d2cd61f7c3eb87d910062164a2283eb12ea164420a86d313ba20f43dd851306250faea9d86b513d90ede04c838d1455065e06580c5056a0264109820f115a0e8c1d4889711721b6c0cb889316f2229445a869b0871065e04c838d018a0cdc1628197249d063e06589e901320e3410e818f2759032e24f80cb076e08744fc890b01320e341d584150e9614844f087d90db2151c9c243b7819626d424f890b01320e944bc821d02d222c448581ef018a193404c838d11c20d1c1db8f1f0fbe1e0440183eb0fc64fe40a6814b00e601d43d740cb8c7e032a2b9c2b3198d032e24f85c50b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f02046c35b01c2023405f878d07562eb43f18b8516c6423c8d08ef70b9e2a7c8cd928921ca590c435478d811a02fc1ad866301c218f41498291275e54fc1258b630a324cac7f9954310ba11b4023913c8a33443487291270f5a011c8cd408d820a2eb41ad851907560a54aa8808d26b24a24b0992a50a95023628c83ab011a004473f45198a324f54a9f451984024ee41ad935904962e14a748e7f071a5b4cb1e42b3acda40c2046d5512a7e0d6c61f808d0a16018c3c694c715b20acca7785188567300461697dd056644a4218938285670acc59b4c2da1ca449c12391a098034714623912e976344a42198f70975318dc1ad854b083e584c02389ec973f27bc8d64ac59f1e10a48dd4337866e0d1c5624b5f87360e3c5af4b59817a0a4c33a8099082a21bc460889d0d1a04a45a5c4db0a11223e3ae82052a4e02f405b80bf2dce1fec55f865305260264138808301fa223c03f42b385660e7c1c88c00966f0acc5a5839316b114e629c885d06ba23e459b911704a608ec63e83fd21ed2cde59b8b48969b445c63c842518f914e659c8b4d0a720acc9464b8d8aae156c6644b8597522fb45f582a517612e0e0bb885496ef521c1c44b57ab6e2d5a5b8c74b03e24f7a577caef16e101fe31e841510f601fc2bb46b5991a30e46458b6d0d6a07c418a4b5b83e22a925abcc8d091a2a92526cc8d160629345b64a6b991a31bc6248a6b0db61a7c5914527929e149c0f04aa58e962a92181cc8d19161a6c1814b419112029a591c74b274e4bf258bc7450d361b224bec97d19192c3e3758692860732341818b6c859f0a1c16783868a4f149c2ba4b0d96c658da57fcfb9245a10b49054af1810a1abc415812509fd2bbe5ae8b73054a2d6a053c0a7051526fe4df8ee721b608fc83b4981a67a26049aa88ee92df4b0cb08896e948b5b842ba49a7948a4c4c4d34aeb88da2b8e796920b081a4902429c85300fd2afe9bd8679156e5ea2425c22126b118ee31d875910961b842c44abda2aa58ac9f547ad85321eb24e9c759042e014410789d28b4f169c3a04ab7842e0144030948700d12a8e0ff8a8a899f04ac2674a9183ee2a2e1ce871c94cf182ca1e878e938300a48348eb7048a41523ccc9c104260e2a014c0290f3209441278eca94c7373c11d8d9293d3424411d90e6922f02a420e4915922e24544f440bb816a02ec01549bf937e3b4411d8ec29223244484f4a618a1614342668e2a94bb1d0445cc37911712966932912712563fba52acd612251294600888a087731d441dc4a4d8e9656a23ffd4c90ffd291e02293c5027908c610b823111170144445424d8b960932522d20b26263e8a521c42520e128be216913a945710cc7b94a25978e2f042a98b3893ef14dc2a88b408703153c4fb42d98702048c16c4a23875e20bc01581e902460cca03fc02b2b0a01fa50ccf57213e10d485049f182fa348a378c5230de126464c889f11eb128362128fb28e931d249c54a0787de584a4fec435084e10c47ce49fba80e34924fccbe10a8a2d0a3f1c7e32a051a9641386a493ef156c5a149f5886e10cc73446bd8d7a17f24f9cbcd2a222f924f8c9911eb527bea1691c308663e3a19cc14d067127b67b8912f086644a24f5c7130f7127a683990d9047a44ba4f3d06d229e0bac89049e5875a07a2456c0491159278e5ab8847908e103c20591ae908f3be42048f0087930f24285424d849a211a4f0c8932e6d277e4178a0282ab0ebc2e386bb113a05524eec1451781276e2f0929493b328ac5f649d786922b524e9c22913a52756835914106023fba1a0cc3d160e0d0457549d38c6a18ec370898c93a3337465a8c590ffa30b2246cb8b0919273e65b9445185d273647e8433084a3dda4ddc32f139a1cb439c928a928b03fc4dd4923928a248c17b9048939b1aec197496f913a25ba4e4c1e325520aba4e3ca3f00ea2f124e1c6bb066525ee413897a936326c413649c18b8e4fa443749bf84a2091482f4815902a15d24ddc0fd103a1aba4dcc62707151a9e2ec88270d4d26de5719445162126c62f888b092ff0a9c13640fb81f634940924883875a1d04441897e8dd31ba41c549af8a16535494049ada3521b1490749a98c2a52fa4d3c4251f61228e05a88a293472cb40978b8c93431bbcb32435d86ba5b1cb6890b2933f209ca674997825e51b24becc4912fa30e23fdc72b0ff52656b6e8abf1639264e10081b4931f1ccc1bc8332931b1aec3a0494b8032252a4c5d09920fa0bb47e749878af215d42638a94930b2d2456b8bf32eb62fb24c1c4bd11dd260647784c12679189e313897f8dd2171a4a5c00f1295169e2c486bd0b8d13ce28684e909e6142a0a4c1fd02921c7c2d3497d854a322a4bdc68d09d125e6375977492ef12dc2608fbe92eb049499649739e8a3d3c25a8f4a92e306ac2cc820692df1a34094496d91760fda35fcefd238a101c8d946bb8d7e1aec2e346318c621d024b5c495025125a63e4930892cf1c143858740927b24f44b38f0707fa3c124b3c4050816474a4b2d2b90a15258e8cf8ef7081646624b0c1d903ce04224afc10903ce2ffa4aec6af10de02b24adc4092331217642e91e123de0ffc8ef4959892a29624abd199233a10948cf49538bfa1b824a8c0a92b090ca610b8051113a0ca446f85c6929f15d42bc86eb2e2d24fe503893f23ad) (ReplayFast.packedGroup 6 0xc342a547d3811a5204a3997ab2ea64b0ca93875d112221bc4608b4b12dd1c6e046875d0426224444e8009015e4b0a16cc08d2dee1e4433a863d0c6e08143ae93950fa618642f682d9100602bc05f80bd016e4b8c14980fd065e0d6c046875d007e549c38d8bad1a4a255c4cf9266900718f430c808d2dee1e44ba9951317091ffe5d6854a85b318f430c85ed2a8a0234b7b8791007e08143ff80af017a02dc004888710060b644f048038c3217b43e989de8fff18f430c85ed011a5bdc3c89753140655149e282d489c72e945e28bc71672138c56347fd83da265a38ecbc7175e2ce456396691a811c6e26d8a46865f5944511430785fa0b9c8444143865e5d2c417408d860e050c046836112c9149e29385108ddf44f484f825323dd14ce4fe89a6892b12cc4c1921486572f541a98aca860f18f404682130c6e1aec18380b7017a20bc0a18291275e0cacb0994c9140510465b1885c86570c1c14893af011a02dc10980bd105e18f431b86bb02860d84198832b02ab19d433b85f102a90cae04683af060e02dc10980bd105e18f431b86bb02860a4c1b083310822521c14880bf0c7e366c3fd8b770fc649a4299832a8823084c07f80fd00c21bbc0f4430782860c1cb098105008e018cba9863d011a084c31b86bb0c7e0d843e18331299217ec9cb828111220a3c18d804514b10cae2ba8b63092a261428889d71d2a27ca183c307028618f414a92a5011a084c31b86bb06565d4c198871b0c7e00fcb9c84108e37084c04683af2c225d4c082931d2c3222a40228930860f0c1c0824527869e3c32288cbeb06a62b42250d095193a46a224ac9bd0e3a2612220c253238910461e497070a961ee44c8824f185a27a2183c14329d25614195808d2aa20a3c9d7863f0f860c1cba987ff07925c1c2a58345185a26444d382f724850c1e1d1830686570d840a1c08d0656050c2088099092a2e1c220863d017a02dc41786372af21aec19998150452089ca4388910dd62154250852f02a23a943494441813218f431b86bb016e02f41d79275088209c430786750cee227444844958c7a023420880990c6e1aec0a1958f1b3618fc05b80bd017e0cac1d7850d112a49d4ad2844104e2183c33a86771122149c4bd444181fe03f40418a2288230a4c0a14369aea630fcc0a4143820a0214041832b04ca0234425850b16f2084c0a18295111a39fc5028021170e0da416b414386560414132808d0a162de4109863f1096050c5c397b7140e2224181c2cb1121050e195810504d60234285863f04ca2de410984950ff60e343e1850d0d825544042808300e218f431b833510960da44488845038a24242fe87430a6a0f7c18183a3263a57cc63b89912c6e10447ea81f707761f6c3ec878710b2058418085110286116465b44118ffa2744b86869b16521c6c58843038a6a26f452284112c6e0c0c1dd87df100611047ea8459196a5c3465b4441939e26dc552872108825c3465a4909842618f444888450bfa13c427498032b4922562858b79041e08a4113836911211ff666f8cb7185e1ff462d45d18e8a17421b4c50b06d21432195c08d0c6e18f419580bd016e0a4c234809911221aec114889486570234082808510960cac3b488650452224423480cd0c6e020c31f975313764c749378889170e0c1e183850a90cb18f431b884b020a0cac3b486bb2ea60cc2195c63d0c6e1e44ba9832b0662084c35d47adae962252377c12310a918461a48347163d0d7e1a38b06811b18fc046433d8dde443a046c08d067a0d7c286850b26fa02f405b80af0c22183c1ad863705220a4c9d78099112220ac455849309fe55ec136808301fe03f4357962b170e55e44f892dd2946136c692435f86be0412377d1a50f5a439a1afc08d067a09a49ac80830c1e0d6c31b86750cee5d4c961835f170e584cbdb83f909ee1d0444488650dde5ada444ca05195d0d7eaa886770cea183cb0b850b11821054011830d06bd1ad64f78b9f086a3e2224ac88511120eaa19ec6b5275e0a4404680d106b61da4140863d10da0a3c13a80852502550c32a88a727361fecb0893d50a1a142c24a9537170e2d3c297833d12111ad6046835b0ed21ad405b826f04ea085cabd80ff01fa014461f8af10a151ad60828c3f2ea6142c48a957b0d6a13fa48ac35b04de023235ac50b06b64a0431e954309e253bcb098e990a950cf629a84db2c324a0458686b52fba256c8d04243957e09ba0a1cc49191a2c0c36d8ebe811b18fc1218143011a19d419e42cf81320b3c1c4433d975a0cf228cc12303d10cf619e808d04860a4414980bf06b614646cd937d15fe34a44c38c2d237646b421291c28a3319dc9ca433d811a4c9c1ad89150a320cf4995451986b602341219327122a0a4c33b80bf1382558c5d585192c26366c57f8431084a261c8dd4a25944a5ac45e04aff96c6255a121c105175a090a19ec46d0679090e04695630cee18dc1ad939519b2152a11ec051047a090c6c64a6394c601424f4c9a715fd14664f49128811b14640468c01070a0a445bb4c2d971627e25bbc7fb16ed14661498c00870b02fc9cd835b0cc60384a9f829305221fec04c838504960e24091885500c6563c5d6851915b22ea2600cb8502092ea659c839f178d2e165d6955129d22ea238ec3812c6e1c745f54b378bca32523c6cb392d46)) (q (ReplayFast.packedGroup 6 0x2640d68d8e96970ebc28c94bc963f13acad74abf8b564db24c0cabf1f9523be64e90688a33047c28c45fd8dd61d0225fc6510bf912564c088ef097e12524e6c175163d0dde1bb81a10755051e93e8147139a10ac7c54b1f8aca264a579c2991f8d2a962e7943f04290bb67eb90bd05da421252ac25319392796c048687130f048c08f89e505a525961b0892b9256193a316c62d0841223661b870d0fcd18c68358c9d226d0d96aa8834506ca2234552808f163e313a1b2c631008e0d94552888d0c520d848e291a9212a2b644f78253186e32748e384ad098212d4809955b238118c61b290730c623de4552888d24b618a48b08c3711ab0bdc8b2463186ca0d848974365aaa22234552836111aa18c4314837306ca2c7c047436592ca561474c836506b118c635a89ed11fe1c4c14a92a5163e18c246acaa5011e2354a409473019a561246aca55130e011c047975306c222345a594d9197e306446a847315e52d2e52a888d12c929564c3808f06c22a9444680710d6a14d43148c6318ee51cc083820118d6199c1298ad317d20cec3ab8a54930f023c1b08aa5111a2ec44c38629169631dc12b9473270e11b42934b4b9ea210cc8364b2995fa04bc5b34b1f8bae3094af78cbe962341a47f682e9223918c602394d9079918b63168630961b2c348e64a4da7062932586c51f14a52c1e2568c9c95ff1f9cc0e4af1a46210b47de4ac99f3e10bc900492b92563f2c17b8ffa957f0bfc83d4aa5868a2a9255ec25d049e430a552d55106c2152a546c20110e12a0e180903694fb0ff481c4a6385ce0bf48434a5582c207e49ba4a4b8b9e52d2523d1fb148b3ea4216921c930748344c1922e940f41cc1749122925324a47fa4a039d2e55bc32d846693fb133c83949d786023fd21a2c345068e275a4f9d5210529278614c859c93bf0bac89149d18e3a5fc473f49cf823a1642220c4412129133e7fa830122c9065e2678196939b49f47c44935808224d24ddc55116e526de23784591795185e30b8372934f204406549978e42507a4c6c3af1319061e8f68fb9030e411219fc33f2c71261e8a68f7f0866458a4c2cca3124d260e2168fba8c6718cc1458a4b2acd25be29c8f69085a43e2447cb690e810a0e141888e917b010445e4621ac460d4431046178b6a16b430b4965951a0d3c914495ba2a63b3249ac039007a3d12498c173014d245648a8a04924f559c5258a04924745047f784c1226d2456525944a867f0adc5ca833f1585125e24b892692272b2419f8ba692130adc5d146078bbe137c1ee45738ae62e443038b4491fb21f422a48d78cb20aba45ec03b1ea122de3728e7e914f4f1441795992cc2229a454d0531a7e1f9244aca55225d223e11685c68f5b1aec3d6451d8b7a1472446c07f011d222e44582fb05c6401a445d17d05d2409a172d0811fa60b9484d488983aa06ca2e0c0530b81016604c805890f709ac1b0486d8cea24d2344c6910d1121962a188bc90a754d445b40eb86a603aa3c8c7550f21212e368886c90831b44420423d847a298a401c1f3257505ee06a817a86cb1d6c1b246d18da200723ffc21711150e9e21283a68fdf1d34a80445b88b62a0a3e9c01911ad1e660fb95ac86970d2cb3747918c0a582a38ec21311191c6e26595688c9f3fb48348301226914e687990f108523d9a271c63d00fe007444888450bf9123e5c68555171d1046a758b8d16f90e164e6836991fa455c2168f78865f0bec17e901a81bf037c0f4430d80560b3e0bb82ce85b33fc483682e92241090e6428242859b453c83683011fe1092e491952c848728d415a8b9a817b46a480984c1238d023615d891280ff18fc04695270a6a08143ae82d92dce1fec39f86530ca2193c31e803f00fe041408494872eaa4fd45ff80bf017a0a44067879901323c440e288530aee21ec161887f06b6223c3f1871c80ff023416c863d2dce193c32886530ff6549c3ae8243017e02f405b82930132092c447808310fe01fa125c08d05b2090c14980bf015e5b9c3299351007e1944a9385352dee08149bc82cd06b60e14125853916c621745e38b71175d0b3604696f7040a0b64b73865126f218f43ae8243052602640e2864f0ca64b8c07e80b7017a02fc9a8803f187e549c29a832f05964d94161868708221c745a68b6313a9090e04682d9040a1d7418682cd06b6090a166c08d28e6033431e875d06d2084c0e282cd0d5d0c36046820505b25b9ca39805d1e6a5d4c31e875d26c207141868a7d06b50c3604682052dce3cd4327947318ee5d4c01f8c3f06621ffa16cc08d2a4e08143ae82d902124f6c4b08105290e5d5455e8b59011a0b640828291017e08149ed8abd0c6e042463b80cf27ea5d54a438961007e18f4b7b875d0c324f442f688a5061a0e0ca89835b175a2bfa186c08d020a02f41028109013221bcbaa812709fe023408280bd040a042404c886f017e549c284855d09b24c0c164835b175a27044ab84e31e060bf43f742d9811a00fc33a96f72a4e08143c882d90472183c1358083061a02bc05f80b7052603f404c88910d5e19ec08680fb0e36001410d8d250baa010410a84db0f3e14242bb880909d6143c2478ddf1c220ecc711471b85b219d404696f70f22183c135830d05260264448803f0e361d74413916e861b02349ff803f0c6e51cc4328c770fa6) (q (ReplayFast.packedGroup 6 0x32f411b88b1003205fc4508384995732441cf8b6e984f3c6c207921a850f0a1c5c68c26990b32143a048c781ae231a487d387121d01960328454995302640e58139113d2d761c78b5c994321f41f74c9fa48a483c2068f3098b714ccac988ec970f115406b88a093f332745c38c52804b1cbc01249f793ee27e25c3cc9d170d059e396816687df0fbc35e4c318ffe22ca592c5dd16f238ac3429569116618e42fa8912958719249f043a791da26445618b7705fa0e9a561c433084a316a488cac312220c046184ac39a9e3e6a476c8ed22f10ac61588ac2834f069c0ce81e893bb282453c970d14f5198638188dd11761982487cb2513b90e9e171890f074e461264ac0111b6932163ff866098fb11bc2388a3c98f317b446e46c38b4e1b0a311cb6718e2300c3118a6e812f40ac7a280971fcd02b6056882a98d74e0c6544c63a40a10a47d24c5b874e3eba62cc6931165082e2f3820a84ab31bc638825514dd315e04c864118ab1b8438a4c53a13645dc17591dc92a702643208952989f20bc19949538e2a1cd44a94c478ce2296a61cc72b294930d633285d30b9e486a5d7c2e305fa3bd412c9196974f5e2ca8f4b5ba9f62fc2595d24b16552cd62ab855516912cae90984b124352b0e613844294cf493490b84b5248d06460c891f694c73cac78a84b11e3528961ce838f18a527b61c78c5693830e741c78c5a930f07dc32490cc92ef48ec92184b5241525ce0ba852c92c712c490445b18e661ce42d34307860e16c207ac0b101e924467a1842d204119be332866e91df1a8438088bb116500ee01d8f5c91db298cae64307860e432c1719194912f1ccc39c873b0b4d22564c382d48a67244429990c505fe3f62327d58506c9182e7938f8723fe101c90d44c3856a2cd2242c97312ee45a47d3433da35212d48e04287975228920f5c897050e07aa14ec4e12ab9098603581e90f76035c015424383ba1152051c0a311d907ae44b8ba682bf090c0af827303d61d7433c8653090a0cc45d641eb848609cc03f89e304c20324121826113c609cc14e40c9888a28ca061c1eb01860322121c26d068a090a06dc4c307f2006406d88a10f61090e0af86750eba01fc5d58243088a5ad431f89ed067a182c781864f186a28fc52086991469193e0af875d00fe090c4f6934f2d6a229431f86d3088a596435a8c350a6a29046278b5b1435182e3ae860b0d690cf62228c351465090e0af875d0cea2eac03f866312c623bc14892850c9e023412183d318aa0cf2327d129225e2254327843118b1258eaa2955d11df27040af807f095a5964149863f05224a144778a6712c62b0c627847100ea3bf250bca17175d182e26c8b2a890b3c442d4435f873a2fb2159c34906bd057e4d7815f13c6057c13982b30c160a7603f866305221214942808c82bf057c2228c390a16535403f89c104da28fc5008a3b146223ec14e4c3982be111403f89ed186a09b45194a67a252311c76e415f8cee19d403f89c1052209b49428bab02be23ecb3f415f94662f04046815f11dd121689490d3226641a424285e714cd30d661a8c63086630e2631ce8b048a3d9262cc49d22612616055898498ab46a40778ef8867b30d419e4c4f94360e7c5204c47881644ba0f5d1af03d63be247dc47108da28ea23dc22f11f611ec1a0460b84c2198c6358c630b9e182c6d882148c171e843b2860b0bce439c87484331ec9029605281e8965f0d1c1a48b2e988b04dc0cc806b0055126624c95f093ff07f40f989fe9793234411946a38d421a8c2e34ac395862802046c08d179123be5e488ef22510caea28832a9657209c5954a17869e0d4450b4287850e171a5e4cbc914652b0e15a8ac2987b04dc4394c399dfa09148744c35a2523be412290e6985f003c1fc406780ce130a311c7550c45110e5198bb908862f0a081c20502050cc6b9c8330985b32748cc4b9f973e45ca124c45501b64f42014c249138200a49fe4445a61e111489743f3914a171a198d4d507e657ac2fb83308563197c1584c01946611d45e04bff81d228ca158c0dd05612ebe5008353147d2e9ea1b85c6958b2b148e146c38e8222ec3614a5b83ee296a5d2c2fd233d2e7e8e382eb212927be03493d09283250484746b58d6a27bc8d4447f97d611fc51f4b9594b60efc3a88ce297232f1c1c98bae971b0e741cd8b7283df2db464081ef19192b26239854f192129361cf8b5a93d31234526453385fa602a1b2c53313d20d9456445fd8b2e17f42bb491782fa245a193c327170f0bf41719184864f42bc173908083070c9c0c14a0d886628325c2c88b21452dde8ea91d708523e52489c7070e022632453d81d11131d7c46f4365886e311219fc1db111108f60d581a103d1022e1b2973700c6023c02188a70e7e022c1d783b100fe244c5fe88e7047a26dc19f8e0c92270d94b9b8063011e010c453873f01160ebc03f8ddb11ce08f46e7932b2c72118c48948e7ab02229e1b2973700be023c02188e7114d2dc6236933e92cb38ac28448a7914e563c1b248a792ca023c1b2807f0c365cdc03180432b320d844538bad15b22ff45acc2912c51229e1b29737011e01fc30d8063008653a49b088a717fa0d1456c496586ca2d64a94896496b3023c1b2807f0c3603fcb9b889300c6293c2d48361225244bc2188425226244b431495c6969b) (ReplayFast.packedGroup 6 0x52c42f682ab0d6e086c45a88dd0dc655e42304a6b801a1e343ad85d714d60814975810302020334583870511692c1e2eb8e7f0dca22d2535c00d0f1a1d6c31c85d7003a29ac38294b1156f26341ad4a6b801a0a5400e82670f1a175c30994b10b6e17b446b86b7070a333c68380ab111d235e3ad83b111ae2374517c1d70b351e36006878d106927ae0d18c44843702bc0028d2504362c1c74449e78a8a337a4a9c24504763b0241ac27906e506360c5818d1e910c3604c8a0501560c323c6c78d0c3600323c6c00d04ce1e3441a829301325bd42f785ed2eaa01bc4ac88549273175c45ec7010e0e22d241ac1050f1b00343c686e5074a0eb42eb8633116a1c1ca1586b7106344f48b282fd20e51e3600e8639001a175c319835b075e1aeca5896f512ce244c2db8c5a8eff3264502472796c220d45af46738ce60aa2377c41716ae15d2319d26108ee11cc53a44b3998e5322221c6390132190428588972ce6254a1f0cf49085a40f21e0d2a505290b9e8b08fb901ce3cb2158c8dd12a5083607b8ba083730a4c4f5400d896606e46fc800c83231adc670400d83720a4c082800c8127324415b8c0e801b06e41c68335001a09c461487272956110a006c361042e014425981b9051e0a4c304819104725a0435b8eb905620e8c101848d032e0f844f381b103360f0445e806905ce31d42568501027252e42668c9d07aa187c01590631d66419c83a906f0fda024c106811500aa0032173c43722d50ac635b9275032e0f844f395b1100210dc65a41b9837212cc0c8833505ce0a441388c290562081405f9629197a2ff43198bc3175211744af86ee856306e413882b118520cd439342b183720b9c6148271052212cc15482ab03ba1cd41c48b9105610b9e08282e703720cd441882e703720a54140878c85cf06e413842a19ee628bc89b41b9837212cc57f41b98efe12cc0c889390372081465e9378837324e43bf84b3066a0f341ab831d05420a4422b81b885430f3414a827705ce0a824fcc899051524e63bf84b3032208e45358205020a02fc65e8b8d02122adc06982371b360c740c18c5326ca024449c84ad13f129ae3bf821700a212cc0c88a6b04062c341488cbd0d6e115c246831d02e622c222bcd3515ee115a586c19114d61dfc14a947f2ace1adc1c24a6b84721dfc25989878d6e2e3483591410c620c0425680911fdd06e665e8bc8814f06e499080a6911f165c44744b389660d82418cc290e4f2f0c319847714651b7e67282bb057a29da319cbfd158e2f0c4c38b988c474e5cab38726896712cc14987132d1a29aa259c1910eb618e432080990c6609c410b80512d1a4e7c36f888d0e024ab41ad93a30ffe2bb419289130d6e22cc35188310d0a188c284876d186612ccb0f46dfa73e09c43ad8b0d2746315c38a80e52ece08a436f8182961b4e7c138936524ea060a259c4b32c6129ae0828cd08f731424a688b248c675a3404c81910eb618e43208271042e0144319888d0e020d6c3ff898d15da0c9445988310d4603cc34285090eda1ee2319c75b020a4e7c35b835b04520c7462b9365032d158e148810483230644148810503220a441478277066a243c31982a10ac630a2173c457175e419c173907a85432f0c51982a1173118ce487819105220a3c13885638ac61adc31583350a3a60741c28cc9015618cc18e928318d627f22b1c6b705220a3c66783850e1a1c0c38480ab2ace18ccae787ff0ac60c74311823722ba2c32487d68d06c11e366148ca319ca0e12361cc5904e1172609c8c3c8a93069c8ae43238b9211ccada4287857e30ea12ac9130d8506461918293066a0a1c05f890f19b22bfc0c8878d272e1adc4fe8c6b08620b320c8c293042e014466c8aff017e0cd441f81af0332047408d81370706095457b81910a9229aa487c2711852243c672ca33057e2f0a3c6d2630a65123618e8df2850f0c8c14983350f1a12341388c29270e0a1a246c78d0a3a32f4191829315fe33942468183063a39dcad9801b024608dc1c48735276933965c6804926ca569447683070862314a66ec0492e9a569408c8382891b2e3465e88d1091a08cc35b823912aa18c23c6c3350f1a0c8c66cc293013231661b08c590a191e361388c290f19316631c864106b6142c93a86bb045222cc35184930dc11e369c3878c8eff5a041b046efa0d644fc76f9139257e0154ac3448d852e4e5c9318d9b0dde427c8888f0923de479401985cf0efd0c8e082832283df12340f7432398b2143206fc0690646037a663d3972e722104b1f82a88dc322cc3708692995f3d4464e8f7498b3316457f8c59066a147414a8cc7195e0e8c66c86b7121e56cc0cb4caf98b20a5466383350756081c66e86b7121e32bc670c31d032d337614a8cc719b3136c6684cc7871a4e5cb468cc698b30074320863918b21a8438687010e0e1a8c3ff884119a1334e2b781ba98b3316414a8713074a13a49348cd3272e1adc0cb4cd3a4c64892668c6b7199f33249d291609993496c7ba84311ef13166266801d18b1243e6148271121d316614a87050c7219041b0835b04e21aec114831d18b11f9e3f389c306b52d5e0ee81d70365145e10b805083df26f4b588c8d03de2db46408b0316ae145c6a14cc78886498c662d6b320e6458c12c8ee4996f32748394cb5993a41da657c6b7075a)))) (q (q (ReplayFast.packedGroup 6 0xd6cad29814856317ccab7410f8562043c00688e7003a008c32083690a0e293c07988750f71141e00686410046043c15883690e5e239c132801d149e03cc32c850711ce1cd439782650a621b1a1b4c8e704ca586c03188a710fd0ac6087800d11ce099401192ed0e72586c00e86410a1a142c1588a4f06ba03cc32c887509264cbcaee94c70056011454142b180c63eb4453925106d1043e330875b001a239c132801d0372043c58642558eb618e432082b10e6616c4b5f410f8eb6586c00e86390c82018c92886c3021e207c3b0870104a9207e5178cf28cc319840064761916e1c52361c6390c82257a330c8e704ca586c00e86390a1a142c33086bd11661ae4249932f09fe531c01581e5008a237435184e88cc3586c00e80630d86494439881b9021d095649d82548a0f0a3c3898a2f055103ee3b081b2804703ec00680230e72239c132881f00860a4c04c8507016e03fc07e8083121d141e148800d0226198435b939f0a0d1ee63dc835a8a0f18cc283481f801a239c13280230e5e1ce407d881f010a0d6c22182052902086cbc69753020e166cc0a80cd10de1c4c1648e7e8887143428581591c562de4a7c8443074a49a240fc00d004603ecb0d88e511de1adc40f48ef81f6008c472800d2c361314477859906c923be07d802311ca0034320801d0cb2239c1328b530d8f1b1c28448e5801a007447382650c8218cc285850701e61964363d57506b5198602188e724a2099400d8672843703443688265010a020cb14835b0502288a011c0fb0c72190400680230eb6239c11c82650cc208149cf858b16a61c4c381850901321af42d388b325864cbc10d41978d8e065a330c00d11ce0994011875b01f6007458681b98c7219043828ab6804703ec006850d0a16239c13286bd0cc2020c65f885b0046026436395850371216e45986b9265e124c42a975309fd1986006850b0a1a18e400e863311661a8c28386b90926198446e94c7297e13a2363c0c5056e266a283c8e704ca08e48a390d922a241cc42d878f095a1e7c58f850689a7007407286c681f7003426980fb01162394102800d2ab223bc9a88fad140625a604e835a92bf1c4c087893c91cb0034031961b10ff494440fc385199e157c45040fb801a022c40f84d3001a018c31c864101f61ce47d685f314060d6c0ac981505c721fc1c240fb903e0034042826509a6018c31c864112be02bc14980b701fe03f404c86af01f6239438682e31bca374417e8d8c92bf18e432092c3199e24f6389809905c5207e269800d00c6207c7d692510709207e3198ddb103d216e11c8cb689a7003431c8641008e099426988a710b624e6aac88ef8eb6018c47782930e0a52044b648ef8c72190404c82e30b15216e3ad801d0cc21adc1718a2f055d134e006804704ca229c42d84d305261c1438592c306b6058c3a044d3810a099403186390c82026426980af016e215407f80fd01f6239417183051a49239607e80ff00c623bc472890f94460d6a477d57913e204fa269c0990c721904961829505c60d94285877f0156134c450485b801a011c132885b114f011c9a894ab01e5216e330881f801a1b0e00e80630a1a142c04484f709e2011446e84e90d3b1c1c477466187621ada2fbc4f90a150b8e38187090b4e22ecab7406f84e20d82006c2e3020a00342eb8819052602644b0975504f2184ca5883730bde17b446e806f10aa25642c5c75b2745003600682e3020a0a447888293162a02fc4b0858b197a257c102850d0a1613dc27888a70bee13a466e8b628bef15d46948b628b170034171810505223c443c686390d3a2584baa9487040a1d6c4af858b274617dc330469d820a0d8414980990d8501e6019807887bf1e34abd42e3801a0f7c2eb82e304f2184ca5885ef0bda1a744b383729033099c2c243df801a0b8c1478f110f1a30541e6800d05c60a3c788878d182a0cd413880f3042e55ecabe832512ce0f7c3c5875f12d21e5a3c5caf50d36053a171c78b106a0b8a3c5c2e3001a1e2c9cf875b0bae184c2db85ef127a1a7449c88b50dca2d842378c5a8d3b001434e83fd0816346a3c5c2e3001a4bb42eb86130bde24f4858869d12720bf4b87469d800a392468f44efa3ba478c2008f0e85c7003419a82e3121e30543c583df9e220f7c57a869d0a022aa435984ee8d3b2bd435490dd0d3a1e5e64f8c270812102c79d478b921e0b8c0068c15079a03cc3ad86390c823c4400e835b131a575c138414f829e42d2277caf515ca2aa40a684ef103e20643c5885b29961e5cb298ab0961b0d6c31c8641075e1aec48982b08f1b4e5c58640d9ad2e036406e83f485c7243c0068b151e2230543c6801d079a0b8c05c80c1128e09c497682fb0a1a55f44f58b0685c70074487800d182a0f3414a800d182a03cc58a8f110522251c13882fd05c649d462c957d0ebe267cb338b259f0a10cc8c24b07a05a411c2068ea88f1b00343c68b25182a2c1c58a4b25a72e3c44586ccc72e7216acb3c478d801a305458a878d160f00745c986c307991e360068b1504fe0a0400692ed052200743c68c5916c51e3660a96b304e2328c64d8c210c02260a006c00d0f1a20d2535d02d0602483a3c6c78d273e003430d8a6b0f1a1d6c00694b10bae184c2f693a312c22372535ca6b01ca0a44006826704721e343ad85d70c26) (q (ReplayFast.packedGroup 6 0xca610983288a07074c3e54457873a234a0edcbe50a762faa056c1db03c602b20b8cc9502e2236a0c3c139026e00aa0a0c141030d114607780ed1d2110fe93b91b0883b07e44ff43cb8eb6157c2c740a59a960294450433d867a471a1d3c21700a220fa197d33b0f090c2619782f186120bc44998fd085e30bcc1788fde865f2504197909905fe3f3a1c5c72d112d0da659784752e4d0c961928c1105e60bdc84f432598222e9484a4321985a423a184c2f505de0bdc81442e3935a4832158ca631e2d0a8628c82d08437156c4f341ef889e11443978a2e837f177c1ed8cd28373101c91141b3a04a428418091f683232c041d5402d8322186c0068191005a00742ef82672b1e4a541eb82790c2652c400883730b6e17bc2f684d7036606e43b0875b031a14ca0dcc70b037106cea5885df1392235c56e419183220d820cbd273005506460c89553001906460cb8119005a09941ad831d03660644280861f037d06ce1ad8325042e014400e800d0bbe31644448642832f00341ad82212aa5063697686328283063421f4119a79e003208bca9d19622fc2085cee701d23df204bc22310e500b6406800d801a21ec011c00d0116008c57f800d012e09941508023022e0a4cb088119005a0e8c4c9835b07921af428a8197024e2592016c097022e0a4c147800d010a00b413282a100460eac0858a4f2ea65844961835b01e6263c281838b04260c84437874128e61d7a085c023022e04641478293001a025c042802d04ca0a84038810b07565d4cb0892c3066a0d6c4c78503071621bc19094730ebe1d04079970713d1046604b8117001a020c04282650046046498e83a3019a21a40a081978b0e0d6a0a0c1370c121aba08cc097022e0a4cb08828f001a02141508023075604ecad2838b0042268439a8cbf083a56c41b24117854207bc04c800d012e02140168117017e4c74bdb829510de2d5c08d8137023a24541c283a72fa5045e04c800d012e020c042802d00460d6c08b818306d214741714117875e0264042813b012256941e580210232045c4078e7e812f00b4006861d04ca08e4150802306b60c240cb86b7012e0a4c0a084ad0be632bc0d9906d21ae00e42d9821483673274454866e828331d45074097801a008c150802d012e0d6cb0d8661003a08e435b81410366010c1489251105e017428e850708ae080c44c82d68283586c330801d04720114a5f8141105e0174256863115ee226410184cd182d025e11c89a9012d07be363885c836706cc2834197949e1e2caee4097812e21745c98a4e812f1adc5c680968217084c0cb40d5834a066c44940979246086a016c00d04ca0ac4147962905520174a5f81d703ba0a4c1508023005a0e8c0da82650cc21af41ad402d80460ac41d58363001a0994147962905520174a5f80d50526187411c82a1005a0d74aee8935042a1e7c3da8ca3060240dc34e8096805b003413282b1051e0aac15480232c520174a5f80d503ae1cbc149838d29560a5c30e8239054207bc2cd853513ba02240168ca3070a19944c882150f3e1e943d4810b0fd616c41ea8ae90d3e5cf20f7d263066a0d6cb8381ee8563003413282b100860a4433996290cc10ac600682a100460a54140827f05624f5436146c786ba0bf4aee46c384ca19841ad86bd24fe49e41578739302a147416b46bd879215ac28e850905ae2de2158c2650da20ac45cb975301a251cc357873912b10ac64d4826529562d8c95282b08d3b102453e466594f60afc64846618026589a312d4c70a11187661a8665215e172c856453988de11642388a8482171ea429c810b043247e21b4c0af01fe03f442a8d250a31045e08b813706d117ce8378c9d228516c64b78219148d042e3da87a90216445410c90ce89170aac157829116ad121619083790e810cce4638454856324445bb42a180460a84312981d05420ccc011800d26a25edc47385f32cb655c41588fad0e6a1ce4242848b01fe25a2245d4812c225ecc2864485af6e239c0428368879702dc4a24333801a018c92882a126a2197c7d688e701e60e12150c02315fe0034150802307960ccc2428cbd2c2d1216102896911cd0cce006802305420f2c27c84f109ee143400688e7010a018c65e83f72f6e119c1ad875f06d20ebc3a084e9091615d2150c00d00c6008c65e83f909ee239c13283f72956596cab8851d0112011400992512c36533c27585b10a021214529835b075e0ccc16b8ccf0b2e1664447874110e222e4150448586b643743c583af0c3a121424a888f209210a482045b1847216c428392ed22ca3fd48a3907322be269c3c745b18d6e4bb43af835b075e0ccc52e85328a0f18cc4fe4443850219ca1e5ccbd2add0b8e14a89d103050a861e590dd0541086e35b81c3971a18c20d9ce7f130e05cc10181b2821f31c43018c7280470b8c087800d11ce09940e1872f00460d6c22182050436293a171c10f001a070c31c864111ce020c2f982b11f5a0994453835b05c62de210dc739043603ca12ad5790529070e087800d11ce099404181c3040a141c2c58b530e261c34284809904aa1af496188b3265e2152283c10f038624e400641c3821e0034473808304ca143428585070d7a216c10981c28a0f043caac800d0a1613e427884f70a1a239c04180850c72190449e896701321a742748ca906d3) (ReplayFast.packedGroup 6 0x465c4f3807102b601e413a88ef211a465c8928a9f230e4afc3d187bf0f4a1ddc12980010dc309d403685fb07f2083c3708297046e03cc36086b714f222444e9863d12f229ec53985432e191b8616086630059056e8468079232e449454f918700da17ec1fc92bf0f461efc038825329924a24a3b82970f1a1b0416086630c561b840ad8a328dc317ec03c9197041e10348c285df2b7612e4370415ba11a449403c919704a621849f3828f185645fa03cc9fb1dea27a47c29125211a094403c87c1134e46142ed80e7253a0f6c007900905ea45d4133881927a2198c14b82c080f3269c8c285db224a27a47c289fb1dea039c84682510eee27fc8c3805500f24a64804815b13a127fe4d3918513d23e141078dff231e10a445f9188934f27a44d38f8493d30a4c0c189e91dea27ee134808a93d34a648c2918f211a4494128840b193a10c42568db72329279e207918e8d5b173c12c92bf080e1ab24eec5cf0d5a05924eac4052ff92746b7f9174936b187c95c83de936309e404749afa30a269e219918e9127558c8c240238046023caf1908d04ca465c449912521c621243d387952b4646144c0d58f1f09008eaa8827900fe008a449c89321c6241e132808a9127449412985cf0bce463caa0957f0812461c66191848a07185402e800f0a06068c44948c58b4e22e23d6c9d5120e26021d4c0692e0506f60de8740867f1384b004179857e2c640bc41cf86920d1c57341bf8132231419f41bb87521eb40e7863f037e06dc01196fd07524e7c31f81ba87534e7c3d681cf0752026405f888503960c14b0c48b586465edc0c647ad8116073e31f81bf036e008c31c8641075202649cf81cf031a22d406080b9052209d44d387ad175a44bc4f186de934f12cc78885a90dbe44ba45ad39f0c7e073c0ddc1bf036e008c1d488b503760634286891389c20c9245ad39f0ade14320e7c0bf020906de31f83a901324e7c3208639134e1c343838701135e06340df89392dea52c445a85ed039e244c0f081d9075a014470681b72b2a376c6fa830b093526be05f827924f258724d3c9a7017e26b613c8104934f18fc1d4939f031a269c0dfc1bf279d269e49c8324837f563c0df4231875e5564118815e933701fc9a28993811e057a4c7c3d707b216ac617498784de022a4c1c3311c5524ee11c875981161f8a31ac70d0d490fce3ac85d90e0218d433a893b07e525d632f929f2ace0ab246dc8db25c925be15f847d01f10c9e15f832702f125a615e834f077d25960a694ca92bf07dc359835317ed25761a98c4681f307d403a875106a65bcc07c4953a7063222470c083011521b604581048ea7022c08446fb8df61d4cb6a46fb97d21d345f544d189a2551a167cf93236210b48df4279aac601fc13c82cf011609a413585d72dea52c432185ed0bde32fc19189af1c1a46a44b388dd0782470c21591b88b171d2c37d42cf8b160b3c03f827900fe0a542eb940b0c85162e03f85d7017e21b43ad86cf0b161c0c04888e1116921b603f8834859f0a440458211013e4b0c10292ff29020084108807f0bae0a3c4368e7f059e17b44a98cbc859f18ac14782110c4e0b3a4a9c8dd0b15027e042886f0d5e027ca39494d875615dc54a92a513411896312808892832afcb7a493d80720852255c03309550196abd8065046d24e631f800c926b018ca5f491992323012499c91116e5248e56d82b51411247e79982091d2124563968cac9223156c2a18b6a90eb21d4777918d081a4602487c5ef15b9242e16b92690026553c274479998461e62481c07f160a11cc58148ef80fe00fc00648ed8bbe0032473c00f2a9d239603f832289eb13d44ba48e1815e27ea46dc9531d9d1b2638f86c891af0774c07973e91a716b447e48b991760fe245bc39b16b922a6598955c83b7076c5a348a7a9923c42366c6010d99043eb168f37021d22664d88274912f083c036802a911702a420f4889871613fa43fcb6f08e62db243ac8751de610247764875881e102c8c145c3920a170a305c0c31d7a0bdc3054871911631fc5c2486980fe4bdc191485b96de156c648483fa192493417591928ce32dc49c343278c0219c2183c8ed060e10c41934821844252aa193c32718a5207e4fa8d4d0862351a40ad2750d25203e474852c87f70fec33c46a58bba1a921d3c3a718a22ab234ec69d13051f2e46f8c848f734b2c83944418f722af422047b9a2c641cc12b912e8f1718fc387802c8f0b289c2a78a2c8ec33cc47de80e722c91c463ff82368d8f41cc89e82fb1fe90b3e01082cf05151b0e1c78bb686430c8484791a104a6449a1d3ca131d7e2ab21c0c381074e2d2210dc21b17162e3c2a18b8887834b8c1e046bd8706367c481448f8d7a2a842a18aac88a31044a75848e87332aac559839914d10e9e2a88bec826f04dc1d342e78aea2054587410b85ce114408546bd8a9e14dc55346a19656299a34eca0d18c50b263868e16832f0b240cb4673a502051a337c6a10e021c1c61846658612564c8b7450383be140a32dd4d706110c8e659832289a72344269421b8aa2086a298c75b0a610fbe32d83ee8933159424c44e589ca1c42319c0bf1519182610988208be7007403f890a8b67007403f89b48b63007403f88e08b1f007403f899a8b0f007403f891e8a7702144ae4017875e005a283c20f1299))) (q (ReplayFast.packedGroup 6 0xa2a0d0d65b0f76028c94f828a821701fc00e86770cea183c03380ad01ae1a3438981b109b615dc54a83aa81af16f426d86350bae571c06b81b1051e1c4c4dc83aa81af175c0d040ad8cea19dc08580ad01ae209c0f0c89d0305068614a825503c2036e35c897881af01fc00e83b6815b01fc00e8677082a019c2eb807f003a56242de80ad2b8e035c35d87c481af042c05680670e2606841bd8886815b019c3898675021619dc44e868d0bae0a3c03f801d0c1e562406b80db0d7202b4b2d81290486013c13081ab0b32253a121d65b2bc660543db40ad8d1a00744608e2b015a013caf187b681b7183c03f801d13720eac28485150a15035e2eb828f113a1c4c4dc80d701b60eac2b0941283d714242ae850a81af2274413868d0d7216244bc960f16d20484008802101ae596c130823d0b320b9a0f0c985124e4a94110849c8217019cac48d25000a08e403f810b2bc6026e02883ad076210cc4028da31bb6347c50280530135042e1d792812d69026e4f08dc680cf019c0108019002207ac30785d70cea19dc03f801d252a18fc20a88730216090c92f809b01ae0ccc3d883f92a9602ac35c8295110607841d781d90e6e0eac16888cb26de1a4a0f0c01907f201fc44e81e0848701fc00e86770cea183c0f58067003200840088873021610542eb9295090a090c002881f086e0ca603c8d2484872274008929500fe142c0f0d61b16f20d6c0af410b8bae5bfc11b83290a15019e0f5860f0bae19d433b807f003a18dc20a810b0a6255ac210806703c2003c94a84fd099a142c4558625298e5ce40af835b075e22745bc41e187ee061c27e958f099257a4444850a80cf19d433b807f003a21e43fb87b100ce13c41f8882703ba075c0c38520821707ac286867700fe007420a86750216563c9f7889a821719dc03f801d082a18dc33a81eb0c1e042c374889a821718dc2eb86750cee01fc00e84c9252a003c08587330e7623140f08497048614ba0f0c6370cea18fc03f821b08421214227925e8217175caa186370cea18fc33b807f003a220c0f0821b08421214085925f10f21fdc94f80670b4e39fc369838d083a289c5508aab14261ff4556441d88da10743a48a7a913725ec69289f500091ba633a807f003a175c2e386772532142c45581e108420d92353c1870a1913f627e897a8a6314340f5c6770b36523c0e981d503ae076429885090dd2183c2eb86750cee01fc00e8637082a07ac2d388c10dd609543d891552e0a00644688e7e84ab559c12a45318cee166c0ec867500fe007444d87330dd214c4353807f003a19dc2cd81d911361ba42eb86750c6e105435d889d06b645ba298c3f30a611ba633b859b03b2074ca47867500fe007431f8415051e227437483aa913719dc2cd81d9291e183c2eb867500fe007446f88830e82171c44d88ad075619dc2cd81d90cea209c3478182915b175c03f801d0c1e19dc2cd81d90cea1d0444d88830a02523c94c83ab16c6185402b83f92e6a243449f41e18dd6078496e4329a5720ca4a6a44858c7e39a433a86770d4e490cae588ad1cd2430417582f705fa462c8e191ed0236564c24282d4915b39a4413889d2486462c17590c0892f16dc96e8951092d20ae270850d0af60242312c82b111112c639a95f12bcd10fe258843f239d12c625891c9096a46b2258d277096246aa273c4db1ae908c60d780e589b60394aab4079aab20a4c03c83ad075e196a03cc625075e22b45d686252b0208c470a8d9300a234546e7807909cd22b6312808a8463189439b8731076226c494c82310c3518960288217115a55644d388ad09c255642ec8051042e1cec024826d027a1894286939f2ad1269e13c826c915b5564456413d809204f433082790a2d22b6b8d80508a2f03fc07e88ad0a2e261a45ec061130d0fce2ee83f3117923ce33092510a1a3a2402f805d040623ca4c0c0d10ea524ee3ae937a912714dc2a18bec905b0364a6c481991de09d2341c12f2e4917a62078bfe8b83519c41644bd94de11d4637449d8c3e536403240db81b6122e5c38e9887fb0a3c24542418cee175c4528618847724ec2f88028807b0944bfe40238c364d140af4001a11a0004871918f007a465c12085e700463bd4019840f0475008e01e80010046261a11dd12502b7292caa0403d807a056c070823b253a461211dd08d0002438c8c7823b1dea102c2ea886a807b00f48c78049009a2c920adc03d07fa056c8c243fda53200f211dc893007a09e40add18f086210942199195231212747c2403d807a12b40ad918904764e4c8c2423ba012463c34184bd232a10cc28f95791f09056e8c7815b084a46120add54d007b449401e918f0002438c846815b230a17542e084331dea3e1413c8cec82b700f4ab1815b2312176c8c7937f08523e120adc5db1bfe4dfc082801d117d00f68469009007a463c00090e3230e17a402d91250476056c8c295631dea03bc202807b03061dc43d48ea7051e442a0adc3fd193903b607789d480f3179c3ca87a10eca1e7c3d485d504761034ad0961510d5000600080e1211a449403c919702b646148c780ed08123e1452a8431084a46548c4849d0c5255cc34147c1a9921dde148878c82b7000489295511dea039c4c0400182b63e140008ef5224a008c8ba8293076645fa0adc0011dea55444d7400180f2) (q (ReplayFast.packedGroup 6 0x1434285976112ea54da02cc62b05ba0164042828f014656ec00693650611055e1ce839b1691028e051829110d9028e148810504f2059c4c393ff2ea6584414780590c56028c2c880572b4a0a2c1c387330e56050c9d1815681474ffc14881050106021413c8167130e5d4c961828f05ba18ac1088cbd0a3a00fc11b8195040a4e8c051872d0516065c0a1419589e61434c0a871d1215059e042862b11da190a042c291010a041204fd64f04e90216147809f00b20b74315821104f2022caa88b41010a020c00682c702ce0a2c02b830882cf059c10886e5050a0e1c819871500561c743ad8157aaf62562067d26f0b8e08a416a409f8522041404f82110c5619043848703131a1c4c1488279258a022c0428083058e1ffc079830d0709027e14892c30c8218ac108809f0ad2135c05388dd05224d2c08282c70116020cbd440a78716142a04fc6410c56084404f838b0a11027e3848703052218ac46e93cf0a1a520408293410f960b1a02cc1bb051e016406883b104020844148961d0502022c357881d29e10166148809f00b2041204fc62b12620a44147819480b3055c13c8291040218ac10883d900b20a3c3218cbd11da0b1c045832f2902584496188b1013e04744c1850880b30a44100862b0a0a033c0538059019a041a02cc21102ae227c0458291040218ac14786af0516016408d881682af18ac00880450c660a2a067c2010032033c0ab89f8814f0a3c14882010c5615c405342dd8c56177432185dd0c56084438382dd0b8e1a8c17382170f9218bc14894810a190b9e2b185dd042218ac16e86a307ba09e416342dd8e0e1c042b182790ffe5544163c00d130d09ee43e8466848b015c3044243ab1e003211fcead08123a8a0f0d01d0812409a0dfc75b11ba166a0d0c18f04e501ee0828a76807b41240df803d001a406c81a84331e9e0a4c178403d834200f412181e126fa06fc824810525d900f612181e11d5e3f7c03d85db037e00f402a8d37207501ee12181e11d5e176c0df8239047e16147f1403d84860784757937d1e9e09142ed929500263f7c01b81bf00f61dc43ba87b50ef600f42cf85a305ba3fa404a872304f64c5c05982c7052e0d8c1ca800105ae40a428e87131ff65ed42a8904e85bb06fc147830911de00b201ec24303c23abc01e8ffa848b03a482441a18486176c94a801126fa3d3c0df8d852b12413c309934b0bda32f44b383cb11420682121c2432aa23aba121cffb0486563c7a74243a0a2039c0578071037e4124082840f0cce29da0dfcffb048608e40df8eaf048a097c7f190510be24d3a121c2dd1e9e563c81a824320910b760df82dd05ce0c0e033827085cf06fc7578ffb01ce01fc51982e720a219dc33a90491756101481d42dd85ba18f4173934520a10b9e0df8eaf00fe17a482442dd837e3abc7fd80e700fe198c03390511fbe09d435692bf0b9e40ec3d187bf05820a5c49b82dd081e412216ec0e70dc23ad20dfd551206a01fc1e882dd2076018c0df92511e9d0b767ef903503c241443318ffb04c301042e782532b3e50f4599425984b2015401984ab042a5ff430686ad03ea1e7c3a68df11c59090e12184331e9d090e31b863d0486198c2c7807f05223f7c7fd85d50082098475780ef007a09444358a331d56015410a8fe300ce09d481d87a30f1a1efc49b86e084c301047fd824303c2010c828825302b6178c2f285e7084a171c81d8fe320821f041ef80a104ca11a2121c40b08123abc0f09050846308e404541e19fbe022cab190351ff609a47f187950f3e1ea411c806703c23d3c1488fe90532086481d85ef2de90786ab19035037f10cc82441a9889206a446641a1885e41020cfc2dd000106760ce855b0a9e2db20cec9bb191905c62eb94b10c2631e465e40d782e201fc0338c3f098e067462086790eba142ca63808906b609945bc83c909f2035c09484d909b6554429a863f033e4a1414a897106ee07a4bd6844903220e8c4c881a114d60f841808af0834311c42368399155a1a6c1d3419f82e20a3c148875d0e5e55441328067187e1fec31f807f09b6131c26c850b06b60564c0a81a1033e497c3778c96833f06fc0cf91d723ca10b47cb41bf87c240b20d0c28f0c6e01fc00e83c10efe0fbc181419f85f65ae20cec1712aa2099403380d7187e18fc03f80ad149e1d7449a806309b20d6c04492510bee60540ce828f0f59067603f8295250a25c41bb81e92f5a11241c2417180ce30fc3fd84d71e22131c26c827100fe00742fd8815112104a6928811300ba017c0d440d78e62035a085d3ab0709036e033867881af1cfc33c40ad8cf2194c47c406781ae02b4033807f0cee007420a807f09b208c41498675015e5624692867703c1035e30780ad015e019cac4807f0462349400e86750a1218ec286859901ae0a4c2eb86770c6e1054455889d0bfa067c0df80c10252098446040d7815a02bc033958900fe08c469286750cee00743468414815b019c03f80ad01ae0ebc028821701b60d6c13640db8cc2171206bc6750cee01fc00e80d7113a105206bc67700fe007420a8067015a136c28486750cee019c05684db0c6a183c2eb807f003a18ec06d857700fe00743078067015a19d433b868d0d72175c182810b0b32220c06b85bd2b12067414a81a1118238ac0b889c90f6d05c614a85bd02e2) (ReplayFast.packedGroup 6 0x144b64069800a01a22c4c0050f7501ae002806a8ae3001445d4563800a233a2b0c005117d154e00288e28a7f001446f4531800a2372294c00511b1148600288268a070014a5144fd800a2292279c00511390496002812489cb001442b44c3800a221a255c00510791276002881c893700143a041e9800a07a224bcc5d08be29ba0b3c1670d7d0ac63508495297e1e5c158840f081a258c4bb4485840a1d7a234c2f70079113e0f196da889319649da4323857a24220cac1950645110e1bd808a812f0044010809686170044185420b8b9e082a20ec3a303b10f5e1a99748876318dc31e86550da209fc9f2928503ba08942e388830d1626e21d7c3a5020f03443688106875b0344368949304422d2c1408b970d5e25fa1c9d25105290c2e0108442812f025c42941c7825e5d0cad481c700e22204bde42738bba083c34387c30b8e1c0438387fe84c308e40458c2884a7046c47842498ca6536412441e18f1200f20d4c4012ffd01ee333807a82b70c2c7509551203a056c81284312045056e7e8830b1d42554480e815b04e600141858ea104f204a20adcfef204e056c333902282b7409c1858ea12aa240747f78261203e09cc0028fef06163a84aa8902704a64074020902303c210940ad90210bc618a46cd965b03510c2e185958f1e86177c1eb84d7204a10d4811430ba03a0c2c1488fef2046102c21290210707366c1acd39701250ca614b809286174074139cf430866408a083c27f055a0aa41118735020e2e0c1c442478a8e1b643ec88590b15079e1c986f683cb0d34b2e41df83ea5b3ca6541d984fe0e0c0ee85c0820f09fc14a409b936e2fea03cd12f22ca0be47fa4051a2c617948a84009938a5762002c00503ce076403c80510012563c0834051800a1cc40ec94d280131cfc004873101b601e40028051042e137404d802d04dd026e39f80090e62036c00281e50e76176c487861280130ec4004809b079a091c03c8005075a07640ef863f2a9e004473f84d7214e0eaa123d58f0009026e045896080f34f3c00240098012358c6c680791bca36241748dcc80f3363400483011ac50026406800580f255646e783af068201e400280090812376a03cc30b013601e402c824700f20eb41d8828f2c3639fa123c00900a217fc10b82712b0101e6aac83290012014412385ff042e09bc03c8dc11a76364c023829904e50ca619a809a84e7167402d8e06813700242ff8051042e261c03cc0090bfe014410b83b104e6057c97583cc801300241858079000a0eb41d88295140a2012004c30b013600246b28d328137026c185c0af0651026e03c80051a7a10cc70f4079883a01e42248d25015e11a4002842d00a20ebc1d885d70136113c1ac849b0616384c7298e0a86b302bc234800500a2085c39f81e702be019c0238359100a1154ac2409b800a10cc0288217001a019c04588db0135113e6928005086637d46c4824a883b01e469280050866376a03cc44900f2001420e8535103d107620e8dcb00f200142428433092e113c1758e6e889f113c6d444979b96113c6fd44859a7234cc1758d5488d309e4975444f875a2a6220ec00509ca107422785d90866335c38784852ac9113e002843708391126002844f089210dcad88e7a889f36b46c0844f1d0636241748dfc889f36b41808d8088930ca46a8441d8652201a202c07f1325100e3429330878713c41e143ef84f202221f0c6912b710f76029872287b301fc56940b381ce02ca074c76101d203bc7c043c996b62f1a1dbc2bb09850e9e519845f177108fe5838b27160e103c11f439981a608143a943938e2e1b221c5c363297d0dee03c894486ef26049bc436380f2140a197c5cd16650c360fb8968860b083c33742f180f21f4a173c63d11d9016603f805885bb56fc3f34155841e055206fc3af01bd0b5696a8b94858f09e449242af809227aa153c20111450a0e06d8baa84230844141428588ee117c6324149adfa09d2049c08d00fe0524142809315225f2a142c08d00fe06ecbea81492f960d4cbeb82850fb61f7c3c38793073656a4bcf8d7a850b023403f81bb2faa0524be583532fae5aea0ffc88506e9065e03f80590529052656d82b71609023635b808d02920ad415341498d6e0a14046c14911ee065c0468a6f26220dc4491408d856a02346018c070a7e1a7c36c8ebf1245065e0ff9310811b0ad460682b50d6e0a9c35b808d18820d240fd82b50eba065ca9e8bf90fb64b3c42f86b12ca507fe0a488f70a022464359831503ee248a0a4c1ff26220d2415782c714f60e7434d88670a523b643ed87df0fb22464539885f106e2164b658a6f2e521244988858d0a6a154ca8e8a1f14be57cc152872b0292295a163c63f0d6d0abe35b82b515460a9e31f8c0e850b18fc53d4149875e4c4435b808d1882007447b814906921a6c2948ed9123229cc36087410dce10520a4c08d0d6e007415a83490d360e7476c8149180e300cab58414832f0e4c36d86f3262207ec15a83490d3617442aa8c030a0222ba0cac07f24bd059e0b391b5080a3c020b3c403081e3bea042c62f04e5016602c945f010a016414892da810b021413c80590c56059c15395bb058d059e16e805901160344157890704420a3c13f865a810b021402c40a389ee0362042c0d104221904148828125b6584443686af1096))))) (q (q (q (ReplayFast.packedGroup 6 0x19c6de887b0bb2266a19fc2bf14390c76097839b02b501be93a806e86230d24560429d847e251c17d8b14850701fc00e884481c709bc13a80610e21000e00180e283a3000c0e8426180061ca20a1c6090285094e32a80da8483275c839423780be52fa10ecff920ee0c048b540b388e6163a005c63f001500d625e846d08e22a3a005c6532f720064af086290836002c28f80110cea195431e929501663c440498034816701fcb0d40358cea194c47c95e10ca2195403f8663006a497cafa855d016609c413a8237063a2532059c23304c20e9a01ad07322c645443568ee48017194c314888b0cea01fc39a841b0a5e5ee400c801125c61954af0961b0c7a41847888093199d000e0018311043a17642f7861300ce4ea2001c00300161a02010c4cb0785002e0598241043a1b743a780210016094c36584cb09e2129c17486f8804309043a7840d0dba008410e8403006a558436584af0dfd0906141829d0ed6087412083110d96132c27885088623000c340424180061a04010821d00c61b74b9b882b04ca002c3c186fd048220443ca429d8dea1dac00186810dba018c14e82f500150a76010808b043a1384a5f8b4d027a02d41bd4283843a0a0c6de876e8507008410e95291a31094e25b9745107100d62e6803507aa1fb43d392be80970fcc41a4003843a177410e80030d96132c6b640038042000c02589db0439000e001876e822b4ea42ec810d80ce184a001c003095e12dc086811510161fc4141410d8016008410e86f904a61bfa001c0030fca1d8c4048de70505000e10e857f0b020c446f38489090e000c08685a10cf60f541ff8401067e341414e8d26867f002c19f821c8623202c3f883110507146c1418021043a0f9c3a795ff04f2357c27085e887cf0f9c3b5431190161fc41f3876b0622202c3f88283043a1bf4aff874e848312dc6f3402180420fb410e8ea50015008626086cb01660f4412080b3043a1b5c010842d0da900863149605004212a2260c6d70166087425b8de70ece1fa42ee83ed0e1a10b436a95650c5201fc00e84c10e9e20e49b8876b0d02586c7d6806316d2179c2cb962e89831c3426c86770cea17121f6c0b307a20902059c21d0f121dba017c02f01650f9638685dd0c99045633f81151a610c461ff83e526e10a0e2c1858107d90876355821d0bbe0f6c00583010db90876355821d0dea0bdc36e421d86220874120c6d70dfe10dc3b7421d801a18dc3c184c106221aac36b876f085a1b5410e85230a3e1b2c73288130f4e0a0c3a7806704810a0ead186dc843b01fc00e857f0afa559c20d8421272e194c008802106660a0c3ae8cc11542320406b821c89831e0c18886ab09821dba268c5d3049e24f2260c4c109761bfa260c6d7096a1304294886d00161b2c9ff84d08a531b2c2bf83d3085a1b5431496050a3e586c53980e70ed50f9695e83e48a370ffc1f243118d560a4c36e82fd06211046031839287cf160c2c0805508020f9a1e2c251042903b602a80ec869f54e4857430d84f201fcac7800d04da17c4b7a42bda79e3c42150c56b0af5098e4ad83c5052e0af2062cc4101b501de60e80771492300c56f80c512de306a062c63f183a01dc5248adf03ea2a2c60f407780fe031415082bd15be306c4ad834f14b61d543ed87b310be300c302807704c6272c60e83010d990af631283af018a022c15082bd25ce065215ec0d1020a02bcb0e851b057a0c3457e8abb161618141cd892c861b1d541a7830d0fb61f7c3ee87870f262144208839b1af5146ea0380d12c3a024403f8b1d18e25b741a7807712723a7a1d7c0c501164b9c1d7441196ce1e445ba43af81a20314045961d01220a842bc84110a360af41d78ff9163604bc5be451b80fe2c745bf8ccd03ff1d2c0ff85b8875f104415082bd075e2c8455d839f0a350ebe150834f2b810a860628b9b0542071c5e842a181a2022cb0e82a1167a2b2c0fb807f17a61d5423985512e8220ec3f094e485430e6c59e41ff815e21b20e3c205130103ee31288e4818b071c06282a111de03ec973850c81f70e34083807f01f62d8413c88b70c225a145c040fb81a2080443080bf03fe03ea1d6c05927690a860e380d1263a071c2868091075a0a8435483ad06b60344102861100fe021c28e8894875b081447783ac854308141d780d105420d6c048861100b2329c9e793970a52065c38780868a530a4c971895683cf547c01883e8838f307403f8c1b1806180456f81e706a6071c47791c483cf300c03f846f1835071e03f8c1b0eaa2b7c1a381e7038e06dc5a841e795be307ca7387d910b21f6c42f839d068e17fc03f8c1b0eaa3074b9081e6820314a402280490201189602c939687d30fa402a877887e71c3c04c83f28c1f29dc5578a151d1a2a6a043c98b010e00f4175c2e90001021e17580868c1b252c04445fd80ea2f02002c0052d8917a600288f2837f00140df43f3800a0fca094c005025105c6002817081ab001406a41bd800a06f22f3c005118909060028240875300141d445e3800a22e227ac00509e9173e00288988543001415045c5800a1a92052c005014903ee00280fa855f00141574549800a15222e0c005111d069e00281a68b4f00144f745a3800a18b228cc0050a3108f6002823c854f0014153459f800a259a2cec0050b4d1646002899e8b17) (ReplayFast.packedGroup 6 0xd4c3ed90830ace59ec14d881b03cd01ee0298501006e135cac7802f2ba201ec21d94d9011a031c3078a1f14f22824538874d029a0d4c1df83430fb604b43c3881b10be4f34a8f97310c060fa2063c4771816323c5828c7b16de5f5c1a983bf018e053405887db0fbe03c4004881b10be0744a8f9731030a27747b0408d88e211bc307407b8a0200dc29c828514da1174307405389be563c28a803709ba5844016892a806f135c26f84dd2b1e00bc01b805300f6145447a961103de53740f0834d011a109c21a802d1f1502360168ac480f7014c45a803680a700dc26b84c9005e5964029820b0439014e01b965909be135c01785db253a019c0ca89010902115201bc4d72b1e00bc0299563135a01ec0338037032a0dfc12489bf0c7e067423883f2806f014c03d80672b1e26b42ed84d7005e5094b9a875d268a04340eb84fd25561b4c04680370c7e116450b8a891442156c526407b80a6563c4d685db2ac6137430d810d0be200b4136405389ae13240178053041601ec12c85a5027e074c5a942598a5a30e4295420b8ff614ac29781dd262a2542029c02f00a6082c10ec5df032a4a5452888788417014c03dc03f0319014e26b850100a61b3c31f84d709ba00bc2ef9551252a004445081ef00f600b413a407b8dbe26dc01687e280a7014c03f893b2dd21d740498037018a11645448a21142e2a042ad86d91499014eac7805308e211bc03d9481091e2aba03dc20915d1014e017809300a6188c412828500f610a491b9221166e42e203dd58f1f82554403d420988de11646528cb916265e5c65d417d89a64b7c0458209010605f2104c52f0a5a1cd40508cbf11d106e679681b9248106ce449841717cd04467989227218a0964922409599aa2fb42aa8bd080a7014c2a2893280a72444643402fab1e56241bc880d08621e242ef93cf2aa24a5400781b3005e247c029828f022202543c6820b0eba0824ae5420b847253247694209843a01fc049837f081e09d4037883e8223177c94a800f0f1220349e79551036600bc029811106f24bcc1bc95e10cf1014e38587050bc6162c27b85010b3e194c082818d2b9500be2ef9295001e06ccaa893cf101a1e24017870b0e0a178c2c584f70a02167c3298105031a1e2c125402f8bbe4a54007837900a604441fd85df252a003c0298111002a00bc0088379101a1e2427b82090b6e0712104c3f71122194c279840305da10bc4114111997a190c1fc84f70a7d014e2ef9295001e06cc147878d005e55449e7843100a6025665e83f90a021d7a029c72b00fe1d741ff87b9006e10d47a8403788e2024a017c789101a0b5c01e81b3095e177c94a9551006e0de4175828f11d604441e3820b04120624029959f0f3e1e943be802f220e0f7486f402f805e10d404a911880a744048b6911b00a62782105c8eb1d263f147c08f6d1ed6014c14c820a85d75ce417d8275051e4e5c49b82ea85af0c0416b42fb851e12ca16bc80d05ae0de4aa881b305f63d1c2138f4885f73d3474385df252a0044314841f1e92103c14783591e7d0b5e25785df252a004c008800f279e12b4406843105f6102c31484210a1e547416b84351fe90b5e33e95a3086a1e7c40484871ace13ac80183f90b6e0b5a205c80d086a10bc81e42fb86f2203421a9046836720343c481b308160bec3c4880d0366102c0ad83011f3610d4299440b896e102c50c44b79ec610d4862440b85fe3cf421a840a836706cc8508fdb05fe432a0d9c1b305f70bec17e803c895f10c4257880d20961e249248301218d12be40684310f1212bc7df8f4b06023d7a257c80d08621e2421a90bf247e0c04821443189e213244c7440b9fb20bfc84f43c5aa3a281446b852c86ff23ec60043798bb60da62f7810c833f0bdc0cf42b58bae09d2086c10d0c3107861bf8b1308be2852094c61f04d903be1bc86f081db404c077900d0bbe03b47a080ef26fe4032076c0ed02523a7a076cfcf01de403407685d303c103b67f68251056a406405789ad003a03bc80680ed0852403c2b09010856b03bc80685ff06d23fb2077cfed02523a7c20580ef0cc60f447e782b5193a10cc21284311e82404480b86292ae630dc50840ef9f9e01042ea8fed02523a7c20580ef056a0f143d187bf06530ca416043838e0e126a094d0132aa240340949019081210cc2128fed1e824044148838288f30c2c6514129aaa2404c8068279086210cc80b81291e810da680c9013081e03bc12f8071007e09d4519435188f25aa215ac25104b63f3a09ac133026a2ae2085c10b056a142a085c335068a01fc1a881490eba5ba4b2c94e1018a036c9e7810a856b01fc1a2835106d230fc0dd82b5066a4a0415991fd257214343e18079297e137c60a42b5868a01fc1a89281066a5b5c0e782b52e4d12a6af48adc894f024c1c2435180ce0d120aec35106a62b5a078c07303da1f6c3ef87870f020744078815c891f28a45588a77142a5e5c54d448980ba017c2a444699662564a042c65f0f1a4d44042442d91de09b2080c0910402040220dc07f061a4d2220bc54f17c110364e085370a9e27b2201c49b0dd6168a027c0c1009d081e2b284171812081c29281e887ff123caf883f38f0a15442ad8aac87db0bd423443e78442030405c801d044e20bc44f855287ab1d7406d40698336069403486a68787)) (q (ReplayFast.packedGroup 6 0x412044c045009a012400a8011001e061c0dd808902fa065cb1d83750202218400282010362024c00685cf175a098c30b80c307ea5eac2788240819f0a5473f862b02e6189c0678386811308240dd80150022003c0c38045009a01240cf81972c760dd4430800504020e8c049800d0662022430585a70bae246a044c0150026003c22994390112340a0cfc04d001a0054008800f030e098c0dd81170d3e0e8436f8045009a069c0cf8397022a0d1c061419f808a01343058f03069e1dcc177819f300613ba0d3c0150022003c0c382630dbe0f34026801306621e3406c80dd04fe056495c81a7287211a4ac98691056105f60dd80150022003c0c38045009a08241ab86df175a0f3408b82630d3e08cc3c6817d04fe1aa432d417d84120f340268045002a0044007818706ae1b7c5d682630376045c34f823301b213c40d8819b034a05f4a55858904830e5c21f4233818622a4781417d86ae4a240be4209808a013400682b5013d05f636f8bad0752030a0a1d7032512182a020c27900ce023a01dc19f173d00e601d804100723e7a01dc03b215502a6463802b01521ec2083c38d020e22da054c0a903d1049e03f800d02690396b528092811316dc2d78233138501f62808bde80671d1c34d807d10c619a438f803280fb1a6c39287212cc62c5a019c84d0ded00860b494b6802f039400b92990042019c019807d098e324c1c288ff0c5258140dd8d74802f005c072407d806602248b284cb00fa34bc3634089848201f603e8017804200cc00b827504e220ac1f083ea80fb01f4415916480fb41cc94c9147006613348b080210472005c77284bb024e099c28490d909d613c48a88b0905fa31cc03e829f0f5d0086044802120e61b1c2678ff5095a050c9839654811300844159165041201348a384bb22c256c4418402180423fd4044817d009a0826a26803282fb005c8a38c1520e6331464e4127a25e41cc41588d48113005c0108ff5253200cc26684d522ca02245848091037631d2044d5452661009e2f7810c80430084839812b004e133a010c12b0042005c772916322a2101c66290730066133c2658bba804304ac5038033024e00844fe4033806605f48b284e1011105f6019907302fa137c4eb417da0e61a5401984cf09b61a541f588310fea333a019c17d20e6133c00b8ee520e600cc1049163198a567c104916302fa45948af80171dca1e943f5880d2b3a451a104d07302fa459410489de843b17c40864209a2be05f410e85f109f6084c94c8ccf070a175c31485c70d161a3c26188ff001a1c4c104421da2ca4a648a384b5002e236c94c914720e6175c64e8369161108268b2913d05e644ba0bec17d10563fd20bec12b0111050e2f0907305d253448914017802e039683984cf011341cc7fa86c705d252a48914017811209e407284df228e005c477808881cb0224477808904f2005cacb9146811301140448e0300a2137c1c58cce80a3136c2444017843a050c4c38061002e01440d68291017e0e4a028c017043a0f440a1808b0ed201144e7820900a21184314817c80a3136c28b80e4802f08741e88143130e11048b19073008244bc6678017149e01449b284db20e6042c1649403154908761e88275182a16a4897420987a2050c00b8986828724a489740178c3e13dc2fd965b2e72083c0318045297e034c02c83df0286005c27382f1199d009e839812b0d8e0ba4891870f004d05de380838282b729ec50f8a750f3629e203cc0f12502190431c81350e2602643848703131a01e443b85c70452068203cc71301321aec09a863f0e061c244c680f10376574438681770ad206340ad96d701e64d9403c415b8c8a14d42ff9365098e1a4c165872702b60be48f841778e2604d431f80f103761c34048820902ee0ecc0ad420981222962086c5d7021904d607883450e061c2410480f103761c4c04c870d0c72190409a853126ca4a04b6b80f314b1082627e827903cd04d635d928081e31c4c07880990c8218e438681350ad2136c05385310412024c52c42098cbe06546964135837603c404880ed026a2ca20f7ca79057e323a078c7090e0607bc2eb80f083df190431c871301321c24381870d2b122b644f185712cb655c4ab796170b3a1db422681ef0ad24e7c2cc92b301da34b4104919905fe46c2104c40918d907be389870d0a1a136c18441e7883604120f0c05706f5074635780fd0a31031e06396f4830b46c4180909082ef24bc15f8994825b066c0d281e8823705dc5b141038b6a16b408640f189fa0432063cc4d0c350236033836080f7046c95a4037806252149c9802f057900c626484d7006e00c403d81950a0250940e9808d00fe0654a47863f018e03c45368a7314f6287c209839f283903c622f8b6518c215b463440c788e211645438a7f14162a24bcb8a20811b2a4c407407b8062135c264802f0ca65cd422a807b03ba14bc39981e3005e2b7203dc031005e014e43c8653091500c602980310319014eac784c909ae00bc0188195300a32fc39a86572aa20dd42978a93084100c601b84d72b1e00bc280805300f64e8c36787430e5e32fc57480e1041202346328c8f160a31ec42d8cab14ca0d4c1df895f029a1acc84185672cf61f5c0388031049a1ef408182a31815023622e8c6918be2bec633855b28620e7c0a686b303da) (q (ReplayFast.packedGroup 6 0x1fc091858d032a05f40ba81bb030232fc233841903362dec4d285551311066e100806b0a6a054c28240bb8176066a0a9c00501a6054c153819a8303163429a8123028605f40ba87352be21fe40c0419b8402158c57c41818402065406984f5000905f60a1807f0b1a05962a8846d10fd054629084a2828716340c6863f08ea153c2368a7a824711b423a84730a6e29cc03f8c82816b050c5f780b5056e2e8464d8123038e2faa05ac14317de1d540918beb016a4e7c5a381f102a20ef43ef8793033605945ea85350abe2f9413e813115a905960a8812317d602d49cf8b4703022f140cd8bd50aae0f4c9e791d882a3048c5f580b5273e0e6c5a340b597e60e740a18ad503ee2fcc0be8bef034e048c5f5814302ca2b540fb8bef0eaa0ef43ee88510fb221645f98181178a05f4490855510ca3fdc3368bd517ca1914323815128fe15045e68a3f016a0abc65f4181828605f45f7838d03022f540cf8bf315aa07dc2aa81a7932e3fda0cfc14317de1d540918beb273e2d1c2ab836b15a906061c681810337050c5f7812317d64e7c5a393c30fbe1e0456a817d0d9e28fc4e380f483030e340a1812317d605942b5820317e6166c280872b17ba2b540a6814317de1d540fb83bd0fb221643ed881b02fa21947fb8be50e4a13b4af8417d82862fbc0918beb178a11f42318a3f07322f320a1c12317d6050c5a3939f17e62b5403f8a3f03f6067c085808b25fa1f6c3c38bc5138e25945ee850117aa4f3c1e983611df1050e0c0863f02fa2b52091c1230336050c51f807f02c9050e56a812317e6066c1b38b468247066c5a3858d0c7e2fbc0d383a5024611fc64d81432bee076c1cd93ac828718fc0918bef147e066c1068b468247069c1d2863f17de066c5a38345039a0adc0458ba103b256f40a1836102460dd41cd974d2015073631f8bef03362d1c0f9858d068a0b543ef883711922f120d3cbb503362d1c0b4858d0c7e1bec5f7839108e615440a1865c8337066c0dd8bf3034e2b541a3849e834f069c5f78c9b056e2e840e4c08b10c1069e0cd81bb17e6067c08582b8833f0e745f9419b833611d451f419b80fe11cc5f7417d82ca2fcc5a3807f062628fa0b2cad5168e2fcc0b28a3f0ab607fa0b2c1c917dd05463008151027a4e7c1e480e119360d1c23e8075136607340ef41518c022fac09e80e119360d1c144413d827a2b4a0a1cad5025e2d1a09ecad50c022b1a08dc615001e0912088cad3147a01d45e140dfa9d21392067c47d064d03261b0815e81431c3c6fc409d822601960458065066a09e43b480a103c20272050c33504f21da407f808301fa146442a409d816e0a440458065066a09e43b48043010600ac13789b5013a08a418d81512b1e0a4c459811b10ba0aca04ed28100c901a602180a109a609e407e808301fe02f43b4826f00560dec0349567254a02742818153105901a64da8069098a0ab2034c0690b6a16f428388d3122d01a6015841f13e232fc0a8830e80cb022c03484d311de019205ec0ff0426074204ec28d124d019607f808301fa09e407080a10472010c3b4826f005607441bd81251622563c48280ed0f5605943d187bf013a2b64237861f0bf65ce422382c125720a5c032409d81da1eac0b287a30f7e0ca433391af19b63272034c1132b1e01a413c80c918da46ba044c2652c52024a034c5ff2b1e01a4089808b01fe03240418ad904de280cb9c8467253e0274bd440698226563c0458069011202f406484252251032603f8242817b022cac78069011203fc04180fd00fe17fc3338425084e163c42a849d048601fc5b78b05235a03b41498135026232ac190408980fe08e400b8089094246a4256842b027a470c05e81351c2d02261328b59012501a603f8069048646e2034c0ff0116020c07e807f2b1e01a41078265225a469c3338a55160a2dbc42a8131093a03b2034c08b00fe17fc121826e809b43cc10f91fa802b55941b24011868e2b02007c0c9008a0134024801500260044007800d05ce01fc044836106b6023418196a50452033c0cd81a501be5ba403440898122136c044804d0092333a072c195002d0326022804d0286030e02680450112305402287e304ea02240228049002e04141d38a33180211dcb748bc28113030c026800d011a0224022801510560d840728303018a49d478882290972245444840c3819201140268101009a01140be815f0192030c453809281870134061804502fa057c31b863d01920224139861d0c7e581c0248105002a0044007812b045a24ec448837f05960c941d582fb030e042c7888c75022105f6061804500920414064804d0dbe0f340be8f1113c6251c3c682f704fe56543cb417d81921dccac985d704fe161442040c3808a012408280c90112013495c817d079a0364061417d81124ae4026804502be187c0248105019205f4b038f11146616a4222417d809a01140a1c0c90201030e30d86df19360d2406141018bae008a064c04501910226022808906b60326136821d04e902261ab800f009a0114044815f25125c0c5d680452c0e01fc026804901860322044c04d001a011400781010dbe022411a81430b5616dc2fc85f502ee343a044c1010dbe0f34026800d008a00a4044878d0556309419b80c2811304041e6804d001a022413f828f255a196a080c0450092) (ReplayFast.packedGroup 6 0x2f4c1ec81f70ad615945f48be302da116c5e580d301165872096c12b17a604b426d8632825b05cc1d181ca82570f640958be9016a04b49cf837117e104b61ec80b50ea22d14019836a82570f641a383d90a9a5c4c5a281bb17e104860fb8ba705b5043e29a961b0c9d03360158a4e81030cfc5aa402b819a0274788835d00562b64087804502420fb431f863d0e364c141b280811141048604e961b1e21043e04e8f112c360274788804506ba00ac56c808b04de0fb4788808b019a17744468365002a18a420f83050e021c1ca6c80f303790336087802b0199043e04e92511e21033645e8f1080cb03f407f8855024a019204ecf110116020c527802b0ed2033407e80ff017e2154092809d06b903e62378459068e2c4a066c0f906ba01fc56c947329020334ac28365111a0bdcaee40f995b23c4452780590a161434ba9961101161da4071895909fe14ec24892812dae03cc24540e38e5a1ccc39c86c1075a038a015c00d01f253643688f110116241c03f8c41187e24ec25f92ab250a1984b0d802b0a1a142c0f1844f0c56010cb39849108460d9207ccf110116241c079800d187e0f54285835b2aea138a075c4772e4d037e28684b9040e13a206ac5bd05960a2a067cb970c19029e04c8c54812b04b430a40878bda043203bc005028901d6078871480772e7c01d90928003021c00082f7014d00ce03e81bb00fa14d40198077012a033c06a855500ea523c08b407595ae29040ba820306de2f1c04783d300e9035603b8033159628d405a80d5177611c407c40d580ee01f404a8535291e098a03ac0751dc1033e03b80cf17ae14f45f340cf8aaa150c5e74077806601dc2a780cf147607ec06f871f01a9037e03b80cf0066153c1af8a3b03f6144c2888b2281ab0c5405a40cf80ee00cc06a8345016a037c0678a01074207ec23b84570e42433206fc0b5147a1404c068bda81ab596403e4077806601f429a8a4100ee0354a478bf081ab02d456b896f178d01de019807d036629045f6847500ee0d1c56b407783fa1d5c2ca883b0fc258f41e78ba32bf21b0a019c07d0a6a01fc01981b302ea01dc5f68bf108e601fc5f8812b01d6276203bc0330366025403e85350a9e01dc0ba812a80ef01fc3388be9123a05d410080bf139a52e429380df01aa21845ce403380fe00cc03b81210aaa043a090c07f079101de05a803300fe04842aa807717a62b2c131832b0c9219aa090c0330a6a01f45eb815d0a7a2f9c0ba8bc7040201fc1e9861b06de526a019c07f00fa02d40198bf115ae2f1c1e4846f12ba03ae0e48322806701f405a853500fe150c0198a91027900ce05a803308722b3a019c0b500fe14040ba812b01d62b1c1a283d908de00ca075c74502420d4c07587db0fba2ef45ed885f10a211bca7f412b871a072a075c6b303ee0d4c07593c701eb04ac1c6854080fb01f42ad8ab5019f07dc54580b480fb033c1c0813701ea01fc5a48bf115ae1d540f6807d016a1acc0ae83c9278e062c6f440f581ea04de0678b35167a156c5eb40f5819e0e0407a8ab5026e286c28080b506a62ce474696af02fa0eda07ac0cf0702156c56b819900f9033e29a8181019e155c0bc89f717a20e6c568813f147618fc5f4837d057e4f0c3ef87810bfa03d209fcad103da016403f8be90eaa2b4405a8527027e05fc5fa83bb0fb61f7442f8851178219c430094fe827f04fc991818917ea591a0c4c483092254345ec41798eb614d49d180cf0aae18fc0c48a35177602c42388bd317762b2c03a834702f10626067863f0312140456680b5027a1acc2354189819e14040c48bbd033316fc05a4189819e023c29a85450c7e066463e8b5303a6186c09f84cb099213341e5823f052606247474199977e28e40cc863f17c50666567896f0169033e0c085351686033c0488ab50d062cf459c83d30eb64e8c9e78a1b08e240b2067c18116861b3c05a8b3914362ad41a980cf0c7e2d120c0c5510c7e2ad40fc8b4508e62ce41a88b45016a15cc1a987ee82fb20b459d41378a022cfa024c1370092142209bc1ad013206bc0cc81a309c2514c05f80b9026e1394016830306c101260c080490a0206b4ac781af02f9060605c81ad013214341578a6106b505f6a3e882b060d05961e6801682ab063400b402b8056088c4294021872a008208cc63f0231054e3688448828711c414240518b76014205ec0bd011501de1d78076824701fc242412183ee0f5a084c155264d035615b8ac28177026435e40518b563282022c0b3003a181c022944d135252fc11b961b00c601441b180d5017618dc31e810b1112142ca3f88a1028d02ee04580b3297e018413789a9037652fc06a83630bae27ca059c607120e52fc00c805d00a20e2c022944d0c2a035400682950c6e4aac145951d11420d92053c2e105f23f3201ec0ed212e0c048e84001807a000416f80868103082c252981c80d7194c03f801d014e048428540058b1a050c03f8165028601fc035817d0b1a065406981230a6a05d410081810832001465f8735093202ec470810880d716345bd80b2800b048c2c681950a6a050c0698181083205d4002820102fa01ac0a986e3251e126404085bb0175054e2c681950a6a048c0a180d3030208040ba806b083201fc0cd8b7b02a632f41fc419b828601fc56441818f621cd49e5417d8286)))) (q (q (ReplayFast.packedGroup 6 0x9d202ac031101a0034125404f84fe2682008c311069a0042025c00f09550126025808d022a17c41e1878902bd007e3c3881b10be04849e68055003d00fe01f8ccd163a2a44665403f963a0d1c00681bb006b02444ca80ec804305a41a381f10736052c162831907761c5c38c87cf0041007e3a597312a3e257c35985cb1aba179434b88430eca1d8c3ce801f1052192c130402d8e6a111c6f6858a80331984b52400d801a0b9c01a836100ce30fc01680192b1e4f3c1ed9589005e5964254402d801a00d41b0806712761954286835b045608842e483fd250900661b0800d003200b401f9739060500fe016800d003200d41ad81bb00fe00741b08067019a024c043806b082a080cafa948f2cb23a64150850918ea55d421e8eeb07ce03a4536402d801a006401a835b05ce0d84132802d0e5e0a0c9a8806b2aea5a3a016c00d00fe02cc00c836101b60f54043850d0222024a00cc00d06c2019cb748653006a01fc00c958f05260a4406080b9009200b49cb80930ff6033401f94df0bee0c0c027848d02de25aa016c291006a0034149958f005a0d8403396e9037608e43fd94df0a1a12b457b8630807f0074330850b07260fc4199402d86c20034033807f0032563c1498291182a10445274019801a194c00c803500fe00741b080670cf20d6c016800f297e01740d881a506062bb4037822901522244a5c811d007e245202ec019001a01fc1b0835b005a0b9c1ed882100ce194c33c87fb2dd200d4a5f81bb003a143428584db030e57cc9398ccf01262c542068aeb138100b61b0835b001a019cb74803500fe0074016889100be01745ab8c970a1a55ac12a405f81924f3a02ec35b00ba0564006807f003a00b4448836110420b9c0338c3f2dd200d40dd82390a1a12b4ab5849300be13a4adf9815012a024c4a3823f05d221d204acc15002e32bc21982d880bf00d400683610356035c05284a680bb00341b080672dd2142a016c36106b6003403396e9005a142a00cc35b001a00641b082270605006600c80350376003403f801d06c2019c132805d00be018c95588e706b60b9c31b82dd0d76270c27180d50d2255d414a8095047a5cca02bc0c3002d00d601a800f001a01fc31b82e7003a0d8403395a500ae04ec1ad811d0d76313c11488910ff620ac349406b832a031400b4035806a003431f807f06c20cd403580c50eba02b408880a708e211b45568a27065a2aaa088c00d06c2035c31f82e700fe0074033955104ca142c06685f709e20b7427440a7806a00341b083350c7e01ac06280ad01ae1d7403387fb02222b8c10d94ef2a3a0f8c0534111899200bc105821b037101ae006803500fe0444b0d8113001a005c018836100ce1fec31b82e700fe0e1466788a12b0a58142ae81eb0ca601ac27c82068223003401a801700620d840338c15095a18fc11c8111001a18fc1b082390526070a088c017195e333c2199305059902b6033807f171a024c129893b0e86056c0ce80ad03e20eec3ef8837022211d42c94111991a0c7c64540ad96da11d4b5840a1844a52aa01ac00d00fe028401f93cf06c2019c01a875d2dd224ec06280ad0126125c00b40a1801a4f3c31f82e700fe00741b08067007e25543ae81c5018a200452987f30aed00d6006863f08a215e403f80352b9501465159136807f0464354402d8b6e08a4028400d85ce00fc1b08243032e00b40098361007e090c0068197279e554414a8271005a0c14a90403f801a00fc050802c81cb039c51940cf80c6178a064c50b005e592a061c0cd0125029e5b18b1480db01b404580c9018616a405380cc818703240368361011601fc0b38a33088a563c067893b2dd2030a067c37f0a1a12b425040c986c21d62036c02f00d9030e1d38093002d01b631e863f0ff601fc06494c9251212ccb9c94770c3e01b4461893b0502084454b8159169e0d84adf831b0186037a064c08b0191029e0199589006e06e2043c75d01c9013e181804f112d02060338000804b0d54094401380ce012a000c013106a022c1f780190102012c1358269022201e43ad80010e2a009437280cf1cfd0006045826b07de006c2eb8269058e09e4022804b074a0002009c27901160114040804b04d609a42eb8013010e1cbc2f597e500f2029c1d2859b0bae075448d800185a20002043c08b04d609a408885d72ac6040c0b88087004e04ac1b981d503ae167c48d8455078219ca095c0810206021c0df837282230444040939f10690446148827911a20a4c1c94081811609ac04082790716012c1498308810304444d8801704d2558c13c85d702e200541b2862908f206dc04080872962009c2cf848b052a0f040a089cf0789044613c818c811f04ac0478bd315a604b4a7387db0f0e0d1c099811102c104b65f881bb168a023c0488ad317a604c41a3836101d9023e096812b17d2023c5f8837d2df22b4a047cad3016a04b45f4812b147a0df401997df10661e1c1a58bc3011e044439e8f2d0ade0cea096c033025a04ac0888136825b15ac2b4812c826f022c09b412d825a2d1209bc62106c23bfa096cbf1025628f41898ad282570f640958bd3025a2d1409b8501016a16fc5ed413797d200cc0968b450eae0dac1ec412d837604b45d9858702562f4c09b8201017e52e404583752c3a06d409c886e826f2fc436d874b0256) (q (ReplayFast.packedGroup 6 0x20c00d80d3017e012c01085b100ca0a4c0c18871073654a4204909a804302fc07f801b01a6012c149831c803701fc00c8043000611bc0478459017e2ba42d98c130036020c03280b70086116423785b3088601fc58980f9063a04bc14680ed1f92241c579401b8006010c03f846f0032023c21680c32e7202742f881e6803301fc00182390116010c236845908de30649ee90008007000c02c80030036026404980d100fe4ed49cb872f00324e8c10292e728e6260404480b708862234184401b8006024c068801b052651ca00dc0030126189400cc1950085000e001801b0c7e006200dc003015a006c2ff8021057602d421c8ac6804329e421c8a088037000c056806c8033000c0568bc7057629ea001c6df0126000c00c8221003609fc06382a905560e340ee94268037024c36f80190442000c15f81ef003632440108b79301a31ea010c1ef0692000c0fd82bf0036324434d80c1071e1b6c2e885352e921f5c3e680930dbe0064110830b10420b0c93480c925a65c645b78c8304ee25cc25882aa8037000c06081ef06925f5c0dd805f00e205a409797bd01ce56a200cc003057e07ec0f783490dbe08e4049829718760064060838f058a0a94ba48c910fb61f5c0dd800d0f8e1f3402f952f294e0db400d96cd04ee1e348b8401980060afc0f783490126031c03a839d1921000e0f783492fae024c010800300ea29ec1ce8019083a013c02f8a73048e5aea00cc00d03de008404986df0692000c03a8a7b003258841d1832d00bd00664a08019301101d600695bd074a1b940e981dd03b250ac4f28074800707bc010834900fa06ec00140218dbe024c110800d04da0004b6b401b85860afc5708c3b2fae07bc049801d259a0e6cb5d80c70fb6030416982d10f8e05a4a5385b70b7a16bc00d811f004231ec1fb888881930b0c1c881692a2a1f443c98192818f0afc04980c900be031c641817f2b7a32441898070818f032402f816b057e031c1d28c910a8e350c03840c78a1e032402f82bf01265244632827f03f605ec06a838903ba0ab4af380c681ab09fc3728c910e960702064c2bf0126524463283a3135657e40bd86ed0846320c063c1432e45000e001805e804352ac9cb821704ee542c18b400380e20084060800302960a1a060c2bf1895008652b802114bd02eea428274815b024c32a80670c7e0034b6b8341015a01f405d875d2dd21644b8581490182031c2b58055028d031e57b83410756213c57740c1801a31d49e782ce8177024c00680670c7e5b5c1a080ad018202ec4be40ad81260ec4a1583a3015903060ca949100fa11d44be40bb86822bdcb1e4003825e0e54001407d94ae29e452f82a514f501c658282bf1411010e0218071020a010c03893f5008601c403e937d001a0c34080407d80fa427c00b80bf008601c466280bb2b1e251a05dd4870126041c05d407d808601f4021807127ea010c038807f01c20304063861b23de2a7c8ef801700b2563c3c68b150125031e0218071018d030602180710182031e00680a481874df440c40c1808601fc05f801700e2521c05d8033001a563c00985d502ae190409a8ae32bde030205dc093185656f45d440438086031caa8801280870f4406380c3016e02f405f88e10116010c13c800d00b20a4c4c380a7017626d484f80cd116d030e006808b046209e41e889870186032413c80cd01165d4c00b80590c5231dca3980932dae4ed41a087392ce61ad2064c279130e08c404580c31f5a5ce4bdb861f032e01fc02c862901c6167c4da981d0236092a061c197002e0f4403f854b06ca264434e8059026a1e3c28e87a10eca030c2ee8af10d8a4c6c522973909725204bdb819081871da41e8815304f65ce406140c7801a4fd477e8f090766005a062c00d018d030607090c10352488a05cc005267102ce03f8ce306a62cb2054c6010c0a02d202ac78900a90296186827481232034009407d84a2005a02bc05704b6097479740579dfa097c8e2404d801e1822009c04d2156004c17b8090809b00348d4401380ae0134036800d235218fc00990ab04de55ec30f92b90f860bdc9074057801a46a40098057002d01360098017009a00348d480578f1a0a3c052404d801a004c054826f2af6187c95c807d002e013457a800d29520b8a026c00d215646a417791d68027004c026800d00ae175c059863702121012059c013009a02a603e81648027015c00680132352483c17b90aa80af013402b40918092483a026c00d009a46a400b8293014901360068f9f2156005c8d4824f012202d405480cd0bfe012490784d10f3e1ea41d983b52d3e087402640a9812242ac00b91a9049e3e7c03e80a901ca3c4a054c08b012342ac8d480391f3e47ec04880cd2dae0d02048c017049e0a5c03e8091042a1e7c3d4821921e609a41108f1301ce08ba04ac0492e3d02462e9809080fb005c03e809504f200348d4826f015202740498221068102a6054800d012a01f413c807f010a0eb2054c00d2352005c03f97ec812b003403e91a904ea01f404a90aa814f02fc13c80830ed2019203ec01710da02fc855808b1e26094403e920b0526049c0ab91d6814b0ecc8eb409585ee0246009920e811b03acb124087965e589400881cf01ee5c9a037c00d130d01ae0bb981c80bf2dbc15f8a1e80ab01549e7405d801a) (ReplayFast.packedGroup 6 0x10408694b102e217c405082ab012e0a44327404180aa001c02c8031001a033405180850f1a18ac13a806b008a092a018c007001a186c045804100b2015c018400f801e51f2027c65f2f5101060038008807f001c0274039851e1992018c051011e013c05a8361068a1d3415f8a9100ba06ec018812f2e8616fc076814b0082046c54b8038806b00d48e1401d8286117400e402388ee008a016c03f08de11dc016400980120552036c00902c901a6004808c80cf00240434065801214e2022c0090089017e004814880bb002408b405b8012053a02cc0090319005600a88fc80a700244d4405180120e82027c0090799013600490dc80970024b93404780122bd2021c009297d01060048a368073002451840318012286a016c00914dd00a60048a7a8047002451940218012282200ec00914d900660048a78802b0074004c00d00fe00a4004802d0ea2010c0ca97b7137a006400a846f08da008459683bf0a1a00c43ed88470046217c2ff9699188500b6021807f08de4b22004c029005a00e403f802900121d5402180bf10fe240c057847308965ef42dc80ed02d605a429a974d1902312408e951c8073010c1a38902805300b40148015014900a60148205002a0ddc11d8040805300a401c8041802a4f7403f809b008500e600a826c805300540144035a1820bd48224025802a044a00fc007011d002600483471609001600f800d000a0acc01a40099912000c004401f991e2c141a98c8f037632441ce8005007e1a645828003077207dc5fb87d90e3e21642aa87d4801301dc4a94005800600240aa801511022c14002801f16de0024a3789491911007e02180150012080405f88688013323c0048b6f160a14042df8c7a80132c140028c83273e324436c8c8f0a861a6c75f400580820014648939f16de00e458240058082140463d8005004a2c146478745029a000c1a9801f01ea0022012c0251609007e6478745160a07d44cc899d00060accb3583390fb61f84039801e808300146448475005d001653b804119221b3c002404194ee2c143a5839d29ce1f6c42f80410a0231ec0f28c8e800b010c6448003056600144a940418086322400180b8804b07dc3a580030de632ac1de87df0f2620dc5b78025008e00fc02088031911011e2ac96fa80832dbc01cc50118f616fc6474025815e2dbc058802d14ed008e011807f0c36006400a8105161202dc024842d004a089c95c804d125500b600a81048047006400a8c148043008c0214015801a0054045804304f200c405d4015802a09e44c380190042293cb9c948100862ec4237802388da02ca010c019008600541598bb0802b022c05b8015003209e400680a70ed241a483d844305f23f2a00ac00d002a022ca9488e101fa03fc05f8043003209e4053876920da21540928069148500566de801900fe2234667400b800e002c0068f8c80173d74011800b07a21774010888d002900860058f5d0baa0f4401c802100023eec0068f8d04ae08543cf876300860074020870d0e0e1c0431c8fb906ca00cc0168f690ffe05440798016805b3eec00583d1021e10ec0168fa9019a016c414402d805a012a010c00b07a201240104041802e0a5c0058f5d0baa0f4401c80411f52011c11c82150f3e1ea410c8f6900063ea400583d10802505c066404780160f44001861b01990106020804700160f44001861b1d1d01060058f5d0baa0f4401c8239042a1e7c40480030032028c06c84eb09f213c40068f8d2c6601041378e8f00c252fc17a8f4880833edc00583d100922cc47de8465019655247a492831f0500ae04089b080470bdc7de40219d1e00ba005c00b1eba3ef404883011e91002e3c48f9e800f003431e8055000e019c0458022800f0154015802100fe198c00680cd0016065421d804100da001cb83847a801701b4005875d0042015406680030c7e5ba40288b8d29c2013a028c00d00fe0522005c00d00fe01b40a4806d0eba00ac06d802100aa0334001805100160e12027ce99070901060108052800f08e40019129226644ac197884310921d8c3d380072b3e41a2015c02f00aa00ac00680212cfe0254788402f8006005a015d5510042005c00180410199008603f800d00425ce4017815f2c56063a010c02b00fe18f4010808b00ce187c31f800d00b24ae4adf8149009d016601580210116019c3fd96e92aa20034abd80dd0eee25d428685fb2cb612e403f86532502081c35a404f801a18fc010807f00c652fc045802b097217ecb2d955100ce5ba432987fb0a1a586c06f84e9114215d4085854a8097126c27b80ce80570084045806700fe00340d040218042019c02e4021804e01b200dc0cd0005006600c804300360344a3980fa80370064312801900860344001819525ce09e44a1958f0055006600c8197003221b40798105135a000c00d846700de5544b9c809c8037000c021846d001a006c00c886d01e65844ba98105135a01fc02c806f2aa218a404e8c772af6058c4da81e928e6167c09180b30a3a126c07786b48037010c2378002803301fc021800308de11b405f80af003600649ee97c113460e6c03f8b2d068e338c3a88798803302dc05e827900fe0064021800308de023c04180bf004217cc03284430526060c438952908120b92010c0ff016e02f413c807f0032010c001846f011e))) (q (ReplayFast.packedGroup 4 0x4e00b801d0025001e00380688043001c6a2401f800e00b200ec0070189006613a87e3003d004e01b8c14801f003403c4009801a03c2002c001000e2bfc00480050016001c00780172fda2084940400f800a001c00691c7001e005c02d869b008d003e002800b000e003406e865f2956524494f94d9055a20b42d284b9051e140419e8a25233d0026003851d15fe002c004865f01ba003415693e500710026003806d000b00c40028043000e003c02a800d008203b4004803c801f589423e804a800b001c00284770052006454880208017002c0038065003a0012005c00f0bbe175c2d7803b001652a4006824b25060cc400d8016801f00ec00594a9000e003400b8003049601ec0228027013e0d12005c007001a002cac7801700060c9402480cd2e721ddc137806c8017003c01d800d001600bcaa88013064a013421b8034805f00bc007800d064a012402a829c809b1a1c1f2400f801a244c007803a8087001c41a4027801a010401380452cfd010600680cd13c6018c021403b800e003492c803b0b861c3c2708e168063001c57f400988120612000c0070012000c0188007001a016402a801307a60104026800100be5fb435a84db2c5e092a000c003008201540038059001a175c01381030002190cb3f81bb00cd010602a8031000e) (q (ReplayFast.packedGroup 2 0x1540058641001e261c03084b908aa005402794d90d11003e274824b092a007a001c75b0012166c0eb800b0006175c01040098012003c1a24003801a09d43f180190026015400682750fc60064000803f0006006c054803308de1e3406c877701461a7492080ab254a13c427c876d0b81004e0098023002d) (ReplayFast.packedGroup 1 0x1000a4e7c00680550012000c012805300161c3c35a8011000e0502005c003273e014c015875b001a00242cd81d703aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37118 : (runProg 6 (evenMask 217) (s37118,get4 s37118 0) p37118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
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
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h118 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,Z7098,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z4734 u76 76),(R Z7741 u104 104),(R u79 Z786 79)⟩,⟨Z1822,Z5453,Z1822,Z1822⟩,⟨Z2664,Z6447,Z2664,Z2664⟩⟩,⟨⟨Z167,Z3886,(R Z7217 u82 82),Z167⟩,⟨(R u86 Z1052 86),Z4878,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2055,(R Z5779 u100 100),Z2055,Z2055⟩,⟨(R u113 Z2940 113),Z6699,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4168,Z7396,(R Z400 u88 88)⟩,⟨(R u26 Z1308 26),(R (R Z5016 u76 76) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u108 Z2269 108),Z5955,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u118 Z3208 118),Z6826,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z671,Z4510,(R Z7590 u104 104),Z671⟩,⟨Z1492,(R Z5176 u124 124),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6158,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z6958 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7120,(R u65 Z28 65)⟩,⟨Z948,Z4760,Z7772,Z948⟩,⟨(R Z1922 u102 102),Z5495,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2713 49),(R Z6507 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4022,(R Z7244 u82 82),(R u65 Z227 65)⟩,⟨(R Z1153 u31 31),Z4894,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2128,Z5823,Z2128,Z2128⟩,⟨Z2997,Z6737,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),(R Z4246 u124 124),(R Z7491 u88 88),(R u65 Z447 65)⟩,⟨Z1371,(R Z5041 u76 76),Z1371,Z1371⟩,⟨Z2328,(R Z6003 u104 104),Z2328,Z2328⟩,⟨(R u63 Z3238 63),Z6850,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z707,(R (R Z4582 u100 100) u124 124),Z7640,Z707⟩,⟨(R u26 Z1519 26),(R Z5220 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2511 49),(R Z6203 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3489,Z6995,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,Z7151,(R u1 Z45 1)⟩,⟨Z974,Z4783,(R Z7827 u104 104),Z974⟩,⟨Z1998,Z5643,Z1998,Z1998⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6558,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4054 u76 76),(R (R Z7274 u82 82) u104 104),(R u86 Z290 86)⟩,⟨(R Z1205 u22 22),(R (R Z4919 u76 76) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2156,Z5843,Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4356,(R Z7521 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1401 32),Z5068,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2355,Z6063,Z2355,Z2355⟩,⟨(R u127 Z3263 127),Z6889,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4652,(R Z7667 u104 104),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5273 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6302,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3550,Z7031,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R Z7185 u82 82),(R u65 Z117 65)⟩,⟨Z990,Z4841,Z990,Z990⟩,⟨Z2035,(R Z5763 u100 100),Z2035,Z2035⟩,⟨Z2855,Z6619,Z2855,Z2855⟩⟩,⟨⟨Z353,(R Z4110 u76 76),Z7321,Z353⟩,⟨(R u26 Z1292 26),(R Z4961 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2178 108),(R Z5866 u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3152 127),(R Z6796 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4460,(R (R Z7548 u88 88) u104 104),(R Z589 u44 44)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z5135,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2378,Z6110,Z2378,Z2378⟩,⟨Z3317,(R Z6913 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z4698,Z7702,(R u79 Z750 79)⟩,⟨Z1770,Z5303,Z1770,Z1770⟩,⟨(R u113 Z2575 113),(R Z6387 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3619,Z7057,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,Z7106,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4741 u76 76) u100 100),(R Z7748 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1830,(R Z5469 u100 100),Z1830,Z1830⟩,⟨Z2669,Z6459,Z2669,Z2669⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3980,(R Z7223 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,Z4882,Z1063,Z1063⟩,⟨Z2105,(R Z5783 u100 100),Z2105,Z2105⟩,⟨(R u113 Z2952 113),(R Z6714 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4176,Z7412,(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R (R Z5020 u76 76) u100 100),Z1341,Z1341⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z5963 u82 82),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨(R u118 Z3217 118),(R Z6832 u104 104),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z689,(R Z4562 u100 100),Z7611,Z689⟩,⟨Z1497,Z5183,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,Z6972,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7127,(R u65 Z32 65)⟩,⟨Z952,Z4765,Z7795,Z952⟩,⟨(R u38 Z1928 38),Z5502,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6523,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4030,(R Z7249 u82 82),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z4898,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z5827,Z2134,Z2134⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6741 u104 104),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z455,Z4322,(R Z7502 u88 88),Z455⟩,⟨Z1382,(R Z5047 u76 76),Z1382,Z1382⟩,⟨Z2338,Z6026,Z2338,Z2338⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6856 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z712,Z4624,(R Z7645 u104 104),Z712⟩,⟨(R u86 Z1546 86),Z5243,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2524 49),(R Z6218 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7002 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R Z7157 u104 104),(R u65 Z66 65)⟩,⟨Z978,Z4806,Z7839,Z978⟩,⟨Z2016,(R Z5668 u100 100),Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6574 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4072 u76 76),(R Z7287 u82 82),(R u15 Z309 15)⟩,⟨Z1273,(R Z4929 u76 76),Z1273,Z1273⟩,⟨(R u108 Z2164 108),Z5849,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3093,(R Z6765 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z517 15),(R Z4364 u124 124),(R Z7525 u88 88),(R u15 Z517 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5072,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u38 Z2359 38),(R Z6075 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3267 63),(R Z6894 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4664,Z7674,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5288,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z6335,Z2541,Z2541⟩,⟨Z3578,(R Z7038 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R Z7203 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z1006,(R Z4847 u124 124),Z1006,Z1006⟩,⟨Z2039,(R Z5767 u100 100),Z2039,Z2039⟩,⟨(R Z2880 u54 54),(R Z6638 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z366,(R Z4118 u76 76),(R Z7336 u104 104),Z366⟩,⟨(R u26 Z1296 26),(R Z4965 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2187,Z5879,Z2187,Z2187⟩,⟨(R u127 Z3163 127),(R Z6803 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4476 u100 100),(R Z7556 u88 88),(R u15 Z621 15)⟩,⟨Z1464,(R Z5151 u100 100),Z1464,Z1464⟩,⟨Z2386,Z6126,Z2386,Z2386⟩,⟨Z3325,(R Z6925 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z757 79),Z4710,Z7711,(R u79 Z757 79)⟩,⟨Z1788,Z5307,Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6402,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3637,Z7081,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,Z7110,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4746 u76 76),Z7755,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,⟨Z2686,Z6470,Z2686,Z2686⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3992,(R Z7228 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4886,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2110,(R Z5787 u100 100),Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z6727,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4184 u124 124),(R Z7437 u104 104),(R u1 Z415 1)⟩,⟨Z1356,(R Z5032 u76 76),Z1356,Z1356⟩,⟨Z2300,(R Z5975 u88 88),Z2300,Z2300⟩,⟨Z3222,Z6839,Z3222,Z3222⟩⟩,⟨⟨Z694,(R Z4570 u100 100),Z7622,Z694⟩,⟨(R u32 Z1503 32),(R Z5190 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2477 u44 44),(R Z6182 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3454,Z6979,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7133,(R u1 Z37 1)⟩,⟨Z965,Z4771,(R Z7802 u104 104),Z965⟩,⟨(R u38 Z1935 38),(R Z5506 u124 124),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2743 113),Z6535,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4038,(R (R Z7258 u82 82) u104 104),(R u38 Z262 38)⟩,⟨Z1181,Z4902,Z1181,Z1181⟩,⟨Z2142,Z5831,Z2142,Z2142⟩,⟨Z3018,(R Z6748 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z472,Z4340,(R Z7508 u88 88),Z472⟩,⟨Z1392,(R (R Z5054 u76 76) u124 124),Z1392,Z1392⟩,⟨Z2345,Z6031,Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z6868 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,Z4634,Z7651,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5254,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6230 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3506,Z7012,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7171,Z88⟩,⟨Z982,Z4810,Z982,Z982⟩,⟨(R Z2025 u104 104),(R Z5691 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),Z6591,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4090 u76 76),(R Z7307 u88 88),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R Z4933 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2169,Z5854,Z2169,Z2169⟩,⟨(R Z3097 u44 44),Z6775,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4432 u100 100),(R (R Z7532 u88 88) u104 104),(R u79 Z550 79)⟩,⟨(R u32 Z1412 32),Z5095,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u38 Z2363 38),Z6090,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6903 u82 82) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4676,Z7686,(R (R u15 Z741 15) u31 31)⟩,⟨Z1712,Z5294,Z1712,Z1712⟩,⟨(R u49 Z2549 49),(R Z6358 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3595,(R Z7042 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R (R Z7207 u82 82) u88 88),Z141⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4862 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2043 38),(R Z5771 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2884,(R Z6651 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z374,Z4138,Z7354,Z374⟩,⟨(R u26 Z1300 26),(R Z4987 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 Z2217 108),Z5903,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3175,Z6814,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),Z4492,Z7569,(R u79 Z646 79)⟩,⟨(R Z1470 u31 31),(R (R Z5155 u100 100) u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2395 u102 102),Z6134,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3351,(R Z6947 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4718,(R Z7717 u104 104),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1809,Z5311,Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z6414,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3644,(R Z7085 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7115,(R u65 Z24 65)⟩,⟨Z927,(R Z4750 u76 76),Z7765,Z927⟩,⟨Z1912,Z5490,Z1912,Z1912⟩,⟨(R (R Z2697 u100 100) u124 124),Z6494,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4010 u100 100),(R Z7237 u82 82),(R u1 Z213 1)⟩,⟨Z1130,Z4890,Z1130,Z1130⟩,⟨Z2116,Z5819,Z2116,Z2116⟩,⟨Z2977,Z6733,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),(R Z4216 u100 100),(R Z7473 u104 104),(R u65 Z437 65)⟩,⟨(R Z1364 u31 31),(R Z5037 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2315,Z5991,Z2315,Z2315⟩,⟨(R u63 Z3233 63),Z6845,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,(R Z4577 u100 100),Z7633,Z702⟩,⟨Z1510,(R Z5212 u100 100),Z1510,Z1510⟩,⟨(R u108 Z2493 108),(R Z6195 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3463,Z6988,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7142,(R u1 Z41 1)⟩,⟨Z970,Z4779,Z7814,Z970⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z5613 u100 100),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6543 u104 104),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u86 Z281 86),Z4046,(R Z7268 u82 82),(R u86 Z281 86)⟩,⟨Z1192,(R (R Z4911 u76 76) u100 100),Z1192,Z1192⟩,⟨Z2146,(R Z5835 u124 124),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R Z6753 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z503,Z4348,(R Z7513 u88 88),Z503⟩,⟨(R u26 Z1397 26),(R Z5063 u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2351,Z6050,Z2351,Z2351⟩,⟨(R u127 Z3257 127),Z6880,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,(R Z4642 u124 124),(R Z7660 u104 104),Z721⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5269 u100 100),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2532 113),(R Z6267 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,(R Z7018 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R Z7178 u82 82),(R u1 Z102 1)⟩,⟨Z986,Z4834,Z986,Z986⟩,⟨(R u38 Z2031 38),(R Z5703 u124 124),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2847 127),(R Z6603 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4098 u76 76),(R (R Z7313 u88 88) u104 104),(R u79 Z343 79)⟩,⟨Z1287,(R Z4954 u76 76),Z1287,Z1287⟩,⟨(R u108 Z2174 108),Z5859,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3127 63),Z6792,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4452,(R Z7540 u88 88),(R u79 Z557 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5101,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2367,(R Z6102 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3292 127),(R Z6907 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4688 u124 124),Z7693,(R u79 Z745 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5299,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),(R Z6367 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3615,(R (R Z7046 u82 82) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z162,Z3880,(R (R Z7212 u82 82) u88 88),Z162⟩,⟨(R Z1044 u22 22),(R (R Z4866 u100 100) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2047,(R Z5775 u100 100),Z2047,Z2047⟩,⟨(R (R Z2910 u88 88) u104 104),Z6671,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z378,(R Z4152 u100 100),(R Z7370 u104 104),Z378⟩,⟨(R u26 Z1304 26),(R Z4994 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2224 108),Z5931,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3200,Z6819,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R Z7581 u104 104),(R u79 Z657 79)⟩,⟨Z1480,Z5168,Z1480,Z1480⟩,⟨(R Z2400 u102 102),(R Z6143 u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3359,(R (R Z6952 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z765 15),Z4726,Z7733,(R u15 Z765 15)⟩,⟨(R Z1815 u100 100),(R Z5444 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z6426,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3677,(R Z7091 u88 88),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,(R Z7100 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z4736 u76 76),Z7744,(R u79 Z788 79)⟩,⟨Z1824,(R Z5466 u100 100),Z1824,Z1824⟩,⟨Z2665,Z6450,Z2665,Z2665⟩⟩,⟨⟨Z173,(R Z3974 u76 76),(R Z7218 u82 82),Z173⟩,⟨(R u86 Z1053 86),Z4879,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2083,(R Z5780 u100 100),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6706,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4170,(R Z7400 u88 88),(R Z401 u104 104)⟩,⟨(R u26 Z1311 26),(R (R Z5017 u76 76) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z5958,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R u118 Z3211 118),Z6828,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z676,Z4512,Z7594,Z676⟩,⟨Z1494,Z5177,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6159,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R Z6964 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7121 u104 104),(R u65 Z29 65)⟩,⟨Z949,Z4761,(R Z7778 u104 104),Z949⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6510,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4024,(R Z7245 u82 82),(R u65 Z232 65)⟩,⟨(R Z1154 u31 31),Z4895,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2130,Z5824,Z2130,Z2130⟩,⟨Z3008,Z6738,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z449 65),(R Z4248 u124 124),(R (R Z7494 u88 88) u104 104),(R u65 Z449 65)⟩,⟨Z1375,(R Z5042 u76 76),Z1375,Z1375⟩,⟨Z2329,Z6007,Z2329,Z2329⟩,⟨(R u63 Z3239 63),Z6852,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,(R (R Z4584 u100 100) u124 124),Z7642,Z708⟩,⟨(R u86 Z1534 86),Z5221,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2512 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3491,Z6997,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R Z7152 u104 104),(R u65 Z62 65)⟩,⟨Z975,Z4800,(R Z7829 u104 104),Z975⟩,⟨Z2001,Z5647,Z2001,Z2001⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6559,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4062 u76 76),(R (R Z7275 u82 82) u104 104),(R Z295 u102 102)⟩,⟨Z1235,(R Z4922 u76 76),Z1235,Z1235⟩,⟨(R Z2157 u44 44),Z5844,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3068 u124 124),(R Z6760 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z510 u90 90),Z4358,(R Z7522 u88 88),(R Z510 u90 90)⟩,⟨Z1404,Z5069,Z1404,Z1404⟩,⟨(R u38 Z2356 38),Z6067,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3264,Z6890,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),Z4656,(R Z7669 u104 104),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5274 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6310,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,Z7033,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R (R Z7188 u82 82) u88 88),(R u65 Z118 65)⟩,⟨Z996,Z4843,Z996,Z996⟩,⟨Z2036,(R Z5764 u100 100),Z2036,Z2036⟩,⟨Z2859,Z6626,Z2859,Z2859⟩⟩,⟨⟨Z356,(R Z4112 u76 76),Z7331,Z356⟩,⟨(R u26 Z1293 26),(R Z4962 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2179,(R Z5869 u124 124),Z2179,Z2179⟩,⟨(R u127 Z3153 127),(R Z6797 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4462 u124 124),(R (R Z7549 u88 88) u104 104),(R Z590 u44 44)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨Z2380,(R Z6114 u88 88),Z2380,Z2380⟩,⟨Z3318,(R Z6916 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),Z4700,Z7704,(R u79 Z751 79)⟩,⟨Z1785,Z5304,Z1785,Z1785⟩,⟨Z2594,(R Z6391 u88 88),Z2594,Z2594⟩,⟨Z3620,Z7067,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,Z7107,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4743 u76 76),(R Z7750 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1831,(R Z5470 u100 100),Z1831,Z1831⟩,⟨Z2670,Z6462,Z2670,Z2670⟩⟩,⟨⟨(R Z190 u100 100),Z3982,(R Z7224 u82 82),(R Z190 u100 100)⟩,⟨Z1075,Z4883,Z1075,Z1075⟩,⟨Z2107,(R (R Z5784 u100 100) u124 124),Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z6719,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4178,Z7422,(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,(R Z5029 u76 76),Z1343,Z1343⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z5967,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R u118 Z3218 118),Z6835,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z690,(R Z4564 u100 100),(R Z7614 u104 104),Z690⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3439,Z6974,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7129,(R u65 Z34 65)⟩,⟨Z960,(R Z4766 u124 124),(R Z7797 u104 104),Z960⟩,⟨(R u38 Z1929 38),Z5503,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6530,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4032,(R (R Z7250 u82 82) u104 104),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z4899 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5828,Z2135,Z2135⟩,⟨(R (R Z3015 u90 90) u124 124),Z6744,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z459,Z4324,(R Z7503 u88 88),Z459⟩,⟨Z1388,(R Z5048 u76 76),Z1388,Z1388⟩,⟨Z2342,Z6027,Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z6862,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z713,Z4626,Z7646,Z713⟩,⟨(R (R Z1549 u90 90) u96 96),Z5244,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),(R Z6219 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,Z7008,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7159,(R u65 Z68 65)⟩,⟨Z979,Z4807,Z7841,Z979⟩,⟨Z2019,(R Z5669 u100 100),Z2019,Z2019⟩,⟨(R u63 Z2820 63),(R Z6575 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4076 u76 76),(R Z7289 u82 82),(R u15 Z320 15)⟩,⟨Z1274,(R Z4930 u76 76),Z1274,Z1274⟩,⟨(R u108 Z2165 108),(R Z5850 u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3094 u44 44),Z6767,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4366,(R Z7527 u88 88),(R u15 Z518 15)⟩,⟨(R u26 Z1408 26),Z5090,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2360,Z6079,Z2360,Z2360⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6895,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4666 u124 124),Z7675,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5289,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),Z6346,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3579,(R (R Z7039 u82 82) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R (R Z7204 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z1016,Z4848,Z1016,Z1016⟩,⟨Z2040,(R Z5768 u100 100),Z2040,Z2040⟩,⟨(R Z2881 u54 54),(R Z6639 u104 104),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z367,(R Z4120 u76 76),Z7340,Z367⟩,⟨(R u26 Z1297 26),(R (R Z4981 u76 76) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2189,Z5883,Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z6805 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4482,(R Z7563 u88 88),(R u15 Z622 15)⟩,⟨Z1465,(R Z5152 u100 100),Z1465,Z1465⟩,⟨Z2387,Z6127,Z2387,Z2387⟩,⟨Z3327,Z6931,Z3327,Z3327⟩⟩,⟨⟨Z758,Z4712,(R Z7712 u104 104),Z758⟩,⟨Z1789,(R Z5308 u124 124),Z1789,Z1789⟩,⟨(R u113 Z2621 113),Z6406,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3639,(R Z7082 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R Z7111 u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4747 u76 76),Z7756,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),Z5485,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6478,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z194,Z3998,(R Z7229 u82 82),Z194⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z4887 u124 124),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2112,(R (R Z5788 u100 100) u124 124),Z2112,Z2112⟩,⟨Z2961,Z6730,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),Z4186,Z7443,(R u1 Z424 1)⟩,⟨Z1361,(R Z5033 u76 76),Z1361,Z1361⟩,⟨Z2304,Z5978,Z2304,Z2304⟩,⟨(R u118 Z3223 118),(R Z6841 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z695,(R Z4572 u100 100),Z7627,Z695⟩,⟨(R u32 Z1504 32),Z5191,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2478,(R Z6186 u82 82),Z2478,Z2478⟩,⟨Z3456,Z6981,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z7134,(R u1 Z38 1)⟩,⟨Z966,(R Z4774 u100 100),Z7804,Z966⟩,⟨(R u38 Z1937 38),Z5507,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2745 113),Z6538,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4040,(R Z7262 u82 82),(R Z268 u22 22)⟩,⟨(R u32 Z1187 32),(R Z4903 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2143,Z5832,Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4342,(R Z7509 u88 88),(R u26 Z475 26)⟩,⟨Z1393,(R Z5055 u76 76),Z1393,Z1393⟩,⟨Z2347,(R Z6034 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z6870,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,Z4636,(R Z7653 u104 104),Z718⟩,⟨(R u32 Z1617 32),Z5255,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2529 113),(R Z6231 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3510,Z7013,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R (R Z7174 u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z983,(R Z4811 u124 124),Z983,Z983⟩,⟨(R Z2027 u104 104),Z5692,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),Z6598,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4092 u76 76),(R Z7308 u88 88),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R Z4934 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2170,(R Z5855 u124 124),Z2170,Z2170⟩,⟨Z3124,Z6776,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),Z4440,(R Z7536 u88 88),(R u79 Z551 79)⟩,⟨(R u32 Z1413 32),Z5098,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2364,Z6091,Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z6904 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4678,Z7688,(R u79 Z742 79)⟩,⟨(R u38 Z1723 38),Z5295,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2550 49),(R Z6359 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3596,(R Z7043 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z158,Z3876,(R (R (R Z7208 u82 82) u88 88) u104 104),Z158⟩,⟨(R Z1021 u88 88),(R Z4863 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2044 38),(R (R Z5772 u100 100) u124 124),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2885 u54 54),Z6659,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z375,Z4140,(R Z7355 u104 104),Z375⟩,⟨(R u26 Z1301 26),(R Z4988 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 Z2218 108),Z5907,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3177,Z6815,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),Z4496,(R Z7571 u104 104),(R u79 Z647 79)⟩,⟨(R Z1471 u31 31),(R Z5156 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2396 u102 102),Z6138,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3352,(R Z6948 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),Z4720,Z7719,(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),(R Z5312 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6418,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,(R Z7087 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,Z7117,(R u65 Z25 65)⟩,⟨Z938,Z4751,Z7767,Z938⟩,⟨(R Z1918 u102 102),Z5491,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6495,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4012 u100 100),(R Z7238 u82 82),(R u65 Z221 65)⟩,⟨Z1133,Z4891,Z1133,Z1133⟩,⟨Z2119,Z5820,Z2119,Z2119⟩,⟨(R u26 Z2978 26),(R Z6734 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4228,Z7487,(R u65 Z440 65)⟩,⟨(R Z1366 u31 31),(R Z5038 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2318,Z5994,Z2318,Z2318⟩,⟨(R u63 Z3234 63),Z6847,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z703,(R Z4578 u100 100),Z7634,Z703⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5215,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R Z2504 u104 104),(R Z6198 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3465,Z6991,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,Z7144,(R u1 Z42 1)⟩,⟨Z971,Z4780,(R Z7819 u104 104),Z971⟩,⟨Z1977,(R Z5614 u100 100),Z1977,Z1977⟩,⟨(R u118 Z2790 118),Z6546,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z284,Z4048,(R Z7269 u82 82),Z284⟩,⟨(R u32 Z1199 32),(R Z4914 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2153,Z5836,Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z6754 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4350,(R Z7514 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),Z5065,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2352,Z6054,Z2352,Z2352⟩,⟨(R u127 Z3259 127),Z6882,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,(R Z4644 u124 124),Z7663,Z722⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5270 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2533 113),Z6279,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3525,(R Z7019 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R Z7180 u82 82),(R u1 Z104 1)⟩,⟨Z987,Z4835,Z987,Z987⟩,⟨(R u38 Z2032 38),Z5704,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2849 127),Z6607,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4100 u76 76),(R Z7316 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1289 26),(R (R Z4956 u76 76) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2175 108),Z5863,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3128 63),(R Z6793 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,Z4454,(R Z7542 u88 88),Z579⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R Z5117 u100 100),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u38 Z2368 38),(R Z6103 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3293 127),(R Z6909 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4692,Z7694,(R u79 Z747 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5300,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2570 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3616,(R Z7049 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3881,(R (R Z7214 u82 82) u88 88),Z164⟩,⟨(R Z1046 u22 22),(R Z4867 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2048,(R Z5776 u100 100),Z2048,Z2048⟩,⟨Z2912,Z6690,Z2912,Z2912⟩⟩,⟨⟨Z379,Z4158,Z7374,Z379⟩,⟨(R u26 Z1305 26),(R (R Z5013 u76 76) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u108 Z2225 108),Z5943,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3201 u54 54),Z6820,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),Z4504,Z7584,(R u79 Z658 79)⟩,⟨Z1483,Z5169,Z1483,Z1483⟩,⟨Z2401,Z6146,Z2401,Z2401⟩,⟨Z3375,(R Z6953 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4728,(R Z7734 u104 104),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1817,Z5450,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3680,(R Z7094 u88 88),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7101,(R u1 Z6 1)⟩,⟨(R u79 Z793 79),(R Z4738 u76 76),Z7745,(R u79 Z793 79)⟩,⟨Z1825,(R Z5467 u100 100),Z1825,Z1825⟩,⟨Z2666,Z6454,Z2666,Z2666⟩⟩,⟨⟨Z179,(R Z3976 u76 76),(R Z7219 u82 82),Z179⟩,⟨(R u86 Z1057 86),Z4880,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2084,(R (R Z5781 u100 100) u124 124),Z2084,Z2084⟩,⟨(R u113 Z2946 113),Z6707,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4172,(R (R Z7404 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1312 26),(R (R Z5018 u76 76) u100 100),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5959,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u118 Z3212 118),Z6829,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z678,(R Z4558 u100 100),Z7596,Z678⟩,⟨Z1495,Z5178,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6166,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,Z6970,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7124,(R u65 Z30 65)⟩,⟨Z950,Z4762,(R Z7779 u104 104),Z950⟩,⟨(R u38 Z1925 38),Z5499,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6511,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4026,(R Z7247 u82 82),(R u65 Z233 65)⟩,⟨(R Z1155 u31 31),(R Z4896 u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2131,Z5825,Z2131,Z2131⟩,⟨(R Z3012 u124 124),Z6739,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4252,(R Z7500 u88 88),(R u65 Z450 65)⟩,⟨Z1376,(R Z5044 u76 76),Z1376,Z1376⟩,⟨Z2330,Z6018,Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z6853,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z709,(R Z4586 u100 100),Z7643,Z709⟩,⟨(R u86 Z1535 86),(R Z5237 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2514 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,Z6998,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R Z7154 u104 104),(R u65 Z63 65)⟩,⟨Z976,Z4801,(R Z7831 u104 104),Z976⟩,⟨Z2002,(R Z5648 u124 124),Z2002,Z2002⟩,⟨Z2806,Z6566,Z2806,Z2806⟩⟩,⟨⟨Z300,(R Z4064 u76 76),(R (R Z7277 u82 82) u104 104),Z300⟩,⟨(R u26 Z1236 26),(R Z4924 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2162 u44 44),(R Z5845 u124 124),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3086,(R Z6761 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4360,(R Z7523 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5070,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u38 Z2357 38),Z6071,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3265 63),Z6891,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4658,(R Z7670 u104 104),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5275 u100 100) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z6311,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,Z7035,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R Z7191 u82 82),(R u65 Z126 65)⟩,⟨Z1004,Z4845,Z1004,Z1004⟩,⟨Z2037,(R Z5765 u100 100),Z2037,Z2037⟩,⟨Z2877,Z6627,Z2877,Z2877⟩⟩,⟨⟨Z359,(R (R Z4114 u76 76) u124 124),Z7332,Z359⟩,⟨(R u26 Z1294 26),(R Z4963 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2181,Z5870,Z2181,Z2181⟩,⟨(R u127 Z3154 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4464 u124 124),(R (R Z7551 u88 88) u104 104),(R Z591 u44 44)⟩,⟨Z1452,(R Z5149 u100 100),Z1452,Z1452⟩,⟨Z2381,Z6118,Z2381,Z2381⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),(R Z4704 u124 124),(R Z7705 u104 104),(R u79 Z752 79)⟩,⟨Z1786,(R Z5305 u124 124),Z1786,Z1786⟩,⟨(R u49 Z2597 49),(R Z6398 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3632,Z7071,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3701,Z7108,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4744 u76 76),(R Z7751 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1834,(R (R Z5471 u100 100) u124 124),Z1834,Z1834⟩,⟨Z2671,(R Z6466 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3984,(R Z7226 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),Z4884,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2108,(R Z5785 u100 100),Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z6721,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4180,Z7423,Z406⟩,⟨Z1350,(R Z5030 u76 76),Z1350,Z1350⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z5971,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R u118 Z3220 118),Z6836,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z691,(R Z4566 u100 100),(R Z7615 u104 104),Z691⟩,⟨Z1500,Z5187,Z1500,Z1500⟩,⟨Z2454,(R (R Z6178 u82 82) u88 88),Z2454,Z2454⟩,⟨Z3451,(R Z6975 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7130 u104 104),Z35⟩,⟨Z961,Z4767,(R Z7799 u104 104),Z961⟩,⟨(R u38 Z1931 38),(R Z5504 u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2738 113),Z6531,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z4034,(R Z7254 u82 82),Z244⟩,⟨(R Z1179 u88 88),Z4900,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z5829,Z2136,Z2136⟩,⟨(R Z3016 u90 90),Z6745,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z470,(R Z4330 u100 100),(R Z7504 u88 88),Z470⟩,⟨Z1389,(R Z5051 u76 76),Z1389,Z1389⟩,⟨Z2343,Z6028,Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z6865 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,Z4628,Z7648,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5245 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6222 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,(R Z7009 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,Z7162,(R u65 Z70 65)⟩,⟨Z980,Z4808,Z7850,Z980⟩,⟨Z2022,(R Z5671 u100 100),Z2022,Z2022⟩,⟨(R u63 Z2826 63),Z6579,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4082 u76 76) u100 100),(R Z7291 u82 82),(R u79 Z328 79)⟩,⟨Z1277,(R Z4931 u76 76),Z1277,Z1277⟩,⟨(R u108 Z2166 108),Z5851,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3095 u44 44),Z6768,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4368,(R Z7528 u88 88),(R u15 Z519 15)⟩,⟨(R u26 Z1410 26),(R Z5092 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2361,Z6086,Z2361,Z2361⟩,⟨(R u63 Z3269 63),Z6898,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4668 u124 124),Z7677,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5290 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6350 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3589,(R Z7040 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R (R Z7205 u82 82) u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4860 u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z2041 38),(R Z5769 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2882 u54 54),(R Z6643 u104 104),(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z369,Z4130,Z7350,Z369⟩,⟨(R u26 Z1298 26),(R Z4983 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2212 u44 44),(R Z5887 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),Z6808,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4484,(R Z7565 u88 88),(R u15 Z634 15)⟩,⟨(R Z1468 u31 31),(R Z5153 u100 100),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2390,Z6130,Z2390,Z2390⟩,⟨Z3328,Z6945,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z759 15),(R Z4714 u124 124),(R Z7714 u104 104),(R u15 Z759 15)⟩,⟨Z1791,Z5309,Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z6410,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3641,(R Z7083 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7112,(R u65 Z22 65)⟩,⟨(R Z887 u22 22),(R Z4748 u76 76),Z7758,(R Z887 u22 22)⟩,⟨Z1897,(R Z5486 u124 124),Z1897,Z1897⟩,⟨(R Z2695 u124 124),Z6482,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4000,(R (R Z7231 u82 82) u104 104),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4888,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2113,Z5817,Z2113,Z2113⟩,⟨Z2965,(R Z6731 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4188,Z7444,(R u1 Z426 1)⟩,⟨(R Z1362 u31 31),(R (R Z5034 u76 76) u124 124),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2312,Z5982,Z2312,Z2312⟩,⟨Z3226,Z6842,Z3226,Z3226⟩⟩,⟨⟨Z696,(R Z4574 u100 100),Z7629,Z696⟩,⟨(R u26 Z1506 26),Z5209,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2479 u44 44),(R Z6190 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3458,Z6982,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,Z7136,(R u1 Z39 1)⟩,⟨Z967,Z4777,Z7807,Z967⟩,⟨(R u38 Z1939 38),(R Z5508 u124 124),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u118 Z2781 118),Z6539,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z275,(R Z4042 u124 124),(R Z7264 u82 82),Z275⟩,⟨(R u32 Z1190 32),(R Z4904 u76 76),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2144,(R Z5833 u124 124),Z2144,Z2144⟩,⟨(R u63 Z3025 63),(R Z6751 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4344,(R Z7511 u88 88),(R u26 Z478 26)⟩,⟨Z1394,Z5058,Z1394,Z1394⟩,⟨Z2348,(R Z6035 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3254 127),Z6873,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4638,Z7657,Z719⟩,⟨(R u32 Z1623 32),(R Z5256 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2530 113),Z6242,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,Z7015,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R Z7176 u82 82),(R u1 Z92 1)⟩,⟨Z984,Z4812,Z984,Z984⟩,⟨(R Z2028 u104 104),Z5693,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),Z6599,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4094 u76 76),(R Z7309 u88 88),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R (R Z4935 u76 76) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2172,Z5856,Z2172,Z2172⟩,⟨(R u63 Z3125 63),Z6778,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4442,(R Z7538 u88 88),(R u79 Z555 79)⟩,⟨Z1414,Z5099,Z1414,Z1414⟩,⟨(R u38 Z2365 38),Z6098,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6905 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4680,Z7689,(R u79 Z743 79)⟩,⟨Z1736,(R Z5296 u124 124),Z1736,Z1736⟩,⟨(R u49 Z2551 49),(R Z6362 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3613,(R Z7044 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3878,(R (R Z7209 u82 82) u88 88),Z159⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4864 u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z2045 38),(R Z5773 u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u118 Z2886 118),Z6663,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z376,Z4142,Z7359,Z376⟩,⟨(R u26 Z1302 26),(R (R Z4989 u76 76) u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2219 108),Z5911,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3198 u54 54),Z6817,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z648 79),Z4498,Z7577,(R u79 Z648 79)⟩,⟨Z1478,Z5165,Z1478,Z1478⟩,⟨(R Z2398 u102 102),Z6139,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3353,(R Z6949 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z763 15),(R Z4722 u124 124),Z7722,(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),Z5440,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6422 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3651,(R (R Z7088 u88 88) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,Z7118,(R u65 Z26 65)⟩,⟨Z940,Z4753,(R Z7769 u104 104),Z940⟩,⟨(R Z1919 u102 102),(R Z5492 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6503,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z4018,(R Z7240 u82 82),(R u65 Z225 65)⟩,⟨Z1141,(R Z4892 u124 124),Z1141,Z1141⟩,⟨Z2121,(R Z5821 u124 124),Z2121,Z2121⟩,⟨(R u26 Z2981 26),Z6735,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4238,(R Z7489 u88 88),(R u65 Z441 65)⟩,⟨Z1369,(R Z5039 u76 76),Z1369,Z1369⟩,⟨Z2319,Z5995,Z2319,Z2319⟩,⟨(R u63 Z3235 63),Z6848,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,(R Z4579 u100 100),Z7635,Z704⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5218,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2509 49),(R Z6199 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3467,Z6993,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R Z7145 u104 104),(R u1 Z43 1)⟩,⟨Z972,Z4781,(R Z7820 u104 104),Z972⟩,⟨Z1978,(R (R Z5615 u100 100) u124 124),Z1978,Z1978⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6547,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4050 u76 76),(R Z7271 u82 82),(R u86 Z285 86)⟩,⟨(R u32 Z1200 32),(R Z4917 u76 76),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2154,Z5839,Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R Z6755 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4352,(R (R Z7515 u88 88) u104 104),(R Z507 u76 76)⟩,⟨(R u32 Z1399 32),Z5066,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u38 Z2353 38),Z6058,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3260 127),(R Z6884 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z723,Z4646,Z7664,Z723⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5271 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2534 113),Z6290,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,(R Z7021 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R (R Z7181 u82 82) u104 104),(R u65 Z115 65)⟩,⟨Z988,(R Z4836 u124 124),Z988,Z988⟩,⟨(R u38 Z2033 38),(R Z5761 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2850 127),Z6614,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4104 u76 76),(R Z7317 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1290 26),(R Z4958 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2176 108),(R Z5864 u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3140 63),(R Z6794 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,Z4456,(R Z7545 u88 88),Z586⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5128 u100 100),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2375,Z6106,Z2375,Z2375⟩,⟨(R u127 Z3298 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4694,Z7696,(R u79 Z748 79)⟩,⟨(R Z1762 u100 100),(R Z5301 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6375 u88 88) u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3617,(R Z7050 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z165,Z3882,(R Z7215 u82 82),Z165⟩,⟨(R Z1048 u22 22),Z4876,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2049,(R (R Z5777 u100 100) u124 124),Z2049,Z2049⟩,⟨(R u49 Z2920 49),Z6691,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,Z4160,(R Z7380 u104 104),Z380⟩,⟨(R u26 Z1306 26),(R (R Z5014 u76 76) u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2230,Z5951,Z2230,Z2230⟩,⟨(R Z3202 u54 54),(R Z6822 u104 104),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4506 u124 124),Z7585,(R u79 Z659 79)⟩,⟨Z1490,Z5174,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6147,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,(R Z6955 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),(R Z4732 u124 124),Z7738,(R u15 Z767 15)⟩,⟨Z1819,Z5451,Z1819,Z1819⟩,⟨Z2645,Z6438,Z2645,Z2645⟩,⟨Z3682,Z7095,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7104,(R u1 Z7 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4739 u76 76),Z7747,(R (R Z810 u76 76) u96 96)⟩,⟨Z1828,(R Z5468 u100 100),Z1828,Z1828⟩,⟨Z2667,Z6458,Z2667,Z2667⟩⟩,⟨⟨(R Z188 u76 76),Z3978,(R (R Z7220 u82 82) u104 104),(R Z188 u76 76)⟩,⟨(R u86 Z1058 86),(R Z4881 u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2104,(R Z5782 u100 100),Z2104,Z2104⟩,⟨(R u113 Z2947 113),Z6713,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4174,(R Z7410 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1314 26),(R (R (R Z5019 u76 76) u100 100) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z5962 u82 82),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u118 Z3214 118),Z6830,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z688,(R Z4560 u100 100),Z7604,Z688⟩,⟨Z1496,Z5179,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6167,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,Z6971,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7125,(R u65 Z31 65)⟩,⟨Z951,Z4764,(R Z7781 u104 104),Z951⟩,⟨(R u38 Z1926 38),(R Z5501 u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6519,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4028,(R Z7248 u82 82),(R u65 Z237 65)⟩,⟨Z1168,Z4897,Z1168,Z1168⟩,⟨Z2133,(R Z5826 u124 124),Z2133,Z2133⟩,⟨(R (R Z3013 u90 90) u124 124),Z6740,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4320,(R Z7501 u88 88),(R u65 Z452 65)⟩,⟨Z1381,(R (R Z5045 u76 76) u124 124),Z1381,Z1381⟩,⟨Z2331,Z6019,Z2331,Z2331⟩,⟨(R u63 Z3242 63),Z6855,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z710,(R Z4588 u100 100),Z7644,Z710⟩,⟨Z1536,Z5239,Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R Z6211 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,Z7000,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R Z7155 u104 104),(R u65 Z65 65)⟩,⟨Z977,(R Z4803 u100 100),Z7837,Z977⟩,⟨Z2015,(R Z5666 u100 100),Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6567,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4070 u76 76),(R Z7279 u82 82),(R u15 Z308 15)⟩,⟨(R u26 Z1241 26),(R (R Z4927 u76 76) u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 Z2163 108),Z5847,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3092 u44 44),(R Z6763 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z512,(R Z4362 u124 124),(R (R Z7524 u88 88) u104 104),Z512⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5071 u124 124),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2358,(R Z6074 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3266 63),Z6893,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4660,(R Z7672 u104 104),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5276 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6322 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3575,(R Z7037 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R (R Z7202 u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z1005,Z4846,Z1005,Z1005⟩,⟨Z2038,(R (R Z5766 u100 100) u124 124),Z2038,Z2038⟩,⟨Z2878,(R Z6631 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z365,(R (R Z4116 u76 76) u124 124),Z7333,Z365⟩,⟨(R u26 Z1295 26),(R (R Z4964 u76 76) u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2182,Z5875,Z2182,Z2182⟩,⟨(R u127 Z3162 127),(R Z6802 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4468,(R Z7553 u88 88),Z618⟩,⟨Z1456,(R Z5150 u100 100),Z1456,Z1456⟩,⟨Z2384,Z6122,Z2384,Z2384⟩,⟨Z3324,Z6922,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),Z4708,Z7708,(R u79 Z754 79)⟩,⟨Z1787,Z5306,Z1787,Z1787⟩,⟨(R u49 Z2598 49),(R Z6399 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3633,Z7072,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,Z7109,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4745 u76 76),(R Z7753 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1837,(R Z5472 u100 100),Z1837,Z1837⟩,⟨Z2680,(R Z6467 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3990,(R Z7227 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4885,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2109,(R (R Z5786 u100 100) u124 124),Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R Z6724 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4182 u124 124),Z7424,(R u1 Z414 1)⟩,⟨Z1355,(R Z5031 u76 76),Z1355,Z1355⟩,⟨Z2295,(R Z5974 u88 88),Z2295,Z2295⟩,⟨(R u118 Z3221 118),Z6838,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z692,(R Z4568 u100 100),(R Z7617 u104 104),Z692⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5189,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R Z2475 u44 44),(R (R Z6179 u82 82) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3452,Z6978,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7131,(R u1 Z36 1)⟩,⟨Z964,Z4769,(R Z7800 u104 104),Z964⟩,⟨(R u38 Z1933 38),Z5505,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2739 113),Z6534,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z4036,(R Z7256 u82 82),Z247⟩,⟨(R Z1180 u88 88),(R Z4901 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2141,(R Z5830 u124 124),Z2141,Z2141⟩,⟨(R (R Z3017 u90 90) u124 124),Z6747,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4332 u100 100),(R (R Z7505 u88 88) u104 104),(R u26 Z471 26)⟩,⟨Z1390,(R (R Z5052 u76 76) u124 124),Z1390,Z1390⟩,⟨Z2344,Z6030,Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R Z6866 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,Z4632,Z7649,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5248 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6223 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,Z7010,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3828,Z7169,(R Z87 u82 82)⟩,⟨Z981,Z4809,Z981,Z981⟩,⟨(R Z2024 u104 104),Z5689,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),Z6587,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4084 u76 76) u100 100),Z7297,(R u79 Z331 79)⟩,⟨Z1280,(R Z4932 u76 76),Z1280,Z1280⟩,⟨Z2168,Z5853,Z2168,Z2168⟩,⟨(R Z3096 u44 44),(R Z6772 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4424,(R Z7530 u88 88),(R u15 Z531 15)⟩,⟨(R u32 Z1411 32),Z5094,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u38 Z2362 38),Z6087,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3270 63),Z6900,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4672,Z7684,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5293,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6354 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3593,(R Z7041 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R (R Z7206 u82 82) u88 88),Z139⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4861 u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2042 38),(R Z5770 u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2883 u54 54),(R Z6650 u104 104),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z372,Z4132,Z7352,Z372⟩,⟨(R u26 Z1299 26),(R Z4986 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2214 u44 44),Z5895,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6811 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4488,Z7567,(R u79 Z645 79)⟩,⟨(R Z1469 u31 31),(R Z5154 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2393,Z6131,Z2393,Z2393⟩,⟨Z3335,(R Z6946 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z760 15),(R Z4716 u124 124),(R Z7715 u104 104),(R u15 Z760 15)⟩,⟨Z1808,(R Z5310 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6411,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3642,(R Z7084 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z7114,(R u65 Z23 65)⟩,⟨Z917,(R (R Z4749 u76 76) u124 124),Z7763,Z917⟩,⟨Z1911,Z5487,Z1911,Z1911⟩,⟨(R Z2696 u100 100),Z6490,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z4002,(R Z7235 u82 82),(R u1 Z201 1)⟩,⟨Z1129,Z4889,Z1129,Z1129⟩,⟨Z2115,Z5818,Z2115,Z2115⟩,⟨Z2966,Z6732,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),Z4194,(R Z7446 u104 104),(R u65 Z434 65)⟩,⟨(R Z1363 u31 31),(R Z5035 u76 76),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2314,Z5990,Z2314,Z2314⟩,⟨(R u63 Z3232 63),Z6844,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,(R Z4576 u100 100),Z7631,Z697⟩,⟨(R u26 Z1507 26),Z5210,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u108 Z2492 108),(R Z6194 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3460,(R Z6985 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7138 u104 104),(R u1 Z40 1)⟩,⟨Z969,Z4778,Z7812,Z969⟩,⟨(R u38 Z1942 38),(R Z5612 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6542 u104 104),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4044 u124 124),(R (R Z7265 u82 82) u104 104),(R u86 Z276 86)⟩,⟨(R u32 Z1191 32),(R Z4906 u76 76),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2145,Z5834,Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R Z6752 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z492,Z4346,(R Z7512 u88 88),Z492⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5061,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u38 Z2350 38),(R Z6047 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3256 127),Z6878,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,Z4640,Z7659,Z720⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5257,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2531 113),Z6246,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3519,(R Z7016 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3832,(R Z7177 u82 82),(R u1 Z100 1)⟩,⟨Z985,(R Z4828 u100 100),Z985,Z985⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R Z6602 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4096 u76 76),(R Z7310 u88 88),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R Z4936 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2173 108),Z5857,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3126 63),Z6789,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4444,(R (R Z7539 u88 88) u104 104),(R u79 Z556 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5100 u124 124),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2366 38),Z6099,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6906 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4684,(R Z7690 u104 104),(R u79 Z744 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5297,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6363 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3614,(R Z7045 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,Z3879,(R (R Z7211 u82 82) u88 88),Z161⟩,⟨Z1023,(R Z4865 u100 100),Z1023,Z1023⟩,⟨(R u38 Z2046 38),(R Z5774 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u118 Z2896 118),Z6670,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z377,(R Z4150 u100 100),Z7367,Z377⟩,⟨(R u26 Z1303 26),(R (R Z4992 u76 76) u100 100),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u108 Z2223 108),Z5915,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3199 u54 54),Z6818,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),Z4500,Z7578,(R u79 Z656 79)⟩,⟨Z1479,Z5167,Z1479,Z1479⟩,⟨(R Z2399 u102 102),(R Z6142 u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3357,(R Z6951 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4724 u124 124),Z7729,(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1814 u100 100),(R Z5441 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6423 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3665,(R Z7089 u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,Z7119,(R u65 Z27 65)⟩,⟨Z941,(R Z4758 u100 100),Z7770,Z941⟩,⟨(R Z1920 u102 102),Z5493,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,(R Z6506 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z4020,(R (R Z7241 u82 82) u104 104),(R u65 Z226 65)⟩,⟨Z1142,Z4893,Z1142,Z1142⟩,⟨Z2125,Z5822,Z2125,Z2125⟩,⟨(R u26 Z2984 26),Z6736,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4242,(R Z7490 u88 88),(R u65 Z446 65)⟩,⟨Z1370,(R (R Z5040 u76 76) u124 124),Z1370,Z1370⟩,⟨Z2326,(R Z6002 u104 104),Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6849 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,(R Z4580 u100 100),(R Z7636 u104 104),Z706⟩,⟨(R u32 Z1516 32),Z5219,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2510 49),(R Z6202 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,(R Z6994 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,Z7146,(R u1 Z44 1)⟩,⟨Z973,(R Z4782 u124 124),(R Z7822 u104 104),Z973⟩,⟨Z1983,Z5628,Z1983,Z1983⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6555,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4052 u76 76),(R (R Z7272 u82 82) u104 104),(R u86 Z287 86)⟩,⟨(R u32 Z1202 32),(R Z4918 u76 76),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2155,Z5840,Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R Z6756 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4354,(R Z7519 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1400 32),Z5067,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2354,Z6062,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z6887 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4648,Z7666,(R u15 Z726 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5272 u100 100),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2535 113),Z6291,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3547,Z7026,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R Z7184 u82 82),(R u65 Z116 65)⟩,⟨Z989,(R Z4839 u100 100),Z989,Z989⟩,⟨(R u38 Z2034 38),(R Z5762 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2852 127),Z6615,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,(R Z4108 u76 76),(R Z7319 u88 88),Z349⟩,⟨(R u26 Z1291 26),(R Z4959 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2177 108),Z5865,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3151 127),(R Z6795 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4458,(R (R Z7546 u88 88) u104 104),(R Z588 u44 44)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5134,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨Z2377,Z6107,Z2377,Z2377⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6911 u82 82),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z749 79),Z4696,(R Z7698 u104 104),(R u79 Z749 79)⟩,⟨Z1765,Z5302,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6378 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3618,(R Z7052 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z166,Z3885,(R Z7216 u82 82),Z166⟩,⟨(R u86 Z1051 86),Z4877,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2050,(R Z5778 u100 100),Z2050,Z2050⟩,⟨(R u49 Z2932 49),Z6698,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,Z4164,Z7392,Z390⟩,⟨(R u26 Z1307 26),(R (R Z5015 u76 76) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨(R Z3203 u54 54),Z6825,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4508 u124 124),Z7587,(R u79 Z660 79)⟩,⟨Z1491,Z5175,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6155,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z6956 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4733 u76 76),Z7740,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1821,(R Z5452 u124 124),Z1821,Z1821⟩,⟨Z2647,Z6446,Z2647,Z2647⟩,⟨Z3683,Z7096,Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37118 ok37118)

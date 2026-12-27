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
private def s35480 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 990873288056635412) (lf 155653)) (node (lf 123156108116112) (lf 756690501989793816) (lf 9003002007648207601732) (lf 123156108116112)) (node (lf 120410416439435) (lf 1044940126038065160) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 990907373118521426) (lf 1925227) (lf 1925227))) (node (node (lf 92918464454791) (lf 89619861930000) (lf 1098987168514752548) (lf 92918464454791)) (node (lf 15772016811) (lf 9297996768450533867548) (lf 15772016811) (lf 15772016811)) (node (lf 133605092909203) (lf 105013293219860) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389566565) (lf 8560054936911655288840) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520417976457) (lf 954858789453594670) (lf 891806190077001770) (lf 88520417976457)) (node (lf 7852236821) (lf 7822257252446690033710) (lf 7852236821) (lf 7852236821)) (node (lf 138003542139035) (lf 1098969576328912934) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050869) (lf 846753699786424332) (lf 17249050869) (lf 17249050869))) (node (node (lf 8043618171440365453450) (lf 702640708586242064) (lf 1098976173398556722) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 1080983764853276744) (lf 16980091067) (lf 16980091067)) (node (lf 827459) (lf 882808887433527356) (lf 827459) (lf 827459)) (node (lf 3375385) (lf 801722100888141844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1044926379994693668) (lf 1597587)) (node (lf 127005338443943) (lf 1080956277062172696) (lf 1044956066809086032) (lf 127005338443943)) (node (lf 6241689613) (lf 860290892316508172) (lf 6241689613) (lf 6241689613)) (node (lf 2072817) (lf 6789032397843495747592) (lf 2072817) (lf 2072817))) (node (node (lf 13624270987) (lf 107214061027352) (lf 882796790993518630) (lf 13624270987)) (node (lf 96218744414351) (lf 8265105201110486532124) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 122606955348004) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023607) (lf 9002812823478508863496) (lf 2023607) (lf 2023607))) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 1098979471933243440) (lf 14161207443)) (node (lf 135801968418983) (lf 9298113871936450363438) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 108864469516336) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093889000144529899614) (lf 765688907835981836) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 121506840682645) (lf 8855139796094808195088) (lf 891813886658396216) (lf 121506840682645)) (node (lf 1597507) (lf 8043744303011894837332) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 909834889686761540) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 6936741465019331723284) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 846774590507466788) (lf 10000375941)) (node (lf 26940786663433) (lf 1008919572671741976) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 1004423672578670604) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 7305577260705321746440) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 756694358065217564) (lf 9002839861568947552294) (lf 702640716170477700)) (node (lf 7583703057) (lf 7822239234749645635624) (lf 7583703057) (lf 7583703057)) (node (lf 14295802005) (lf 111063492804644) (lf 14295802005) (lf 14295802005)) (node (lf 16443580601) (lf 882780299124572168) (lf 16443580601) (lf 16443580601))) (node (node (lf 116558232961156) (lf 131952334995528) (lf 1044943972181000240) (lf 116558232961156)) (node (lf 3825541145) (lf 8265123229802647207990) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 891817741525762098) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 7453313345080875483148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 7895990169053459496976) (lf 882808886426894396) (lf 221207)) (node (lf 1026937276495052932) (lf 105012488036360) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007269) (lf 1004413780866187334) (lf 2007269) (lf 2007269)) (node (lf 3309873) (lf 7748434233061047418900) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 882808885621522468) (lf 13355835527)) (node (lf 128105521160359) (lf 8043537106642709839900) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843385361) (lf 860285395295158292) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 990866690986508296) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 837761900606865448) (lf 9002920926362240368678) (lf 13892706439)) (node (lf 3825623061) (lf 9298086847040151207976) (lf 3825623061) (lf 3825623061)) (node (lf 118211661586583) (lf 134155384815652) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 9003001974662858768392) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 1080980471888609364) (lf 8117396152626348228658) (lf 10330428896601853558792)) (node (lf 9224227824150620029098) (lf 9298239979323086733370) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 882806688410271800) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 8560181039900245147660) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 7896134284241535614992) (lf 9003002003250161090620) (lf 1564815)) (node (lf 57729259987013) (lf 666607518017028104) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 990902975072010314) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 8117414150532183326740) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 8560235087493820203028) (lf 1138821)) (node (lf 1368227) (lf 1008892084880637976) (lf 1044943972181082182) (lf 1368227)) (node (lf 1053955576127045770) (lf 1099000913752653832) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925323) (lf 1099000918718709842) (lf 1925323) (lf 1925323))) (node (node (lf 756683911430455428) (lf 963877532305375248) (lf 1098989367538040868) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 981870486714122268) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 945837291984273428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 846751500763267080) (lf 16443662549) (lf 16443662549))) (node (node (lf 87970662170764) (lf 1080971124630487086) (lf 9003056036550084984874) (lf 87970662170764)) (node (lf 65424767508519) (lf 954858784151896110) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029675162) (lf 882798991828877354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549853) (lf 945832893064970252) (lf 16980549853) (lf 16980549853))) (node (node (lf 85835946946058649289785356) (lf 79169669234704) (lf 7231970454783723536440) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 1135039055815114824) (lf 1564859) (lf 1564859)) (node (lf 843811) (lf 103360469008444) (lf 843811) (lf 843811)) (node (lf 3522841) (lf 891794094777729044) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 93463857414180) (lf 1409359877)) (node (lf 127005875364007) (lf 1080959575597105176) (lf 9003002015344788996178) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 1004410478438940684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211051) (lf 630578719991365640) (lf 7584211051) (lf 7584211051))) (node (node (lf 7453250302387237781643) (lf 10939334680) (lf 990883183661023270) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 8855446047466539712540) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832804051) (lf 105015306240036) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 7453313342881852227592) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 107214866546746) (lf 103359462211632) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9298239972726016966702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 6375997488) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 882782497342357516) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 6862945479326081286160) (lf 909828285167910968) (lf 121506572181645)) (node (lf 680003) (lf 8855419056655101018196) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 107758515519556) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 846758097833033748) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3375473) (lf 97861903990820) (lf 1105927)) (node (lf 57727112241161) (lf 1080980466318344216) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523123217) (lf 1098983321835044876) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913489) (lf 8117233999950018412552) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3154255887) (lf 837759151358033948) (lf 7453367402570055188518) (lf 3154255887)) (node (lf 3959840787) (lf 7822257249148155150376) (lf 3959840787) (lf 3959840787)) (node (lf 134705007206549) (lf 6375997476) (lf 134705007206549) (lf 134705007206549)) (node (lf 2105529) (lf 9002893888271801679880) (lf 2105529) (lf 2105529))) (node (node (lf 3691192343) (lf 954876381639639118) (lf 1098989367538040880) (lf 3691192343)) (node (lf 33539064487979) (lf 963872580610621498) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 97862910869554) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 9002839847275296391180) (lf 8657969249) (lf 8657969249))) (node (node (lf 10551960966120767406094) (lf 819734301850910736) (lf 891816085681651772) (lf 10551960966120767406094)) (node (lf 98531217821735768226848834) (lf 105014769737770) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 1004418178912763974) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 7231952420594004721684) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 1044938474622779428) (lf 7305658333200028598407)) (node (lf 127555698237606) (lf 6862972507520915324956) (lf 127555698237606) (lf 127555698237606)) (node (lf 50033618231379) (lf 1004403881905946644) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 6789149491433807593480) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 954870334661230632) (lf 846770192460939306) (lf 26939175854093)) (node (lf 7852236851) (lf 8855392010868080934952) (lf 7852236851) (lf 7852236851)) (node (lf 1843415) (lf 860288695038050342) (lf 1843415) (lf 1843415)) (node (lf 9298289549712696230074) (lf 6789068428839538032652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 1080981571400237142) (lf 8117414167024857743410) (lf 3959660571)) (node (lf 1548349) (lf 1080977167783411784) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1004411580903374904) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 8560199054298754662412) (lf 3482023) (lf 3482023))) (node (node (lf 2214830097) (lf 8265096187314162008080) (lf 9002902928456405270596) (lf 2214830097)) (node (lf 57729259986953) (lf 122604673597448) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040680) (lf 1098989372571549770) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342661) (lf 7453367392674450538516) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 9003056024455457079316) (lf 1138823)) (node (lf 1368103) (lf 819747494782369816) (lf 990902974870585418) (lf 1368103)) (node (lf 6241787979) (lf 105012755988492) (lf 6241787979) (lf 6241787979)) (node (lf 16846250187) (lf 1098999268176199772) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 1080953530431176720) (lf 134148203872292) (lf 2885787659)) (node (lf 1548429) (lf 7822347314543632957468) (lf 1548429) (lf 1548429)) (node (lf 51132995625029) (lf 1044940126843371540) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547861) (lf 74772159791112) (lf 16443547861) (lf 16443547861))) (node (node (lf 3422724115) (lf 100066497462326) (lf 97861903990832) (lf 3422724115)) (node (lf 11437233557518980268054) (lf 1080959575597318190) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6510321755) (lf 1099000916034355242) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345000124) (lf 747674507178983436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 1080943082922508304) (lf 9002857885863061717048) (lf 85837127663781805736230924)) (node (lf 8657543217) (lf 8043744299713359953998) (lf 8657543217) (lf 8657543217)) (node (lf 1925349) (lf 1004423675799896124) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 990873288056274964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 103358119936036) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 1080963973643681816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 1004413776973873164) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 666607514057605128) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 117658683621400) (lf 6936777503711955402790) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 783718698971414568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206611) (lf 105015977410596) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577896633) (lf 9002839845076273135624) (lf 16577896633) (lf 16577896633))) (node (node (lf 5704458261) (lf 1135009371618508858) (lf 891820483057057840) (lf 5704458261)) (node (lf 466999) (lf 1080963973643829302) (lf 466999) (lf 466999)) (node (lf 6241820701) (lf 134153237332016) (lf 6241820701) (lf 6241820701)) (node (lf 2056415) (lf 1044912086343614476) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 7895963147455695224848) (lf 1044936275599687736) (lf 8117288054694580748428)) (node (lf 1728707) (lf 8265123247394833252438) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 990899676537126980) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 990873288056373268) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3539313) (lf 846777889042399268) (lf 2617368583)) (node (lf 31338833158153) (lf 1008926169741606936) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223433) (lf 81370236092436) (lf 6510223433) (lf 6510223433)) (node (lf 13577380161132323209264) (lf 74770012209160) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5301985295) (lf 981874339434151964) (lf 8560172046994641551398) (lf 5301985295)) (node (lf 133603213598867) (lf 927833887450136616) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426781003847) (lf 122609640030244) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 909801896888844296) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 1080977173353726030) (lf 134148203872304) (lf 14429642899)) (node (lf 11585104750433446281258) (lf 8043708259921224646714) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1135030266232520860) (lf 1004423675128807474) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050865) (lf 7305793435686459179020) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 927820693310603280) (lf 909830484191166524) (lf 1564833)) (node (lf 127008023109831) (lf 107764958093380) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 1098987173548294214) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 7748461254658811691028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 89619861536784) (lf 107757508788260) (lf 22541666230281)) (node (lf 127555698237576) (lf 8855220867485170778140) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438002440724053245970) (lf 882786897200971796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 747672310303211528) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398541) (lf 1008913530189774888) (lf 6936777505910978658346) (lf 44533509398541)) (node (lf 4094107685) (lf 8265123222106065813544) (lf 4094107685) (lf 4094107685)) (node (lf 51133398278219) (lf 1004411579695415334) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 666609716033650700) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 1008926176385433690) (lf 9002893911361545863218) (lf 10537361547)) (node (lf 4094124061) (lf 1008922871206674504) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095471648) (lf 1004418177973239864) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293449) (lf 1098955282677628940) (lf 3293449) (lf 3293449))) (node (node (lf 270361) (lf 8265105194513416765456) (lf 945863679390908484) (lf 270361)) (node (lf 57729796874249) (lf 860288693024784392) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960214593576) (lf 120959097602128) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3342663) (lf 8560172037099036901396) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 882796790993436708) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 954855485616750616) (lf 8560280153176907939914) (lf 88859811084653856798556166)) (node (lf 6241738765) (lf 76972189679628) (lf 6241738765) (lf 6241738765)) (node (lf 1974507) (lf 1099005860212703327) (lf 1974507) (lf 1974507))) (node (node (lf 10403029131) (lf 107212852920344) (lf 1099005860212703268) (lf 10403029131)) (node (lf 25841409253391) (lf 8043735265026314502172) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 1099000914557960212) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 6789203534629336137736) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 963877534855512118) (lf 891813885987192880) (lf 10403094675)) (node (lf 101717107957911) (lf 7896161322331974303790) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 105015977410608) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 7453232280287582666764) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 702640711539064848) (lf 7748515317645549535288) (lf 121506572230797)) (node (lf 1441222253529727024) (lf 8265123242996786741326) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1925351) (lf 1099000917242314812) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 7231871355800711905300) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 120952453464100) (lf 4630814725)) (node (lf 31338833174565) (lf 123151745351704) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 945832893937762316) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 6567707497755597504520) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 131952334995480) (lf 7231952430489609371686) (lf 86321394720901)) (node (lf 7583703087) (lf 8855220874082240544808) (lf 7583703087) (lf 7583703087)) (node (lf 14832804037) (lf 122608700391460) (lf 14832804037) (lf 14832804037)) (node (lf 17248985321) (lf 8117414143935113560072) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525670533) (lf 117660831105096) (lf 990899676335603760) (lf 117108525670533)) (node (lf 3825655833) (lf 9298086854736732602422) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218715) (lf 860290894866645042) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 8117369110137863028748) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615890572) (lf 6715398548333900709904) (lf 9002956965054864048184) (lf 8117414157133615890572)) (node (lf 125358554259650) (lf 9298239994716249522262) (lf 125358554259650) (lf 125358554259650)) (node (lf 6778560549) (lf 1044957722250641476) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 6936777493816350752788) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 945857082320945188) (lf 10134560903)) (node (lf 57728186064937) (lf 756690504137375772) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223377) (lf 860280997248581652) (lf 6510223377) (lf 6510223377)) (node (lf 13577380161131920359472) (lf 882780298319003656) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 13892722831) (lf 783718705078321192) (lf 8117459196424061763622) (lf 13892722831)) (node (lf 1089973376418857106) (lf 1080956277062434856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16577650899) (lf 127556167467044) (lf 16577650899) (lf 16577650899)) (node (lf 16980599019) (lf 1098953083654373384) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 1008922875703066708) (lf 6936804531906789441586) (lf 963870385950048390)) (node (lf 103916399648923) (lf 9298113878533520130106) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 1099000916571226162) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 8117450174931155845132) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 1008885487811231760) (lf 1044938474622943292) (lf 1564827)) (node (lf 1035941177349128326) (lf 860264503768612872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 111057050402890) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 7231970434992514236436) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79790579942186610048679940) (lf 878294295977984016) (lf 1098986069003108388) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 7600896313666168111132) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361361107) (lf 1004411578487455764) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 7231889363602151653384) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 837765199141748782) (lf 9002857878166480322602) (lf 82209907429036952849072140)) (node (lf 7852204069) (lf 9298167911833444024360) (lf 7852204069) (lf 7852204069)) (node (lf 121510733439179) (lf 990883183862710310) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 747674506507878412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 1080987068958376032) (lf 909824986633027634) (lf 14698111123)) (node (lf 1024061) (lf 1008923970718318664) (lf 1024061) (lf 1024061)) (node (lf 1153045214564941984) (lf 1044936275599810616) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 9003056020057410568204) (lf 3457297) (lf 3457297))) (node (node (lf 794657) (lf 9298140877041540218896) (lf 8117513256112264724548) (lf 794657)) (node (lf 7181295691) (lf 1004411577682149384) (lf 7181295691) (lf 7181295691)) (node (lf 16175145189) (lf 127550328922192) (lf 16175145189) (lf 16175145189)) (node (lf 3408207) (lf 909808493958610964) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 1044916484390387732) (lf 155659)) (node (lf 303139) (lf 783712100156669976) (lf 9003056050843736145988) (lf 303139)) (node (lf 129206509461643) (lf 1044909887320743944) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 1044950569250971730) (lf 7181262891) (lf 7181262891))) (node (node (lf 92918464454789) (lf 107212047974416) (lf 111056043720740) (lf 92918464454789)) (node (lf 12550758539) (lf 927827290380369948) (lf 12550758539) (lf 12550758539)) (node (lf 133605361344659) (lf 81370236452884) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389566549) (lf 9002776794681489833992) (lf 8389566549) (lf 8389566549))) (node (node (lf 720655664502898824) (lf 981880387217866798) (lf 8560181056392919564330) (lf 720655664502898824)) (node (lf 7852040213) (lf 8855274920576303972398) (lf 7852040213) (lf 7852040213)) (node (lf 138003407855819) (lf 1099000915765919782) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050845) (lf 882782497342259212) (lf 17249050845) (lf 17249050845))) (node (node (lf 1286173) (lf 756683904919994384) (lf 9002956961756329164850) (lf 1286173)) (node (lf 139100906021021) (lf 1135026961187029064) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 1004411581171810364) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 828743699055018004) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 801734195516096548) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 1134999473395925016) (lf 1098999263142838352) (lf 100616656707719)) (node (lf 1695823) (lf 1004406080392364044) (lf 1695823) (lf 1695823)) (node (lf 2072805) (lf 6936606350433440595976) (lf 2072805) (lf 2072805))) (node (node (lf 11476885643) (lf 100066497314840) (lf 891803990382477350) (lf 11476885643)) (node (lf 131403384971431) (lf 8855401011470265925660) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 12818186276) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 6936804508817045258248) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 882808885621522480) (lf 12013756563)) (node (lf 135801968320663) (lf 8855401021365870575662) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 122608834625584) (lf 6510321749) (lf 6510321749)) (node (lf 2105595) (lf 9002776796880513089548) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 9297861653864642740240) (lf 7748524324844804292664) (lf 121506840682637)) (node (lf 565315) (lf 8265105231896812109908) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 909834883244310596) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 9002776801278559600660) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 882803388063301668) (lf 13221601413)) (node (lf 57727649128487) (lf 1080977167783411736) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465169) (lf 1044940126306500620) (lf 5436465169) (lf 5436465169)) (node (lf 16040714415) (lf 7453151213295266594824) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 783715955829489692) (lf 8117414160427787976742) (lf 1171471)) (node (lf 11216124826914795094032) (lf 8264961092519480180776) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443416725) (lf 111057050353700) (lf 16443416725) (lf 16443416725)) (node (lf 2007225) (lf 7748515291257270468616) (lf 2007225) (lf 2007225))) (node (node (lf 954848892909928580) (lf 131954482479176) (lf 1098987168514752560) (lf 954848892909928580)) (node (lf 12416639145) (lf 8855446061760190873654) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218709) (lf 1004411580500721714) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067569) (lf 828739302619283468) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 8264925050528321617936) (lf 8117450201319434911804) (lf 221199)) (node (lf 1630279) (lf 105012756471820) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 108864469598278) (lf 1876165) (lf 1876165)) (node (lf 3359031) (lf 8560090972305744085012) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 909830483788398628) (lf 11208417415)) (node (lf 128104447402121) (lf 8264898035527627112476) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 1004400583371014164) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 1044909887320260616) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 92369916067880) (lf 1044926379995037734) (lf 13892968591)) (node (lf 7852204083) (lf 7896161319033439420456) (lf 7852204083) (lf 7852204083)) (node (lf 9076798001593970114710) (lf 122606686961702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 9003056017858387312648) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 1135023667417153620) (lf 9002839868166017318962) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 954876376337989704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 1004410481391730744) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 909804095912099852) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 8265069165716397735952) (lf 891820483728162884) (lf 1826959)) (node (lf 40136939708425) (lf 1004384089891045384) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1004423676739420234) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 8560136008302017871892) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 9002956945263654748180) (lf 1204357)) (node (lf 1400995) (lf 1080949679992307736) (lf 1098987168514834502) (lf 1400995)) (node (lf 1053962173196812426) (lf 860268902083624972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925291) (lf 1044956072647655516) (lf 1925291) (lf 1925291))) (node (node (lf 92368171745412) (lf 981874338628845584) (lf 115454224498724) (lf 92368171745412)) (node (lf 12684976269) (lf 1008892084880998428) (lf 12684976269) (lf 12684976269)) (node (lf 8929206032956583854226) (lf 1004418175557320724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 882780298319101960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87970662170760) (lf 1135002774548742190) (lf 828760191729549360) (lf 87970662170760)) (node (lf 30239992635415) (lf 963865983540854830) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 105014769614890) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549821) (lf 990868890009763852) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127537679366701088780) (lf 954842291477086224) (lf 7453331383668640809016) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 7896161339924160348238) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 945859282216828988) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 909808493555646484) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 1098971775351734308) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 100060390408216) (lf 9003056058540317540434) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 891789698409218060) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211047) (lf 8117197971152999383048) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 13086818328) (lf 1044926379994775590) (lf 1155085)) (node (lf 1071961176664260774) (lf 9298167905236374257692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916741) (lf 122607492284452) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 828737103596027912) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 927843788759089210) (lf 990895278289027120) (lf 1220629)) (node (lf 9076653869361651826838) (lf 954863182198407222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 122609640030256) (lf 6510321693) (lf 6510321693)) (node (lf 2105535) (lf 909804095509233676) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 756683907067609104) (lf 8560199078488010473528) (lf 121508719730837)) (node (lf 1614019) (lf 8855446078252865290324) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 122608700489796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 882786895388868628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 990889780730806308) (lf 1543577607)) (node (lf 31339370061861) (lf 1135023662652096536) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192783) (lf 1098955282677751820) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084153393) (lf 8559955857719852957704) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5301739535) (lf 107212853280796) (lf 882796791798988838) (lf 5301739535)) (node (lf 102816619585683) (lf 8264979106917989695528) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 14965932068) (lf 134704470204565) (lf 134704470204565)) (node (lf 1908921) (lf 891787498379329544) (lf 1908921) (lf 1908921))) (node (node (lf 5838675991) (lf 1008919577168183374) (lf 115454224498736) (lf 5838675991)) (node (lf 67624059232299) (lf 1008908577555415098) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232520916) (lf 945860937054306354) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056881) (lf 7231970430594467725324) (lf 1056881) (lf 1056881))) (node (node (lf 1319067) (lf 8855256889685120040976) (lf 8117459208518689669180) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 105015306608690) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 990900776048754758) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 7305739396888977145876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3408255) (lf 1098981670956531748) (lf 1122313)) (node (lf 127554691580040) (lf 783712101901647900) (lf 127554691580040) (lf 127554691580040)) (node (lf 63227757748243) (lf 860290892853379092) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846332147) (lf 6936723444023752441864) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854089) (lf 963877533915988008) (lf 93463857463338) (lf 26939175854089)) (node (lf 3422855189) (lf 9298113868637915480104) (lf 3422855189) (lf 3422855189)) (node (lf 1843413) (lf 1004403883113906214) (lf 1843413) (lf 1843413)) (node (lf 2072701) (lf 6936642381429482881036) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 1135024764781297750) (lf 8560136024794692288562) (lf 6107144219)) (node (lf 499771) (lf 1135020364117164104) (lf 499771) (lf 499771)) (node (lf 12987084341976450695248) (lf 909832140437930040) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178761) (lf 9002920912068589207564) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 8855391997673941401616) (lf 909834882237677636) (lf 270365)) (node (lf 57729796874309) (lf 1004393985495842824) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 1098989367538212938) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162439) (lf 882786896194338836) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 91262686642212) (lf 1204359)) (node (lf 30239724216359) (lf 837761893560287256) (lf 1044946171204337738) (lf 30239724216359)) (node (lf 5436432397) (lf 76972189581324) (lf 5436432397) (lf 5436432397)) (node (lf 16846250155) (lf 1098999263142862940) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 1080971122617221136) (lf 990907372917112868) (lf 5033271307)) (node (lf 12617859212) (lf 7896134290838605381660) (lf 12617859212) (lf 12617859212)) (node (lf 64327672045651) (lf 1044916484390510612) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461525) (lf 990866690986606600) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570207763) (lf 107214598111286) (lf 1098976173398310960) (lf 5570207763)) (node (lf 11437512781245968695318) (lf 1135002771931070510) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057755) (lf 105015306240048) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 6789149493632830849036) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 6198808649475800924176) (lf 7305793459875714990136) (lf 86322065875085)) (node (lf 3825606689) (lf 8265105228598277226574) (lf 3825606689) (lf 3825606689)) (node (lf 1990885) (lf 1044938474623066172) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1044916484390027284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 107756703318052) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 113254932742168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 105012756348940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 6124985639985762959368) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 117660831105048) (lf 8560090982201348735014) (lf 86321394720907)) (node (lf 3288719401) (lf 7822203205952626606120) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785941) (lf 122608163455012) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023657) (lf 7231970428395444469768) (lf 2023657) (lf 2023657))) (node (node (lf 5704491029) (lf 113262784528456) (lf 909834881834975280) (lf 5704491029)) (node (lf 3825655849) (lf 1135007169977581622) (lf 3825655849) (lf 3825655849)) (node (lf 68725718556701) (lf 134148203995184) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 1098955282677366796) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 8264898028930557345808) (lf 1098979471933440056) (lf 8117414157133615939732)) (node (lf 1613893) (lf 8855419057754612645974) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1004423676336767044) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 1044916484390125588) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 882806686598234148) (lf 2617434119)) (node (lf 57728185999397) (lf 1080987063388209176) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965257) (lf 122605478903828) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488242360368) (lf 801715503818375176) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731956875) (lf 1008895937198424092) (lf 9002893904764476096550) (lf 9731956875)) (node (lf 837769598262853778) (lf 954855485617012776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12618104422856248672278) (lf 120959097602084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 9002920909869565952008) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 1135020366734786638) (lf 1098993765584617520) (lf 12282159239)) (node (lf 11585104750433446281242) (lf 9298086856935755857978) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135028616763703452) (lf 1044940128856637490) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050849) (lf 7453367388276404027404) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 954842291477479440) (lf 8117477222917199183932) (lf 1826977)) (node (lf 118211393151111) (lf 115461539487826) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 1098987168514957382) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 8117396136133673811988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 107212047581200) (lf 945863679390810148) (lf 40133852274697)) (node (lf 1400875) (lf 9297942725255005323292) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 1004410478975811604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 8117315064743311228936) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 1080956280485314600) (lf 9002812842170206535722) (lf 44533509398537)) (node (lf 4094107669) (lf 8855419032465845207080) (lf 4094107669) (lf 4094107669)) (node (lf 67626072694811) (lf 1004413778718703654) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227422780) (lf 7748299120674179547148) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550643867) (lf 1080983768276009050) (lf 891810588123512882) (lf 12550643867)) (node (lf 8389107771) (lf 1080980466318344264) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450596896) (lf 990896933730746424) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326217) (lf 9002956940865608237068) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 8855401004873196158992) (lf 990899676335702084) (lf 6509830169)) (node (lf 12101532530700077023240) (lf 882810539452432392) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16175145191) (lf 120952655151184) (lf 16175145191) (lf 16175145191)) (node (lf 3457353) (lf 9002893894868871446548) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 909818389160312868) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 963862685005709336) (lf 990907372917112912) (lf 88859811120682653817520134)) (node (lf 6241787973) (lf 122604942131212) (lf 6241787973) (lf 6241787973)) (node (lf 2072811) (lf 5460866824533992112136) (lf 2072811) (lf 2072811))) (node (node (lf 11476770955) (lf 92369915805720) (lf 801731996492890150) (lf 11476770955)) (node (lf 61026049810471) (lf 8265096193911231774748) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 105014500835364) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023667) (lf 801715505831755784) (lf 2023667) (lf 2023667))) (node (node (lf 12013707411) (lf 981884785264377910) (lf 909828284765110320) (lf 12013707411)) (node (lf 135802102669491) (lf 8043735274921919152174) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 103360468844592) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 747674509326467084) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730843) (lf 7822122127965194256400) (lf 8117450199120411656248) (lf 121508719730843)) (node (lf 1441222253529727008) (lf 9298140911126400680014) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1990887) (lf 891820491177246788) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 7748380189865518874644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 127550328537124) (lf 9463472261)) (node (lf 22542605918217) (lf 131948912115736) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 1004418175020449804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 6789068426640514777096) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 131954482479128) (lf 7305739406784581795878) (lf 9731940485)) (node (lf 62125695688721) (lf 9297942731852075089960) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443482325) (lf 108864469516324) (lf 16443482325) (lf 16443482325)) (node (lf 2105589) (lf 8560136001704948105224) (lf 2105589) (lf 2105589))) (node (node (lf 85771907383428) (lf 119859854393416) (lf 1044942872669356080) (lf 85771907383428)) (node (lf 466985) (lf 8265096208204882935862) (lf 466985) (lf 466985)) (node (lf 123709890977949) (lf 1004406082942500914) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 9002812825677532119052) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 6862972500923845558288) (lf 9003002001051137835064) (lf 270359)) (node (lf 116561454579844) (lf 8855446081551400173658) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908965) (lf 1098986074036666436) (lf 1908965) (lf 1908965)) (node (lf 3359023) (lf 7231925398996240449556) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 990893079265738788) (lf 11208302727)) (node (lf 57727649128457) (lf 7600815248872875294748) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965201) (lf 1004396185324437524) (lf 7583965201) (lf 7583965201)) (node (lf 16175194345) (lf 891787497707962376) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 878297596123529256) (lf 8560181054193896308774) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 1134999473396187176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134423) (lf 127550328922148) (lf 14430134423) (lf 14430134423)) (node (lf 16980599003) (lf 8117513223126915891208) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 1008922871206674499) (lf 7231952437086679138354) (lf 31337759285257)) (node (lf 138001394393267) (lf 8855419042361449857082) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 860290895269298232) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 8560172032700990390284) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 1080943082922901520) (lf 1098981670956695612) (lf 1826971)) (node (lf 1035945575395639430) (lf 630578720997998600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 122609103142986) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 7305757411287486660628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605864921497911300) (lf 783715955024183312) (lf 108857020432420) (lf 79791760605864921497911300)) (node (lf 10994736881380117200906) (lf 7896044218846057807900) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410819158163) (lf 909832138022010900) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 7305676339897124077576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072136) (lf 95668450951214) (lf 7305793452179133595690) (lf 82209907429036952849072136)) (node (lf 7852204053) (lf 9298239969427482083368) (lf 7852204053) (lf 7852204053)) (node (lf 138003542139091) (lf 1004423674323501094) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599005) (lf 76969035464716) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550627467) (lf 1135030262339436640) (lf 9002920932959310135346) (lf 12550627467)) (node (lf 8389107741) (lf 1080981565829988424) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 1098983324787834936) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 747678904554389524) (lf 3490065) (lf 3490065))) (node (node (lf 10805813393) (lf 8855446040869469945872) (lf 8560235113882099269700) (lf 10805813393)) (node (lf 5302214667) (lf 105012487913480) (lf 5302214667) (lf 5302214667)) (node (lf 15638241449) (lf 127558314950736) (lf 15638241449) (lf 15638241449)) (node (lf 3440975) (lf 7748542319452104507412) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 1098959680724140052) (lf 77978150488493595035746308)) (node (lf 319523) (lf 85766739034136) (lf 909835981749305414) (lf 319523)) (node (lf 1053962173398212802) (lf 1098983321566609416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958123) (lf 1098993770618060882) (lf 1958123) (lf 1958123))) (node (node (lf 756683911430455428) (lf 927831143100301328) (lf 990902974870536228) (lf 756683911430455428)) (node (lf 15772115115) (lf 954848888547246108) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056162730178) (lf 122605479264276) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936101522781798484) (lf 801715503818473480) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 720655664502898824) (lf 1008901984982138926) (lf 1044928579018293290) (lf 720655664502898824)) (node (lf 1499191) (lf 9297996778346138517550) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 860288695306485802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050813) (lf 909804095509135372) (lf 17249050813) (lf 17249050813))) (node (node (lf 15944730714125) (lf 783705503086870544) (lf 9003001997752602951730) (lf 15944730714125)) (node (lf 16980091037) (lf 1080987063388209224) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 909830485197799484) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 846758097832935444) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3490139) (lf 828755793682972708) (lf 1089541)) (node (lf 127005875314855) (lf 95662343831576) (lf 1099005860212703312) (lf 127005875314855)) (node (lf 44535523139655) (lf 882810539720867852) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573144292) (lf 7231754255613330292744) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 13624369291) (lf 107214597963800) (lf 909818389160394790) (lf 13624369291)) (node (lf 131403384971407) (lf 8265123215508996046876) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509879316) (lf 6375735332) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 7231952413996934955016) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 1135007172595253302) (lf 891816085010481200) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 8855446057362144362542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 122609103093808) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 828739301008605196) (lf 2105591) (lf 2105591))) (node (node (lf 121508719763613) (lf 6420223621556246741008) (lf 8560181064089500958776) (lf 121508719763613)) (node (lf 581699) (lf 8855401042256591503444) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1004413780731969604) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 801722100888240148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 891810587452260388) (lf 13221666949)) (node (lf 31338833174537) (lf 981901273039798296) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412361) (lf 1044912086343999500) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 666607517010395144) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973579) (lf 819744752848519196) (lf 8560136018197622521894) (lf 1140973579)) (node (lf 1466419) (lf 8855256902879259574312) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 122609103093796) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105577) (lf 8117450172732132589576) (lf 2105577) (lf 2105577))) (node (node (lf 116558702747780) (lf 138549404860488) (lf 111056043720752) (lf 116558702747780)) (node (lf 12416630952) (lf 9298167919530025418806) (lf 12416630952) (lf 12416630952)) (node (lf 123709890928797) (lf 909832140035276850) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067553) (lf 8117396131735627300876) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 8855220860888101011472) (lf 8560172059089269456956) (lf 778267)) (node (lf 47834058006599) (lf 105013293342740) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 108858027147334) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 9002812830075578630164) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 103359462211620) (lf 13355901063)) (node (lf 128105521160329) (lf 8855193845887406506012) (lf 128105521160329) (lf 128105521160329)) (node (lf 101553901350691461298454544) (lf 860288693830090772) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852679219) (lf 1098953083654012936) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 107213658587176) (lf 9002956955159259398182) (lf 7600842263877932630150)) (node (lf 4094058533) (lf 8043735271623384268840) (lf 4094058533) (lf 4094058533)) (node (lf 15101255893) (lf 860285396503117862) (lf 15101255893) (lf 15101255893)) (node (lf 16846250171) (lf 666609713080860684) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 1008923975214694486) (lf 7231970451485188653106) (lf 10330428900450345582600)) (node (lf 9224227824150619963546) (lf 963883575726948424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 891817741928415288) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 7748542315054057996300) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 8855364976076177129488) (lf 7748524331441874059332) (lf 8191210140627507527822)) (node (lf 57729796874311) (lf 105012487553032) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 1044946171204460618) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260741) (lf 9002857866071852417044) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 8560280123490093989908) (lf 1335429)) (node (lf 1466531) (lf 1134992876326060056) (lf 9003002008747719229510) (lf 1466531)) (node (lf 8634058124478159274122) (lf 666609717040283660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1044956066809110620) (lf 16040943819) (lf 16040943819))) (node (node (lf 92368641532038) (lf 1008895936393117712) (lf 120952453726244) (lf 92368641532038)) (node (lf 1548459) (lf 1080949679992668188) (lf 1548459) (lf 1548459)) (node (lf 8929206034056095482002) (lf 990873288258060308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 891787497708060680) (lf 16980549861) (lf 16980549861))) (node (node (lf 87970662154376) (lf 837769597188259894) (lf 846774590507466800) (lf 87970662154376)) (node (lf 65424633258023) (lf 981880382318772270) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 990885382885965866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 1044912086343516172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 963849490866044944) (lf 846777890384609336) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 8265096221399022469198) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1004418178241675324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 81369229459476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 97859890708516) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 954863182198259736) (lf 9003056064037875679324) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 1004411577950584844) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 8559919828922833928200) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957195) (lf 113262784528408) (lf 1098969576328527910) (lf 1140957195)) (node (lf 1071961176664260750) (lf 9298239962830412316700) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416787) (lf 105015708942372) (lf 16443416787) (lf 16443416787)) (node (lf 16577896681) (lf 7748461248061741924360) (lf 16577896681) (lf 16577896681))) (node (node (lf 1946361877) (lf 1008908582051905594) (lf 1044938474622779440) (lf 1946361877)) (node (lf 9076653868811560468630) (lf 963870381587365942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 120952655151152) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 76971183046668) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 7600815242275805528080) (lf 945857082321141816) (lf 121508719730829)) (node (lf 1630403) (lf 9298167936022699835476) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 945863686705791044) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 81369229557780) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1044932977064558628) (lf 2617319431)) (node (lf 26940786647049) (lf 1008923970718318616) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412305) (lf 1099000914021089292) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 9002677715489687502856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301723147) (lf 954870333855924252) (lf 7748515307749944885286) (lf 5301723147)) (node (lf 133603213631667) (lf 8855274917277769089064) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 115461539381284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153056760913526968) (lf 8560181037701221892104) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 5838921751) (lf 1008919579315667022) (lf 120952453726256) (lf 5838921751)) (node (lf 32439015923739) (lf 1080966172667084858) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 1004418177570586674) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056865) (lf 846753701128798220) (lf 1056865) (lf 1056865))) (node (node (lf 1319063) (lf 837748700360425488) (lf 8560181066288524214332) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 105015709261880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1004423676470984774) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 7453313349478921994260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 22541666164743) (lf 3506559) (lf 891820483057057828) (lf 22541666164743)) (node (lf 1044936279962468488) (lf 7822203199355556839452) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222141603906) (lf 1004406080929234964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 7231871349203642138632) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175837705) (lf 981877088682983464) (lf 1098971775351783466) (lf 26939175837705)) (node (lf 7852154917) (lf 8265105207707556298792) (lf 7852154917) (lf 7852154917)) (node (lf 15034138836) (lf 1004406082137194534) (lf 15034138836) (lf 15034138836)) (node (lf 68727329235005) (lf 7231790286609372577804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 9002857882564526833714) (lf 6107389979)) (node (lf 4094124061) (lf 963886874261880904) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600452128) (lf 105015709139000) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211529) (lf 990868890010124300) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 9298113855443775946768) (lf 8117477227315245695044) (lf 6509830173)) (node (lf 44535120437257) (lf 105012487651336) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 1099000918181838922) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211591) (lf 7748515297854340235284) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 828753594659684388) (lf 1335431)) (node (lf 56627600613383) (lf 92363808899096) (lf 1098989367538090058) (lf 56627600613383)) (node (lf 6241738821) (lf 122604942032908) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 1099000919389798492) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 1134996725959720976) (lf 1098993765584617508) (lf 5033517067)) (node (lf 1433647) (lf 8265069172313467502620) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 1098983322371915796) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980628) (lf 1044909887320358920) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570453523) (lf 954870335600754742) (lf 846777889042399280) (lf 5570453523)) (node (lf 11437512781245968597014) (lf 7822347324439237607470) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555816989) (lf 105015708942384) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 7231871351402665394188) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186389) (lf 6420169578360718196752) (lf 7453367412465659838520) (lf 103914386186389)) (node (lf 8657510449) (lf 8855401038958056620110) (lf 8657510449) (lf 8657510449)) (node (lf 1876163) (lf 1098983325056270396) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 1098959680723779604) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 111055640854564) (lf 2483200005)) (node (lf 1384489) (lf 116553870278680) (lf 1384489) (lf 1384489)) (node (lf 999912930287337614) (lf 76972189941772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 6272559592575707807752) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 123156241842200) (lf 9002812839971183280166) (lf 9731940491)) (node (lf 26941189333009) (lf 7895990182247599030312) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470319301) (lf 107764957872164) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577798329) (lf 7305757404690416893960) (lf 16577798329) (lf 16577798329))) (node (node (lf 83418980732527781374738436) (lf 116559171977288) (lf 107757508788272) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 7896134305132256542774) (lf 3825655833) (lf 3825655833)) (node (lf 8389369885) (lf 134155384815664) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 6789203536828359393292) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 8855193839290336739344) (lf 8117513249515194957880) (lf 8117414157133615939724)) (node (lf 5704851525) (lf 8855446079352376918102) (lf 5704851525) (lf 5704851525)) (node (lf 7852564549) (lf 1044942878508122180) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 1098959680723877908) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 891813885987192868) (lf 4765048839)) (node (lf 57727112224777) (lf 6420223628153316507676) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416017) (lf 860278798225293332) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132323012656) (lf 828737101985251336) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9731956871) (lf 1080953531236483100) (lf 7453376409769309945894) (lf 9731956871)) (node (lf 1089973376620322978) (lf 981877083783888936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248573974) (lf 120952655151140) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 990866690986868744) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 963886881576763476) (lf 1098999263142838320) (lf 14429642887)) (node (lf 11585104750433446215706) (lf 8265096210403906191418) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1135030266232471708) (lf 1098983324385181746) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105585) (lf 882782498147827724) (lf 2105585) (lf 2105585))) (node (node (lf 1269911) (lf 963849490866438160) (lf 9002920938456868274236) (lf 1269911)) (node (lf 1035945575865442498) (lf 127556167467103) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257831) (lf 1099000917913403462) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 8560117993903508357140) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926016521) (lf 734172510832263184) (lf 990899676335603748) (lf 40134926016521)) (node (lf 58827026554891) (lf 9297978754052024352796) (lf 58827026554891) (lf 58827026554891)) (node (lf 102158438020456222074355730) (lf 891817739512496148) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 8560036922513145774088) (lf 16846315731) (lf 16846315731))) (node (node (lf 82208726765350394861289480) (lf 1080971124227833896) (lf 9002839863767970807850) (lf 82208726765350394861289480)) (node (lf 7852236857) (lf 9298140890235679752232) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825608357357961242) (lf 122606687223846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025498824769596) (lf 8559955859918876213260) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698127515) (lf 1080983770423492698) (lf 8117459203021131530290) (lf 14698127515)) (node (lf 68723570860061) (lf 1135023662652096584) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821469) (lf 1004423675531460664) (lf 17248821469) (lf 17248821469)) (node (lf 3244301) (lf 8560280119092047478796) (lf 3244301) (lf 3244301))) (node (node (lf 270353) (lf 9298122862643030704144) (lf 1044942872669454404) (lf 270353)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 122610311200848) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244363) (lf 891794095449096212) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 91264834125860) (lf 1597579)) (node (lf 100617059377319) (lf 981877083783626776) (lf 1044950569250865232) (lf 100617059377319)) (node (lf 5436383245) (lf 860285394758287372) (lf 5436383245) (lf 5436383245)) (node (lf 16980517093) (lf 630578717038575624) (lf 16980517093) (lf 16980517093))) (node (node (lf 13624254603) (lf 107213658325016) (lf 828753594659766310) (lf 13624254603)) (node (lf 11142328842871013457934) (lf 8855392004271011168284) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 64327672045637) (lf 122606686879780) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 8117369107938839773192) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 1008906383028650038) (lf 101160438923312) (lf 14161191059)) (node (lf 101717107859607) (lf 8265096203806836424750) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 107764957872176) (lf 8389369947) (lf 8389369947)) (node (lf 1007711) (lf 8560036924712169029644) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 7895909104260166680592) (lf 8560172056890246201400) (lf 88521223348365)) (node (lf 1441222253529661472) (lf 8855446074954330406990) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1892547) (lf 891820484734795844) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 9002758786880050085908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 134148203610148) (lf 10000343173)) (node (lf 57727112241189) (lf 954876376337989656) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465225) (lf 990896930777956364) (lf 5436465225) (lf 5436465225)) (node (lf 16040943791) (lf 6936642379230459625480) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279629) (lf 138549404860440) (lf 828753596270444582) (lf 10537279629)) (node (lf 3288670225) (lf 819747495990444072) (lf 3288670225) (lf 3288670225)) (node (lf 14832803989) (lf 108858027065380) (lf 14832803989) (lf 14832803989)) (node (lf 17248985273) (lf 9002857859474782650376) (lf 17248985273) (lf 17248985273))) (node (node (lf 954848892909928580) (lf 123156241842248) (lf 1098986069003108400) (lf 954848892909928580)) (node (lf 466969) (lf 8855392018564662329398) (lf 466969) (lf 466969)) (node (lf 139103053766869) (lf 882810542271004722) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 7231952416195958210572) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 783705504831881232) (lf 7305793462074738245692) (lf 270351)) (node (lf 125357547602052) (lf 9298167939321234718810) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443580645) (lf 1098986069003329604) (lf 16443580645) (lf 16443580645)) (node (lf 3440943) (lf 7305712375291212873748) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 1044936275599491108) (lf 13355786375)) (node (lf 57728185999369) (lf 7822176177757792567324) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 105013292957716) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952553) (lf 909801896485879816) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 819747502097350696) (lf 909818389563260966) (lf 13892706443)) (node (lf 4094107699) (lf 8265069178910537269288) (lf 4094107699) (lf 4094107699)) (node (lf 16577650887) (lf 134153237332004) (lf 16577650887) (lf 16577650887)) (node (lf 16980598971) (lf 9002956938666584981512) (lf 16980598971) (lf 16980598971))) (node (node (lf 84626873552489231146975240) (lf 1008922877850550356) (lf 7305739413381651562546) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 8855446063959214129210) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 1004406083345154104) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 9002893890470824935436) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 1134986279256653840) (lf 8117513251714218213436) (lf 1237135)) (node (lf 8486466157489704943750) (lf 1004379691844468744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 945866978798223434) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 7453331363877431509012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869319544422404) (lf 819744752043212816) (lf 990900775847247908) (lf 79791760605869319544422404)) (node (lf 12550791339) (lf 8264979100320919928860) (lf 12550791339) (lf 12550791339)) (node (lf 133604958691475) (lf 909808494965243924) (lf 133604958691475) (lf 133604958691475)) (node (lf 2007157) (lf 765686708812726280) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 107214061240366) (lf 882798990822244394) (lf 82209907429036952849055752)) (node (lf 4093943829) (lf 7822239238048180518958) (lf 4093943829) (lf 4093943829)) (node (lf 138003542139083) (lf 1044957720237375526) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598973) (lf 801717702841630732) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698111115) (lf 1135030264486920288) (lf 990889780731052082) (lf 14698111115)) (node (lf 8389107741) (lf 1135024762163740744) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 1099000916973879352) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 765693303332306964) (lf 3522833) (lf 3522833))) (node (node (lf 15100813469) (lf 9298167898639304491024) (lf 9002956971651933814852) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 74773166686216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145129) (lf 134153237332048) (lf 16175145129) (lf 16175145129)) (node (lf 3457359) (lf 9002920916466635718676) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1106053) (lf 3195219) (lf 8117513229723985657876) (lf 1106053)) (node (lf 352291) (lf 954848888546885656) (lf 990900775847329862) (lf 352291)) (node (lf 981897982089117834) (lf 1098953083654496264) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056427) (lf 1098993765584724050) (lf 2056427) (lf 2056427))) (node (node (lf 79174032212100) (lf 927848735286345744) (lf 1044946171204288548) (lf 79174032212100)) (node (lf 102816082649227) (lf 963856087936204828) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 945860935041040404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549875) (lf 828737101985349640) (lf 16980549875) (lf 16980549875))) (node (node (lf 79724123619464) (lf 1080959579020197934) (lf 1098971775352045610) (lf 79724123619464)) (node (lf 31339772796967) (lf 927837185985019950) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 882810541734133802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 76971182948364) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237020685) (lf 819734300642705424) (lf 9003056040948131495986) (lf 51129237020685)) (node (lf 138551150198940) (lf 1135030259721961544) (lf 138551150198940) (lf 138551150198940)) (node (lf 843843) (lf 105015977574460) (lf 843843) (lf 843843)) (node (lf 3490073) (lf 882786895388770324) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3318163) (lf 846770192460890148) (lf 872488965)) (node (lf 100617059360903) (lf 954858784151683096) (lf 8560280157574954451026) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 882782499154460684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 107214866432024) (lf 91264834207782) (lf 13624500363)) (node (lf 131403384938639) (lf 9298140883638609985564) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509764628) (lf 14965669924) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781975) (lf 7305739390291907379208) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1135014320695902262) (lf 909830483788398640) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 9298167915131978907694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 12818448432) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 846753699786522636) (lf 2105583) (lf 2105583))) (node (node (lf 103914386137229) (lf 6715371526736136437776) (lf 9002902921859335503928) (lf 103914386137229)) (node (lf 614467) (lf 8265123246295321624660) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 107764957970500) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 828743699055116308) (lf 3326245) (lf 3326245)))) (node (node (node (lf 882786900221427845) (lf 3285391) (lf 909824986230177828) (lf 882786900221427845)) (node (lf 57728185999399) (lf 1008922871206674456) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434569) (lf 1044957718492545036) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 7748299118475156291592) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 878301993364799516) (lf 9002857875967457067046) (lf 1140973575)) (node (lf 3959873587) (lf 837761894499958824) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 12818448420) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248886969) (lf 8560172030501967134728) (lf 17248886969) (lf 17248886969))) (node (node (lf 1237015) (lf 138551552344136) (lf 990902974870536240) (lf 1237015)) (node (lf 1531963) (lf 954865381221662778) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 105015306485810) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056893) (lf 8560117989505461846028) (lf 1056893) (lf 1056893))) (node (node (lf 188431) (lf 9297942718657935556624) (lf 9002893916859104002108) (lf 188431)) (node (lf 56630687883271) (lf 12818571300) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 122608834707526) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 6936804515414115024916) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 990895278289027108) (lf 13356032135)) (node (lf 101166412513416) (lf 9297915703657241051164) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728595) (lf 828743701672427540) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 747672308155727880) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 927848736896958504) (lf 9003056034351061729318) (lf 1187857)) (node (lf 4094058517) (lf 8265096200508301541416) (lf 4094058517) (lf 4094058517)) (node (lf 1761493) (lf 1004400584578973734) (lf 1761493) (lf 1761493)) (node (lf 16846119099) (lf 666609713886167052) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1008923977362178134) (lf 846774591849726002) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1008919572671742024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 891813887665029176) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 8117477196528920117260) (lf 3350935) (lf 3350935))) (node (node (lf 2214830105) (lf 7896161305839299887120) (lf 8560181070686570725444) (lf 2214830105)) (node (lf 44535120453641) (lf 74773166325768) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 1044957722653294666) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293509) (lf 7305793440084505690132) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 9003001981259928535060) (lf 1597573)) (node (lf 10773348921001831055364) (lf 783718697226534936) (lf 9003056051943247773766) (lf 10773348921001831055364)) (node (lf 5436432453) (lf 1004384090159480844) (lf 5436432453) (lf 5436432453)) (node (lf 16040943787) (lf 1044957723861254236) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368641532036) (lf 1008913528579162128) (lf 127550328799268) (lf 92368641532036)) (node (lf 1400973) (lf 1134992876326420508) (lf 1400973) (lf 1400973)) (node (lf 1744981) (lf 1004423673115541524) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 909801896485978120) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 878304194132918326) (lf 882803388063301680) (lf 1204243)) (node (lf 65424633258007) (lf 1008901980485648430) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 1098983323848310826) (lf 1810525) (lf 1810525)) (node (lf 16980353213) (lf 1098955282677268492) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127663781805736280076) (lf 1008885487810838544) (lf 8560136028093227171896) (lf 85837127663781805736280076)) (node (lf 4094107697) (lf 9298113889528636407886) (lf 4094107697) (lf 4094107697)) (node (lf 1892581) (lf 990895278490615868) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 945837291111481364) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 101158828245028) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 1008906378532012056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717199) (lf 909804096918732812) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 9002641686692668473352) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946296333) (lf 116561319460888) (lf 6789203551122010554406) (lf 1946296333)) (node (lf 1071961176664227982) (lf 6715398561528040243240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 122607894986788) (lf 14295916693) (lf 14295916693)) (node (lf 2023669) (lf 8560117987306438590472) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 1080966176089964602) (lf 1098981670956531760) (lf 46731190542357)) (node (lf 1515577) (lf 1008906378532159542) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 127556167467056) (lf 8389369941) (lf 8389369941)) (node (lf 2056431) (lf 990868890009862156) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 7822176171160722800656) (lf 990893079265935416) (lf 6936696433977169445004)) (node (lf 1663171) (lf 9298239993616737894484) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 945863680263340100) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 945837291111579668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 1098976173398310948) (lf 4764803079)) (node (lf 57727649128485) (lf 1080981565829988376) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434513) (lf 105013292859412) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323209296) (lf 747672307484622856) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301723143) (lf 963877533110681628) (lf 8117450189224807006246) (lf 5301723143)) (node (lf 133602945163411) (lf 9297996775047603634216) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 115455096930340) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9002902895471056437256) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 1080977171206242382) (lf 127550328799280) (lf 12282159251)) (node (lf 67623924949035) (lf 1135009369000837178) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811344028) (lf 990896933328093234) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105597) (lf 9002857861673805905932) (lf 2105597) (lf 2105597))) (node (node (lf 1319055) (lf 8855274904083629555728) (lf 9002902924058358759484) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 105015977697340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1044943972181205062) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 828743700665794580) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666164741) (lf 13086818339) (lf 909834881834975268) (lf 22541666164741)) (node (lf 1044936279962468488) (lf 8264925057125391384604) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 882810540257738772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 7305658325498614562824) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 1008898686447255592) (lf 6789203553321033809962) (lf 44531361882121)) (node (lf 7852154901) (lf 8855401018067335692328) (lf 7852154901) (lf 7852154901)) (node (lf 1794139) (lf 1004410480183771174) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619388) (lf 7453151215494289850380) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537361555) (lf 1008926174237950042) (lf 882803388868755506) (lf 10537361555)) (node (lf 8389107771) (lf 981901273039798344) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450695200) (lf 101161445752888) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227913) (lf 1044912086343876620) (lf 3227913) (lf 3227913))) (node (node (lf 2214797329) (lf 8043744265628499492880) (lf 8560199085085080240196) (lf 2214797329)) (node (lf 57729259970569) (lf 860285394489851912) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960348811304) (lf 115455096930384) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3293511) (lf 8117450179329202356244) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 846767993437601828) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 927833887449874456) (lf 8117513259410799607882) (lf 88859811120685952419553314)) (node (lf 5033730061) (lf 1004393985764278284) (lf 5033730061) (lf 5033730061)) (node (lf 16980517099) (lf 1099005865245966440) (lf 16980517099) (lf 16980517099))) (node (node (lf 9597722763) (lf 89620666875928) (lf 1098999263142838308) (lf 9597722763)) (node (lf 26941189349415) (lf 8855364982673246896156) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 1098959680724262932) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1098953083654111240) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 963870386754863158) (lf 882806686598234160) (lf 10134659219)) (node (lf 101717107957927) (lf 8855364992568851546158) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 122607894986800) (lf 6241869909) (lf 6241869909)) (node (lf 1056879) (lf 7305658327697637818380) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230805) (lf 6862891436130552741904) (lf 882806687403638840) (lf 121506572230805)) (node (lf 1441184869865881632) (lf 9298122896727891165262) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1876131) (lf 1098981670956818492) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 6936723450620822208532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 5369102372) (lf 4630683653)) (node (lf 26940786663461) (lf 117653516124184) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998050958) (lf 122604942393356) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 666607514862911496) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 123158389325848) (lf 6936804525309719674918) (lf 10537246859)) (node (lf 3288719377) (lf 8264925063722461151272) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319253) (lf 107758515421220) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023609) (lf 846751502105542664) (lf 2023609) (lf 2023609))) (node (node (lf 117108525670547) (lf 116561319460936) (lf 945863679390810160) (lf 117108525670547)) (node (lf 3825655849) (lf 8265069186607118663734) (lf 3825655849) (lf 3825655849)) (node (lf 123709890978005) (lf 1004403883919212594) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023647) (lf 801717704855011340) (lf 2023647) (lf 2023647))) (node (node (lf 8117414155484147122316) (lf 9297915697060171284496) (lf 8560235107285029503032) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 9298167937122211463254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 1044942872669577284) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 6789203541226405904404) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 101160438923300) (lf 9597689991)) (node (lf 31339370061833) (lf 6862945485923151052828) (lf 31339370061833) (lf 31339370061833)) (node (lf 7584096337) (lf 1004393986301149204) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991730552880) (lf 846751500763168776) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11745239183) (lf 1134996726765027356) (lf 891803991053746214) (lf 11745239183)) (node (lf 1089971177395601554) (lf 1008898681950765096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14430134471) (lf 122610311200804) (lf 14430134471) (lf 14430134471)) (node (lf 16980599027) (lf 1044909887320621064) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 1008922871206674467) (lf 1099005860212703280) (lf 14429905047)) (node (lf 103916399648939) (lf 8855392020763685584954) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 1098976173398679602) (lf 1826911) (lf 1826911)) (node (lf 2105569) (lf 7748515293456293724172) (lf 2105569) (lf 2105569))) (node (node (lf 1269903) (lf 981863889644355600) (lf 990895278289190972) (lf 1269903)) (node (lf 963883583311200390) (lf 134153237332063) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 111063492853834) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 9002839851673342902292) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926082057) (lf 756694357259911184) (lf 1044942872669356068) (lf 40134926082057)) (node (lf 10994520702000933650442) (lf 837755297430192156) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410953392339) (lf 891794096455729172) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 9002758780282980319240) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429028706310520840) (lf 1134999476013858856) (lf 846770193803214890) (lf 82209907429028706310520840)) (node (lf 3825508373) (lf 8855446054063609479208) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608357357895706) (lf 1004418176765280294) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599029) (lf 9002677717688710758412) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627475) (lf 1080987066810892384) (lf 9002902918560800620594) (lf 12550627475)) (node (lf 499741) (lf 981902372551442504) (lf 499741) (lf 499741)) (node (lf 15101304993) (lf 1044940129259290680) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 9003001976861882023948) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 8265123208911926280208) (lf 1098986069003206724) (lf 6509830161)) (node (lf 6107553867) (lf 891817738707189768) (lf 6107553867) (lf 6107553867)) (node (lf 15638257833) (lf 127556167467088) (lf 15638257833) (lf 15638257833)) (node (lf 3359055) (lf 9002902902068126203924) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 990883183660941348) (lf 1335443)) (node (lf 96218610196615) (lf 1008898681950502936) (lf 1098993765584617552) (lf 96218610196615)) (node (lf 6241787917) (lf 860288693293219852) (lf 6241787917) (lf 6241787917)) (node (lf 1974501) (lf 630578717843881992) (lf 1974501) (lf 1974501))) (node (node (lf 11476787339) (lf 95668450738200) (lf 846767993437683750) (lf 11476787339)) (node (lf 11142328842871013425166) (lf 9298113862040845713436) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51132995510293) (lf 105014769303588) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023639) (lf 8560090965708674318344) (lf 2023639) (lf 2023639))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 1044936275599491120) (lf 12013723795)) (node (lf 100617327796375) (lf 8855392014166615818286) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 107758515421232) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 9002758782482003574796) (lf 974959) (lf 974959))) (node (node (lf 103914654638229) (lf 8264843985735028801552) (lf 9002893914660080746552) (lf 103914654638229)) (node (lf 1441222253261226016) (lf 9298167932724164952142) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1892515) (lf 1004411581708681284) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 6567806583544469602324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 828760191729549348) (lf 13221568645)) (node (lf 31339370061863) (lf 963883575726948376) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223439) (lf 990868890211549196) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 7231790284410349322248) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 138551552344088) (lf 8560118003799113007142) (lf 10537246853)) (node (lf 7583703081) (lf 7600878305864728363048) (lf 7583703081) (lf 7583703081)) (node (lf 16443416773) (lf 122608834625572) (lf 16443416773) (lf 16443416773)) (node (lf 2007273) (lf 7305793433487435923464) (lf 2007273) (lf 2007273))) (node (node (lf 116558702747794) (lf 123158389325896) (lf 108857020432432) (lf 116558702747794)) (node (lf 3825541145) (lf 8265105215404137693238) (lf 3825541145) (lf 3825541145)) (node (lf 121510733455517) (lf 882803389875388466) (lf 121510733455517) (lf 121510733455517)) (node (lf 1827007) (lf 7305739392490930634764) (lf 1827007) (lf 1827007))) (node (node (lf 778273) (lf 7822203192758487072784) (lf 7453367414664683094076) (lf 778273)) (node (lf 1026937276495052932) (lf 9298240000213807661152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 1099000917779185732) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 801722102901522452) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 1098979471933243428) (lf 11208351879)) (node (lf 101716168335497) (lf 7895963154052764991516) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750363153) (lf 122605479002132) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663541480) (lf 74772159692808) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 878301994170105896) (lf 8560199068592405823526) (lf 11745222791)) (node (lf 3825623077) (lf 8855364989270316662824) (lf 3825623077) (lf 3825623077)) (node (lf 14430036119) (lf 134148203995172) (lf 14430036119) (lf 14430036119)) (node (lf 16846315739) (lf 8560280116893024223240) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 1080980469741125716) (lf 828760193340211250) (lf 10330428900450345598996)) (node (lf 7010609527555859234970) (lf 9298167921729048674362) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 882810542673657912) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 891789697402585100) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 7822347307946563190800) (lf 8560280145480326545468) (lf 1826967)) (node (lf 44535120453701) (lf 860268901815189512) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 990902981514461258) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 846758099175309332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014209028) (lf 837759150552727568) (lf 1044943972181000228) (lf 79791760605869320014209028)) (node (lf 11745452171) (lf 8855274910680699322396) (lf 11745452171) (lf 11745452171)) (node (lf 133605361377491) (lf 1004413777510744084) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566579) (lf 8117333079141820743688) (lf 8389566579) (lf 8389566579))) (node (node (lf 79724190736521) (lf 927837191689322542) (lf 8560172049193664806954) (lf 79724190736521)) (node (lf 7852236837) (lf 8855256906177794457646) (lf 7852236837) (lf 7852236837)) (node (lf 121510733373595) (lf 1098983323579875366) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067049149) (lf 828739301008506892) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 1135039058432458864) (lf 1044932977064804402) (lf 14698373275)) (node (lf 12685107357) (lf 1008926169741606984) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 882810542942093372) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 81367081975828) (lf 3326229) (lf 3326229))) (node (node (lf 15100813457) (lf 9298239956233342550032) (lf 8560280149878373056580) (lf 15100813457)) (node (lf 129207314800843) (lf 945830694914506760) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 134148203995216) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490127) (lf 945837291111841812) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p35480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc961c5832486530e2c19442db841a0b6a16ac20d05a90b6610682d88513082c14443dd875a0f721ecc3ad07b10f561d683d487af0eb41eb4409875e1022205c3af0815122e1d8848a8a1b158c28645098ac61422283c5630a0d142e2b1850a8af315842bc5331875a4cc2982c3b1260906e610681b8a50f0e2c943534780861ed293bc20924ed132e02284caa68b18e432f53438216017c117534182be4cfe416878590ae1e12156c22b04621764156533d823a050a3cbc79703914cee01b83b6a673011409d47c590ae1f1299bc05f03c94c4e0b981ae9f373e6c9895335897a023a30ec5dd0baa1b3230bc6170c3a16aa999c17d027d4cc603385df07b94cbe10686dd0dae0b6a996c0df01b6008a1dbc3a3076d4cae2ce8017045d4ca62ac874d0add492e0bd924aa5ef4bdc50a833915794bde1a092f6a19b1b6c2a0871089130ec42444f9ba6523e6c25190cca653126c24b8f98a64f0e3406b8144a64b07ac1b68169031947e624d91f8a647128c24d91faa64305f406981e4a63f20d40c687938fbe1e4a987c1f9261d4c760b686d508d213d298dc6dd06c14bee97d90731f0e125483a45738ab215ca1dfc03f077d4c6631a86330b554c5e2ac81ed0a4e15ba900d00f2402126491444898cf2122298ac171016e06ba989cf9d21ca126486953119932382424c8dbea2a744f47da849922a512260938488a61f15643a6856f25520e72986c3af0c2a16aa1b1c38906c51ee63e887b8a61704742455309801e005c042530780b608c2982c5630aca1212981c5dd0bb21d02980c27d06c14bfe1d8811d09114bf636e8362a5f74bec7c784911f214bee24f849921254be61d88488a5ef0cdc51552f590861dc64138770a5e700f404552f18656054c0455149875a174c1ec5143a28645242129150a5df08242ea822c86cb0e241b252ed87121b741b252eb82e606d2974c1fb017a0422157c38d055d4b9e2d885ec84ef081c0488276a5cb0aac971c6410c7a16aa13dc207012209ea970c3ef0b620eda8f6c41f083a104c8f652dfa5be3a1c0778f24a5bf03c40798e20a5bb1d0c37852db871219ac3378366a5b30e24335866f06c13b6e103809504f51f9e41387e68eff1f443bf4ec59db63b8424b8ec4a4b3177c92c52d78b76175495d44378ac2036421b429d8c5e0aec064829ca5ab035c08452d38e8e0e6a405c0bd016e202c02f8022a5a34aec3a78740a5730eb42b3856507b91b1e0ff92b88d6b1ad43638740821b025413c4107821a073c08352cf81b20412966c5ab0d0e1892965c12709191db63b687e2a5930eb403080e307b94b1e18b9258a58b008c93082cf06514b0e04e8406a5831594931802302de07923ddc8690f754afe0e881e102094af6415878d90be1e3295dc6d90dae16aa95cc0d702154ade81b90a704763a4295ac60d0c8908be104822ea5670274204525984124962958c6110812101400d86df0b55494e2b380e324a54abe04e840aa55b1b7c23c8508a557035c08352a98fb620c64198830a54f0cdc952c1f9073d4a8e36a816d06a54a861c486e50c661d0294fc56307121b9c3a043bd808a0ef294ec68f0e2106e633c812705ad06de0db81cb03714a6e2e68055079d4a6611d9297841e4a5603d92938f3e1db642d876ca5231b743a0528f82be4a3640a88690f014a2e12a820ea513093c10752878d56055c19452858cba196c3a052838cee1b9c16c528183da07242b7879510d220a293fc6ad0d721d0293ec4c3011d051631c82ae827f1b6c284408f828a002c09f408d811e001c046527b8d6649e63628740a4e70ebc93952778baa098418e8063046149d6938813aa4e718540538408a4e3046408b81e4878300ac014802501d649c41d585c3078213047bf52538c8610da919c38d055921062b386430875202e0c9819d016e079408b82090182008c0c9819d24651fbe10692528f63159c21b47678ece1ec23f5c8270fdd1d763ae87ea89970eac26547b390b21eca3b0c76110150f362e483cc8ebf1d7c42047ed8ebe1fb2404c3ab09820eea3fac7f510aa2022938c02d005640ca265c5c509951ed61d585bf0779132e26583be85530e3415447ab8f56216c3da526f898249b61d583be8f5321643d4526b87560ef2934c5cb0bd9499e08e84af028549964178779909a1de2931c15102aa008a930c153029e008a92fc6db02ea142292ec0c9056e03ea92dc5bb0cbd496603382308ed320bc3b4884b0ca9495e08d82d6a4ab02040418022a4a7046c33782d6a4a307340ea81b4a49f493c928915f05d246ca928c2f505ba4602927d167231a0b8c8ed524d839e075c0da5249893a12448dc420f8406083a921c2090b360b34119523fa486492491f5237a46e493416e82f1209149368b382df20c94926924906b05be45b2925c72b0e460a0c1b25243a4860bd416e82f1209d490692082f505e240f2924c2e305f24102923d03105da443291fd243247d491608d80230b4e0b62921d24305d20bfc81f5243a0be0b948b149bb85720b044dd5241a05e0bfc890523fa0a245641769190a47b48e44f1923b970a11644ed49e388a2115421e89e2a473114c22b844116cd48de8af905705ca463291ac05f2467018c0f252318082050a70ece1d2462009c0158ee4a463387471880311c353876014802f006a3872917c1f90735) (ReplayFast.packedGroup 6 0x50e613e935b81c64d6aa1bc7630f6d50d619a93d4a86718e41479232a7bf07f49ef5431a4e205029ffc38927fd50be01e92e1004550b69a7856ea857075c0855429807e0eeaa13c1ff27014d9e0f3812f02ca4d9c0c5542582ea14ec0da537583f24dd2a11c11b0281508640c882ca83f3b5c72f823d1ce14fae2b8926527d55076410882aa8370e740c794198f221f6aa0bc62d01961df2a0ac3b523814ea639793a8a7774eec40a88290ae5504e0b7817124a94b0605c92c0a7c305a49f0541182de05c401147698e921da42b853e186ea4f823fcc8210ff121264248654a81f05cc976540d8ae64cfc0b2540b8da60dbc379540989860502a03c11d095e0502a02cf2f1e52105479554038d461d02a00c3f70c62109a9ffc6e106c64ff63398740a7f717b49fcc75f0f3d4f960b993e4a7ef017404353f5a7ea108420c9132a7eb44e420b9146a7e71b941b253f184fa4ea40eb92eca7df0dec3a3839ca7db0324317877ca76f0dd49db53eb81920adc07c53e98a5a1d142b853e784fa1c8c393836503ae4ea29f2c27d27c74ea43978364a7c31b4c1aa53df8eb215e29eec1f90e9a15ca9edc74726420e729ecc8470fa94c8699087d48fe71fcc41753d7903213529bdc75326f54f560fb807327a715cc99f8162a7a3010c1dd53cf8f4e1fa29e6c6d507ee13da9e5c0830176041a9e4c39b26c6058a9e3d26106554f160688428a7871b9c28653c18522041a9dfc61f0b554ef605d80b500454e9e9d384e2a7770f1434c93b9829a13529dbc1690a5a07b4415878d015e063a9dac46305824dd29d9c2b701924eba9d8c04101814ebe1ce937f01f14eb6370817705a20d9a9d5c0d7275309f491953a783720d9a9d2c8510ca94e8e37987938f2621929d0c1ff273f0364085539d8da61bca9cdc0d725d14e6602d822ea72f175411753958b860ee29c9c14b02c54e460ba850aa71f177c1ed538d83ae04123e8c7d110c5213e42786548e2f05fc373850a8cb304bc0c646538cb21c5c329538b83d64e0a9c4d379270f1f6c4188572a70b07b42959374a7071d2c1ce538181b204229bfc77b0fb54df606b9232a6f7151c9b053798e9a0e7295ed2bd031d4dde06b935ca6eb1d341ce9373a55215c29b8c84b0cad4dbe89c841d1e5d4db60c792bd0ae14dae31683c5085121463ee8850a6d307fc2bc53678f1a1e0a9b2c341057a0e5a427c84f0ae54d8e3c387daa6c307f42bc44f588d213d2427c831109d4d7e06b827d26bb18e4919535b8c8648ca9acc631053d4d5e2df83b8a6ab1d843f253538da213d29a8c41720e11c864238720a69f211c415534da4ca03ea9a5c24920754c8642386f2a63b1f6c980c83126514bc636886f2a5cb1ee43cd52e180ae01640f2483b839220ea3bec0f90caa1df442852d78c6e10e2966c01101094b1631b865ea5631d14296856ea54f125c7d5529d8c720aaa94cc1270cf20b62944c0070026050a940c8470de94976055810690170104405524587164b12436c5c1259921ae2ac9280855b0824156486987164bc2433c38d25c9217e015929890bb0834922485b8ac64c8242cc55b2639215e01692e090ab0e34980485384124b5a086c60302190f361d283cc909b1d349534833875e4ac2413c74f253920962d9928884f3081c13c43fd874e0ff23efc1f524b915c62ac857087930e941e443cf874a0f3a10dc2050435085e10282168433081410c4471875211c21e5c3a5079511b61d4846c88eb0ea423a446f875211ba27bc55b09ed109e2af84268fbb1f7c3ee47898fbe1e223bec7df0ef9072641981c88f2320cc3c847ff90661ffa3e8c83310491dee419877a8f0f20cc3c340058fa200123d3c7d10f4d1dce3e887728ec7209c3b14777904e1dda406c8271019212e426884a8ffb21343fe47f3909a1fca409c8571025206642b8818908f217c42e482190be2082408c85f10211f2e42f87ca907321a441c476590d21d9240fc869103d205643488148fef21a43fb47c990d21f223e1c8690f8520f642388529007215440147bf90aa1efa3bac8550ee9200642d8800906f216441b475b90b21d6a402c85910091c864358720907721b4390483990ce1c822c6c8390b1920de41b858c8f3720f42c64799907616320e4c79b03911e563cc81c88ecb1e540e440058eca00123b1c76300091d6e3ad800489eb156c27a44d38aba134a26ac55d09a910a62af842888e70ea4239456f8ab215ba2b5c5590ad515b62ac856ca667158c999532983f24ca298dc38926350efe1d583be827f158c09f530784124c1a986c20b26194bf61c492fca6170ec498552c78bbe4b1a952c74d25493b6e3018edaa5870ebc96152cb8cf24b2a957c3af255d4a0e1069282a5670ebc959529b874a4a6a1dec3ab07794ab62b192ac828b0e340a25349808649aa937c5bf24dd497e2a0925e9013011440442ab871a0aaa158c38d056110ee2b3843a8a0b158c28243bb87560eea1dcc3ab077110361d7840c880f0ebc2034405875e101292bc20d24ad10d62b384348867159c21944398ace10e2193c38b064d0cae1c5832a865b0e2c1964485876212121b3c38906cd0d861c4836086bf0e241af4231841208c2116c209045908ce104823285a7083416942d7841a0b5a246c3b10919121e1d884868457082411543db875a0f6a271c56509c5)) (q (ReplayFast.packedGroup 6 0x16e410787a50ee201ec0798d6ca5cb180c9728eda874b04441d28dd19ba216cc2d88cb49ba336d42dc8cd8874b04441d28c549b5b16643124d5b8c124aca62cc38b06893006027807c97bf130c34a43a5a9fe0e24a858bdf1b3632d469e950f074a080c17282eb05be36ec6bf951318de357c2e0870b298a54641c38bf3096e069c146802b009e36b461295031a0d2f7ea8594ff17be336465d8ca907c2316465694c517ca00b46ad8cdd0cca0bbc1748c4f19623004375870f19a612741db87e5107a1a12600c3891801356e5ef950b195231643618cac9a8319b408e84b725f131661c482e305c20b7466e8c4f19621c2c600c38717ef06ac0d38cd3084230425efd4ff00723504a8882e505d60b7ca898dd10b8254546ad828d0522083c3d2879f0eee1f9c3af8c5917be53146bb94d51ac92f7ea7f8c0117ee2f7c1f09519091e0eda62cc389070e060c62c81ab0d8654766b98421183d31666058c5918ba03b4a8dc091016154661c5838d0d2a166c1199517800e004c0a055158e16356e3618d5aa98b097ca624dd1aa2600e4a7f8dd11c2e365464a85c907c233041db848f011e06ac0d38e1108423122a89c235298a08d41c59513068a35daa89c24f04aa2fb2a88d50b29fe54046a99511046a0954a628beeaa2300e4a884d418072542ca7f867d05da35046a994c7046a5446a86820eaa1f32d41768d3caa1b1e7c3af94d4aa170e241c5838d2a130b54169859b002608caa80c38907165402a83c389071636ec64d8d3caa03350464d8dd0a527026c1444d4b87120e346a2c615014e0a22660c7e30ebe17b2088c5c318aa33041dc811124d531ee076929698eb4a4c1074111a9fe0e241c5838d000e00240058025008a00fc021822b046608d42cc859b0b8e175416d9507022231d465d82eb1a810446640838907160b6c0888be505d62fba088c38907160b6ca80840b18f61064049950902220fa425c8e0a8223080c02783a507120e2c16d8d450eba1d6c1e781130222133c2468d4aaa1312e466955058f3a1d741e6550381220454a82820e9a8b1e7410782eb0b66354a660d503077131ee63d8cc105d63512a83cc0b183a0bac60855058ec61e92a81c1e10e7a53fc21c872b03a249ac01f8043257e212425c8578909321244f18b670886276225ac73303b212d42628508aa031ccc0ec84ab09721422a7fc38b071a53f62ef8067046553ee30492aea9f3021ca7bc0110181131e02284c707750f262e483c8a9eb13e495754f389ae53c602e83daa9df17141dc54ed89720eeaa75c3890716049c33c82daa9d3182431254e78b7e5322937c04524dd326e33782d498ab315464d4cff899233a60d4808e99cb00640a04c5598aa339416f8ce905da1b0c67f54e5891e0ee2a71c03d299953860d49230a9bf19b43848694a9bb1c3c1c354db807e53662e1926aa9af0fa42e4804f079d53561f085c925cd534e26b92fea9a3135ca67c5d307b5533608e8140a997171425f83be98ab0e241c582d528ae19bc62a830319fd532601f926aa98f1cac1c58739068a1b32a62c38b071a530e02d822a8f8f18bc3e354c186f24b4aa5fc6d3107152f61b7814d0d320b1c198831325a61f0c3e953cfa79e083aa5dc59b07b252daa5cc20b04120aaaa5bc48109c5485e23483f70a2e485a9fec67727f952d67e791b30606415aa1fc023265a50faa59c0af03d2063aa58c5c5269152be3ac9368a95b48cc1578281044216aaa55c60b0c4952a60bf86e70a11529e06980d5004552969bf839ea94705a4a50c6d306a5527e1c092eca93b14441fb843f2421526e0fb845f0ae50c5634c814d06295266296818ea92f1f143e654958a6a4e8aa49d14107c644eaa48c2512075523e29693a2a69f4d3c37a53a386ea4e8aa46d48d291e4174126911ea91f096c12a902ea91b3a1c757824f1ca9522e22e8445152d52262258a8ca57b4af42b74b518da61b445a8548782ae138aa42c1f302c505be0b781ae824b049409081e4954f14a42958511154d520e01f808a941b14a42958a0ca90300f409e4a9f8a5214ac2918a9ea8ff0024008808aa7a707cc9e94b5b8da61b445ad547d83e20de43a3947b867a0e6aa3cc38902e60792a3bc53b0af151d60b98364a8e7190c0718438a89f0534a275417833e49c2a07d457247d4de63e587d4a5fb0e0ca07526583f24de2424c43f08b211444e8479582e64bf214ec1f5053a1d2c3dd87d3073d1e3e41c884881f3499407c478b8e9207dca0b40eb81be089c15740e982d207a4075818901d203b43ca878502b903ae3c7878b0f0a1d94075815ca8c351840bc82d2a8e31cbc28454518c865142a37c2a903ba0cb2a36c07302c551860dc946105a951ae0c6946983820572a33c12d03ce06329f4c1ed08ae4fa23e3c2bb0ca91e1e18981630f0e1f1a3e7c7cf031951961768e96a8c70b6494186790a11518633b8508a8bf00f4043545d8ffa20baa2dc16f026e06c2951c2c7254551661638352a8af046c1695455a65a0abaa29c3b1075e141aa28c0e3055d513e34c8312a86b117ca1a544d810e512e009813aa7af1a0c099900e8ff74f5c3fd544982f20792a23c50b288b075c3d847938f26063a3e7c7910f9d4e8e0b486d32746063aa21c7850f2951063c986f0a87f09fc919543d83ae142aa1dc21d05560aa439a81dd0655) (q (ReplayFast.packedGroup 6 0x3b4e08e84869d070ec49654e339c66306e60a824f183539de38781ab0a9d38ce7248bdd0b6238cc3f487a71ced33762f58cdd00f539de1078c14985b30b49988c169cbb12f471c4e4980723052719ce431c66310471c848f097a0edc01b8c0e9c87158c2b38e418c12101271cc5610ac61c3c2a54bdd8aca159c1f783e117ba30b471bc05d07ad38d62d885650ace53546169331182e172c2f683ef07ae01745ee4e33882a10846184e318e8a1bd2602c6e702fe0d923dbd3f528091d8e10482688d6b019c9c74673a9165224541458b8ea24a421e3c1cb2719001601f9395000a12e4730841f1cbd024e18b924305ad001600283030125085602a82188127001401f80450afe001401f804501260be471d40938012011401f80930b1600142db8663272a123c012800b000e0854107879d100a11cc277840b1c8613c41e34215846a19cca8382148ce7166c16b8317042b085471946018bfe18dc35a458ba72a011401f81130972392420f8e4481274e5401f80450c12024c0898e4308320f1e25c8e48842b08dc71b4093a72a001430485a10c02198c247803f008a009400580070752162c7188e43040616dc04983c70f3a15fc17f82f905b20b5c71e8e3b068e0d5c18b8e351c6609ec10792e50f6e08543b143c78b3218041d48805106e1d6c23884cf078e39022c5c005272a0c0c01f86091cba106425c8e608aff15fc17682ef1c6115fe71c83031ca5001601f8ee11da639940228e4d02264e54247800b0012182420584ef000a1ecc40284730cce162c3308ea105fa3af41468e8304f60d1c16c4005a72a002401f8ee11da6182420584ef1cca080c0228e4d02263014604848f0b860094006800b000e0eac1d4879d05d60bf417b8ea11d7a3ac4941828d2a4a39dc7418ee30afa15fc0488473101e1ee4002827b2a560d1c2d582d30ce64a141a195289dc300fc9ca84191dc139de17b8eb105fa3af41758ea1180a3024a92820f1dc608d4a94865b0cba4ff474b94f9046e39da770c4b91dc154ae2ea85d31cee015476755298bfe166c2e782d906b61ad2720c3db1c81549e36d8504aa4b16cc10782eb05ee08d411e8ea11d6239dc18b94f90b3608c2a91c6090811548630a840aaa3f4fe41075519aa1654563aa8740aa23152c0ba8554aa171a7c2765507862e08c2a80c5c907d217b2a7cc2f705ae0c5c75854eb862e0b5aa43c6ab290d537e0088408a98b00c40158e24a8370a0c0bd835e8f5b086416187bf0f594f5660e82df27a9502611b820e98d70e240d58c6aa7ab1b0c60f529389f24c2a630c45127a9302e6308c4f18ca0a4460e82eb1815381600c82888ecb1d943e94d3983d6506a333c1150ccd31ae38683868ccf199c2394c61989e31946308d3905d631aa6cac2e5183931866278c6518c134f66328d0f85ca34f266ec2bb0431318617e82e518c133363848ca98b821a5264fc5c129bd313e6328cb5189e33346588cad19520ba464f4ccd8522304264fc6c319b9313e6088389193e3654a8f8d0f199a126462781a7070d343ea8f8d950712343c1c381ad19a53656a8f8ca91b2a33346878cd30e1a0b8c66e4d0f893e313c0208d0e9b2b125c2488cdd0e1a334a687c1a724cd327e6548c111a1e313c088830707120e2c1c682dd05c632c466e81a7070e0a2c64f8ca3052e1a3c57e4d0f85c232a2632cc6518220e241c5945705aa19bc1488cdd189e0c046584c6f8f520862632c2c518ca16e42db950698cb31bc6408c651a1e32046378c650606302a632cc6506060bf464382911b2937a601d94f89b77002c00c80c098cb32446dd86cb18c936ee1488c6b071e3172690c1e103a20422687cc871891326e1f69512990f0e241c58c9a99030e241c5945698df0e241c5945718de53ac1c4838b1a1e321c640849719363252640c03919020edc3f487a7104a3172640c3eb1901343e63780390222172ca75838907160e3418182d305aa043c00c86610b4219bc1448c491a1e381424c8d21104a34c2690c3a3022208143ce8805106e11cc30184ef29f637a2637c2c507120e2ca2b9507060631ba65dc389071a182c9494c7b87c2348262ac5c907ca300632685ea97b32f64016802718492f665f9803317b12fde2e485ea97df016ca2f4be58cda4be23b6c4bf24d90e961c4838d2a1d044662a838b071a04441d292ef04c653143b68c0119762fbc01c802d17c92fbe1c5838d0baa08cc009800717de328c66e8bf7071e32c25fbcbf71b752fbe1c5838d0baa08cc0098049000e4bbc11a826329fe16e417882df2a1634e4a808bef1a2635541f18dbb034e31ec60e4dbb8986050a65dcc010eda0e2c1c685d50466004c00394091b7530063b694c518020bdc35f8c9498031afc66e476da98a0e2c1c692ef046a098ca7f95112a2a16d417c8cbb17ca313c1f1802d02b6128c600876d076d5446a6295112a2b0be465a4da18122024c6838d4b1b4154461c5838d0baa08cc00980110092001c977823504c653fca8885b52a2a00b4a8c83b72a261fa407387a72a420be465180ed1821548606081a7041e547e658838f194554661f183ed1b85545617c8be4aa2700b41db876d00f554462478140aa1f0a4c3058288aa071c3ca7454c587160e3497782611abe0e2c1c692ef04c234541318bf1195a00e411a94ff1aca0f8c2ea82330092) (ReplayFast.packedGroup 6 0x131c2e38cf118b6085e17582f70b0a2fac10d40cd85be316a025c5e3181e550c1f7804b042e17242e580cd185254f22c2c5650ace2032066c6c3009717242e581df0aca1cdc2b385e30436317ca9e804b074e316c26182df18fe4cc4195807d8fde339a025c5c90b96086c62f953d181e550c1f7802d0af616140ad804b091e12ec25683b725061e643f087e9022620143bf84730a3e04d2025c15b0b92172c62f953d04ba303caa183ef005a15ec2c385890ac2158c2b38ee10f32126408983b7148e28f452287e10fd21f8c066877f0ee61d7c09a807d0be205ac28a804b0e9221aa607c5c90b96171c3988c0f0436317ca9e84bf18fe0bdc62d4c7f8b92172c2f18e0f074e080c62d82df05e2350c63f8d8298bf0be462d4c0f8bc6303c2e485cb185230b6361953c98530c0c62d4c0faa8a0e9a5fcccf117d7097c02d950697bb360c9988cec90bb06a42a6480d9a864cc467347998aca159c67b93311b911cc62b2856707a9131e2b2856717f24cc45f54305898613b210dc5650ace35a49988cea842f00042c68c470b96172462d953d042e0bb46734217988e15942b393310b920bb46a142038aca159c61640019c1e311c2b285670002172c2e48c2d188e00042e5858d0b9254f410b83a70236010414787670e62076c1b29457062e329a000cc47042e16cc1d3811b25ca1634707856304363134704804129f637b41828d03047a04ec0a081a70352123c70a84f1051e4b9470483a904061cc40ed8d1106ca180c16c8661106e1e643ce880d041e000423943058082046c39881db062e0a3ca2b876706c9086e1d3811b1c1e1cec0f1821b062e495ca2b859b060a0d5c9198233000e04ec0a081a70982303a182c3a7062e515c08d8e0f0e62074c0ed8365051e131c5ee8c29036a4ce210dcc47042e16cc1d3811b0b1a1cc439481db191e010409d81a9034e1c4414780b718be0d9442e945705b2012418285a10b26189432385eb107e1ea410d8ca785fe33b2647c3a71c1e2f749488c28842f0e9c972858d1c1e311c60a8ce119a216bc331821698b715942b3954c8ecf069c09d42178ac653ec66292e519a20ea439881db05220a3c65383651942515c1038603060a0c5c64e85cb04860a5c3cd8767042d16361d38e0f0ac6163460a94fb099654946628cb9082a335a2c6c3a70b1a316ca9286c31aea0b7c1788d511b22321608d81a7098648c262dc3a71c1e131c620458d988e16cc1d38e0f0ac6163460794fb190a316c6d2803909220edc3f487a70ac653ec4128d24990b12dc26186c31ae20b7c1788d4d1b1a31fe08d81a72461317e127823d19c5316e27883a70ac2158c2618b6f0a462dfa60dcc1b05be0bc469d4c1b9aba0b9469b44b7896e3b4a607cbdd1851163626583a79c1e311c6078c530b1a306c1d34c57862e0b5260dc5b30b1a52c4639803918361fa43d3882518bd306e2b194fb18fe0edc20a848f1836323a2c6d53b2a5631ca1d3cc992ade158c7078c0f29f631fc1d38c4718a616cc1018c57190a316c2c6875f18be30062d9824f1801316e2b18e0f181e53ec63f8603051e316aab8c5630ace0274206476d80861db2ab7c5650ac6198c3328c8b1d06318aab6c1a90ac2158cab5c4bd0a9955a60d5808e898f2f742638c28aacf0b5c1b35565867a558e0af9561a6c60e6aaafc4ad1dc155762588ee0aab706ac2a855598032050a42fc04d10bd54eea9d83e118f1383e7218e0eaaaf15842b18e76aaab046c09d4e3980622092707ce0f1c7212f4a9855538b9601341248218a51716cc94555518b66083a9ecc1ab0ac2158c26493d8aa9f12cc769554d8b961724aa5cc9d266232fa666c66f09923332aa4c3a9092e215a98ec1f90e9a4c741cf554787c20eda71cce0f1c7231faa9dc5650ace0fbc1eb805d17c538e605581d303b654ec0d79547097238e2a9dd53b2a8f105c639553b8ac2158c25c854c9c1f54ec7074c578aca159c2e585c918ae4cc463c4e358aca159c71a553baa7655162609530aa7754ec21084191b49550e2b285670b9617246cfccef2662367aaa0c03d04be54fe02d808aaa7b15942b38d0326623752a9dcde32a62130420b8db2aa7301141dd52838aca159c2e585c919f64cc46e64e0f991e106463f4dfb8cde379e08d82d89b730c5c3f747658eca0e6a623cc471b72390c6f3840f1bf5311e6fd8e0f188e104c9414e0f8ac6159c9618de70822383ca9bc04329d954d625c84ecaa67123ca98c5610aca13b295cc05d257154be2b285671c6d54b632f8624aa57170c9a44c1b8ac2158c60d55298e12501625d9404aa4b1c242b085630992152aa7cc5c3291712e41dc5489975e0ae459054058ac2158c2a553f5814e185420653d98e1a153a9c7c66f05b14e363868550a6e3158c2b38407080a00242c8926c819f115c52140cd819a033c3ad5305a7b21bba972c5650ac63a0a948c04509820502941ce431bcd39261cf8c75a6e21f62289c1f90e9a1b44289837929824f64378407f804e03b463a807e9c6b0f5c1ea80070b1e49aa719c29704312f766238e3318462f7460782fd18292f76623928317ba38cc2b081d303b6158c04781b518371c242a54bdda5063b4c61d8c4718362f742d88c4d1c92125c1db87e30ebe38d2769c5650ac63b4a941cc471c66308c2618c4d05fe3052770c66d2609)))) (q (q (ReplayFast.packedGroup 6 0x2962a00c17f06cd4fbe033822ea7db393c1218e628b0f161c56c53e98afe39929d9ce5f276641c29f2cecf1dc60f8476453d780ca137c1ed4ded95522eac6f68bbea7ab0524a1a4beb9fe22fac80853cf80b6016419653af9e0e03b472f529ba1220b8c82447eba0a64ebc72a47ab82924f4a10cc7ab04311ebe3d787eb25354f363e28314a413002490453b59cca0f8c84053b387c641ea9d7c3e320a91fce3f98572993703cc64d538da68215ca9b5c3c509a94d960af81c103114d3e0fc92b8a51f1a6494784d4a6731ecc086532983ba040a965d3292552354295cc74d270e3542945d2f500f54a0e02e9148a4bf035c154464f905e212c327524585461912917c1fb021548260088086a3cf07ec0d74cdd80ba0f623b9c04d0fc21fa43f187a90ee61d7c66e5105857617aa405c2091015435ea5c943ea01b4b8ca564ee183e65032769c2bb27d93b360fa93ae9d97169c9224ec798ca4f5203fc24d00fd1e2e227878a9d7f07b4a4c4e1583ea4eca6f6c53327ad33062e78cc083c716c40f1458b8712162a14ec2c10539373606894009b930dfc9f24dc782da4f326e0c44726d536e60fb93b49b3f07bc9b24c9f8962327a63fc15318fd3646015928a9b1b00e4a624d838d4652da6bac375294535c625794d29ad307f4a3b4d6383d64fba42bc1fd28490e8e1d18856821b081c0864d518e9a48ba6a6c0d925ad33f62b1925e80fb01f467e4d43a20a0a5c8714d2b8396075c0844d258b92172c86b4d239a4624c41b688d69a470dbc1bd88c89a2f0f941f5906c9a23523412582591cc5340e27c840a828749c40a14cfb807a050267bc5cf0ba21d0267ac37f04fa3012679c53b27bd33c63a4934f27d133be0ba850899db1cd4397867b263133ae03283d699cf07540e681b099c7004c0a894ba99af18342064cc18c0a16ec2d54ca784ca023264ec5d707b1323e03081e4990b114422a845313f531fe111832a98bf095c12e949097f307ec06a81e497d71274251900c97bb317c5ee8bf907d22faa5eecc5f17ba3b041f28ec698bf31fc5fc8c5f17d531fe5ee8ebe98bf2fe41f891e297d72fac8fa4bf987da2fe262dc3e107d641ea61dcc3b07c20f7c9124c3ba41e0fac9054c2d8b960862614cc2905d60c0c8c04c29a00a0bb47df4c17982e0bb41758ff6982f3ef41819176981f303c8c383031f85303e17682eb20212fe61f783e324112fae1f883e723cd2f765ee8ed707c23b2a5eec3eb07be3b32522d3fd05b122ce2b380d903c922c60f8815e90d708241d685df2575203645888b30b551e660f581f503e226023bfc615014e1504205473fa002423418192228e5318ec2d5458d814a13fc20545858ac65122278c1ff0211131e0f6818c867f4ca415f88350fba4a92182c30305de32aa0f1c3e1267504d62b085650bc60c140f1813519720bdc3618d62826b04d42c2833f05ee12de1798cb2867f178c19f41358bc60cfc09a84b6867f15842b28305860a0e9a09ac58504a613c4263800107c216c460a8e0f005e54cc08983b70fd21dfc2c6833f026916362b0856303064e3460a818719ad16163618caf0b0a093c68b45858b0a00e42d8800107c254cc2c4d3cf076d16162638c1500020f8402585b11c1e00bca998cc1076d13c6263800107c216c4aaf8c3b1c1e00bca9983b70fd21e9c6688e391a55131e00083e10bc6163426384f12a52335a278c56329f6105466244c7896e094c12786c31a2d12de01b800107c216c4a9983b70fc61d7c02585ec80fb178c25b83a71c1e305c64e804100fa340c17682ff19ce33b408d876680fb077c39b86c319d60cac16f807c896f12dc6818c9d05ee1b0c67544b7aa6600042788cef07c212dc2d883b70fca20f42638cf70cc6161437586848b0b13c467785890ac2158c2a5858519f516262c48cfb0976340c1818c9c8b1313c46778585882a1612278c4f1097233ec67a84110b0b390c67944f1aa6600042b38cf507ca4dc4679842516c5131e2b2856307624b2c67384f1095a131a278c5650ac60ec49658ce71dc2131e1778d02896f00e464e435784fa527a10dc44115b9080e3f587a48003000406641e3897e54c2066c5650ace552a000d53103c654f406684c70bc600041f782028003078ca9e85e305da0c0c17c85850002086a101c35709820c0c1d341e38bc612dc70783a70406130c36181e3043512de17b86c304350d5e2b285671b3d078e02082f105be078c2c281a7055b046c0a1421787ae001c93641e38aca159c5ee40cdaa5e371ca9780cd1b06178c6788217197e078c17e83a683c70b9417885851b72086a066d52f1a46193439485e30e76197c6788217019a16642b18cbf049e078c70783a7040612dc9ec95710f3237346e084f115e6089412f87ef04360b7c2c241e3aa5e33c465f805b019a166c39f81e305d60bdc2c2821b062e097c16a83570559085ea978cbf2a7a0c0c67880cd0b36178c1d382ed05f2161410d831724ad033695c8cbf019a16142c4821b257233c42f1821705f20bc470783a72a7a360c6428202819b4ae4066821b05be32fa066d2b9197e0bac066458795ee111456f40cd99e2178caa083a68097172c2e48c5b0096161406682ed185a086a025c5e30b8e172c2e4804b098e4ae42c383a70b12086c62f8c7f098654f22c4d2b917f1161e2e585c90096) (ReplayFast.packedGroup 6 0x591a4f9d64f13b527064fd89f31381270e59189c293f70adc4fd4b23858259424fdc2c11645270e4e189fa93e70ae44f95651856e2c92b27c2b913795936b2682c105722612b26c991056e28a24e1c2b91385592e006801b0181592658782b713b153de00394f6ac8f0adc5885645836a12f40d75603ac0610fc2288932ab6f1cbc39a95b6ac8746cc7e78301231928ce5198a39087a2902b20c3e117ed58fe1f08c16ac7b10542108f68ac771814a13963a8f5b01543d6563bac0e1892b1cc50f259558de06c92e8ac6b170431256338e7a1cec08f953ca93305eca4c56318e960e6ab0bc32904be0cb23f9c0a32c2d0fce3f983f2ac5f08340919254ac5b167c2d28644ac5746041729090a2cf41948b382ed23b558a6256850886230524188562786de29dab12c5d707b92c9e15c8b26ac4719bc16b562181b210d2b0fc37f1bcd5876027961b80564a5ab0cc0632bdd585e3078288ac2b175c1ea5329839a4ca2b03c58f2c0d584e1739162ac2346447e382ef22b12cb60a5814916593b2e63f8ecaac1f22ac21e88acac1b08342d582cf27792a061b5837706f22a02ae3c1cd2b8d582e1b58b5f06fa29f2afcd5f91709582654682b914d550665b982b9161106461bb958128320642537ca6f1551581e2c8864494df0ae453756058a1a154ab01c94d087a24fab00c1eb06ee5604a0c8188abff0ddc1b58a7eabfb57f415c837706f229caafec37706f22ab2af7c73d0e5e1cec39395eeabf7183420455f985722c3aafbc3771195025e04c809703c926b622c843f135957d6091835905a557ce03083d8abe30b1ca2755efa60608caa15c1cb285557b6010801f275a4c62af5c1fb1a5606c2af4c4bb095233b2af3c1d706cd5796035925cab1f178cac755e38a8a52baae2c1cd2b89578628e92f0abbf051c196536d8a564db2aeec43f16d1576e1978326ab8714fcae1546f84160824106946eabb31c2c34a55d79ce2093480e53c5888a0f149e28572abab173c2ff53c5a8ba4f12ae9c01507b156060f58377073530ee61d9580aba307dc2268572ab531494ad455cf8a7652baae6c59b0b4219120c6c12d06ee079c0c6839aab9704bc0f8837b0a664b4c0c6c7d70fb61e143c8818ca62f1d3419e9316a55b14f495655c986520c9c0a9822e8f9f1d1409687ceab8f077408555c583ba04229a0c72f0e6a0b349a0832ca62f0ddc98b42039b22080ca6b533fa67e15ba9a0c1d506cd1f3e29687cea63f010409d4d758412083419347cf83ce15bc416882b0f0a1e340c6c18d02bd0dd66ba837502d21f3a98bc1f3025a4d04293931703824c7a394c63f0e5157060ab95c1290d558e19e9562ab8711e4677556383e2558aae0c679065956fe1989574aac704b41bb9562ab7b08341d886790b55206601d808a89a7151c388414d8d320534397873510321f14269534183e604bc9a09316ab7741fc1f19076ab73082c104925e89a7134ca278467058a19ea688cd1104ae52329b9c007046537360fc874d0a524dcc19d94c08ad71d14294856a96d7114421f8b6a8ff3371c3fc8dccab6f14340ea84e2ab6b04c452e55b383e605242b647fb81a205343fd55b187ee47423e5c14b27911c8639092f08f2f1f2c3cb4a33887e114451955af842209a237ac52f0d061bd23fdc3c50d321fea253c52f076a04c434184a702bd56b6254850cab571f1418955a986f24b2aad3c24f046e39d2ad2d1b123420f848cb4c3b9876480c1f291e8ab47568c847823721c54d0e9cc9342ab47093c121901cab43096c120824d2041567e02d8086894f129c4088782ab3b1d340f885290ae220d43ee947cab3715049c84813905a204c25255998032004c072456da68215b2acbc1570659565628684a90aa950b6a168e30ab2705342695591825a04c454e558f80d609aaac5c21d04d14fa6614864d1f13303c7c4958b213130a661490911f1a0bbc82441bb83764fa2ac6ce291ede0fbc7aa558b85de0c0c826558987be41da3d7c7af04291fee3fd8428ab0f11a4269558586720524aa2558398b6423a946c1fb116520769468162903714b41bd92ca8f1305241e2869909aa206c40e87fd0f1237040de8162ab0330ec8fb4c5b98b641c276bced704b6093c72f557f83aa0cb276bd08f049a3b5aabec1f92a9955ee3a693731aa122c69b188b0aaf31d242b94f89981e3e4a60bcc171f1155de29c850aaaeb0ddc9a7557387de0fa483655719cbe41c41f7908eaadf05541195561888a4d3a945c04f25162fdaaafd27102b155363a4864f0ae5510ea21815eaa971d1c9e455458e9a4f4aaa1c1f1025a0ddcab08160aa7b048c0f2553381b254ca940d2810fa954ee3a4845d27a554ce04c809d11664f5c21a553182fe05dc2455339a672083a94ac02b1b220fa40279294aa5303cc4ed552582ae0caaa83c4bd2ad131be637879ca9a7004c0435339a6721e7210ac5cd042953168cb8eab07c64682a5dc1eb06f64b4a3c9c8210fa915fe0b5879325e106ee2bf8e4d05d63a820b2c035041d05860b281bb02c106360e0818ca96f13ac04754ad87b2037c15454a3a7de019c3218c9ca93305dc92a549184b251de11f9020a893512475782431cd1512612d8241217d50fe1988ac4a86b095c11f8e4ea79307c49e4508185de3df27c4d0811f120bbc822542580b2138aa06ca15025a)) (q (ReplayFast.packedGroup 6 0x480aae9c59f2ba55b0e2cd95f2a2ab5b0c89c915509463ec2b7ec08900ae017421c56e7a23e5b9c817406187b601843d84c7b9a3a31ec69756fb8c22101232bc2bf0c5a111c32b539d8fae1f4c3e287c9273a0c4ab7cc213213d5bde9bd845713ed4e1e0fc9386a74b17e42f992ba826b04d462343998e964e941cc56f58bfa5bce3aa865eade3174c2ff56ef94aa0ae453256ed86de295aa88d51123ce1552b75c5c30c495ba67f583e11fe95abe563836d14b15a461b78aac964b2c94b5755a5970e0dec54546ed8dda40f2922d5a52d2246741ef91a48c1f183c92250c583524312b4ec7532d3955de36d9576ab831aacae04ce38d46338aae1c6df2b85566e36d959aaa4b1aaca9253ef8bbe4fba6c1c1511b051e561c187948c03159c300542580ba5092855d0ab047240eaa51c5d9294521a6434832b00765712b5ac65b2d6914565c28b810a2a2a32b73c23d21395b96210841b1e855b8e005801301155b8620d8411226525d64b4897508d22582b6fc60d08095b7656c845715ad5afead196beadb7003400a808aadb3017464e56a7881e448a588d6a7057e0acc5884f8f9f1e3e6a7ccc45315ed3e3e7cc83eb1f1e4ccab6bc45317555b5601f94ecada70f7c1f591ccada3114c228843d17395b3e0b19363072d5b362eb842b19b95b2e02d96969ec710547b14a978a3e14ac5d34a83952e2a0a7abc49b1ead2c06580836d14d95b26783840f1e094cce91584992021454e96a9696a2634ccc7804f8f892e128c7c7823d20113e667cd90731f3208f49919202a12b3e3c84a8f949f1f125c2518f8e9f333e1c7cc823d1fe13ebe8988faf22a53c46798823d1e215b1eb5e912cad8b107c21091348437161c22b821aad875b0c7da849d1f555b0e250849f22795b0615982bf163d5afe81b914f047a429ab5ed031047a427ab5dc2b3162d2a0e541844115193f462ec822c8ca319449534b2585660afc5924e959fa23a52b5cca210572283a562caaf05722b12b5bd34b254d193e3a4864f0ae1569e255926ca48b176492248519d0e447c124909c8adb07cc2b6465190a21942082c0d7020956869a59382a7db447c88b83ef1d0d38b603b81629c4f389c1f08e2ca41f0fbc1f1920ea697214432a5333a0c2105c8315021a666548a76ec49d09223b727e8d5a12b4e4fb273acab305722ba2733c5b52131393e7e48fd7092e3f42128c2511ccd097612e8e751cc6393c1238e549ceb408412982391ce940869a58eae84bb5adc12e824504a24082b5bd6b7202a092482e56b784aa08ec85f56978bb208ba9a5c23d1cd146e69a584a3093246e29a5d19f09364662723d34b1c7e391c24b8e4ca6974d2c25184991db94d2e764849b1d85425624c9094a18b0104259933c9d2b4d2c74a90c51ca14d2eb4b934b20255a5e12a823b215544de74a82531ca144c68a9849b094644da862c255047a399a735d0c51d76395c11e8e6aa18b43148348249202d431611d8255218941ce8398f87093641e2746ce8d226a44c47454e8dad2e44c41ef8e8cad2f5a5c748513187ce0fb489856b58b9e5ace2dd85fead632b341b68a64ad5f2bdc15c8ab691b7236c15f82b31211236e47a82b911b55ab6b568e91229e0fbc89a56adad5a0fac1f88e8aad5b3a541f6913aad57138c27656a9ab8e50ac08588b32be5524ea498e951d1a0f847455493a9260fa41f79130ad4f2ac415c8ad8ad4b2b642208ad0ad270db4b4956a3ad4224f422b8940ad4311442298976a83f18ec9579620a1c7438ca0f569fa32e3aac1f791b0ad3b150c2bc569b9fe20fb472550e3a1c6092412a901ca1c7423c11d90e2ad335a6475d8eb307d63adab4cd69907e20fbc8e05699a38a0fb48ec52b588564ad2b0cc20d2c31597633c965cad2f0f8c89f5687a22e44641f18e86a2835a5cb43913b07be4502b4bd135227e0f848a7569589ae13b263ac74b18ea4e2a54bc453087a2a5ab49c1691a715a46ad283eb07ca464a39dc73d0e765a3e0928486909f115c427568d83f207c451c568ba4722e12b44c1f9116b07c445a4fefa00e125c7f752a78e960e7a32ac74b0ca93ebe9538faead0f0f941f59130ad0b0ed45d5568396860ce45295387a70e4a927b0c3e31ec15a060fc93898e9a4e22328c74b0ca1474e8e9841b082246fa8e9d1d3081e470ab3fc1f903e207ac504567d84fa05cc1bf8364acf714743e8567981560a4a3d6c5cd0f595606b039664a5030de49409580acef105c8d44f499d6203b47a447f38e7a1cec30782890fe6027c0f2539d83820d4a594c2c116514db60fb936c8fa31d1c1b78dc70fa24e72b3ac50d0a954db6057936ca50314d494056739e8603b4755567184160a4a32cc5330cb12bfe3848fe093972bfc4e5499786ee0dac4cb566f8a764e420c8c12d032159b63c687d528f959ae17e9004acd30b04b344b29856e2ca2b34c2b7163d599e4f582b9137d59963028624acc7188c2d54aff85822bfab0cd63300454cde39e873b2c324cdc119559f84d200ecacf566182364c7ab2fcdbb263d265615c8994acbb049c245565b9d620f8c8cf5659a7660be4b2bd1f724160f8c76c53658076021a4e5d365139559562a293deaca70de41bb89a2aca3072c2bc564f8aa615e2b23c2b911212bfe15b8afea6cb0ae44dc4b2383ce04b49b249c7938e0ae44ff49fb8582) (q (ReplayFast.packedGroup 6 0xdc4038cd5194a314440081a90c9a043c0604465881e180c30485af0abe156461f87671872125c6de8d01004a00b44038bdb0fda200460c83c90c9a30ac232805d01ce021a3b3c4f91a06002400c80a1014a2f0c2ab84a91c0e121c25184db181a2f5c0f246038c06107461746038522330c17f8d8487fb128c6178de11bba431463e40958abe156c04a860307f910de31b84368b5b000c401846e824301043b3410f81ce1192001c09708de156c2ae83eb07ca0fc40878d9d17ea01745d48cb7024236bc33185ad0926126c6d88c71007a021c0738be7027a060c0d48c2700621fc43ce87a5100a1ddc23a800301612f9e08d82ed1a7d048602e8bd129e6135c2cd8e37090a4be40bc800b0242021c27681ff11652ea61f5809707e2043c2378be71b5e12bc6388ba908dd2f9e2478cb70b5b340440787a70fe216b4613410fa4d64d24a6483b917b6001408740978b86025a087c4ab17fd025e237810f012e16ec6db8803996e2f1c6138d1f0abe15643268e3901e2200a5e3cbc7052236025e3c2ff196d1fc671c8d1e8b5b0bfc18182ed1b0231c469f81a72cc1043e237810f178e025c2c985ad0836335401c8dbd1c021fc46b8830319191fc601c8dcb07921fc43d388251a592f1e20e8e13021e11bc04b85ad1826386424b8dbd1a0200940168037100e1fb41e4840f0b2e16542c88557178e2f9c6288cbd198601740d4809d2566008c08b8cde9c33384c6098591199e53d42078cc29c2711bc04b85930b2216b401c8dbd083a103c17f83031c26362e1488d8529ea362a709cc39181a374c617410f88de025c0874e078ab62dba6f5c4b32615374e25992929b7b125c6e9410f821e127424b841d081e36f2087c5ad083a106c207810f1b7a374e1db93551a0136f62c885bb188a38346f294f51c0534062ad855d0cc611b2087c5bb0072336a04bc5910b1e16ec04b83ed07d60f7c6018dcf19ba4f5c02e810f17aa107420d840f188a38346f28d0109fe4aba087d365083a311204bc5bb1b6e0f941f88d9d17ea017404b8dbd010d025e2dd8db707ca36741f88bf5012e309c2c794f109ae36bc3318cdd00ba4f5c06c8dd31a3e043c40787a71c7232da087c55b0aba11d4236810f0226123ca408c709ba72f442cb85950aae07ec0f294111b7b00f46388ba9860632da04bc58f29e2337402e8bd10b2e165404b936501b202cc0fd92c0812f00ec2c78cdd00ba4f5c5e885970b2a16442ab8ba91b6237a40808d01012e008c0bc8411255e368a5d4c03b0b1e53c426b8daf19ba01749eb8bd10b2e16542c8855b0aae156466f8de901b2040468087b11a3e025c31b864d004604640bc8c711776126c2728ba89a0304044594cdf80764abc216809d09fe079408080c0992f06a499a4c4b813a008a603c09702024d925ebc1a1267911be2378bd72e7e36f41f585bb1c312f5e5eb973f1b792f5e2378bd70aae0fb41f583df083a106c2078c071c32374c6258e131bd6174c941842b29e21824a7d84dd09fa1d0494287030c4911be6808c970ab61574b9f8dbd006e107420d840f1896384c6f5860929ea381c089849908de1d843f283b70b72337ab9fc5c307724d2425c8c4b083e384a1e4c55f0aba0f22a10d3551a65365e24793569a67156c2ae811308dd34066808dbd1a6654e26abc11d004534ce68084c11b79340666f85b92e82301ca108d011ba6013c20e841b081e312c7098deb1a6601040d4809d049a4a5a680ccdf2e82301cb9f8d0100ce0eb4104841d081e312c6f58041013a008c148811b1b2e0b946ab5741ae8210746255741807a2f5c2ab841b081e384c6f581a90c12027495980c101b20404938931e9007119440187a0ae7f34cc2dc942101e6217aa10c3f107da38649378dbca81316e4a04529780560304073929689ab55e4a1084d4ae7b1d242b8557b83f255eab9dc6870d1a1ca2b9cc38b0d421d029dfc619277d5ca631c96f4aa43029ca90530d8c72197c2e9972926b6494c30580a70816159431c838d24b64c349fe97252e621a8c36f867aae6f019cb9c57358bf217cc2d555bb8d3e1b3291ad235046543feb9a830305da3eea87dd52b101206c273cd0fb21fe0fa473c4f399e160bb479c5573ae6e55ccadd57398bbe0f62b9bce631cb20f8472d57359f0e0bbc8215733a7fa0b52b98c6750ce21d02b97c6a30e8219d4271572daa4649ccb95c0db24655ca68a485d32be6019c0a257278baa08c2b92c66b0cd21d02b91c4eb0d295c8612f808cae3f04dc09c932cae3b4de41a8535981a24d62b8dd377051e59a2b31c69d0d3616aaa52c61b2cc5185e3aa86170d361a1c36640fb83ea529407d571985824a9ab8bc6372e2b1d6432f546d83de51b29b1d363254d42063a481f708c615ca77ecee505de3bf2811d08120455c4e00d840aae2335b460f841d1abd1386270806507b5120e241850cadcf0cf4aa1566981ae13c2b33c5bf24d92ae6b868ab9056e26d2855d6692ccd091eb7390ab04a6091c809570f87aa5854b7fc5db0e8127ee1bc96fe93e727ec4f9565bacb6469ab86c2c105722692b85c6b5055e190cb0a522b892212749155709a972008c996805b055d2fae999932317d542fe11b824b217d5c1e10482b0ae0b003400a8088ae0707d4ad0570183ea0e72b7fc36b169d5ba6b74900280c301842195333a666) (ReplayFast.packedGroup 6 0x157c2ac894d1296123c2ab8b6707725b441da875126322f443a04a3f8db6141428581d9091e15742ac855f172611fc26c86db129a252c2ab8bc10d8a33043a0454f886e03042af855d0ab228fc549854f17262e345cf84770a7a549a2a7c54f152610dc06080970ab2139c4ac8b7112ba304c31b96d6952710dc2ad855d0ab22a4c5d84a3f886e156c2ac854f147e2a4e2738ba6947f10dc2a7855f0ab228fc2738b8c947f025c06084370a9e156451f87b1086603641d68c13149f24f422a888c947f025c375876693eb11fc39449ef83ae10d22a7c55d0ab210dc060855f17262de42a787b101b211544f8454f8aba15642af8b930c6e300a21bc0c10abe157427484eb13de26342a78b8b16da114c5dd84371749263661f855f0aba2df45cb845308aa2ee421b89f48a9f1d5c4f78d6909d613a40608003012e11bc2af855d131a072c0e681cf0aee142c283854f0e5a1cbc24486cb0f620ca451f8a93166a0ce4ae5498d89d203042af855d154628dc51f845308aa293c21b898c95471d5c2bc80c109d227bc6b48c8d0abe15745438a9308a6115455184371339323604b84eb13de0ee423787571ad20304097933507fa31c24f7c4e9018227ba61fc753187d32266d1841b1bc1314620784111b6131166f2840f1b6d27be2ad855d16ee15742ad855f1722114c22a8bb3086e27ba61fc5392ca255da1fec41b092e107420783fc982710cc3d884d707a2075c5e3850c981b56dc2194bc78dbe1b8c2d547678c6e599227fc6370f61030627f80030182383462880c10006025c62284ff0006030420f8e0c818311bc060841b083e1d9c9a38bc68ecf309c9378c0d0606304a060c4ff08de1d9c93780c08ecf13fc2378db1083a30fc148876698fb343467c82971a59314620d8db6988b4d246224c398eaa5cd432f4c2f8ab615743ab857926d207f46178b7713aa2a1c20080af0a6230fc9d88c8c985f157422a83b5133a14c46d849e18aba15642af8b930eae4da45b2845513c12f062af85590a9e2e325cacdcf07be36da3f6c0d90871153e706849d094236dc649804524d913fe2a7855f0ab615743f6880309fe2e445bb845308aa2ecc6a689ee9007157c2ae855917262de42298455176a35344f844ff89fe13e43f6854f012e11bc2af85570aba14dc2bb83b910062f045c58b6508a60ed45ca8bd11b3a36bc1f3849b0bfa2fd463892e125e52f062a787ed09f214dc04b83b9100613f42ba853907fe2f0431b862497b72db42298ba49783155c21c81e10d661d025ddcb6d08aa279a401c00308de15747018dcf1b6e125c1ef8b6c8fdb153c1d7855f0aba15643f684f909fa2eec5e08b9316f210ac4018bdb1807114c5da4bdb8aba15644b280970aae598ca8a48038006025c237872b17aa522ca788802978313fc27e84f90a9e000c04b846f0aae14dc2bb857507722f6c216842b17aa4f5ca7881e510072f44401802d17812f562ab85d30bb62f543a04bdb8aae0f54b8785d317a92eee2cc83ff07a91fb62a7855b0aba2ddc22a89ef0c1215742ad855f172210b42ac8bb1255e13c22a7c3af0006025c2ad85570ab218243f6854f180610142058009003602849358db717a21fc4615843917b615dc5bf845308aa2eec4fb81fb250a1bec2a84c2b8ab6156431b84e916fe30662298bba98071fb45e1c60917a5153e3f686090a9e2f0c5e9c0a50815153e3f683af012e11bc2af855b0aae15640e681cf03a215dc4b78b9917a62ffc21c84dd07a2139c5d384a3092e32240d092d10a9d2ffe39a842b09c52f4e3f6855f0ab615642bb8b99039e135c25484390c6e2eec2a5854d08b607ecb7b4bc38fda18242028bc309ae2f4c0f0873d08712f4e5e184db0c12155c0f280a11a052f0e3f6860908de156c2ab8bd3097a4abc2028bff092e10745b78bc307be30ac5edc4df085a07925e9c46f0fda1824957840b01422ffc20e85b50aae30345e1803703ca36f426f83df18551fb627487ec97930fb460148038b6a2f4c5e083ed1b791fb62738bdb080211bc04b80030c121fb427e84f91792128c24b8c891c062f4c4018bff883a30e2401c5570ab206a402085550c42201c4014bc988de000c3f683b3083a2f245ff8c450522336c17f8d92979315641c48bc3197631945e48bcb16aa0a441a48bce97ff0ebc30484fd012e15644ac87f10aae4a145f3cbab08a62dc25edc46f012e000c30487ed09fa13e41d7855f0aae156420492b3003610746228bc318721fc424b92850c4a14f429c8b8c8fdb13a43f64bd7801a007c09e4ba9801255623f6c7ed012e522c3048800900f5a8449e4803875e1fc493184e3085649e2400c09708de32dc312870f05fe36023f6c7ed091e13f43048003012e0ee46db880117a2155c31b951890032f441d7855f0aae15644a587f125091fb627e84e909ce1fb23f8c5d10d4616aa3f6c003012e157c2ab8559171a1a7c1dc8b711b6e2f4422986c50e8218dc5d5460396fe16b622a89f688cb01749b24043807e4fda001c0430005043e30485aa8087025c237804324d601149ca84b9018332341818cd48087025c9358045008611bc060841f18190306181841f1825000e00185ad08de103c301841d0836119404e80c10522043c3b3ccd505fe363a087c60929ea362c17f8cce818316bc2af8559092e36f468080250072))))) (q (q (q (ReplayFast.packedGroup 6 0x156425d8ba6837f063c4ce80950006156c2ac81bf174e25bc21781c507a21a2408741c58ab602542ac899d037e2e9c0018689133a06fc2ad855908de25bc4b88729038a10e2237c0030ab615642e285bd13ea2dfa217c99d037e156c04a8559174e000c344899d037e200c2ac855b12de25c43948559037e26742ad854f16fd07162378b7e837f063c0df8aa309ae2cd20dfc18f133a06fc0eb842f16821cb426c8508837f063c4ce80030ab229440df866b0db607141058209100e293c4bd9377120a4ba4469853518f907160878002837f155c001818f038a29444ce80950ab2043c0df8958838b19b428481d503b22ffcb9241bf831e155c23b850903aa07645ff874109ba10e20c7c99d012a000c2ad85570aba15645d8896712ca2e8c0c781bf176e1a2c36d86930e52511c1ff85ab038a10e42ed8bd516f21d041f584b517a107162ac855d133a02545d18003037e2edc2ad8bb1031e1b6c0eb9628837f26742ac855d037e2ed42ac855d0ecd06fe0c78095133a15642ae8ba30ab62ec400181bf1542259c4b286370b82570c0ba81c50be6197a0e2cbc70b560ffc28541bf8dd6063c0c1837d037e0e1c29a8d8e837f15642ae8003133a156c5d886370b82063c4b289670e2e4a7c1ff9662831f02544ce85590aba2e8c2ad8bb10a7a14fc5db8aa106fa000c4ce80950ab215745d1855b176214f429f898d0c6e19a45508bb7098a143c4b2867d0e3a07140df87190de2218c3c894b3031e27c420e84131a9a4b146d185d3021d19a62ae855915422edc2ad8bb10aae19a4b92929f06fa0e1c5e7498d933a15742ac898c933b000c4ce84bb09d202542ae8bdb09d202542ae8a8713ce03640ff8d4d258a174ca78810a950f157404a84e901ce2eea4cec4e9012a156c2ae899d09d62e824ced369012a26742ae84eb13cd26762bc81cb012a4da40fe899d0aba2eec0578455000606fc38c855d095a04fca548b7d292a2d224cec55d133a11545434a4d8cd619b4677498d8ece2ed2301c17f022b1b9c1b140958c0602542ae8559022a29323b3c45316f1045604a86030ab615642ae8bb10006045455081310ece2edc67e8d41178a26323b3c3790dd615743018559012a000c09881151542156c5d8848f10061a543b385570cd619b4b928cef178a06ac5e7498d8aba15644b289670ab62ec42ab86db2e765ce43a08b3f0d620cd46334115825e060c2ae855912ca259c2ad8bb1091e1c742ab81c5037e1c6408a8bb70db65cec047833d178a319c358874083230cf40c841158cfa0452301c0950c0635a44c680950006123ca7785570d5e1afc4fa847529e2163c2cd863f0d2a1b6c29c874103a215e24c6c003091e53bc33e871d038a06fc38c855d150e28dc0978115131a2df429c8c2e822b0dec08a46598ba653c2301c0950ab615745bb855b012a157400186bf258a114c5d94095812a036432c84e90ab61564301447588ea2f246db465989d2196404a869f16812e2e4ec845b17092d0606c81e103ba155c3a08b41075a0f442ac8a4f10062f1a5a0c4e30a0610ca32cc09501b2077400187350862138c1d8866d09d218dc2ac8803171511d61f583f117e90256274809514a211d421a8659087111d6001809508ea135c26e8b4108561c245514b418db6000c2ab87410e120764284447589d20254528800308ea0ffc35f86590b8254b232cc3ff075e000c2ac8637100e21b223ac7b110061d9a08ac5332882196204ac09518561ec204ac3af012a123c001855b0ab253bc23a848b09ae007c21c87290b7a27d408a4a518c7e0f4421c4475891e025423a49f5972a0fac1f28d9c88eb000c2ad85590d8613a435f8a5112de11d421c83d1021d1fd66bc83eb1ac111d65bf842b29de521c922833516810256001855b0aae15643378095022a1b0c27486bf250e29445a08335179a35e4b9283e50856359a04ac55b0ab2025408ac4e916fd025624780030d7e02542c983b918890256001866d0cde19841f581151b4634fc04a8413184d04562c994e4812b156c2ae828f2a56368c6d78d09022a11d43fa8094821f0ebc2e0810e9007170400146a3978e1d043d886a307fe16aa400c179004516b60fd92ce886f4c841cd43fdae2616aa060d4c9020d000e06084370abe156c2ac800317322dfc1fe854f8f6211be06c85ac87fb156400184370ab6157c5cc8b7f0c6e306204bc433086a1cd40ee84e280070ff40608437000611bc31b83b1012e15642a78803100e27d22a7c4370006153c247969488df15742ac87b10866036426b89f108aa2de2001c46f07fa10dc06080970ab22e7c60683ad00061ec460981d712f60f4e36d850c80070ff4060843708de2e7c60683d3075a153c2478003012e156439786370a1a05f40bc8801127a2e1401183b9188a116caea93cb13b1200622980c107fa18dc31d84371546153c24780970ab20ee4b428800973f15742ac8bb716f21b6c28681d708a61ec431b8bb488df153c341846e97171ca449e888d08c225da59ac433086a1cbca1e4aa38a0a141c397944487fb11bc2ac855f086e153c1fe8683173d2a4e98c9518947f05fc9e143fd886e153c0608003012e11bcacd86db147e2a4c286948b02f215642af8a95091e29041fe812f1b4631c4209813d0082309a549c55f0ab210dc04b854f0db615745c984d908fe) (ReplayFast.packedGroup 6 0x20749dc4c4ba4e60aaa518c3311461311615e89909883260c1608a20880703742014c398d0e1a342d5458980721622617c9eb057a2ba2615d45124e5309e1c680db014a079255acaef05722ad2518c33d14610f762ed869f07b9309660093f91c712006400964c98331d540874c1385660af44df4c0d9f260b9c8264c039806406412190769807093c11b90d097eb2fd4127823721bd2fd6843824320352fce1218f0c938b0afc15989c497cf073c15749c5857a27125f0c44315b92f6e06c80d308112f668d8840f23552f568d8841d1e8d2f4677f841d20ad2f3e5e69015048641725e6c24f217d02de05b8ba897971c9439a865e8807100c3d84bc98e1258d25e2c6372c492f0606b82ae89ff036427f4bbb81963704a2e908097735cec34692d0976b116c3e34bb38d56565a4c6d11305d63ed2258c98d20f10dce1b982c72546525ca27446b809e0ea43ae875b08d6535a245c4b109152ec630884fd08152e9e2fc9662974754849ad8406974313f4b7d4b9f807a54fa245c66d09f2122a5cec2ed05fe0c0c7dc4185830a0bac17e916c830b3f941728fc482bb032c2af87d70fb61e143bd81c902ba061407a4b99a6fe03da0f4c1e9015e3b4a5cac36d27152e4e19c82b92d6d15fe290857e972316442d08694971b095494a4b77857e0b044db4b67899601425b2c1ab29b92d262b29402948302ac75f4823891e023c8aa47fd83ea13da36ac5930c4913de160844f2b4106f61fb86d502da371c27b8823037a1ff421340fd807a355a07bc0f7037a03f2067c0cf14a6110452040cf887e033a5a0c51107ee13de2b8941d09ed0d4e38d8352967f11649b64b3b85de40f259bcfd125de197a59ac58f0b361a52551c23904763a1a128c25121392a8627d8484952746e47274a87950e4d448414a87882610748374a518e6a5b2c1954a4f8c12102a401c2b3100527d68e291c107ca46f24f8c5f70bf616aa4f3cec718212786aaf81e49373107420b8dd6933b267479e8f43081e3d024cec99d232e104c8ca499d883a59da4c6d0ff22e20bac7f949858b7216cc8ce49718b62399a412c5a50b2e189240bc5a30b2a18923b2c20b2e0d192e1c5814f2a7a09de3508328843350440d740538032002409d4051996a01441c4838d00a6341c30582890032343c1c4838b05a5014e65a836904e60a4c0558d3c80a334740888d7f051a341c40b805117e601341208291184a2f642c18cb480a334746bf8051051a044439e81e10522309465a89711b4200c410c80551b361ec494140519a3a35fc14688171a0e04441088bd11b6a090c4128291184a32d41348da1006238e419782190f3a1e943d0805300a21ecc3bb87bf04ee261416180b10c9607ac0b48764930b03c46d348259afe26340558d1d022236d412185cb03c207441c68cb51ba200c4412879f0ebe0424b8685e892e3352c0558cb50062368408881e103a20e3468e8817046e086402a8d9b12e2357c6d3810904ca03c44d242199a0e044440b8237043125c66a5881707160e346d38971071e35fc4c680f113720ce44c2498d852230924b8c1e103a225c41328d1d0212357c1c782911afd25c602e81e103a2206408449658e7a07843d848218b765bc240bc111052e341a403c1f103ea263a3fdc6310ff5200e19b82132139081e10380910eb5200619a89ca8feb15942b381c48edb1db43fa952b1b651fd62b3876d0ac61fd49618de28feb103c6fa476d9882390c6f184131be91d9e22b973c8e3b1d14a1647198e323f1424b8fc08e33128c24c91828e2f170ca744583812208662c1857d0af6086413c4583841e1a443ce85830f6609e2371c5b304aa36449fc95008d2331bc1074669944204b4532454fa7de038cb9b4519a1024aa4b8c44c582ea07f429d81b2896b146442c44779042205a23ac6910d1216aa237c38d0c821d02217c1fb017a06d2087d3190cbd02560f692bc800715742ad855f012a043c00184e9172107162e983d48007000c087809509d22782001c10f012a000c2af855d0a6e53bc27486bf16ca27d471b847482fb05f440041bf8076312a087c0030d7e043c04a81bf0ab2157c5b397370aba2e4c00186c32a4a1fd45208335166d06fe0e284bf0005043e2ac80950abe29042ac80950abe2d9c0878a95037e15745c9800309ce1afc5c689f5025e532c936804518ee0f9c5f0410f885e157c2ac80950ab62e64087853f171a06fc4a6894b0aae212491c8b67173a0ed45e8846f0b421b8c549446f817a025461384131b464ba40508408885f02542af855b0ab22e64087853f038b53bc001410f821e06fc001876d0006043c265855f0ab202542ad8b9902ea11bc0d8410f800602542af855b0ab22e645268175037e25344a581c5021e166421781b508df07ec424442f8e1658d498c8c38838b000c04a855f0ab615645cc8a4d02ea06fc2af8559012a25344a5855b1732000c628810f0b324acc644410f978e043c28541bf800616f42e2858f012a157c2ac8b6713ea337423a409580061aec04a418f951604b451c4095800606fc25d8003031e267404a8559038a18dc5f341c58cde155c2ac9725071604445e58b3b060e1b0c5e6418f837e063c4ce8095000615640e2842f09762564401872918260ffc2d586a716822942217c3b1075e0eb460641c5837e267404a80030ab6)) (q (ReplayFast.packedGroup 6 0xafc45d43939bbe236c1ca83931c1a0cf42d385950b4616741d683b1113a22b445b825904ae0cdc22283f3114a0f146bc4ded92a2248c4bc93bb12d1377e1ca83931c1a0cf419785a70b2a168c2ce83ad07621f7c19888a1114a0ae4a4386a1117620347018d4d115a36b445b84eb1c0135e6a43880c8fbf0cf419785a700420cc4452821d1af236123bcc88303ea377c3a685731bda20bc499877908761f7c47e4e0d867a22aa703c5fd17b9380e3aa85fd0d99380631086949beb0eb41d7844708ba58844a64ded819611349a695d084a32a8c1284de58e5e1c426f1c3ef22053786350832a9bbf117c6d9456f8e8a15ba6eec41d092e3daa6ebc3af075a58826e8d1c3092e47726e7c72d0e21372e8ff8f5b083247ba431d40b2602218a25acdc708ee12d26e3c4692b251fe621f87f89b83401424b8fea9b7b0ebc1d892169b6f1d4c2a193689b6b07cc9c64db388b2220a6d8c44508ba2542487c1fb017a0412463c5a700420b5c4638795121d36be7be8f9f05da3e8a6d6c6312789369e159930e91b70eb421d8d4d11b5368e29f8954924f0eb41d8814b0292249a3e6d5ab0f9913de31684f69b43143c3a681f90ae220d43ee957b298257dc2a489469b3b0eb41d7844b2c4224ca4bec74d0e8e25f26cdc74701f5364e49b85451195363e20b91d49b170decb3694668ed328fc2a841e988b607a21bac62f05721da20f3c1e706e9076e0ed87409b0b1a841934d8182e60d7a2c1c0310b0535fe47583c511cd35e616c827d2875359e2dc820e92db16d4a894927924e521c4b64247979a091a3fcc5110ff10f4e1d783b107a535861d683af1a0d357e28793a29aaf14e468e4d4b973a06126a0c735055534fe1d783b1125228fc49d4d3d875a0ec40a4814b123e521c4b34d2d927652744994d1f9e723dda68ec3af0762549a687c28d246506f628881bc9a1b14ec4aa443b8c860eb41d780e3087506ce0ea81cd036534261d683af0c6e10ea683c637086525560ba9452922b0eb41d8814902962452420c0e31081245648a948712a920869e8953903611da622b87688a9f017440c43dd87ba20842a74cf9a366424417891da99874de4a5d4821811a1d5406b930d2e15153e410854e996b1b4cb8e454f87ba0174661854f01192fae64296dc8a9f153c36192c700ba022c01f803d17d64fa46148f8909620fac56c4bb997720bfc0c24bb997723e541748f8097730b9c180904e8a9f528c2a797370d6a49641ee838d0f624a1c1d6952f196a5b8c2ef8bb927560b642c994e8977308245dc4cdba8a232741574c678e06319a5f5c2bf17d5333e280818098cf1bec3a04beb999e153c046805d103204241d6952f07ba333cb9b85df2946496465a86b5011a017440c808b007a00fc26b84e72756509cb718209071a07ec5f5928717724e3c633825904963e4c17d909898cf2a4c67c8baa97731d3c5dc95ba97d70f74667973726b6528c2a7808d0f62185492c8cb50d6a017440c808b007a00fc26b84e7275607eca13832f258e1b0c63383872a2237b466d92fb049e2faa67cca9319b72ebc40d8a9c97a32f448294bd597aa467266acfd5233a12648db4ccf87ba0174661d451193a0abc06b808c87bb0f740464cbd856e2ac265dc37f262532de0d781732a1d32d62ed86ab29e1324e2258ad0953314442958523153132363a786cd0d1e13b25f9d47f2a452f3e2ed869f29e12f365e69491179d2b16a3f8408956b0174a41486998062fd420b8869046e2fca434cf1d049e3be2351c421082e377a26ac5290a462baa1eed52f00ba0eb41ee8755194a197c92d85d3250653c406c84ff0c122064a3f96db02120744351840a87bb20841ee80d900ba4bcca97808b103251fc01f810903a2135436186c90d6e21a427383db0b32175c3d8874108162ec4281c503099921a626a86c307ba017440c9427011600fc58892f327de13b426b8cb507ba017440c942709da0f4419796372cfe2c94b6d947f27de5bbc1a28bb310d2206c6464869865e2c4443482cd2a1e0da422892b890d30eb4a5244d587ba58dc02e8819284e59fc592808b007e2c449f78cbb09aa135c2738c9289ab5ae458893ef00ba01ac1e183db156a176c0a58869158a207434c943f08ba1352649d3ef16220174045803f19760f7406c881902120744b1b9427164a5b6c979952f075a13b4a8583d12a4a32dc6498bb90d9932eead18c03179a2f3c1f59476996f2c4435d874f192632d6ad18f8f2d81324e588806b2d722b146498149067254ea1eec05d27de54bc035928307ba38dc1ec8c9d09d2166c40c8cb50d9221a459285872d7e32dcb5c4cb5adc613a40358b250b0e5afcb5c8cb510d232deac28ac4996b5ae4197954502922b14b9c834517660b641ae835b0525329631b96d8896343fc2584c93adde323440d832f10d250fa2c3cb251622111422e8b170566161a646cabb05722bea644c6050c0e1d0263ec877056e236263bc58f1b5916262dc85888e3b1a0c38e4c41857e3102638c5c10cda1a524ffc2bd13fd1c76292871c941756440998a0a988b31145104c6f953a2eac40d8bae98cf177c10483ad0c4616ac435867a98a350440fd81e5021202cc9304b618c0a182c9be4a7f98a229fc1bd8b6098a30db4b484c0f849e303a625d4512bf6312a4d0c9a1056e29c240ec6990296) (q (ReplayFast.packedGroup 6 0xb5c1d5862118760a7c275814107f243fc1ef8c1687f3169c0e9802105ae30a214fc06b01a200741c983ab075a25f4b01829f2b0634f417f93c887a712c4b1f8f88874307ecb22439580da17f41d683ab17ba007218ac06d0bfa00741c983ab075a491214fc0d100d6074c1c9874d269e1eac770812d124e0dac46340d1803a074c2d385950b4616741d680d11176353445288ad053e22dc274971b101a2284b0787fa853f0eb406888bb1a9a22b40e988a5003a169c01082d707261114ab095bf06f20dac44c88bf0f2a229a068c01d00da0eac1d68ddf1c0e22ea00ec8ab003a0e8449981d3122605241c981f101a2251c1bc874728fa4f24ab195650fb601ac4658131106248bc49b888309d6574449f40d183e20e84499855f03a6244c0a48943053e23f406885a700420b5c1ca88cb0f2a0c541b58928803b0e844a1829f03a6244c0a48017003a075c0e780e507a618844a343d383e20e4c1bc87472ac65594465812b026202f40d8850f1b264b2c49f43a19ac2250a068c0c301a234244994395872604b4a21816702d60f4c49d431583a6244c2d3802105ae0ec43ca8cfd125224ec0b6879725450a7e0369729128501b600b800f0116074c03683a107f20a7c18a80170b3a08c42ca85ff1d290c5618a8883001e005c04483ce862b005c2ce8231264e0acc18a88fc853f0e541fc83a100da005c0e9859d04620a7c18ac017001e022c1e7429f87260eb448988831a9a4c9c49988fd01a218c4109829f0f7a1eec3e287d3062a213449c84e9127d0e562ca859d0bfe250c00b83ab001e0eb41ca43f981ce0e84036801703a60eac00783ad01120fe448982bd07f61b2ca4943fb87263a1a1fcc00f002e039c04483a100da074c1c983f9057a3a1c15e86c3001e005c0738089072600841d583b10ef207d449f84e909d622ac49c8937165a058c34c8e470f0204f440a8d0d1b8e24ea1fcc00f002e039c04483a103a61674118806f001e005c073808907420e4c1d583ad057a5a1a1e7c39307560eb45ee86cb1d4a35e475343a180da074c47a88df074221e447283cf0892358447343cf91ca0e4c44e814903de0f3c47884e91ac223ac6bf881c879f0e4caa243a1875a353447380170756003c472808b17ba1b2c53f406f8d963a52036c1d310e601b421d806f18c2005c2ce8231264e0e84474806b11b60eb46a6839307560f8c1f383e91afe467427486bf1112596a1d0c39307560eb485d83e3217101be00b859d04624c9c4728913100623f2036c873002e074c2ce8231075a1b0c3658909128623944558913264e01bc03688fd04260e8486d825b21450e864a1932711fa0eb46a6893303a6244c109886f07560e841fc90d10b5e0f3a1fcc1d31226084c2d38021075e16d41e790df07ee34fc16382d721650f3e10983930b92179c12d883f26b21d743de93cd079d0e861d083ab075e0ec487090e521ce434c1fc83fb0b9216c42f3883f08d620da484c06b0d960eac1d68bdc91d301dc4508213114922261c9889d1afe23c446f84e711d2148c24d95b290e7222444e88731155074e0e98343001e005c045890903a60d0c36586c911ca3a549959345128524260e983ad0686003c00b808b07561b2c5ee48899112220c03888e4911301dc0398878910f1d349c341d39212074c21dc8f511760e4c00b85950756167400783ad1286022c2ff80771c1a3a920e9c909075a0ec4a4381d311123784995843b110d21ce03a88729113077468483ad0762521c443d30907260eb470c8887113a21e44728d7f12e9221e1c983ad057a222443988871bae220a70cd30907260eac1d696871d0e220c47280711155074e4848017001e022c70c8de12656035c9bb863904ee1d54350838b0b4e0084727810303a61d041ae82d89c9f3784995828f26ed386600780170116571a6ebc0771c9d31861c983ab075a464c1f691a094ff0e4c1d683af1d4e3aa42128eaa92eb01cc75349099c3231846eb89511c3222ec4a183ad0762521c4b48c6114fe25d44bc874d03e236b4484821d04cd25d61d683b1290e25a41c980210756003c2758dd7128625844a888db078a25d475391931a1a0fb424c8e6694ff25a40a581f107260eb41d783b100d6058c4a18781102a0fcc4bc84eb1bae25441e2936b23461c544ba93c9147e34346ab8a7e87e70e4c1d683af07e65512630ce19002e003c44980871c3222ec1d683b1290e25a40a583931d5a25e43a68c6112853ab645d83ad0762521c1c980210756003c275894312c2236c03989751d4a3a9c686849907be399e09e8fce9c9f0f147534e19802e003c70980870d42380c1d685a70b2a3534310869509d63862493c3932a8a4d3c1bc89269c3317f41c983ab075a4914455893f128e580cace4e138bfa09c2706cea707c23aba700c3e307de46926efc017001e021a6bcc3df1d55236e1c983ab075a0ec48d1919907c63ab23efc6991b8d0e4e1c98e0d07560eb43ef88db0bfa450246dc017001e383446d8087067a22ec1c983ab075a0ebcb109141115a1afc223914305f240da46dc3931c1a0eac1d68e8c8fbf0cf419d889c87e758846d843958116524a1c9c393072a0cf415e889c87270e4c1f943958fbe0e521f9c33d10e50e5619e88a107260cf415b887287270cf46ef8393113a0acc45043939bbe0cf41c9971b113a) (ReplayFast.packedGroup 6 0x1d603a807710e11d96106820b06be0d840eb872f0ec91f462d485972e4513de0fa84f68f7b0dbcb80479781c6190c3b2447788ee216225ac6990969194e10582090a320aa4a5c81cf0e4e4a742bc86530a862092329c5190412082c94e94b90e4e0aa40e785790ca614e441246538a3256e4104820b253a52e439382a9039e194c2bc964b0aa6082c38782928ca74dec41245198416194c46181eb0f2e1464485874706f60a4c3dd80ab12060e4ca4a88f88f77082c2bfc293015615fa3cbc6530a32242c46183870f7a0e4c48145198c421462378c78d0faa0e5a329c5190de22414329850f27bd1bc632985190a52188448546538f5623e428c865306d20e1448587470f2e1bc443d81fb017a4e0447f940b10ca1f443ee89031aa2573c48246f18f2e1b4c3a387bb0faa211c3788683120213ac482957b08be23ea329c7ab11f214641a9887b03ea194c482874d08b215c441588470c42502c48546538b2e003432985450a8e2404936890b06de23ec22a94148ca723ec073820d002a082c006889f010e01cc73f8eb906923a7228cc9070ca6209440188f90fee230c1c287970a321e5c1b5880d0a8e241422b957a901b08343bcd1e120ce0bb48b445198ca620943fb88c3070a20344808779104a1fdc46183850a1e241c0fc8511120605d4217851910f520362918517120a240c3a990cc8fef1fdc096889e8fef209440187f711f1200e106820b07024c6a3fbc37703d6241c3a5879707361f6c3c893250a5624141bb81eb120e1d2c3cb839b0fb61e4499281692c0202ac0c1801f0b2e006c2d2800d015e108420c887b284e1024935813b1fd1061609582ef03091ef60b585211b16227a3cbc33d113d194e48386530b52165c34a877912160de433e879711861eac47c86d30f761f54423852925b91eeea3e889e8f570834105837f1b011e5e48583790a5a33c2329c70b0ca51e2622b93848ca7194c461820d04164c6c47c8169120e1e243a582930156227c0f5812d03121e343ea947a8ca7241c3c4874b070a1e5c43d82c12e021f6c3ec877b10961eac160820904160a4c055845b0ca6563c07b47ab920e21ec160874b2e021f64425820911b25af422d86528f2f0e141a94789841a082c1b4931b06d623e21a9c0bd2ce10c4e1a983128ef313ac4824185841a0614835439382fe0e4a04cc00f01b20e2c0ab86ab2c2e22ccb17809902110f161e287f7102a10a438f936a8c63003400a80868bdb30ac92f45a78c8657ea2d1c5d504c64c1a2cec4d70d69165635786bb0e8115b60d4809d276111ae5c38a8b0a422dfa234c5cb0b6608f42f644498b7216c481d443b8d3a17821b9cb6f168e2dd45b6837316550fe60e781d7017e06c21f9c7550d96197a1e7c88111c624f44a284591b990ec61d896e1228e103c89c43b1a28a453420a9134875f491c89743ad801e1b843729734875723dc44a807512890e5631b96f28727083410586e706cd0c56b259670853f271455c41d395ce297440d8aea81f730bc16082bf135d03463a58e48812f310462240218b76189200ec01d1d660fa48e2401d87c60f8475d401780e603ea007c01d012e114c06880970042074c1e7831519f60a7c1f98133003a0e4c00b83ab001e0ec404388992736228415c911d0d863eba18ac09703a60f3c068801d0726169c00b85950b46167400783ad075e139c27588b7101a021c3a49621115a07e49a78dad06ee22849cd8898853f22bc068c097003a0e4c00b800f01a20a7c18a81d3079e021c3a59543072a257448a88cd0eae4da49e4854706f2258a1cac315001e008404b80d1053e05041fc4315812e114c00e429f803a13ac14f84611bea223a14fc4e709d6259c00e8393002e003c1d683af03a60f3c04580872c4225341e28789062a4682068c097003a0e4c00b800f0e9211740f98573105a1e140e983cf01a20584a4287ab0116021c273812b025a051c0a585a70042246446786a103f602f4b0b8cbb05b1074e1c983ab075a01ac5ee86cb18c20f8c8cb4097812e074c1ca829e87f304c41f9c39307560ec47ff8fcf0d8637021cac50f003a0e4c49c8395127e0fcc27688ab1b46052c1fc856c853f025c01083ab001e0ec421d84eb127224ec49b8141115604c4234829f1fda103c7ff443b927e074c00e839308760fcc6d0443b812e13b21f9cd9d1b65074e04b843b07e5025e00e8393075a0ebc1d8948709d2139c04b8913126e24cc49f88ab02921d2422581d288770e4c1d783b109de1414a2989551a3a1c8c0e585791a7e232c4a3893f11560dc43e743f387e610ec00e83b1127224ec49b888308d2116c28b921a887700741c984eb127e220c1fdc1f70a310fe609688ca87e70eb41d7962107e624e449d89331b7a24da1f9c3af09d634b449f4395803a191c6ab8816862b0d0c48f429f87260eac1d783b11ff63fa47e684970d863ff20e9c1311b69034600e874907264f4c7708131122901b61f49192803b034400b800f03a6021c00e806d112601cc1e741d380da074c49180d1003a0e4c01083ab001e0eb41d781f12c42254414f84e909d625a40a08961078a04c440e8fe707da3fd214fc3ad075e588406881f103a6248c0a4801d076225e43a683f31b6237b4035869f2b8e138a036c017001e0e54043831500da0eb46a686c30bfa00742d381d30042)))) (q (q (ReplayFast.packedGroup 6 0xd341874653841a082c07a931b06ea232204ac0f50c421bcc329874d2ce202ac04a465383f2194c0de46f381ea18840de81f90a56194e46a862f0572115cad041c98c4203d207cc559041a08243a692650fb61f4c0e480f910710ff61fe80f5037a082c32988d306da43a431082b912ed194e1fe80f52ce2188405581bd0ca60db446a82b908ae20aa329c74d037a082c87482b911aa05a4295809487fb083410580f526362324496837583da083410580f5263606f4310892f0a560dd2199c52128cd084e2b8890c82bb1bcc1fe40f581ea084c00f800d02ba0ccc46b8377027622f409686ce87fb06f4104820b07f90cceb3880ab037a1eac05e8931112a0dac15b83330de644bc3e8897a82bb0de4b38865303061d1c19786f302ba1b4c37788650fba1804969415dace202f43d58183015606f443f82b71c2a44bc3e8815c8de70c3c0de820d0412082c3b24653865e0de4329830f041606f410682090de61d9692382ed204e0a5c80b46f38e8e4a02367c1bd0412082c7d48fa1052e3e5a329c379061e1d1c19796710686231430082c725a623243ea8393108e5784468460183ea07c443880bd112d15c610682090a330d0c6c243fda25e431c14b90f8861f06f41068209041643c488682972161084e2cb85a50ec617f431241858006362207ac0f5042606f4104818505660c3cb3880bd1a465b1c89493472d4d0c3e0c28213037a0acc1878379126222541fe845512890ff60de82b310550c3e00a8209001a427c818823b01123a220c2c213037a0a541068209041623dc47085710e8e061463e8877213e346c874910d019207d43de829b069a1f6c3e981c9297e051c1878697065a23720c2d67101561d1c05e88c103d652520aec601125903d6109815d01ea082436781851a4615c41a99671104a5c1467983fd0a3240d411d8e8e830b1b3c2b0801b0b4a167c0c281ff2ce2346489380bd081220946a6939f0eca52ba0c2c6cf2ce2449ca7d964b19e6209207cc6972bbd03d60ae821301ea1b3c07c897b06de24b207cc0f90a520dac49840f99a46082c1a982930e9a07e40de80ab01f20dbc0c293eb10fd03e60de8895019203e22b8c8f706de238207cc45901f215c207ac15d01ea235c4bd967101560cce3a681bd017a225422c8e1481eb057436781bd04121d1c32987db0faa1dec42383330de659c4055878b017a14a444680c903ea03d484f823b20611e2e29488d28de714a447746cf837a0a541598c7d2ce202f44604653873a499445a43338e8e057410983330de518060c288c8866706f410586d311c224b446482b326ea0a4c0c2c0bd08b221fa0aec213037a060c691815d0c0206140b488e1125a14b46d341858426057430081850fb606f43a381eb1ac60accb3888e111de02aca4741858426060c691815d0c021e4410686531ac61f544238333125a14b4263812b1c6219f45ce818520810cce3c883330ca706f41599671148223ba199c535066518060ae8213104a15840c18d23037a16942cf865311c20acc29a86cf062a07fc30096711a32449c6a68765273d1b3e10490c320ce52bc11d97051d71194e0de82950e8e07ac32982b318fa59c4a5780ab1abd194e0c183330a1e52bc18a43339ac61f5442387472815057610981831a4624c40ae816911ee06f4159820b0ca60ccc4bd46538ca6159c47b81bd0566060c2d2859f0d9e03640ff8825295e13fc6a68d192ce2042c3b2d3d719bd1b3e47b81bd05665c141d58e888ca723dc0de82b30c031694b3892b3224d0cce3a696791a7105762878333124a0574295897a82bb05744a9838b11ee083400a85970412167c006844f039a07fc1968325010a1cb43008e6a82bb08341048bb312d607ac47b81bd0566113c0e681ff064a225445e832f1b3e01c40a5815c889f1d5c2bc433391ee06f415982092df1084e19988f7089e2494106820b06be05cc46b81bd04260acc1048377213d0cce1bc83328a3353ec85243fd801e16a42cb85a50b3e0ff2199c1bd0ca60ccc10985188ca70834105835f02e60d84367844f072606f448d88dd118a0acc0f5852127b50cce104844f0a320ccc1a290b68a330834105835f02e60e4c47688c10e8e07ac3dd444f841a0824105836106be1cb4abf444d910201c4454430d86760dac47041bd8a320c340de95b9089e1d94226881d112106f618685190ca61e5c1068209041656e4a5c929d05521cd4313872f1122075ca3783670e9221f40de8331269d06f643f888506d2200c1b79671112a356cacd81bd1115194e18681f70a32194c3c582c12712146418686530f160b04415c20d041644441a490ea8f171d343cb8765103a1e2c1b4836f06da25fc46a96712972356c313959b037a25ca3c5d4b90e6a51bc490934f067222e2329c519061a194c1068209041652e494e82a90e5e579c49747658f2e0824105929d129d194e0fb82c127121e5c1b48765125659c4055878a861b194c28c8797129620744bb862d0abe0834104820b2b7252e4154888d089e1cd439780c303ae51bc1b3891d125a0834104820b05821d2c0fa911121d6429c1a6830b869e0c2c186883a903b0824105929c8fef05a459f444f8ca614643cb844f0fee2232227c6530a321e5c231844f1295205e824905705c23e32406c8d306da24b2401c87f06da21d23fbc44b1109) (q (ReplayFast.packedGroup 6 0x5631897050112083400f800d002a01d40dd88e102820ad4275888c80eb0eac03a844c875721dc4718073113500563189705011206f414a801511b2238200ac0150c4215a431883ab0b4a01d41e745a5812a0da40de829510ee31f42d24631802a08242fe8630810b06f410682090dde021414b901521820bb4857480787b62f722d2c45911bd0cd61818fb686671d0c5da40f58662228a068c14b2ac90216106820b21de409417690f480df05ac199401581a20224106820910e200546c2887d066a03d4377401581a20054104800d0b4a21dc042806e8b4b0cbc36580d101ea02541b488710ae221f40a4820904d601ac40340d181ea022400a800d010e03422cbc149100d03460de820911c220342cb88b9113618bc135826703ea178c19780d108c222a22cbc095041a007c2cb800d11d640f481682ef1efe04ec0d381ab1df640e42d284212065169604a85a5070a5baa475c07311d626340a0848f0b12130489e48eb80e60bb41818fa50282123c2c4926b221d238610688ea901b082474a86cb11e11bbe106815da24240bc176910a81131bbc04481bd02ba0acc43b46ef8112057415a408982ba005400686ef0112203436088f08ddf21dc33e809506d223e447b87472e021f5442386ef0da21b4c476839311c123e638580948f2714843c9415d802a082400686c30d7e057247ac4e907b523c610480f891d73944a328e8491d3256421f894891cf13ac0a048e59f6a3e941768f7e91bf14a49ba48db8bfa09aa46cc2b318f90ad60de8295056a31f2318c63104d5235e2de869480cb019464748d382fe1b9ca54848906c523462948766919f21cc0d848cda0d60bbc82048cb81c2008a464c4572ae91e4e0b593530f2652ea463d3ef24a65cda3f8c6090b86174c935800700120f641ed840b08561fc445692850e821d3c38b4473822611ca034c59f0baa174c0348022918b1d0c97848c38e6a1c9c36648b182620cf40a588b1072d184e2fe83948be30e140db45ef8baa08242de86b924fe5c9430985aa8af717c42bd85ee8fbf175cb7f447788ee1f7a007c00f183122fe0078c50917b003c61c48bb801e515245bc00f174d03f600780fc916b003c4f84475801e11d20dfc00f037d22be00794a4915b003c5e347f1801e1fc20bec00f02f908660078218821f003c08748ab801e5c22453c00f2e3d229600792c09143003ca08489f801e4e9230bc00f0c2d227600796629133003c9e34897801e5cea44ac00f2e69224e00793be9123003cb0c488f801e5262445c00f28252226007960c8e53003c3944885801e57a2441c00f19d922060078cc090ff003c86b487b801e529a43cc00f201921d600792e290e7003ca17486f801e4ef2436c00f2631219e00788669017003c4054853801e214a42cc00f25a1213e007886c909b003c95d483b801e498241cc00f24c520b600792548047003c01145ab801e16aa189c7d70fa61f143e48312905749cc5d196df2e5520a669580a88ceb3bf4787448d8cea13ec246481d967640b2406c2091d2a08d4b6d480783e25b3a401c72f0cbd076e0ec81da84db07d413647bd8e8e1ef23e8c38127e11f3e1b48bb88f7708dc55147ab8072502215dc5a905751e5e01c8d668f1f19d4550478b8b7225c23bec4bf29dd1d960fc8806890707d4b8c417982f2120a201c63b0805000e0018c828de7000c69446cf800636a234bc00317f9194e0018df88c03000c6f94559800635222a0c0031add0ff60018cc886eb000c61a4353800637621a7c0031bdd0d360018dfe8697000c6e24349801e0a540de932c861f5b44b45430ba83e1fb20c8c1f103210aee3528eca831b0cf40c6429b86fa1f3a14ccd1718b5084e2988a968393176499b40f984a2404c81782451ca102560e48349012a03d60de82b72c8e06f204ac20b012a0a4c10980f5037a0824874909f053603e444882992b42115c9bd888c853302540c1860081f307d41048213213e082c874830f1a3602ac07c874b0426165c3a6897709d64d244af8941076a448a07cc1bd05320aec1a7829b069a084c04a80f506160d2c49080f926f625da1a5c45b0ef90aee106820b01ea4c6c1a4887f042606f4310892f0c5e0aec22d97028427084c1a4c35301290c5606c87b0861b150421742138392084a136c2b7073d084e04a80f526f60dac136820d041603d498d81bd10fe24bc49682b703ea18bc231934b254e0cc4109426d841a082c07a931b037a0a5414f836b10fe24bc49681f50c5e0c3423196b682bb021c1364095862a057404a830e82bb0c540ae86ce812b025418a81bd0392235415c82eb20610c56106820b01ea4c6c04a836b1191025604a831482bb007c006813a812b0ddc04a80f50ea64da4384815c8613165c2cf85fe812b083410580f526360254406830906da0dd2184c20d041603d498d8095101a1d340fc85590392194c1fe81bd0412232446a845706920d2c31782b921361e3c18496b68ca702541fe820d041603d498d81bd041220342ac81f90e9a072432988c9118a23541a5862f0572115cabc8829106a20e43ee86972bb64a92329c20d041603d498d8095101a07243a681f9037a0db4497862f0572213a04ac20b037a025446981c912ee0ae43a59679041a082c07a931b125a5a4c28785310a3e25644b786db104d025604a83fd0ca6) (ReplayFast.packedGroup 6 0x93475d4967a3923adc1f191c092c722742684961a0ce257e20a906292bb137c1eb4959862e53f24aad5cd1101254e17d906a92a3158411949378236008a40ec937103925364a68131026626024a6c98b025a266a4a5c62d18e9252617b82fb2079251e17b9036928720e4271493f915a141249dcde100b2021a49cc2f705f6424249bc303131924ce82a90bb046e4462498c2b713a903d619e80f4925f415c88e8237217924b611f824b203924ae4de82b3135524a61818fde924f199416b4925888e2a52491c2ff05ca460a0c0c6db03010eb61c483ad0491248617e82ff1f69247e48f82f705be3efa48fcfcf05d6457a48ec1770045246e31b95d4923316eca7449159e5244d4209913292274504b6c96ac818354ac2e180c08253053c094490d88ba4f72485c343287524262e993d6919b352c4668f84920f1fb4b7e4445888a241c4d58ad70fda324a483c45d088e26cc3f68adc888b2b6457b89b5088a1fb456f4287850e05ec9f148b9917209341278ee2920b018c02f81e4920716bc25195469203049c33c94ea8113198c04448ff8b5e49a22dac5b5267523b62e58c24919f233c476900b093a3fb2476c49109263fca467cfef201d22fe9f794fd06864a1a45cd03d22ae095474b485390a6008244dc10101fe077c0f24065862a0f62000c00100c917be00085ee8fbf00043ef488d8002233a3f8c0010fe11656000859490fb0004b9948738002309a42ec001191121660008c66906f000445f480b800227823fcc00128611fd6000927a88df000423747ef8002301a325c0010c951dce0008cde8edb0004b47475b80025cba3a1c00114891d0600097308e6f0004b92473180025c3a390c00124691c360009738828700040a146d180022fe2360c00119ed162e000858a8ce30004a8c466580024ff2324c001282d179e0009478824b00040924567800221ca2b2c00127fd158e00092e08ac3000498145578002202a268c00110b111ce000927e88e3000494243a780024a82182c00124e909d60009270849300043a041e58002079210bc32f18be344489b420595a22ac456b8ac70ff22b520efc001032649d209ac00100ca0f62066c59b0ce20cb4b0b939880fb016c13193968097166c2c985fe80531e7c3af8bf680030c14446876d2a0e158c1828369026a226c000802919c2314c3658c4710fa332c0258113093619941f280cd1972078c3f087e50fc6201441e875f08e611c434285e709a201f2066c88d0eda159c25c937116c61094662407d8e861b4444685570c921c82014c13500520c0c36583a6805322343b685610aca54d409a86cb0ac6311c014824f1a6900a62b186c1188e000464c81df2622078c3f1875f07c2012c973400183be158c2b2856700021cdc99887f52a5e01f462383a70e1a08ec025887d060600d471a86c126220e8c1f787731a6900062b1889b07520c14446876d0aca159c6708665197e033462987f52a5e126c0898c4717d221f41248001005208143f083a319721cc425c858f042d081602582050f5220dc3ad8c2d04ea0a3465047378ac631e41818dd48e1b158c604830317c51b062b18dbf060631ca182c3050ac71b0c09a43058ac633846cc82fd060a356464c811b111a1db425e94e11c1e31322b1c56319660c0c636888d0eda383c64b8c228ac722343b682ff0602314c707956d182912de01983b683bf22343b684672aba553c44d413591da04d46be81df1aba0bfc65741df91da32bc0ef88ed026a35f42b1888d0eda1584181955b18d1077e446870f0ed904d647683051a6e22343b681df0e6e1afc09a821106561fbc25b870d0b8219bc446876d0d2b12ec34a4305860a0b9c17288ed05d2338465786c1111a1db42b08563074e383c264885d18290c1647688b905de0c146ae86c31b310c1645c830511da0bbc6be888d0eda1c34a024305860a22e247bd64d026242aa182c12b058a0c1245cc2c511da22e447b8c69060b1b0c18248fd800e512a45cc8fd117232ca47ec8ed0d86357247dc331130d23c625e8cfa91db22343b685610ac623b447888fb19c20bd465981ab2ad523ee47688f105f20bc46cc88f7911a39743b648ed91da1afc09a48ed91da0cbc25b888d0eda23c438684bb0d7e0e9c17b82e1195619bc65448f191e2338417d8c5291e30bdc17c8c9891db0cbc39b81df04220cac446876d0ac2158c47684bd11e20be41788e771b3123c6476888d0eda338417a9557196523b6197888d0eda1fbc9ec8c1b19560b7465944b7896e23b463482f118d923b617b82fd1ab912de65784b718a523ae1208c9a91c70cec19e8a1491c300f409d48b9917236641728d5891bf17542ff48b985da0bfc69d489b8ac615941828e831136322a332c6630cca22e466848d98f4e1e5a45cd2e51955228eb138a8e81a307c4068489b9c120c0c6684305860a326462982ed18c50c161828d5905d63382446ce43111a226c6ed952b083e30c2000c04d009e000244dcda50836376a446c415083210446d5952b186d21f62d785b319c121de34e869b112521c61c485610ea61b743ef450389fa140a2fac61f021e17d444947678a221d9a406c53926d11bbe34c95928c630dbc96545a580124b32226c1f3025a14b4a3543cf8e8e14d40578190875714a4abd42b584d20232044c113093211c203ac4ab26ad))) (q (ReplayFast.packedGroup 6 0x41c6908d2b2b8a4f2c00788030c6a020414992730e8a27142858aa705060b4654092ca85070254141836305a220b240dcf6d2422105c8f94745812a07ec0da964510b6152a38ec291068a17f4083832f068a01ac1b4861310364d3c2b4968916d628cc3a2871d279223a40a4814b09ce245a40dc28d2dea34ac401861301061d541b485f510360e1c9d68367154606e4b6f96392951206e2b481fb25d221ec67184ed2c72516a0fccb6b0e8a218c40d81f914f629a453b8dad14f1028e051828898e731cc74990a9047640e260ad201182a47e4467495f950225ec4b4895f1a7136aeaca85509aaf477c83386e32395316e6ab91ed18b536a676a91f307de48826d3d47f2db622b4205485b90b605e247cd3450cbe3694af74751843a4c9a30bc5fd0ea2197c31a88c311f2185a59bc3e723251eb614b87ac8ac3084408882090eaa2cdc4018bcb1a3a1584366866f2b911a9e35382489b4b0844088805b2856241240ec12b1039368eb1982d29b4300cca8d4d9f8bd636769fc87969b3309448178e550482405263acc75041a0d9a3ddc6391fa1094612887bb049a092c7344d939a2a08dc6564d89a0a608dc85c4cc986b60b52497c0a5080d24b6497892d199135fe482822e817302cc05c802298e731cc73982371cc124a649490649afb490488a89491f5135e688b83df2231153e9c08d4d0a9e4e7a6b7c58b25d5058e0a581629acf0024527416382c60f143c0439da60a0e726b1c7472dcd35861f3906c9abf52a424486e69abb04442b04d5988ea53ba458c1f11161355e8f991ed1eb1352e20790349a931d549a24d3f859a0d12212c425224d34f620e8f269a772b6c56b852d14b134e675991c504aa418269bd0671d7209548ef40a983aa02a441d4a618a2214ac5304d0d8a52343269ac38b1076008c0f28123065905e6011952302f133c67809065083e419a5e9c17d17a52a1e5438cf11e0534b62078f689a5314b45424d2394b2285456d829b15ad165e51a8597165534763aa8bcb001e17043664ac3943e0ce45614ac186722b0268dc41f0822106c7a94adda7a2302a3fdcac3156e2bb456e843d0ff53466295852314b9345e578851f14c5085e10b948c9a1b14d45314d09884210746f84cf7806e3b92678ca872d9133b6b7291af083a3d12670c6392d95337e4488023024a220a66dcf25223a107488b4cd19e223bea665c89d0759332681b90a704724472662c38903c9050e020814299835a7c65fccbf07e20fb48ce4cbf9d4a0fac7574cb9a2920f5400384e724d932ce1c585ab0d521994ae44caf910e2b5a2e2c5c524d532aeb408af892bb00044ae81e499432604add873092f740c48968e8904aa25ea64dd72929f925ee818912d1d1244942d9802b12f53266818912f06063ea2649c66f001d323e8949123081e449a235caa708d5322e48a841d081e3caa634c32919061c9439a925a92fb0404634493992fa24e417c90049913199444a4c838d520ca263ec6cb04ed126e72383ed1c8e0f9c8f48fe70936479263cc6a90659318e631826698eb16ac9d6887a98e70934120901e95972b2c3698af898db181c3fa4c6981fe09d44164a03826204cc5014c6798120d9a631c5d50e4103f607e8c0b02491b8637086e51169301e1c48249074f0e9c6034c618dc20d9a62fc8fd28bd316e2078f6698a7187436686a10465229605988a498a3294c0968aa88dcf1b9ca0042998532560cac4907e92ef00444bb4c4da6e609aa623d2870d69200e3918802941756445058a48988b24141154c4183f606c2383c5610e411bfe37f870698731aa41244c3780be08c2455c011115530d682f903f05de3e0a611cc231c4e0fbc7b04c318aaa15442548a3e985f4d3c56b4c2d80f64bd4a6a49a7934e260a613c639052a06f41c68755113a09224d3c339134d308e7a88f5b07d2389260dd67b13ad306624f88ce982b233c25192009813181c603c6e10b5522ae00388aa8d4f2d2435385aa97fb3e2425883eb18512fe64248bf798765ba4181958297d307cc38e4be3917a230a5e3c38d0fbe4b225dcc49909463dca5dac12525f12ece7768ef7092e3bca383c70704912e9e3ef83d88d531aa435285aa974718441244b9d8c0e2d1a4bbc01902b11926324819f032a25da5b6c6fd0e0a09225a3c6b70d9209224b3c967168e3ad41ef8eb2968f0f9c1f691bc9677463475183ed23112cb60e881e102152ae608581e12d51027e04f80e4954720b443d80a893eb27d4b6991d907c24722550c095111e0d9254bce79152e378c73d4a9787c20f8c74043e5952e3aec1f28eb6952f2a5c8e683e723b12a5e54b83e587ca0fc475a4975913a1b3200ec01d12ea46f254bc3e923912a568c4918b081e463253fc5e1109927c64f88f4c948b0294a914a418d421b324f8c0f101da3ada4f0c21102221994190885d0b5527162a88555115a56b24b5d1d312d647024dec2110222079441d8720933708c4450883b03c922ae00988aa931b1d340c8498789ce1ad24c0c72d0e461b324bfd57112fe39641f8907692ff0fac1f68e628347068c0cc81e48b17162c94f854a92fb24e47c6497b87d24a2a4bcc05d2e6e336a4bbc15903c925d68e683ef1d6925ce8c883031f8d25ae8e9896a92e30e3415185d512c525be16885aa925324a48ed496ba3ae10548e84969849e) (q (ReplayFast.packedGroup 6 0x8343544ac19aea2262551d34704e129f66768a7d083e3cf200dc621003605342fe8aa304e217f43aa814d020223e647c8268945f0cf41988a2e94570cc419e8a2a9547041c00d814d0bfa1d8c43b8e0310ee184c3aa95c50bea1a24551401b8c42006a2a8c0950aa20d9254ac12303c924b60888245047e2fb22bdc1111a2a09045f841db9a7655ec56b401b8af617e42f987550036053430c865b052202542d581db165a1cdc49641db8af6006c9a386190522025454a81010bf21d5432d88b70be602f42a78d5b03b625ac1c783b0952b006c2bd86190bf21d5432d8291012a332c00d81010af60a449a380bd029a153c6ad8a811529006e00d810692672b0450c401b8af6006c04a86190cb61974690814d112a1afc496c665247d08e60888239047e328a19bc341066e28b2280cd93022113fe4968b0f07be24ca00dc14d0af6186430f865b0cba006c2d194e716a213fc1c98b531a563484ae28501070d2d4e46e8cca9037316c40d4501a50617cc32e865b0c3e18642d1932706fe1b4446e8893116e1cdc3ad8471115a4bcc102850108a224e21c9c39312592d462f98d210c3e18645f98d4d1b4e2f3c2384393950e092c645401b8af6539c32e865b0c3e18640a68b511996006c1c9840b13392d462bd861929ce0e1c0a692e917b62672587cd89222d15ee2bd8b0f168b0534148828f012a2f2c3aa86cd25b23472587cb0f020d2cce52c837b15b52c3e2bd8b0f029a4d7ca6182470c3e18643aa88dd12ea2ccc5a248dd866223720bdc01902f6559a5a7c7550d992c3ea6d947f161d2d1604a88031a56043c337836296670a345994b3994b255d456b4b338c3e1d540a68bcb100634ac32f86cd06ce4b6caf682d694d34b2c28795ea90a351244284a3794d228da597d117083a3c92587c619029a26742048d4d07ba336a53ecced233515ee3aa814d0c32187c53e80bd016a0a4404a857b12e92c16198833d142115ee04a87550cbe043c31b95fb0d122a042bd4aa3995231c4276859b19ba138a53ec755029a4d145e58803020e1b3453e838728fe543a53ecd2b1a42571408386190da24ba49798bdb188212ec64f9674829b18840a6450b86ee0dac53e414d8a1605341a286cb15431d640ff94af017602d405e9715100623e431b8291012a09ac04080ff112211da534c2b306f60db45824a37856629a41b78a729147228c4fa8299122628dcb5f824f046e300c1ef90da946f5bb4533496fad7e2fd42078c029147296453588a305665b1a431c5310a6a2eb2285c6cb0a151fee0bb886e803b582c00e8a8b03d6218a285c7fb029a0a3c14888030a162a84a1583648a170534148850b017a582c06087fb015659fc43189f52d32236665296f48ff71b2c3fd4865ab4a25ba431cb8716962a2c3a3949490c31d1c0f593a28ff7200c0a6828f26ee0a4404a861f016a02f42858755001e197c31b95fb06c2582c2bd84e701825854141457b8aaa4f444b543619a7e0d82141c9f5161e2b5c1598c8e829b1fecb8d84f1020e34ac06986cb2e2a200c31a814d012a224c1a282930506543a0a6c7fb020e13c469586190c3e0a341a293cb04ca5c54401863518ea05341c344778c3e17d444281790aa5053630f87fb09e21864083834504ca200c9e5828d1a565c5431a8c75194a52bcb6a86c306d2143ca138759065e35a4af181ab09d215ec16a814d18760a6418196e910c210f45c78b9717362d4c23b8b3890c31a0c21e8a3d0deb2d4453d414d86e605345a78b33170611dc5be414d8e8e1bd443088650fba51f4515814d146d15ee11a864717fa3e242588c290af6107442288d90ce91fee3fd8095068a187c4318a790e5e041c4368aa11a560a0a431c1070ff6142c431960b068a17f403594db138a5bd465289f490c71fec1a286b70eaa218c0834a7b83e20de421b48638c3e07ec9c0809504be0204041888b05264c9c10c964510c633ec2768ce310d91fee3fd810692df2e1c23584368ff725bc146834504be09941b483870d6e184c3fd96f50e5e3294ae28d2b274d1fee285806b138a1adc36194db0c3e13b471b8a7b0ff623841e981b909991fee3aa801f2bda1fea53dc50b138a1b0cb3f832f266a0f4c162829918760c0cb748a3302c21e043c287c30fae4b4c5a2944f176d27165c38a391ac62a2a4b7c34529b61864132806b06d2142c19781fb06fe4e04361896f09ce38dc9748bdb138a0a6461d830314f60bb4b7481ab28ae45f48bc841522dd29ee51981f102c21e043c287c30fae4b4c5a28bb72be22d7a4e2cb4b2d1a271253cd6f5068927165c38b2f297a2de24b7c6b70d8607ec9c0837f068a536c13283690a160cbc2768745122e5bd465295c51a56138c4b794e3188125be0d58bfc922f0b4c67182d48e8b2e1c5b88b4b2d1a1b4c34187448ff710ec60345018ff62b5a0edc9c50a02076a21bc747086d1c765c38a8b19861c72474cbad06de2d523a2c747260a4b4a38eca8b27c22d2a285c6210a151546142896f06c5142e3a2828f0c3e02f438e8095068a17f4361891704d6326c6a68d5b0a15140628085508a1717f41358c9b0ad250ac40183651b56142c4744917817602d4040810101fe5bd439e8cde91d32a9c5408d571d71218e30c80951116479c0da96451ade38144784745868a17f430f871d012a15a419786132dea) (ReplayFast.packedGroup 6 0x300e0f282a11bc12fd624b914a97db016402d8de1048e50fa10dc5990b2217fa067c0cf0682086a293c5270a4a2a3a5dbd6c11ce92e6e0198cf6972f00c401a8eec97272dcc15f8ad2970705cc051448da2aa12347d7493f927e35125bed5210c0635125b5c73516a31cbc33d8728957f44bc7d484a322452abe97c8fae927f180c9fa433985722abc19c8a0e88f311e449f4a17942e0ce455f493385722aea19bc33712650efe2e184c1077d2d162748554959307ec2b3492595920dbc575448da9e61f7c26b848c8ce719cc545892515512d0698e89e8961f07440d74a37946e44ea570c72908712b5643a82ae95431b74a874a9f81d621fa538d6ef056629c251bd0a1047a40ca4d2c6a915811b562d086d492f7003c046496f92de0bf41728fc292df45ac1758fe285cf410c7c382e720c125564aa896f20ea1064781496f882a105c78549559e0a41bc21090848d631ac4496c85d08e9240e0e681ae875b1d541d648eb809a23aa414c0d3105123e60f888f88433025410c48638a56218a01bc0371205231632d895490a7181c42940cd8cf2033245dc51d118921e6a5c88ba8caf1d2c32b486792be21e22bdc95f10cd1406496857a847308e428049698cee33220f6c1ed25610a1e06d8286901b1d4c406495fab720052495c2111ab924562078ddc887f10fc5a048f98c5e2e4a3f7c0110fdd228e0f895648caf179432b48899f4e40bc1819120910b432c86484131e29218630f800f002a224c43685e090b72a7c4318a9a8ea3322c48a9145082e3cb237aca0d0a5614a41a08a668c670bf417f8fd68aa3008c0bbc1770aa1153e14b89a48727304c1c94477a27a40cc1818faa886f24e4a5a4393935e0adc55941e7a32e3f3c25191b282a735e488e414d847e3e6a03ec2bd1255003e310800f295e143c0ff875907265c54401873d0c6e18d4319861f018201f4083810b2856571c9e096a9017a02ec14780d518ea02545ee810f10b6154c44282c511120534550821702a501f600783930c3e5c5431986350c6e200ca57875903ce02f405d80b50522025403e8aa10102222423b407d801e0e4c0f38291017a02acb8a86372db2030431a94af0a1e5c6c0ff934300fa05345a2824711462a044fa8adb10c22b1a03ec00f2e3607fc1c997150c6a4d0c30f875903ce0a4404a810f0c6618dc95980ff016a02ec05e96d901822f2ca57850f00fa0b3499a82c50cde2c3c0a9896f150232620f3c00f072607fc3ac81e7086e053447c4437801e13c4069861f0eb21d44106810f059e20b20f3c00f07265c5431984f117b6015c31b96d90182187c31a8803179652bc287971b03fe1d6432391532db6022c0878025086e05340f34437ab8a34ac073832d1bc20b34ade866f065e1fcc2868a87086e153c8a08c3b0b6e083c3d0879f0f7e1d7c16186f51a8634942f446f5887a285c37a8ae08a9f2b545638adb2cf62b421c9c00f295e13ac2f986b30bf20e4c9e08b2d020e025423880bd115a154a1c9c00f018217e435985f309d617f4a5796db2dc60e4c05580bd2462154c60588ad08e10e4e2fe800f03fe153ca3f95230d965c6c2f993430d66196c0608393064e079e4ce81e71609231e3a3818c8727003c3ac820d1126199463280ab1a41079e1c9899c82a72b6c5638a59142a50340f3407da79e34d2007c621001d00760b4946680370bfc174904a801f25ec30c815300361a84007875500fa039c32380c11006197c9e09345020e50acae3863706c602ac05e92b304ee0cb4463832f003a2d444b4895f146d25ee0a9801b0d42003c03e93cf1032006c3508755001e01f432f95c519c20cb20a9c01b00fa25ec0a995c7103257125afc33d0676287a4bdc01b001e31f24b4c97b12d2395c12d9068884b44942129128946f28dc98e4b53865235d441d4acb990608241924561a252419412791d8892b346c62d4283892a30648fe4205802208ba007c01b0716186400786370eaa07e432f400f801e006c1c5861903f208141479377016a083405d883b0c3e1aa403e85610655003e00d838b0c32003c0fcc755041a196c644400f840a02ec05e801b2aaa0c5c1978d5b05220a3c9bb807d0c3e083430c86a90c42003c401859b0cf20b34337888903f250ac5408dab159507e602e9425269213b4266850f16a25afc0fc8a8105052d466918b0f950227d2565d34912d528ce32d865d0baa32ca102c619041a006c1c582050c6e1d5433288950cbd081600d820514661864106861f0d52324c5a74a338c3e083430c86a90716196c32e86652b8a224c2ea832a86bb415c2c491968633093c8d842058c3e006c10686190d520e2c10288950cee11c2102c20500360c5c993861f020e1d54106807d003651fc149950f06ba0b34436870c840b041c03e947f2a465b8ca6d836900361d5418b932706320cbc30f8621041a0e2c695800f1006197c33c82cd0cde5b64286838703f61b4444692f30a1e081421bd6bf12de322a102c205053230ec18196e9146611440f88af9159610da03ec01b068601f244cc6792a624a623a8d5c51796585a03ec01b0c32187c03e80bb016a0a4415d809511261aa4112889880fb006c083875100fa1d8c58782251126187c30c86a92b8a31a43378e02961f187c30c8751020e01f43b186a92b8a0caa03ec61f0c3201f4ae283250656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c2bc819909d601748a0808d001e00dc40c806b068a4f3c44c8faf16e62a145d18a3482a700dc046881900ba03fc01d953f2db602f40a988890d96003c02585bb0b0d22260a9808d006e206402e800f11120a6451b924517da114c6b74a37806e206402e808d02a6222414c86c31876003c51b8d629977023401b803b2a7e2b5251bd6d108a251cc5924889811a00dc007803b2a7e32ea0a9c037011a040440c8563011a00dc40c805900ba003c01d953f2dc628dc02586cb0d7e378416b888902a634ec2298a3091134bdc4444a37801e450451b8de1048e4bdcb6e8cae946f450405e800f065e1b0c68d96dd146e003c055841b263a2e14545830f0e960c2cb49817f169532ee5888ad5851e497a2c3cae115aa29c4159833d025a161c7e74bd7812a069c5eb4c75865e378419b4c159f5244bc177910c888b11147bf4a958b1240ba514cc65023d0aceb5c82bf056628a2467d367176d047e08f8a94894318d42f04283982a233c250828298331bdc495884e97e728645748a5d17471d2cb734b938262034201fc8e3007d2cbe39c872b0d992ad60ba8ab4958b408c8154ab58a7e3102534c2971ef5294671c824f2a1908a6114843a92f716cc9fd820e92333e2c84482ef208d2396127858891bb21745d146d18c1a1012281d6230cde048c08f8cc505a911a62348888829b183420540cfa06216248914037a9b600da01fca93172500de01b80cf011a348469595c5007e1afc3688938819f05343048037065e25ec28183dd007e21a406795c511ba2fca0e9c74f0d9900de01b897b029a02340e98bf2819f169460c9522806f140c1ee803f029a25ec30488e5068a1b0c0468bdb021207ec48c9071211e3c1c848907b0842423499a8f8d006e1f8c3af82ef29aa033c824491992f600fc28183dd029a182447286c3011a571469583450716246461d86d11ac524664bd850307ba0534588947317e523968d8919720ae4914676824f179216248d9848f0946125c7e794e32359140e01f90370a063cb40a6897b2d8a18248a68bc90cd30be48a84503811a05343048bdb021207ec01f8f2d2d8a453481b911d0d864cd466440cf862e5afa01fd4db12f6053401f85030cd2182401080cf03a60232067c0cf2a46390440685a48cd329f466d89190e1e0a4c93981d31831140e0a6808d0a06509c27880d32a45140e334850307ba0234ae2803f12f62394a3987ed164a294422b8a3091cb19a44bd80ce8cd3140c046803f029a25ec0358a7d0a1e18245e88bdb09e204240fd8bd50c9a093c5108af70cd21d346ab4503811a00fc0a6897b165e31d4304850317b6094c27896dd08a22d7a46ed4730fda18fc52888c311ba213a281cefb083a40ca246ca35025a2a120e9c5bb2d6a5bc43f6408ba05e3e9c175910a807f05340e98ab5007e53241dd94ed0956022c046947f0b22015c5628cc30815074e0a6897b068a1adc364838b0c1a023456288e503a60f74a398b1108a22c920e9c08d029a0d141c586b70d92183456295c51a5622cc0fd96db28fe5b8c534840b11ca1b2c4bd81d30fda51cc8a096cb19765b720e9c6c3158602341a2838b0d921b2c19796cd168e140c36d848d03a532ee668841d146d30661ee9473053d2e8e34796348c1b18345d14ac395864552167c2cf06592f36afd8c1891cb13c45e68bda891b25ec2468c6f0bca2392534c38b14d12f363068611168d2b0e27c8fae92933d5420c91ea8f1f0b4c61444699292112e7bf82f91f691116180903c829b25ec56183dd088a023436594e71a4234acae296210d7e1b444ce84372b8a348447186bf0d8a16ecb5a85ff0fea17546f08a310896111c27484eb26d2285c3c7814d066d111656183dd12f611a41978cbb007e532c045953f011a5b8c4618057179a039c94884f1088a24e265dc08d1a4234acae286d108d2238c56183dd053232ec6b7c2f72dd132ee561846907ba238c14c824b011a58844bd8c9a90d30964125908e88d3536c4ce86c312f62b0c1ee808d1a4234acae286d110d211a25fbc1fb197511a65fb84689ac70c0cb74486990d22672368d6e30da20232434c6c3068a58846b184f101ae2c444348c9a9ac70d14b6888692db9357617482ff2091355e0b081f3267d11a61a28c29062e568c5438885181e2e5c2348d4d8b66547a6a1d1e318b73d7c20b9204981f47d462d921290d321a45438317181d34ee7d6903705d64442225c33b0895251e4a38fac9587536c3a846d1a5e61b4447048e591ca40ea534d54115860cb2246d6e3091a2dd45b88a3505360de45348a849a7338dca78863f062934d65c896349a4757345a34d1b999240da67dc3031f5933dea55829299c30a5c2c14ac989a22db404a4ac3807a2b24aaa444b9462285c2258ac299bf1a3426843198632415a3f9c435086651cc0e781dd0fe533267d6830322a123967d9830322ad1af61c586a110b91ac635e86b0903b20744724cc39a5651c421c4cb38c4625d25cbc039172d327e2958a8e9937114c21e8ade9927086c0104c8ba192433c20c8f1499131d3c4ba4b2b96e628d458488f91655320e273855498fb1d3c3884c39871630e219cc339287d31d689d8f31083a453a638cc4b16f9316e20b8f6e8c2b185414486032a413066419824894e329c415f96ee910b221478d841721b9304eafd8bb10491) (ReplayFast.packedGroup 6 0x4ccc9919009092e3fc22f5d3e5241e47a41f492028acb22b428644b5876a0e4a224cbb317723d5c7ae436f86be2a020edcb3303b50a1614282fb05c63ee2142cfe505c245b2122c565050a091219bc9f101e203cc71143259e4e44a40778e88848b15945d1423f847e358472c423f87be0fb472d41b382361d0a050c0a1036609bc11f87590cbe18dc12289a884bb13a41eb424589d2585211fc0a104de003c660825d01c2028412e8cc104de3312070c5db135501b60368e011c19028613381b3014213ac19281b3001e00543ac865b014217cc30c84eb09d216ec66586210fea07e44568d8501c24bdc19b823f076a09144d3807308aa3b02050c1b30b76196c3ac800f002a17cc1b797110c3222dc12484e9115a03844ce8a4f1066028421c40e1838a0f6c00880e1149e1ec21b7c5f3036616ec32d8759001e00546cc84b50c4218644498291051e332c94e8449072601f41da8b3b17aa0dba224c759001e345488b85eb205e1afc2248588896b36640d9800f091e59541488621051e4a7454a85eb1676260c5e8845500e63aaa224c74104b22a4a192c38b00a20cdc1da92f684b302dc6ba808f033a15e2122ca231422284c50e84b5143506ce00780150eaa0914224826f0c3e188430c8975064a0cec1c58d851bc219bc0e681dd10da32a44ef81450e1a130c25d835b0366096419e898284b32d7c12b82590dea3b7a192c24510a2186400780150eaa187c4ba826f0cbe330468e8637064a19bc37c8291246d2f862768ba709c511261228755001e00542248d850d421b343378d1c889309141378647067621449f6844893532f74471463186f22be21e8c3d109d90e763a3839c86df26dc1b789a88c07180c2a54245848a0e2c6c28de10d42053c32d85018eaa003c00a83ad0e8509162fe800f048a014419d86bf1af6140417f8cac848b17e42fe8755001e0054318833b17c2196c31086190522332c1224be18bfa0cec318829119b518c635f85fd0eaa003c00a833b0cb618c46cc8be1253a182c44a828f1af12f862fe800f00fa18640fc8327249d18c632d85f90be6003c00a91150bd61acc56483ad13f51406280838d1a2a2fc403e83ed1aae35ba122c5db001e2f844db89a9136614a4318423f9d1a091412b823f1ce20f7c7374d8989ae58526bfc3df1d9d33160078647051e112494e807c8bd7445c2f58e868893445c84e911f205e11242e58d9e97c32f846bf841d198935fe71082411e2535e6b88899d0cca31c60538c709aeb06a49d84d6fa69e26ca5ead19701e63a925e8c99306f626da2f5c3ed223901b68ce806d1d490c9e22a845113650c9612e864717aa2f442d985eb1b1a083a054c327064a1aa40ee8609015117ae3cf875f0bd6172c85c90bd083a3c4a6b6c0a103c9358e22c8886997b0ba41808fb688f711ec6774a0fa9ee08ba349c68b0d2616aa4c1ca0f130501f603e8cbc9aaf01cc5074a95997a2a5488b4d3b8e82121254fc639153d34b669682f905c6394a696cea105be3992676d15b20a60bb48cf4ceb85160d8a142c2850b550916122823f04ae39b2122ce8b048a428265eccbd1355283e15b8a0e99a318e443c4cc59d56090485e4be1a22e3a9412090b8935b001c1ed433b86762c1237cc9ad17c226ca0f4c74b03d1132626486f908e5330e4d58ad109ee2b6265dc92b1afd0caeb9b832a98eb16248c44a7194e2457a0f6d3b703d9094621c80e1272d03e607c8d9904a250d22edd2df2ce64472195d52507aa33ac2ed832a8563190c1584bf39356116456b4bed81de26aa158c0e305612e8e9f985aa958b57249774a8f83e24a9a4b6c04f12d929f617f918c94e346cc1769056946f24149cb48d78d721ab4268873711ad1be633586f911ad285e03b8e8692e725cc82849df823e0b624a4ca7d19da465a219c72908650db654d836d16a924be6d78ac505d60c0c87949038d42240a483d17322de0f848bf490390ea08a2467cadb06de2b1a466c37906ee2a3a3c9ca8b16fe1e4c5c3489988ae14a45c4467386ee19ca40dcb7506f62a1240cc2ff2cd5125684a9072834b125440d81a512911f3e220845b13bd161e42e80208427084c54d44ff82fa24ba114c22909a1111e17f82e522e10ce63e788cc85671074696424792de41a211cd1bf2382104c7a541a588423d8a0cdc1d5120500fe0d2819b03c900de01b881900ba023401d803f0e7a241c1c5838d001e091c58881990472326c19c8d6c848f00dc40c805d011a00ec01f873d120e0e2c0078d27033208e468a92f7287e111c50b419998b200fe01b881900b2023401d889b007d059e22884532d05054e2288f98807f00dca95803e80931d5ca9b8578807f00dc04681011032158c07f800f02a613a4275804900961b2c35f8bb5006e00eca9f881900b2378404681010eae15e40cc84eb00ba003c0358469007e059c51884531271059e27f8a9317e5012601b808d020220642b181530eae15e40cc850f09d6059c02c805d009203fc007803b2a7e02ac03582b31bc2091c2c39141053249145f68c751112326c1da96e923ea432c01a85b31a4a0ae43484587a5ee285452c936715a50ace046803702a60cbc08088190ac61d5c2bc81990a1e13ac0b3800f015601ac2c38cbb0566233c5384889886a1fb431d858c8b0f023401b81530d6e1b0c08088190ac6)) (q (ReplayFast.packedGroup 6 0x8cc1b2872f26f912be4668041266a5554464801b083634da1fdcc770d6234d208cc8cd18ee53dc2b08dcc81270cbc59c8a9900fe0fec08c831701265424a15949e82330a44361931b0a160ce4148931f011e4cd425784c30232006c09f864887f70a449ad83fb062e1b0c36483450442357499a86730df10fee9ad861b05220254197931b07f602d405d937d0ce6176450e869311912ce61358e951671024e19794f71b76024c1fd4b41964e40e2580d5ff017621bc0be81250a9a0a0c6cc82b916012c9e17f858922792a6603f8291012a0cbc59380b501762a645a08c2d1862542c04784ed0d860d0c41c94fd09c61de419c4c3180fe0a4454c832f168230b411a8b27091e1b0c618942b25da033cafc92cb0a1e133494c833898634c7c25e84af023204fca7d896a985b0d1458886c3062e0eba5a0c26b1d2a5b746174b39adba2ce254cc07f164e02ec05a861b0c460a4404a832f26b6497c9be85d9143a1a4c6d68ba10a1e36f4965830e943b188c04a8875143a087c3618178943b188c04a8875068a1b0c113817884272a6450e8212964f01fc148832f0ac227cc894912308362e2a544d031225a3a248928d91009e54122b0c29526b648f46ad856120ca43dc75b91d923a200ac2d9933880ff041c03f4a5786d6295a324c5110a562a22279cb27177d11ae0dd8f890962305c12d804f185905ee23584f280ff1b0c149836902f60cbc3248c31168209ac6b089f326b648f4b9b8c29120212546c684491c8e2e3c371807f02623fd2618c64905260da40bd808f070a0dfc4f9832f26b648f49a78744968330c414f464982f60cbc6a08d1b1b82143c6d3823504d6207423b89011f5e2d04324858901de39426d3c32f103a35846d38faf12023a526e0c32f22aa35826a0c17b011e0a4c0d58dd098634d6c6e34c138daa379a0bcc6d71b5a05e42a64ba1a6b65cdc2bd96c3055129fe457884d0cf5265e53f86fb0cf622bc394843a914f36b4415d72d0349192677d85891e5105ee361817a865b506c196417b932e0cbc36a829302f620ac1bf864913e6248c62b881c9057265c36a829302f60cbc1c38201105627cc4918dc1062e2072415c293132e1b540bd8649897a37520bdc369002a4d6c6e3923d04d6087c10e84e70d921adc0bd837f18ae30a41c688a70c9105ee9ad83691b8e09ac10e838d070e20ac6a08c31174205ec609482ba6b612f425794a9105606926a0c4cd0372375a4cbc0150c46186c6a0868b0e121bdc3808693125615ec6ea45f18a9217c21fdc9970a160fecaff4d419a820a4c3878381099a4a646ebcdd726b627cc40e4dd7a47a30a26eac9f31ba3373c9b7914c9b9f5b14794841b1e593506257832f05260da437e870507020e1447e86b71a8227cc491892b1b9b08cc1a1822e92473a5413589229a8300549ad846f1b8e22bc1a194570cf506be0eb81cf035d0b3e6a082ce90cb0844088479384d60d0c39044f3acfe55ec5c3879315162dfc51c886509e6362a6e3ccc3247a371676b9037229e09547484dc193e60e2463b82330e4200440bf8a4f0ea10b3e2bd82a903ba0b3c1a447e397120dec54644b79a6e111c25b9069202e41ac3f1875f11fd36fe76483f1240536f68ec8eb720ca1b8c8e44db58b76237a0edc1db119a39aa6d3c9ab15b2118c56b498393061332465cda70491037606e88ca92475b74491405f80be10e26d9c095085e04e44504db18856390253bc36b14ed36be91291f707de3b62223c589088e34da6d6c7271bc9345e5308d16888f16242234dab9e0216247a54d99910e142a6c7c7251b9d35e68108e4097a324ac457462f883a34da1ccc62f07310b964648a8717a208e417f82e497a310742078d7893532f444d4830322612f466c78f4e919323248b342b185622f425ffc1a1032e0792286c6fb10b215345ff850c9247438c6574915950e36642c482fd05fe3fca172c2e5124624548b84ce5801233926d3c92b0c892cae5b98b2b1b3f116c4e941e9950a2dcc58481e913a532c602885891961366654385890471364e63b94e90ac92e2e98e8b8a9b1b47d490e8497244935ee8f784131eb535e648a8f648d23172c3484d6196e22dcc1fd89d29abb02543118d57909a1c4269bd06122ca0bb48e34a7f812a188c53f483ba3821624832432d90760cb266dce41034929fe388872f14fd2dbe40d8b6e99971c8cb284b8f8f1616dc2d9920293db277422d8b8889ef2ebc5c784f713d9311617282ff1d4209548c34abd957a285456c88f915612dbe6228b75150a14845b74cc58e824bfa622cd3720ce16248e14bd5a4562f52602c5310a5e299a5ead1fb0926480a5e8ce6b19852ee691691ff092e489a5d9cdd123c12e8e76e8ec309263b225acc37906d62d62109ca99042501c651a8ad300e2274a59dc1f10c5e5ada54ad1ff1eea105c90c4a1d8a2e14c45524a1ba436488c24b91f29427124c8f84779acba301494c401b80361de2508cc0528c127c6b578cc293bf02bc07b49a99dd6105c7ee49a78daa154c60282d4896f1e2c25b498383720ce2019c0331e0d23266ae962a8037006c84b82e52309214639687350e721a9a40ccb7316e22324542470d949e15340d246f99252206484883011f1908b6a9181a4845700fc2aa4181845a24ac36e8211022208b41158c451256004400981808deb) (q (ReplayFast.packedGroup 6 0x46440e81950f2507a64f984eb03d2023c14e89011f5d08a60c086d5032e0a34148807f043a0a9c3ab822906fe07f462b857903562072114c4e909d64d6c1c382291ba10a9e0cb828d26b6060463b821f07b2087436a807f065e0a9c1bf81fd09d61d5c2748d690af212141b981ab0ce50a9e146935b043a0a441c384eb09d208a46af8cda845315dc2a982290dce240451f429d811e2072114d52312ee21ca0daca490582262a0cbc197030201fc19781b5051e09ac74a822903fe02f492f8c771622151c56c8b3308822ae45444229832e09ac1148e95065e1922114c197036a3a54135828f03020aa415581d70e5e0d9446782b0836b041c0da8197065e0d840da8197052609fc2ab41b584d6065e0cb8181104a084408883fa832f065c0c0807f045206d40ff8c77268506d6114819703020cbc14f8345062e0a7414782a703690a7614f829304e60ba414e42598bce0a22114c197030201fc11a822903fe041c05e8c77119a042c6d280d90466356c18b83391a6e4cd40478961091e111a114c197042204440c0807f045207f412c828f18ee27cc1538119062e05cc39042a79b0227ec1d7425980fe08a40cb829310ae54844f98750845308d40cb818113e623340ddd031225e033c181848f011e3ea20dacc77141d028e0da92eb0145065e361819700fe08a43ab84eb068a0c5c9b081ba8453065c0c0807f0aea15dc36384eb0d6e12bc1a2831d062e08a41498259067108a613e822913f63052114c211022209f413f82a3054209245ff81e504ea333a0cbc2110222060441283fb00fe08743ab8181032e13ac1149361011e06ec3bc8a1105062dba114c07f043a1d5c108811103021adc42e84eb051e09f4151887d168e06ec42b86d50dd106ee0478338832f01fc10e8757043e08d40c084eb09d215dc35a86c7032e0a4c12c86d503761314242822916ea0de434942298ce63eba0ddc9a70671065e108811104fa0a8c150887d0672023c0cb880a830301fc31181bb03020a44146870f0e160e141a284eb011e011c1148e95059e2b4c588882284530d1418b8107095e20720c0c1bb00fe1d4c30d8623065e13ac361937b030208a458882a716224dec2bb8361020e042c06c942b051e356c74a8c8f25da5aba1b0ce950c9108a603f86230c3606ec0c086c30ea608a41c88578845301fc36386230c3606ec0c0945126f60d141c586b7012a1bec42c88750c5e09f41b04181a6f61adc36184eb09d20d1404a8753062e08a45888181054f4da441181e884531ad41c584eb012a08a4481872f054e36b433d85390aee1db2324cad90a8e116c4d5462f9d2a27c20c0d3ef042204449bd87530aee1bec0c08cbb0d52075c2c68435119512be25782bd057e276a2a3cb11142a2b6459d8ab088d74d6ca908840872336b45f341bb80fe1d4c30d862307220a44146870f0e161bf41c2826b12560824457864904d60844088820906d24d6c5d084eb12c6023c3138e1d020e06ec4e98b630ffa2dca0ddc823050619e461481bb01e611aa1c8c07f0c5e0e44361937b04d61d4c2a393691aba1c446dd965f044a4cbc19c4547a6f609ac10881110ea615dc37d892b06861e4c4a8942b29ed0e46317826b042204441478095046a186c311807f26b62e84110884d09d613a4361896318fa0a9c28785470a7215dc99a86c70eda0e4468d8faf15060ddc34943918ce628d43498a8507220632339c4950dea391c37186730c9a54a2339d20b06063fd2324c1071ba918be317807f04d61b0c14987530c36041c9bd89f30c92089418b8d5d266a2072324c9f326f653f427586b71656208c10881110ea614e42bb86fb2a421c1c4f788ca8c5f0e3430d862304d618541494561851e041a03fc07f051e041c2b046158416088415189628a4714c42918a8a8ac301fc147828d04e60cbc2b0862f053a185474a42e9875e311481682e920790a7656c89ab053a2ac2317c56100fe0a3c146826b0c2b18bc4f9860b065e1b54b1a87511b9e029c30a831724ae2e2c68d462f93e60a3c1468dd10ea21c2437d8703014e548430a877f125614f418b81e904664a24561456180fe09f431786490ac219cc27386b513f651cc6e34673865e19ca324c62f00fe09fc1c6860b051e0a341058623113a1b0c2ab82a30c9221642ef9473114d18be03f827d071a182c147828d046a09ac11082a30c9218ba349cb7313a60b04067462f93f60cbc36a963518ae19cc247883b0c5e36aa339c9fb0e8a19cc29192ca8ce72dd45b989d30a5236e2324c60b0416188c4b145619d2a51444678dc68aaf3a5462584af0ea111de135834329f90eae10881110b3655bc3ad430f97fe4a22091cb7116e6115c0914193861e115caee412396ea2dc440d83aa81270b04598407f80fe0a4404a832f012602f42b08211024604441fd819303b64d6c4f98d1b1716106c23b419385220254108811102460fec05e832f0aae06a40c9811d023604dc1af8d6113f62ecc29187448ac309ac74a8923095f26ac1608ad882474bf405e829102461b0c0ed935b13e6046440e41dba47a1be2091c2110222188c14885570352047408b81372a1613b43618c7d10d6138a08cc3172a11024e03f8291065e024c08c826b1d2a5b740ed411981261b5463b807f05220254108811107f612bc08c8339062e53ac62b80130246) (ReplayFast.packedGroup 6 0x1b6c0ed84e71a720d84152d4fb0525076e04a84ed07a2137cb688707017a040407f889b12ba2c044944179802a037403f806b065e0664904823504be05e415283430d8613a427582db26f6450414c8c3b1bd2023c0ed89c1139659340a5869905da07c43c341db85322e3c5cb820f0f4620f461d87270e6a188c3758c4b10ea30fc33081db0d0a1c3c17483d285b7175ca7842a582f201fc0cc80dd190a0d0c36182a5053230ec18182ff05da5ba44fa8907007a0e14aaa42a58e6a0054311805d0bae021ca79800b007a29fc16983810df105e603f819904be037400a861b0c4605e444e83430d8613a427582a50f260e340288c7b076a42aa152d20900ba037ca789365010e166c43882a5001600f416d92f9050642ac40e417980fe066412f80dd002a186c3118c85113a0d0c36181790f2601446fb83e11b8505e63a7920900ba4d94043800b007a05e415283a507020b4c5fe43a595421c42152c61b0c460e920bcc6230c3600541c6869281bb03743a7807f0332020c040817903fe0ebc39786c3090a0a4405e80b5054912160bc80dd075e13a436184eb00fe06641a182350c36509cb3495cd0c8a171c9bd83c3101a4cd43878e41090a134c3a88a87122a112461286f4875f03740bc807f0332097c11a854d0c4610ec35b86c30f261dfc3bc937b0c9e34820bcc0dd00fe066404080830686097c3a7854d075e1cbc3618179052202f405a8101054b03fc388933511220ce20bcc17900fe153406e81990686097c1d786c301060a94ae6819309a61c3c1c0838505aa069461492671af1134e46492570df10a9606e832f00fe06641a186230c360a9444e854d04be0ebc36181791a56020404196370c7e1ca4053875b06d21c3c6e884d309ce13349568e831f1230a4258864d08364b2c5c244d39032148c96595f882f301fc2a680dd03320d0c152825f075e1b0c311861b113a0204041823524be035ca2885ed10ea1904146828f04fe4ba40bc875b091e24521d7c6230c360a9444e843b12c622f469080bd0c9d0a960de8941127a22a4488845711f1037603f80150e9e15340cc823504be037415289f3075e1cbc36185770522134c6f4457793e601fc9048744875f188c30d889d0f261b0c3bf42a581ba01fc0cc834304be4824311861b002a22743a7854d071a312c3c9937b187e1b0c27484eb1bd2076c146870f075e0aa20edc6410e5e188c38882930aee0a9413e873b1b4629fa06ec07f033208d42a682a701ba27cc89a914f227e40dc6ce94d481bb01fc0cc825f2412188c30d8015113a1d3c2a6838d28e6312c361879303b60a3c06e41db80fe076c38781a483b71cbc1c687110526076c152933517fe045c478479388762b2206ec03b03324d9412f80130561029e397863f0526029c21a87f302ee03723bcc1bd057225023adc62324ce555453f46a7802a36ec0df454d80fe01742a686a70bae23d2353c54d00fe0174353825d0dd3509c18a880d29f51a9e2a6807f00ba186c31186a72e421b0c12e84e909d600dc043945129e20d0c005803d0b362abc59546a787ba097c374454d80fe2f3c19786a70eb65b64b6685d72c6e34e436194f327ae139c047854d1f5e20622a6c05d2d9a34e4b6c873d07ba020c286c50d1b5a0a440d2450d8e1e14342a6809502f91d6e03f80370ef21a9c03f8bcf0e9e08d404183430d861d6c3bfc11100a234bc6518d311b3a23fa3bcc6a700fe2f3c3a783dd01060d0c361875b0edb07843998d2125d202ac1488c0b266a31f23adc61b0c4619cc5b682490dba1b6c43e8707017a040407f830506711c1e0d2952105251a9e03f805d0d4e5b64b66864313e61c1a353c07f054e017430d86230d4e349c339914d26ca373a353c07f179e01741ee86a713e6097c5b69451010e1b0c01e81da874b1c3c1d286728e8b1d446e88539149d19ce38780950ce51c1e9b287508dd31d4c00a86a713e619cc1d782ae8d4f0e344f94693855e312c0d286fb0e061a9c5e346738df61c0c35387df29e101fe365807e87871d4c9b4407f8786041c148807f2d3225fc36182ff0a3d193e0558c0b18ca4c7c08e8a7e80f300ac03c4649898a53f21e1c6cb0785154613088de87870f0c146807f2d5a2f74262855087871b2c1e1462fa38e473c1f18ebc8aa311dc14f451f9b5e36fc1f583ed1dc50f0e03f96ad0a3e15445ee829f07860cbc1a184eb09d259344e588f7138207c40a4928e8aaf2ca44e344c5a6b613122a8c51f00fe2f7427480dfae16037c07183d68a3f01fc361851f2d31151e79d841d22e1147e6428daf05fe25fa285cfeb20060fbc72244c597425cdc2c794ac888f03b47aa407f8d9601fa1fdcfeb060647da1d7c1cf0af10cde28f8bbc864b0cdc1924241848208dc72f432d859a0cb2053c0951a8a029c2a84391a2520dce8a882ff206d0d866158d44863b57fc327850a85d306e414142cf859e118c5c48a3b05362a32167c99913ba0a6c4c442b186920aa2153d23b08b6115c4ec429d97424fba114d273052506068a68f6d01da3b5208cc019149d01fe03f81810232065e2758d348233065c1488107023107a65c482b9162504660cb8369065e04641358e950c9251446614119832e01fc08c84af068a1d5c2758317103a541c047819f0af104661088111030231dc0cb807f045227cc0f4837f03fa)))) (q (q (ReplayFast.packedGroup 6 0x415a1d2cc7520a10dce91e843686cf0bdc17882f91fc90d865d18ec4850b0a14b0843378296558a172c535066d0b6e2e182d5877a17c2168c3e9240d0b3e7f0906706064782101c7b1086a18fc1ed40a7814e01fc0dcc5c3054d029e03f80a70372080c03f85c32cca18940da8607059d080e14f83430b8631dca64926b0d9631320dcc38d00fe029c2e196eb2cca2e72053c07f0b860ee4275807f0b8649ac0058203014e0e040da81b91a360a7c1a1878e837306d403f85c324d6002c00480150c3622741dc94c904061bf43878381070a1d3c14680a726b611bca9185ab0e7e06e423c86cb09563b5c53f82d30686345a167cd27168d0ac63b48386840701fc2e18203054f13ac1dc4203814e080a11cc34304d60a8caf74203836a1be20ddd24b004506e691e8d1a836b321415341af96ee27fc57d41999d2603bc797417ba75a0e1a06ec21f10fd036e7489037227e080c8a740cf884a2a22053c80900ff1b2c032c07f006e1b0c06780db00ca0374148828d036a029c1bf963703063484073823506860d844b48d2305a9029e0da80cf01ba0a44ae28d2106d2036c03280a7065e05ec14c8c3b06861adc5fe81b912d2138c5a381af09d6133428783032dd2114c9658bbf14a6231c554417b814e03741c381b5051a0a441b4807f019e036c12f806500d60cbc1a1817b037206ec2758199099906ee0dd8faf0b2d06ee0f494190dea125411c84490d060fec528920a82f734ac07382350dce0d9c39787ed2df61d440bd84b11f12305c497864d081e10743d68f18836b033c06e82912b8a01fc0418065014e06d497481ab01a60ac436486b726d206ea158c137104a20b20ddd4cd2d5506d606780dd052234ac146807f010601940538387027655541b380190dce1cbc3f684072a0e06920d7d63b09d9037603282b1012a01fc067808301b6037405e92e92c6e0a4c43d81af023604dc08e893f0ea20b94a0c40dd846a029c46681bb00fe033c06d80a70686233404a808104be0cbc06e833905b6233406e833903721be40358239283213ac4c181998a1e4b2c4e240dd812a020c11a808f2aaa123c6588199096e36aa067c34301b601fc03280a700d60cbc06e80cf06fe0e944f981b513e60c6c169881c836b08d43bf81b4819f019406782b185a227d2067c0dd01b601fc05380cf06361b5416b8338819f27cc11a803d06360504247877f019e0dcc15889ec81bb036c03f823500ca029c035832f18be037414882cf074b450414c8c3b1396155cb26830305da1a0c0b090ab0f02139c3e1944f13810b3e11a8c5f01ba27cc3a88c5f13e6346c1b4806b065e0b3c4e284eb0b2e4554561855281bb03744fa95fd228103764f988cd01b90d864978f89182e12c4a6a8843108a1ddc3d387971b4219d20bdc389068e08d4373881d125e3e2460b84b10ef25354447883f108a0d9c3d987a70e5a1c8c76d8797123205eca1386d085630c6c11a803d28be05040da805900ae123c0678bff164e1bb45a041b5a8be048e0cf81950ac5037655f80dc81b701fc12f8123051a497c154805728be036c0e781d705220da411a8065014e0cbc158837f03620d0c18d82d307a6143ca288295061630a440e923d09d613a429d8c4b090e06d2158c07f04be048c146925f0552075c155872f014e0e1c1b3834306361b5416b412380fe097c091803b051e0ac492f831a824701fc12f945100ca029c149827d02464e6c1a1831b05a6232419c923d007a239a168c29905fe30ea091c27304be5144197812301ae13c454089f50e3a0d0c16883610672260c48b84ec86c3515c0c988c885a30cbc28782d08247317c12f9451150249cc091431b8016534a185cb8f0f1641e42d7907685d3114c21e845513c90b6e055810101fe21bc605811e836b2a1c5cb820f0f3a1ea416d82390f9e06d427b8b5b14f50b6e44282151a8508e67d78449092a3e6c47686f483b70c6c1ad8248824726a411c411998e20a4a032c0a700ca1814b1a80650232029c03f96d92c6e175ca7982db065e13a42738122833302d44be4065814e01940ed807e80cb046403f805d014e066427494f10b1e01920ccc07f02320174053832f18ee53cc1ec83db09ce58dc091c08f0aaa0a0c637812308a6216c2aa873e823301fc02e8087007a002c0cc80a718ee1b541ed86c3068613a416b8bfd023109761c482d282fb05f42b2406598ee53a403241db80ba31dc69a817989ce0f6a08cc2a7185103764f988cd019d029e06e817904ba1b0c14c8c3b014e0f0c3878118814f01fc0cc80dd04ba05e40ed82990d8630ec176834301021cf439787270e6a029cb6882e9120e0a4438783810372515cae284cd17c10ba661d811985fe27d2053c19906861b0c040808304be188c39387352c6e036431f843505d2029c14880b502020c2c04a8dad112213e44cb40a78c46029c387838107a60b4ca308118814f190c04a80a684bb05e403f81990102020c0ed873d0e6a175cb6c96cd05b653cc9eb96370d8613a4273850c83b705e4311807f0d6e1b0c0cc825f010602040ed86e904ba17843c9937b06c234820edc07f033205e4041825f0d861adc31181db0bc21e4c0f08d2125d20d860558c0b05d31d6c00f88e083b71b0c0bc80dd0eda01fc0cc825f1782020404186c30d6e186c311832f168e19cc5b68ac90dba) (ReplayFast.packedGroup 6 0x40da034c5bb070a12c42a485f1249a494409c81370966007c6d9801100d21a3c40c44b389620e1416a862126f61a3c43f81b5075d12c625882d50c420e1404a937b0e9e186c44e84e30bfe012c0da84b50d821b6c25944b580a212d469344e3803e4afc1c280950c362274310830d0962012c259c385012a4dec45788812616174c42c84ed24a2138a258c385096206dc310821a8963076458742d5a6ae4d1c2df82d485b754ac16d4481811a028223ec3b90776163c4d6440384d200da1ffc235006e085a120c241256d0f0e0b584f486130844088820919bd084e15f8341073d080e0a5946c837f052c71641ada63a2e120bec081006d05de01b810681fb00dc08540f58966533204dcb971735007e01b80830bf649ac00f40859462553451740498b6e16e48cf401f8d7e00dc13282630092007c07e809b010a4a0c0418795086e533467280f4810b00dc132826301fa57146f08177010a00dc13282630092007c07e81771a4217ec2fb800f032605f492f88c50dd231b4010417d851a0eba0bbcd210bee1ab435c892d013757146f0809a81fb1afc00f80370092099407e40f581ea13b207ec291001e064c1d740f58d3e250a00fc6bf01ea02ac01b8081003e03f439e896518161fb40df8bd709ce196207ec03704ca098c2fb80f5003e03f46c281010102020ca998085004503f608080ab041a3194a99882c803f03d408080ab01b228a401b80d9010203d40808019015603f404185fb003e05dc3f686591072139c5e7831525d21b1401b808101b2040400c801f015603f4024826502fa1ccc605867b116a0ffcab5821282fb00dc0408101003e020c0f2860d17a505de39a889116a103d606c80370bf617dc0248081001e34ac69080f50032007c0bb872902fa139c23e82030e4e1cd40a692ad1b2505f600f87290032036408481fb1a5613b46c184812d9a15943864177806e348407a801f00320c540bb85a10fea1b7c20541779a420c5445a86110fe903d601b826504c657146f085fb0bee026c416840301b204240fd800f109e1894029843707a61c3c1c082d30961026e04a800f104a1c2c042c0f50109012601b826301360124a1385f70bf61d5c3598d2124be003c42e86450b0d012605a80ff015600dc131809b24be07fc040800f02ee20b410685a9012a15c42758757009213a43598bd725f24da432c8159181606b40f28889111e58b437f4177803e03fc05581ff006e0204041800f2a5616ec07e80bd02ee186c3a98db707862f2437d808f0612047c360889d14fd05de2dd81ff001e31dca74817d0eae215a04dc28f006e082c04d8d2103fe4b54a1380190416003c2dd828d118a543c0bb85d1114e31da0bbc60b051a082c6048176914f21641e1409b810621ec416809b09e1226e2dd8962911f0e1c2a98a3f24e61b9a02fd4fd00be08ca25ac38d096a01f243fc62100fd1e8e41185c90b961e8c86c487392622c2a438ca25056e2622435c9d1139a306c4ee4869801e01fa430c00f1476115c51c485789d6593a428c00f018201fa421c5c300fd175e2eb92b49083001ca6c417b851605ea3cac00f0325136e26d8bb4861302ac56e421b84360c242dd96b51926227442c46038f2a180a120c2412bad20f62c88ae090771f7c1ed483786ee29da109c73303b214241098d731a9e0b8c7084823952a58f46e546938e121a4a406c23f1046203417c8d2d05be0fb48b8480dacb6203417683df22b9208eb2c8a709037318c13846458c8a2b22052c0a50811206604a884d18f90f461e884e288d7037c2354817951a115c545480d966e3a92405c91f102d1ff6036957305f217aa123c96f181a091a3f9c00f259e064a3e7d17520fa0bb4906415382a65b723e1cc07036512c6258841d0836347a3d6cd09187a106c619425d84ba249a3d1cc8b082a108478c4793978a197a159c2b3181d1e3e8a88dd317e91e2e42e88ca8f0f467c176915a8eff4ebc81b43198efe21a418c477fa29e40dc129911c8edb188438580a68ed3267c29489a288df22f444e846e828301040a0475b925608ca0bbc01902ee0a2238ec36b159d0e961d29051231e093c88a41999a1a066453342e585ca2a9c555851d154908a695982288e0f19ec43046f586be506c48e44798dea27dc28e89fc833314ac57c4181830211e40cc46f58a5214444fc40b7816e35d2376c89d169d1bae5ea8bb88dd3186c4b142b3856635ea371c7091a691b465068a0883770b2c0dd468b8d161bdc3808bd08d4f481c76a908d0dc6488234cc3d31bce48fa349c61b0e0632ca0efc1d903bd08fe11f93b28d0b503c1e94193ada2064a339d4f70d4d0b9629582e4861b05d4186447b8a7e11ea330c0bd17ed193e10689368c67005400788d48bdb0054007894e8bc3005400789408b5f005400788f281fb007c07e45978412266a2bbc20912e111361be844c8a9b0e2c41b45238ba632e2286cb2f194113de10489bc89bf08344f041df8396077a269c3d32aaa48fa25bcc0928e905c667281712c89121609c8137004511e607980f11c551126924919e886b46a48cb84171e8510962128977149d10965e18d6d149d101e2cd86a52b910fee98a8cb687a70f4c1b3c36707f6254c7c243fb85ea0bcc7ca43d392e618cc82f83011f050f463928850875f0ebc67c82f505f241921d7ccf914fa)) (q (ReplayFast.packedGroup 6 0xaee30c861f10ca191c2f0800f051e3e547da85b900720aec72680f3008609344d5804f041e17f47fb87a10f7e154215dc0391f6a219442b803b2022093c03285c70b92172c20785ab1fee3e747fe85710c92027412f82ba90cb0fb41f58e4d10ae404242fc235006d215e7ca803729ce3fcc7da82631f3a1eac3ce87a90f6608d400f8015192a17f442f8ef7051e3e8c14b8215021a3fdc7fe96cd0ba6182442b485fa9ce3fcc3b9c41d200910b621681a30ee5215e2dd889b0c49215616f80348ce318dc3384845908a14d42948a8a908b327c5c348399072536c2fe800f097a12ec27596f30c6e32945fc48398bfa12e45ee898704d51f069b28de900ae01640d147398bfa197a399c65f0c6e244a38cce291d82105c768470d82220e241c6841d1372331c6938bfb1a8a01346708d0a8e0f006c60542a5aa420a9237fd28709be549236fc65b2dea0cea0edc65b0cba1afc911873f0dbe37c484682ed05f20bfc8be91af23ae046c6f381db05ad1b7e6f887370cca488c8be82ed21191b462e080670bbe0f6c26e83d929fe082435d885d0b5619ac3378b490c8622fa249c66d09b50ca60ee8329186d112624984492375124e24991b5092e466a249d2490926466235cc4bd175113ce0d484bd1b76538200dc01b0e560744275808f035215e200dcc970156202463286b9189e006c69882ed1a25006e14886b909e620240558c65003513ce39586b90e661c4436f838d0dfe1b4427980bd0a6a29ba368c80900a2106c1c686df0e561ae439987110dfe0e2c294852b017a1b4453a8a7311f22ab237fc9c30a52155a36fc00f0d72044410887330e72010436f86ff190209aca2f805d280e1c1a37fc6df0d72531a36fc5fd022208442d4926f0d96028235cc6b907161b7c19d86b918b21afc6bb8cad02222fc468a815b16cd1b7e01b86b98d7e1b0c35c4143808204f418d801f02851ae6ad781108287040407f814310ca100a356c05b08051a7e06b80fc8c231d649a2460d8a22147457c45ff81be51ca2f8c5891caa41544b6905e8b9b3ac41768e988b6b2144138456d825a56d22b1c46f0c49151e1f88bec893f4ea442a447193a611645b844658d6a51cc02f43df801e005445b8470846f0ffc2ea80f881e3128c2da4043849a586a01ad04f01e242d48c08035230e08f42e580431d4200ac1f88236808700d40788043080508de88980659a9a300201ac035046e039c03287b522e1019682780f1216a46040328ea107da16e442f4035806a460402080450a8d08de01a83df046e45c21efd26f006901960328035003e08de8c0841b081e10748c2917b0ada3cea01ac035091e08dc8bd83df26ae45c21efcfc523021c6424f9185083a13e4a7d8f3a846f460411b840f22e108de6cb8035a22600d48c080f1216a413c11b91710b7223ac20e8ea11e76007c2324237806a539c11b917b0b7e46049a484131e7508de2df8d552692041c00a87f0806b413c7e28035230203c485a91770b9a0154889823707be45c4a738ea101e60f9c03d83390ed61ea4719828d21e50f7e1ef858887d303cc2ff415b8b961eac3cf875f0f3a1ea42dc823707de554c882885e81e30fa4073904f2226056c8c3856322e2460407883eb1e76239420d840f230a45ec2b6860929ea1c622b8d3ef0acb0a3c262456387d2444ca6d8ea101da158a1f4c5651e760fa475091130086458c148838f22d915961f48ea129b615c21f4c06b07d2056c1388851209e461c8898b8d22ee36443d087bf049e15461388551052a11da2a8c2c30c8e029a1f4d04f02b6461c8898b8d22ee019c2ef83db1b221e843df806b049e4fbc92c94a3052a131435582c30c8e182c2a883e9135515462ef815b230e08241f791710b865bac2ce8a7e87d3413c889815b230e093c48793ab051a5abc8b6415b8c1a3a841f48f3b2226413c126815b0f8215948b885bf01da1ed41de80071f8a0bdc8b182610aa24e5c32382950585056e2b2917122260fa479d860d1d4203b4827824d0ee218448bb804f00f249bc7e2815b0be118462b2917107d23cec1048d552302104c3f8917a8acb0fa42b28f3a87d30a4419c83e91d421836131803687d349bc8b89181209e444c12683ed0b12106c2478ce9230900a62d982551b220fa401445ff87ce586a2f8c6cb22c5174635a92870c9116a600f808c8ae345c42b2c41d23010196a739170808701940468ca7209e097c8c38043222642d442287a70f5638e48b88563aa563cea032d4db003e003c0324043808642d40efc25f006d010e889824f0b66172c8c08c0118aa0fac8bb804322e1067647e8057000e077c0ce8562888b32644908444896b2414b93448385822e6424142db997a584c7eb40db896a188406d82db00d2019430d8623070a025423782b4896b188425a80db05b601a40328385012a222c349842e89eb064cb1b81b4896b00dc06dc0690c420b6c032827101b511be3a78c191911036e9bd862105aa06d416d806900ca186c3118385012a1d3c44e8c89191a1bdc347884f08de133c25a87df053e036a271c4c3075d0b5605e810680d301a41c280950c360b54259c68711690b5616a80bd0963007c08342d58c420e149bd81b505aa0b6e16d939485ab21fc1d740698c420e149bd82d500d202f4311887f051e57540da88df05560a7c894911d05e2) (q (ReplayFast.packedGroup 6 0x365460841db83b60906055870683b7006c0288c21083a361a00dc1db0036215c60580ab0d46014420b811107160e342dd8241099216944e583072a3a540c6b545a581561a8c028811104221cf40f080a10bfa0f742d289b90872548a120c051083a0444108807f0bfa00dc120870c8993302c028841d1a8e321c21b41db8036302c028841d1a4d006e42b801b00a2076c28787ac827b00f425e813c83b7076c640801b00a2210c20e886509920bb46fe44c98992334a432cc810992353a421cc1d18220bb462446a3803e4afa264c38916c9076e028873d0992210c43285bd083a1a8c38581db29d1219602884211085215e028886510ae1084a838e0a90cb336464888651c2e321c1758d5290cb33641818c9090af1c1c621413d863604f2421c70713cd120600784808fdf19b46b847bb89ae07123bcc5d515891dd6104886d0c72101c3dd47738b8221b42ca476f803e021a103c04d040d1dae0078a208e4303b405846bd95a60af44e9450b9356110c56842a78a165a6c28583f1054d1a2e0ce945e8c2b006c4be451b8d3e4d0a0cec01b0339084e0f882128787146c1e1460f84121a2a264cc6b0991148e2df85228b03006c3f742598a4a096204dc3b301350c361c2830c87cb187c42140a3801e028a067c3e5019d15f61048a32847308e413845758c4629fa2b7c5bd11ad158600f893a865b02541964551871a185223bc47704e1091604a82448a9f07ec45243f7871a300a1d5d4fd07550d9e22d844316d107a6acf827080fb01f400783f703d20d9cafc84eb26f65064b048531025e153c04783770e162bfa2a7c07d001e07a41b395f909d61de458886230c364e5444e887f03a6007c2fb93a1165a1912263c4e916f50d9e0f4807d001e036cb04852b00fa003c1fb874d0ad207c40078377067a04b40c8836701561f5c3ed87850f22041c263806b28d1113644583c683d301f400783f52bf207a43a383f70a52567419e947d08ae13d43eb87db151a1e143c881912bca113223fc00f01460a4a1fac3f50d7e11fc03e800f07ea007c58885f704ce153c1088111003e1d5c0ff800f078e1c8435085868a9f01f405e80bb0522134a23fc6cb07eb01f442883f487ef289415c8a3a87eb1d5c03e800f162209c4134808118a631dcb1a86bd046501f64f9807d07ea0adc1fb43f593e601f41fa42af88fe13b203ec07d2c92153c1bc8747055e274c2748871172621ca2a7c07d09d65922213c53b06fe234a1fbc621162501f603e82af855e21c203ec9f300fa0fd631089dc80fb27cc03e85fd0eaa15a432f86371092567443843a186622722157c07d13e65bd40fa833d056e27cc3108b1329821f6c3ff88310e8e189c3978637160e032cae89649079e110c535842707ea0fdcb378b0c84b307cc2b742198c6e082e007884881ab183c13740a381aa028c14792aa81ab035400f80a30c16082c15196eb0a9d082e2a880a3006e035c15781df043a0a3413e868482df44ac79384212245028e305855101460354146816f2dd601fc99a83d283770de41bb8a6682df05bc14781768043182c010827082df4f2c1478107010215440b780d5051a0a3c083801f080657141058c5318ee03041198277037635140d2416f81aa182c421862481ab0a3c083828d01aa154400f94db00fe363c0e94115a48616ac11282d681ab0a3c1058115097201fc06a4115a72a01fc147820b01ab12c434940a381b60a3405180d7071a07ec105828f245e09fc01b882d04ea05ba051c28f01aa028c08340d58c162e0c147828d0741028e12c801f051e07ec2a8860b0776035414680a30aea1894421854f00b6314a06ac28f03f6182c27680d50ac204540698108822b082c12c88a1006e0a3c0fd860b051a20b414482190236045212cc60b001200f4330828881ab07ec00880d502aa09622b0c28d051e07ec305854b0145154630585c10c4a182c10588bd0e021bdc2b0801f1256536c2a7c07f0805151e06b886686cf58c46a88b84868f014c32742bbaa5601fa153ce4b07d638fa13dca391312118c51d423b9fb20fac7f1407b856a09ba021d0050576010c03f8fd71fe6107477b829106cd010e15380430a8e215c9a382bb200a041c64240438a8e215c7268f9500f616fc1dc926b000e010c0278ff701df174c0bc407b8a8e215c72685bf057608d411d88df1f39010e2a388571c9a4d1c77b80ef0b7e49ac0058f951c3a0aec03d876b0ede1ecc3ba80430afa16042a78fa30122081c13c827b01620b2414a834706e200d416c8fe50daa1c3c7da95f90a56403a2a7c2bb051a0f4c42880a68087151c42b8e4d00863ed2077c0ef20090a9e2a385bf054d151e2a394db1c99151e7da85472a563bda2a3d01101da02ac03582bb200a041c1f8864d13b50aee7da82bb0ee6393412d825710c90aee2a38ef72a563fcc15d90048a8f1dcc2a888db0aa21dcc7268fb501da153c1468fe50a8e0e3c432d0110d963f5a2a7cf9d1f6a003c7d1929d0a9d15462a8800f002a32547ca85472022175432e865b11261994365803505be3f5a2a3c7731c9a003c2a390048aa31dcc7268fb5001e191c2fe90111f2a00a46c88ff70f421efc07685508ee7536c7f9800f076621947fb805d0ee64d9477b48659f2a3fcc42b90110c8e3ed42b8c0390b66093caa893f92c810aee15d841d1ded) (ReplayFast.packedGroup 6 0x29b20bdc00f02f610b403b8a27163e2edc0f88341151e1f5c3ed878510622c2448681bf163a084e2748b1880ef21e419f817b006e10b403b86c7032501de06b8107015648bc03b82bf042628d45038a3d0bca0ddc4a542138e960d0410987d70fb61f643c2879110960dec1bb8b2280ef4f4406b922f011e003c5248b732b220d0403b887f1c750cfe0bd80370d8e0cfa1bdca850cae2a4219fc0d702f600dc917808f085a155442d837b057e0cfc7d88a47025a2a6a1bdc00f14922a745d78747089a064219fc85b085a0afc19f8a4b140e0dec3c4433f885a0d0419f442d82f62acc34d842d15cd1a6e06b8037245e1a6c52e8a1903e2003c574874b08ae14acb9e88350fba51ea34dc37714b911360558176885b07fc34f430d90f21e52130c33d066228b20bdc30d01ae4ba4186844d0442035c00781bd02f6007c0ef8261014648cc69a88c284c3007c216821f83a61a6c457417b861a11340de85b5020e1d9c06b85fb10ce1684130821f10de05ec2bb935b19c61b1c276417b811e05ec1e9476781ae17ec43385a1001e10b4b1a465581464df2226c30d01ae028c154430d861a2c7443e800f163e1d2c513844d14da04b427486548a7714d40c6444d801e0c3458e887d163e289c0f8833d2c621f54423874b037a4dec05e844d164222ec58d853b188213a4095865581a22c62186c87d001e195451381f1163e0cf4b1887db1062115caba88d10ece29b4186948890fb0da41bb8a6d017a11fa32ac65510fa29b406d8379164121f61bb8655944e07c40078b1f27061f6c4188655163a1e24468876714da2c84186c30d1635195651381f1001e2c7c9c187d910962c2422986550c5a2c54a1382912251040e398803d0082040a43cc0a326b500761b8801c866b30d419a804310e70bac01a433585da0cd2438c8ab010d1dce0398ad68037006c3b944938036124a432c01b251919c600d86708f83006c3e041238036048a1efc01b07bd12d600d84b490bb006c44d483b803620ea3c5c01b0f15086e00d821a89b7006c26d46458036191240dc01b10351f0e00d87c28dd3006c37444258036109242cc01b19890c3e00d830e8457006c115485780362ffa280c01b0a0106ce00d81b29087006c69d41a38036068a3fdc01b146d161e00d85868adf006c2b7414d8036053208fc01b023d00fe00d803e8a9f006c2a747f980362f323fac01b11b907e600d81f88fe3006c5b646b180361ac23efc01b174d165e00d8596826b006c09a4001803600023d6c01b0fbd1eae00d888c8e87006c3f84595803616523a0c01b10f91cf600d885c8e6f006c42c473180361fe2395c01b0e851c3600d87408e0f006c39b46eb80361cc2360c01b1165161600d85848d47006c360466580361992092c01b0249159e00d856689a3006c2684473803611ca182c01b060909d600d82748493006c12441e580360792348c2c108c65a022f7cb630886274a1b0c6eb0506517c28f836107e20fbc5098a1a8547006c15185ee8d1b0b7c17b8fc31f760f847de45e985f2010a2d2c2bf1265160e0fe81928ae3547c2f443a780361fd2105c72d074d064e10581928a8f185401b44c98b661a4225fc37f03b1127e00d895f10ee17f43aa86390d9a1cdc449822104d111c600d8b46885b1a343438546847b035c4af823c87bb4d9414943b9843a50ec13f8ac081bb037443c42cb80160b2c5a9438d80363a441c6800f13a611c49ca84431d162d8c20e840f08365c5c70f8e8f1d261824a7d84fd07bd0e367488b73071a041c6cf438da7a20a4403f8e891ca20bc4743438b83b22a02137c235006e3a52128c63728e60942121c77d008508ee1f1961c80cb09bc71e94db1fb201947f0841b1fbd01967c2826f1c7a536c7ec80650486006c1378e3d003e1f02032cfa91fc601943268fde80cb3f8c1378e3d29b63f647d485711fb6090c00d8fa904de38f4a6d8fe3049e3f6401c8fdf0476103c0328fdd0b8e18246ad93d7085909be137952b1dd6170c1dc84b91fc2107c7ef426f9fb209bc1478fa91fbe0fb42078fdd0713356c1afd35b00f90c1e14a807c84df3f64121ceeb083a3f7a120c0af14b108f613e92330552087c39781d10ff60d920f0c1ef26c651b20edc8811185076613e835f03ae127a0e8c27d0525044664d96a482132f7403e4051a29e172489f401b803607840e880512a560422028c73d00a21cac39c81db0036044410884bf03b2029c13441d980a2044410881d90d96099a0ecd4e7003501461c68051047a0a7c12081db00360e240e881d90c425364004950f097243ec1c34241aa56006a11ec0371659076e9ca801a80a3014462e8ca303b634c464382eb1a25076e651805106063172028c8090037076c11e8d15071628ac0ed805100360fac693423d80fe191c0ed81110036172c02885b1194608f43cb879f0ebe17a20edc24104de076c051824303b60e241c6828d2412543a121c01b0222178c108826b18b1076e02881db189e107466341db8222006c2e580510f561e7c3af81db048616c42f4864700fd076e264801b0222090c2f1821104d2076c6828c1f195a0f7414b830689930cbc13743078b0601546b2426f8036178c08882110806076e00d85e3022208441c6826f01424afc14f401b83b6090400d805107120e341498d451371076e12081db18ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce09881331409066e1e483ed1afd00a619780bf04aa09a40078015054216842cd832f017e1d542c989751ab20e5412a97290cde1c1c13f802d01b65cdc1cb8277033600a41e583ef80fa1d421e5c68d05310e5eaf78a2b00b62f72150c0bf001e00541978d1c84ff0cbc05f8255001e0a8212ac32f017e187c30c833b044f1a845a7800f002a200c68e8c270cde101a05fc3ef026e17f401b832f072e02842ea86df0cb60f2c11383fd04fe02fc12a43fd8eaa1a842fc85d50bfa48cc26f832887971a842fe83cb0ef10fbe2fe8037065e0e5c05081cd0dbe09dc32d83cb8bf21d542ea84de826f04dc19785fd006e0e5c05085d5001e005419d951719ca238c350822f05d618e400585010ade4a1c35a880c826f0cbc2fe8037072e028419d86a10bfa04dc09c85f90eaa17540078015153e1de432d87c2872f49bc1cb85bf0bfa0cbc9a3948b19ce378419d43978bfa0e5c1e59726872f49bc19793470be61d542df85fd2d6a53e426f8ce7072d0fa60a5958687cf227c1d3430f80ae016418741b38d8a06ca06ac643098a5b6406a43e190a2099a130c2610572280a081c08f03f6040a1efc52915e10f561bc8ada8797001c3da414d849222b40a643c9a3ee47a41f38ec8817f02fc02343b788f233bc1d1c7690a5614d44fe438d807a517c091813a86eb0bdc2f44353858226521a7c37714ad0d2e096837700c90c5e495822e854f0a9c4bf82fd2d3106f614a81bd10e903a6134827100b61d6a001c00301d10bae3278b52854309a45f7827084bb33ec81b42558542165a0f1c81d062e11a2038c0710719068e22b85e0830b188401440a5a376416c1769160805318dcafd8011193a182420280a509f2002432d86390c3e49ac0c28bdd00fa00a20c2c00f241100a632d86371226327431a8639001e191c014884919e614dc0c2826b04e208cc18b888e830b08bc137850a805340dc8a7913f00523a4207ac639080e3f4405040a58c6e1824052865b001e1cbc20285092bf6004400492b30c723274904861f2b4e2f7403e8dd0819f033c5c38a8b0a662dc2067c5271a522dd2016c0cf005a17043aa800f002a54ac35f96f3021e19bc0f487750901033e361802c81670d0c12e402d8eaa003c00a952b0c32187c44e802d0d9a380c2f981f909020ca4a198778805b003c30f82910c420a3ca958755065e1b2c1f9802d10060e549a286350e6602cc1ea8cdd2e6e11dc274826f043232ba059cd5b0d96005405980cf13f612dc46640b39bd2323ca3a89fa805b003ca9587552de60e549a28635005a01f43e08bdd27ae0f64af981a329ed00b63aa83951ab65bcc9a282912a5625ac0168219016603d491182ff211903d620a921505fe420a059d1f705fe41c2016d6f3001e13a49ef961500fa37a45ee400384aa078c1a584d3016603d41fe8653005a000c1a9834f095a135c24482eb0ab100b6059865307de0ff40c280f50fde00b467f834f09221802059c0b30d8603d2059c5410d2e078c1a583fd00ba02cc17b80028167061401b80f50986517c5eb8143016618521a9c49928420e8a016c5b1005a0edc3f487a71b210b7616e870b06a6025444042dd904a31dc16e43538dee11ca16ec8810b7a11342d541e3890e1b3c0f183e105b9078e0f1869706a61d7441f84870d9e095432985c910be4b9a12ac6bf01e9078e07a81e3090e1b3c1e5875d107e0f8c2e492e704aa0ff21a9c4870d9e0f2416ec0f503c71afc329418583c613641f4818501ea000c666855901ea1b0c16e854083c7078c1a784d307660f7c26980f506ea122c20b83528917182468180190915078e1ba84d301ea126469987610fca170426c8709082e0d4ca74800f0d7e194c1d181e30d2e0d2c90496cd1762165226cc4d307660f7a269c0f50efa1b3a013c0270e41125e38485c10d29121e3be80f4889b181c239434d897a1c3442c8deb09b213ec12440f5869a03d42e183bd00060c0c1fe40f5869a03d42a082f907f910b631283d18d661b1439e40f587a203d41efc3750c02108436740f580fe186437980f507a20d341ba86cf082e0d4c21684fd09f20d3c680880f0f4e11341ef8652889b38e41fe442d880a0fd631b83f281eb1bcc1e8834d0d9e03d424e860081eb03d41ba43e9aa0e000a07ac49709460fa40bb8003069e4f2c07a43e9869e156c1da841706a6182468184f92412275c076869687930f841e443d1869a0a441fe82ff03090f2e2af855d009e0f8c1e5439f849a083a0dbc1b724a24c2c1e8439784ee0cea1c9c74f26b60a04a28857712e90dee02783e8867f4ed483c42bf801e54ac14880bd017601fc35f84d284274e545ee41bf8e76566424340fb80020f5a03bcbb701f60a5403b4163837e0e4c0df817b215618840df817b2156084c4df8a2703de0afc58e971707ea2c54039845501960cf40b142bf96420afc10981bd037e05ec8558877067e2d3c33e8755144e0de419e851325962c6c2878a4d0be90cfe3a3817b144e26fc1a18afd27aa2c2215fcb2114da14b43a3818d144d084e0df817b072617f485541bf944e0cf40df416382c6084a0dfc17b137e289c0f781bf072e1f5c3c282bf02f60cfc4df41bf82f626fc0df833f9ac62c720dfc1bf0fae1e140bd89bf144e0afe5848203042506fe0bd89bf144e07bc1cf92a50e8e2c74590937b06ee) (ReplayFast.packedGroup 6 0x1a40a0c08f01e604f6099848c80d31c3c04a86930282178c0ae86270cb601a400f80db027a084a034c15d0cb6189c0a085e300d2049c04782138f3203cc50581bd0ca1057637d83a6828353e42a4853d0a861bec38784e7074e050400f87c1054a26720a0c65b024e06d4a628db1299e53dc21a4127857e041a090c65b07cd047e41680ff023d041617a82f3008503c642788c281130b7434386d480931afc0249057009203cc18191b2809311a408280132e4e17f411a85d50466168c00587b5052a03cc04480f11caa01240b287a108a61efc22a82c281e30fb48cf830320a5022607981170d6a133c090905f20a603c43f088050112534482c412181e61624181919e822f51cc1b385f11d4a414c8c9804906f5041635f848f01e6002cb3391b9024e0cd2052c5d5041216ec109899c80c7050413185fd00c649dc0ee81cd03aa0824052831f023e0b5c28182d31036056433b967d04fa4d6c08284e709d2023c1b9410590de0412052c6bf0282098c090823524ee17540ae82cf053a417c19a8117247e4a449eb950719da1fac052849d0be10a7693b814104c604840ae82cf053a0cd408b82350baa0b6494893d719da012411d91a685b349dc0a08263053a04840ae82cf046a17542db82ed05b24f5c8ae42d9866a08ec9378786859f0a747a480ed1e6a0bb477f429d8b9a3952090d2770d7e0cd408b8120837b25341608a0a82430cd4090923e828349dc14e85d50282018c118831f272e07740de8334853b17540a0806304620c7c9cb927703ba130c91f8d0f029f175431c96b282830a742ea806304620c7c0a7927703ba0734167873102821afc0228eff19da48fcab4842101490b3e2ea806304620c7c93b86bf06690a7635f85d5059e018c118831f24ee07740e683350e62011414e8cec859f17540318231063e49dc24782d9066a0b3c260878685b3018c9cb81dd037b16f40de42cf853a17545cf806304620c7c0a7815724ee130c91f815d02421734126858907c612f435a8f3f08421f3a0dec2a30d1206f4919429d8baa018c1188323029e055c9cb9277028233941d985d51b6a187c32e85ff0ff226720cdc19b2cad0a5eac8808f00c9084e36286b30299081e09f942926ae0014109413f89d6081c27a813e840f04fc25c84ab000a595410382d10539081e09f9655098212e400285bf0f6a17f40c9891b07f210e209fc4b92a56001409f94e709620a5c2fe84eb03260a841288c730c42211422a83a2827f12e42558005059e0b4410382d90e2e04fc0e5969c85b3141c665850485a3200c282850903ae4b5c52242cf800a13ac14b829d8b86064c9358d671a0d0a5e2758207818206d20c3ced505a248820bcc60d07be2bd2089c24906b61caa077c4d515f214bc5734005aa5653e4404877d0b864e54a6d926b000e0b3c002811301de1d540bc40ef8b8649ac003877d10124e54a6d82cf000a044c0c380ef258a03bc64e865e82271c1437e883b0fbe137427287f10c6e041c0da873e800b170c9358007059e536c9ca88090efa001438286fd10761f7c26e84e50fe218dc08381b50eda10da002c5c324d6001c0778113030e1e4c2e1926b000e044c0c3800d000a002407788090efa1374103859b021d081e1ec88930c6e19940a68919083219d20c3cc770c4a0f6c26e873c8227170c9358007059e0a34262800529b64e541cb811302f331dc0bc41138e46003c3ac83b70efe044c20f8efa8227115403e40058efa202416c8043059e0e7c2e1926b29b63874077829d051a22e408983a9052e00140c382fd2aa21e743d2877705fe43b410390ac85ff009c20f8091220d0bf68739157221201346704297917238bc7bc8f331e463c7c026829709910a76b9b829d04e20a349ad895910e50b6618182d8853b0a3414e42d990120b6407794db059e0bf477784111de10bf677a8e1b0b8649ac004860908123bc41f8828d06be3b9a16cc39f0b8649ac0058009000e4e542478809072e0bf417f8609081613bca5482d9083e3eb216cc6631c72107c3ce880508da199c2678fbf07b6166c16c42ff9012107c20c8ff885fb03bc404841f20050b3e404877d059e0bfc17e877d10120b3c17f806506063d3c20f86f885ff0c0417f8cf086033c3c20f909085ff0c04772841f064d0b3e16790671f220c0484b42cf859e0bf617e82ff00850e7e1cb839f1012401c3be92290606424a1cfc809072e1df41cf8f731de60c0c784439f90120e5c3be841f2116487c1818ffe81df03bc9ab439789ae12ac23e43279f1a0c0483242a1864e2fca077c7b5000e03ba12dc2f910a909562dd8270849f1ad41334071806e1af40384243849e16cc2b840f39f9e03cc7e485c304863ba407993491f91090e12182a11c75090e7c180f31f9209542db824284ab3e9c12682551faa02ac258801501e63f241bd84131f961d0c7e6425581e63f242f1825b1f4d03ce7d382a11c760fb4079864707663e0c12a8589083a103c20d8ee91f9a3f4c30494f517922a4a079cf83007216e47d382a11c760fb40798255073e1e843df8307860e0b0a1c4c70104910a867e794db1f920a847ea83eb083a103c7d38ee91f9a0a3c1c442a1a9b63f3c7e4801f083610747e987c11dd109feade8aca84b73f547e783f101e6096c03580c104e226aa12bc45d2af1095612682571f05)) (q (ReplayFast.packedGroup 6 0x8cc020810d020e48f49ad82a302061a12086c00b05a601b401e82710bfa001c13385d504660a5411a804500820094004812b04e64d6c2628107026a176c9d7810d01da0b7c79b410d9d821e5c3ce87b3021a548c7684135836604d474d82df1d5504d609a8f551ebe16e411d4135826a16dc2dc808923ed04d610781350f3a548c3d9810d23d506ce11f9049139a0b1c4e441358476105ca919204825700f40368271000e099c2ea8233046a0114020812b098a40a487e8f211cfa44042dc80ed047504ae036803d04e217ec00382670baa08cc16785fd2955040e01e82710bf6099c16785fd00420e1a071c24312a9038631b8c9c80db0d140038045007a038c05092592e4e0cec01e8d11001e0114020806d01c1038e022807f007a001c07184af020608c416b858f0b3617742ec80cf17bd040e07184af053e011403f803d01f2040c26282ab2d6a2c14036410381c60a7c022807f004209f4146927d0d09038e01e8041020d008601e8045008200340048007090a036c071802108fe4ca41e38103121e21940fd81ab00fa01fc40d833b00ee324c03683d72be6135c17940e38256038c022807f001a0024003803d0082002c13882670baa087412a86a1026a0a4ca87860b02e6302408a8362826b00340048007090a42ac06d85572c9a0da45f489c30eae161a095c0db007a0114020847f26520dfc03f8c1304ed038e06d800d0012001c242803d008a0104071847f26520f1c487886503f60dfc03e807f065604ac3fe87fb1bc104ae006800b000e2e449c7812b1951038e022807f001a0024003848500ee036c0d78683012e12bc01e804501c604d435f833d00d904d601e80450ffa596c19f804b05e2096cb0f862e81c700340048007090a01dc257829f008a002c19584c501be038c321827d02ae4a1c42b938f0366379c33c83608043036c0068009000e121401e804500420d14257833b053e06bc03b868305ba131409a925904fa51443428c9d048232a209ac021053e011401e800d0012001c2428345095e0cec03b80db035e1a0c16e80df09ae06ac0ca819f05b2514409a82f3966a112216ec06d0d7e596a16cc34524b20b62010c00d0012001c242811701b600f40228041052601fc0104117808a01fc146811685b312bc19d84b500d90b5eb9392590ff9045e003803d04e2099c2ea823326b6010414985fb022e0114b3295691055045e06d8117011d0b3e1408550822f123c003803d04e2099c2ea8233046a011400685fb0d1e0e4c8a4811703360b3a08bca2b022e0d72167c4eb247a5312156c6a10bf6134201cc01f0bfa0232019c25b14e100c6019803900623d52152c69d0be61282019c03320e10a763f6879484bb387404d94db005f2e5c781802f1f0d081631c86350c6e0814afd423d86d208f441b422f8d422b020dec1b51a0e21220d4c6390c6e56620d0c00f00fe084a095c59b0b2608bc63c408782d2516203ac5c912f5013633795d8805700ac043804d22a201d435f827080eb01343619150809b09740d0804c805700ac0d48075226a04ac01581a90d7e45442518fad093a453436296b5069906a602681a91f59013681b829d223a013489a804505f206f214ec12b0d86454414e8045226a12748a69507072106f62e29150825704ac7d682a5037a011414ed407005506f604391352d5a40dc6e28588834349bc365911d206e0684334412b825606a681b81a9199100ae0de90371992021c748903700560a948a78dc52aa20a948a781bd22a2452c0438e910f4a1f9c4049549226909063358594837b06a47d684cb03431b0c35f81a0835304ac4a386c32239021e04381a9206e1b0c66441a98352532c8a88087053a3eb20d4d135010e3eb40de804c810f021c00f81a9098244d40268851010d06a60438851010e007c0269539226906860269134810f00f4043951700a213043458dd080a312f4187404d809a0ecc16b84030632453c81b8039059e4504028897b206d01361d982d7063240dc2dc911d1d225ab4138804d03423cb46e88751097a06a406d858900521b8c36a878e83530904b0d41a1809a0c641d982d72d5a09c474890370b7201040d09297013a1ae41d841a181b6069c1ea9128809b3a44026804f214e44fc13893ef076606846e883b11ab60a3c9ad41a187660b5c13893ef24b2177c0d487510c12163499a81a103560a4c9eb83f6835312f414884f303520104894942b0146084c156836e85af251c88e42cf8d6a13742ef93d72e6e082402e803d28be0364051864905d6153435c85811ba10a9635f9151206e1b2c17c911c853b0bec88e41bd8d96447435f81bc844b12ec37141bd85f64542067c6f70711021606789d316e236e45b9407b842601a406d879900f61c3c04a87030df61c2430b861b0d26178c351885d0c4e02142a181bc80f7188c30d82130e1e025438186fb18720a7444085ab044a01ea14ec70f012a1aa410986210df61c0c61c806901b61e64384829d0a8606d464486270a1e178c99a84a90cf60b3418e806505f6476a14ec70f0426188403480db0e1206f6047829d037a0e3c032429d811e35f20cdc23f05f2066a042ca2b146228bc22e80848427057438780950d25057600f812680d31c3c03480950c46186c384815d0a8612f444e8737042601f46be42138c86064cb21415d81b6) (q (ReplayFast.packedGroup 6 0x18640a282892952293c0d2410b85c60bec7c04035808600d417083348173186430f80390dd900062b4811f001e04a408f800f026e04ac2b4819301b20454287817503f604d420080010fda1cbc23d80b902fa042a09bc5692d42068a000c1150ad2064c287811f01b204d4200817510ca07ec0958001026e1b6c67e847b09c2167c05c41378ad2064c2878115023e036409a81fb02ea0004200800f026e5a840a18c7707b504de08f800f113104d63d8872f272104ae08f800f022a15a40c9812b02ea036c09a87ed062a100409b96a1128a14bc49a413783f60004287814309d902e605c81368287219406c81510a9e04da09ac5690a1e045408f812b02ea1cbc67782af026904de0fd87ab0b5904d60fd819301b2136c432412b823e003c2b481298a56114440b411f8ad206d431084590a5211444ee4117a9e21ad4050411588a2116422b851113ae003c5c0410d82d62cfa07bc037121d031e19e846100e6366c0e381e0818b23f40208346813b28844da807315b1026676680f70386031c06283c106aa528413c82c9286d017ea3f8566804702d401b805f065e007c3b1803b0102008c08080ff0c9600dc02f832f003e09a404c8763010208cc2cc858f001e0cbc2378c76813300dc02f832f003e1d8c13480ff001e088414792330c7a03c2045c03b013a19cc00f80ff01020404084876304d2008c30a80992a4249cc045858502a217fa04cc5d10132169c9194099813216642d084f7107a13fa04cc02308122f4c3f681290391017e01b80990ce6214402f41098202083408f408b85162df202fc101010203fc00f80e7013a08d401d876304d2008c08f8615024a022ca95891f01e626140b287a10f7e042492284530d6a177cb9b842b05864a1c14a805e821303cc4c281650f421efc183864d233a33542c440999bd254ac04c801f022a2f648ce410384be497c03e40998bc654ac0818de9006e040408a8081248a09a469c9737062a494c04c95ee820737a4a958037020604240868115081e445a08ac00f0575043601b952b02060424080808101fe003c2f1864d081e10442f0886f04ea0aec0078a8d1476466c0798291042604bc3f183a48213003c11a802b02120d748cb848f082a050c8d781e7042634d2084c25f15aa01f2081c00f02060aec8d44103820200dc04080ff001e54ac081820904be446c8ca864d11ca28ec546886f025e09d40794103806e003c2f182bb04d1037e18481d2808b53a40d240418096011403f8041011e13ac1fa8021032600aa020c04b008a01fc36580210082002406f971701cb548c3a840df801a00240038485007a0104022804b00fe003c01084ed01be040c0ca819f02120d140ab81e507ea0392084c8db068607241f9410380fe037c27686cb0c320f9444e87550526543c08188db068608e423b83ab253e162c0db41039ba2180c2c58d3f10d9037e3658d4900fd029691e802a813f08040f2406d988e3612025c021007a0114020804b00da5ad435983a7013e028407c96b50436324c06d87f10dba0d3c0b7409f813e012c01e806d2d6a0e9c36285bb004201040068009000e1754b938107115a1bfc52794cf037a00aa04fc045007a012c03686bf2d6a00840208009000e13ac274808f299e036c04f823701f25acc01480a4813f3a344718adb15a61a0c890406d809600f47098021008a0104004806d02ba00ac3a281b480db00f4709804b04ce214c2dd9665074d012e022803d00425ab401e821704e2008401e80410056041c28589ab17e6116cb8b8ad8804b1d5c52040218042011403f86cb0c320f94012803d001a001c1a188030eaa5bcc6138395021e5a5c31a807d0fbe570440340278eb2200cb8b86110fbe0422010c021004a00f4022800b000e009c02580a1064201b49cb814f0a0101b602586190c3e008411380248097009c01e8041020e008402284af053e012c5ee8cc112fe131417c827d1bf6147a025c0210096379c2dd827d11be15ea013c03d0082041c0108025008a4a1c01384af053e037c5ee86bf1019009e0129287004200f402280410012028435a827703ba187c30c8775044e10e40529523026e4cd40d24021804200f41e8827080430104003800900160034012803d04ce09c412a85fd00da0a4c0108045116a009c04f938f04e2099c2ea85fd043a01f41c382ad0e1e25240d285d70335027e012803d04ce09c42ea85fd001a008410e8045250e09dc04786b500fa018c23a819a804f0874006800b000e04540138c6080db0874146860b2a1e1b8408a8363004f075413b402582060434013806d008a002c003811700fe1864b8b84eb09d2023c0ac81fd2e52002400380250512027c2f34117820601b402285fd00fd040e013806d007a09c42fe8021296d02ce1608baa804f040c365810300da011408b807f2e52009601e826b0c920104022807f0eaa188400688770c8e0a4c11a8025001600240038dcd2bde01f42e380b32ae6308c54b86c32a0e090c048830b0bd6208c1078a4f0f4a4a7c3bb838703060bb40138e9e822f01b4003803d0472040c02296f500fd04360228868820701b401e82710bfa001c13385d5046608d40228041001a040ca1c86e12e6e07440838117247a123c3b2810d298a0d72086c5e3146228bcaa68627074d040e01e806d04e217f400382670baa) (ReplayFast.packedGroup 6 0x2facace8a2081f713ac57b874d01e226d407e8369070a0e0407d8a6481fb13ac57b874d01fa03c44da88270db61b7406d8af32d62043453240fd8d1e03c42d7821b014e1a4a07dc7f7159903c60788af700be03ec532874d031a1daa07dc0db01fa2b342d780fb15d2058c0fd80bd28b600dc1e3922f036204e443d416395f61b4c3a380fb15d21dac0f885450a7e2bdc579816d087e2b7c06c8037245d03f607d8ae901fa12f433040fd82e60dfc21740fb81f603c457b40fb8ed60cf40bc876a81e306e43ab80f109d613a40b1943f03fe2b6407e81d703ba035c06c80fb1bc21fec041416383fe15e43b58aef02962ba456c81f102c629949bd817482f34c5cad48a6501b62bea078c037065e1dac0f893a109d22bbc0788ad90ed6052c02f8adf022205e4532812f02be1e043c183c50f1a070c92e818a82f31dac06d8175894e2bea0b1c14b03e204bcae5815f15f61e0429c8815103e060c57940f189d62ba2069c5910b42182421940a98a1e4824116408380364502040c353134100be4dd8b03056e273a00dc08100322f7414c802f248a020c01b805104d202a41ba8bdd00b600dc92280190c32188440180150b2a006c1ca849f2bde1a24337866d2a4631a40d2802903aa5812054c01924122f72041c01917ba014414c802f248a00dc13483750102006400a85c1044a06943048562805f0a64040801917ba077c35b86c92412020ca2f802e81072f7400c920906361b2435b81df0532020404188e1005f00bc03f86470c3e0a941ca87f90566090c2e585c91a4a3c5c20990d481072f7402b8059000e0064904831b0d921adc0ef8299010201fc323861f054a3344028825d072a1fe40d282b3007e090c1fd85831a4902060418081005a01fa041c01926ca2f72040c6ad17b900665ee8037001e00643f6863f0c7601fc3b180f08033003c8a08bdd006e21a492281210102034c97480532dd202d469580190ec6020c05181291052182472081750426188ca4f816328c6158c34780a904c2282a0bac609001e21a492281212c6a24e2040c00f17ba00dc434924502421d8c040808302ea05e40cc81950d420bac0bd89388333188c30d811f0ac610ea0cac00f17ba21a401b808118ee08cc201417b819e1aec3fa8d3482f32f7401b8869248a05d4007914102421d8c04187350e4e1cbcb038605118656043fa878b134a036c0478a3104c25ba20bac7630253003c32a8b610c8203c2090c453087a0cf452140e98e4a1cb439a86ab0caa03a208bc11708be11845294117932211744c7410b86360e32082cbc110e103de04a8d56813f036c07b874f0dfa1eb404f83db000e0eec3a786fd0f5a027c082810a813f13a404f410b802a1d3c37e87ad043d03de3a786fd0f5a139c07b83db022e23f427581b5086d041608b94f10d6a099cb5940f78e9e139c37e87ad10820f6a04fd3952a16023c00a874f0dfa1eb4387809f0d9a1fc433893d709da16ec321843109ae2dac141820103ca57d46f090ab03c5027e19595d30e9e143429187bb0d6616ec48481c50ba64524090873d0c8a16ac27384e92be62134b5982950cf6545c03d891710320a0c1c1835902f6027a063c001110d01a60348710806729c4019929a806b0cd401a82f9021501ce082828480bf057406d815d0a1e017c07b80ef025201cc29780c727be06ba063ca23136e05d40fe882115b602341da817880e704a40ae80f701de017c2878aeb0e8e26bc50c84e915c62b4c0a58073018e01dc2138029124a4f22063cad3135e28649ef80c715d105e60398e8a825303dc0948aeb0a2e2bd2094c52f0a3a2b9207bc4eb01ee14a4318805f0e8e26cc2738ad7143e2d7c57680730f9503de275805f02ba05e44db8af908b203dc19e8a2281ef07dc3a68573106a1f749a7826d157633d438e405f82ba143c007819902f205d402f8af915f6115c0078afb032a03dc655405f833205e4077815d0a1e14a402f81750329017e007815315ee23bc0ba81fb017a2ad4a2d8b5f00be04a44878ab6833305740fd850f089d03de07b85a4832b0da4217415d832a05746028a5d0a6a2baa0cac15d09d606620aec15d032a14c40cd8ae706ee287c0ce89b30c422bdc5f582c127161f6c3bd877313bd06760078af70e96287c273833715d9066e3a9850f26d20654298862109d626bc56980af08aa2ba45698a1900e60cf4241419582ba143c5318195011e28042b68a5d14b20ed43a99369272a264c22a8fea832b05742758a6282bb143c2958a611a32188450081f30db629940ca8a5904ae20d43ee874f0d1e209c1b4815d03361b3419796308337230439a869d023d0656532845714b229942738749132628040f98257105e212c3e38a5514be2eec2ff8a5a83070f0c38d83e882e33b9c79984a31e5105be14f802a82cb27745c386911711058e3118c8882b306d4015408786e2021a037c37d00dd055e2fe825082a31c8c105410988aa0d9a082c10505b5026e0848036805f026c017414f80320b2a05cc4ad0171050e00781a8826f05ec0b141358afa4bba095c17100a504a615c83988247025437a411f8c461ba208ac6a5065902e60ee849280a300f400a945f2a2e130c05c8037007a517c02d826918be036ca2f8123033a16ec67b403d877e077ca2f801100ae0144345803d280e23f4091807f0526)))) (q (q (ReplayFast.packedGroup 6 0xac69595c525aa1b0403e80832e6e01ca04cc0ad013241c2057c0bd004502b60158177017a41c401b8ec1049a05748f98291034206ec8e040a5871e470204cc2f90103004c8fb4073800e100a017c5c10c4a59943038594803b00bc4e184e9003900be23388f72156593405280ad0aad007600e809911ee42ac14f85570d06010c35f86c317ca0c6c138401da156036c0408531015a270c06d87990132119c47b90ab2c9a13a44e08489029600740af832f100209dc0e680b90069007606d8081053e1e043c188150f1a2044377801d094a272c017867d06860e0403940ad81b6020485593172c99029629286831026096204cc0412999021e54682c11331018e031939480cf001c1384063827e2024003843680bb09f4373405980820c1202bc0bf00c5005e00b80db00ad005e52389e90166005c5aa8bad11d2255c4ad80470f7a1f6442587d30f921f6c3bd86d30e9607d422d8333073a5684340867f0c5218ac04c879b015a1ee413c835506a2070417788a280af011c4f4801716aa2a6c1b680b3015e2e543ed879102d227a40fa8189025a291a00bc04713d202cc02b813701922dc4230874b148e0cf400b405793d202cca1c80a480a71d0401a404780a6001c023803c807f011c0298a9d007e27ac524805900ae0f3c5d7405980a600f202bca4900a62a741a1808f14162cf41bb802700ca0e045ab4053949200fc5b989eb01b62ebc3a3947d067a1f5c3ed87851062080ca4d8ba509d22eaa01fc03f175e2924a3e87db0e8e014c5d280570a762a7202bc831007e2ebc2748bab09ea15aa029c03f175e2924a3e87d70f0a0de43a381f1008e03449c98a0b00d60b52023c33d149100fe524833d000e036c01ec08f141603ca013c169067a07ac1bb8149058e0c4c1cd87130e2a1f34043400d8e5e10aca6f87de800f03d400685fd100600f401383e5001e005401683432e5211c436180072bde3274071808300fa00ac10c81fd19e64f7cb2a84e90bde06fc7d78883008206ac095864e807b0fd40064007800e00341f2926b007a0fcc008800d0c6e039201ec03d000e0f94935800d01ea17f401f8639008d00fe006803f14f100f600680f5007a019c46d403f801a00f407a822311b500f64208057001a03d412f814500ba0164008800f004e17f401e83e50c321d541528053007e0a4ca878b83048a0864053c047005500fe07a825f00ba0034008800f002a0a9443b875507ca016402b803f034a06140a64053801a051401380f50bfa5c5c0fe952307f600fc41187a301821eda013c00d001e029c0208027040204ec182814307e5009e00680f50bfa5c5c0538041001e597c1f283bd289a014c47e9523004e1d42053c0a701ee003407a85fd0c42003cb9496f5072a139c275807d2c2a278c41c808329b612ac35382d105c903de053800d01ea00acb7a84eb0431038e00680f529b6236a060c00d005a191c12e80e2814f029c00680f50bfa4e5400797292dea0e5406080832db211da060c07d0bde00aa053c00d01ea17f49ca86212e525bd401683950d86029c6c49615168a0a0a053c08300fa04cc0158171083a3eaa03fcd3d224500361f2800d01ea0aec23f80a7002603d400682bb00fe11fc9ca94db052609ac053860f2955003603f926b001a01fc9ca80c1014e1db463b86b081eb03d407b86c3014d03ee02e883a81ef1b2c00440f5806e4f0400782bb08fd03c6150800f02a503be36c86d7116a2602070c08f129a03ca023c08300f900265e5800f002a00dc0048d1d2de62d3c337877d01e90026023861f2de618e40788008808f187c023926b000e0384b7940478c3e18644018047184e4fba023c03704de0284023828d0c3e1864401800f002a1d541ca8c27021e1f7c0038011051204541a24047806e0284197802d0c3e1884401800f002a1d541ca96f3021e1eb437587df2be6139c0aa834505264d041b4838709d200fc0c980ef1b5230ba004c02d0c3e18644018009184e03da004cbcb0942187c30c8803001e00549358009072a309c6ac8b4f2a46011a07bc0370142011c30c839507e6061411440479a0e03dc01b861f001e03ec02380fd00be53e4103818681fb017c00789ab29f20602023c041008d03ee93580830a1626ac3a882b3110a2a1c38c815b088d03de30f826f01e34fbc401802d0eaa0fcc18b8205000e49ac04183ee811317f400540518cb2093a009c5fd0111002e2dd800b0026599407e4013806e1dbc00880f10112099413180fb00f61d4c00987111b5a1b74082950e802700dc132876f0026098c2b0801f00a202241c0810c8017007c01b805101e2022413282630b76002c07e87270b9e599403d80f7070215e40e68de1021b0b4c01a40fd806e03c400f80150eae17dc359811f0b0d03ee07d85bb01e24dec21640fb851e007ca7b829107b903c601b826501e2007c345808905220f4a078c5a90bf603c4216826500f503c62d4808901e2099400f94e71292014449c40f1803e06d204ec0f101f62ba451080fd28fa1f5c3c2833d026202740b040fd95f604341c0805f15f6036c5328acd01f62884574812f067a4c5c57b810d06d203c44da80fd0006052c2748aee821b2bec06d8a65144203ec1bb829681fb288407d8ae915f6036c532812f01e226d40f78acd2d621bc499240fb89d603c457b80fb15f6) (q (ReplayFast.packedGroup 6 0xa6007803b0006114c21e80bd15062c5c0148023016a00ec21e84530bda151c0078a4302420d2c096828b01e63df40ef8a688053000c01d800f08a6008404e83e1017e5cdc09380188043003c0018235006e00ec228843d08a62c949d096ba8007000c05180030052025403e935b004207fc363869f0206007c0944029800601f406b8029052213c2014c00300fa21e4010c1930075000e00380030102002403e8003006a18e404080150be617e41d383e702a20084024802900ba012c029405d93560d044c44053857a2b5a025c00301020af452c81ed158d0126001807d0c720e9c00a85f90be6054445683e7006a0204046804909ce11ac01685db10d501269ca854b00ea252201ac003010201f431c80150eb213a42758071272a00242f985f90d7e0e9c35983e7115a210c2358833006a112454980b7133900d631c802925ee154c075828300962ea417540218006020456d82bd13b9000e02f8003006a12bc03e802104fa242c1d0806913ba53043ed87ff0f221f5c3e289c9287208d402482c5097e0174043806f13ad01264ed89d10c5a0a54a27831113aa08443d782a9018610a4274923c8043000c01a89db095e08d403e8295139a0dac010935b121627444e483a10c5a0b1cb1887d70fb61f143ff95f100be052418883130f5e070c049403583e2017a010c00304e6008402f89c9139a07c402480cb0181008603e8003139a0dac4ed874b095e08741a18de100be051c133833d00d64f22001c4af00fa07d416080210192014c1b5800304e60a0405c821d0686378402f8147006a099c19e8b8900d6552a05ccb310662032c05c8b8881970b1c198836b196a5302001c0c900a60dac16081f5095e08d403e829526b6242c5b48b3101960cc41638003151a036c5c486d3298252f43eb87db273a1f143ff871f00be0c443d784430851032616084af00fa09f4064890b071e01a41bc8b8880d3001c1ab83810dba072c0eb81d927ce140c03440b981b602e2010c02113b612bc03e80d102360d2406e873501aa515c0648dc906ee021a06ac34307710346257807d01a2087428c40d193b601f406a80c900a62cc416380d081ab0da41b581d9169903460038b310662276c8ac80d1151a069c0858f3501da3a62068c9db01922cc4198800281930b0403e80d1010e03245c0817f06ae2e241e7805e81930344043816b058203241c08b890a42362c02f40c989de034404382c100fa50e45b4827d03ea0a1c06a836503ae48cc66b80c881ab09f436e8b890e8e15fa068c2c100fa50e45b4837f2cfa33d414386e5081a2e04064c1092b6103064ee80db133102e60018086812711042144035800e00d2001c05f0092014c00181490125014e1608b4c8093272401389cc806b014c03e801504ce09c410e84b307a600d41c082d314560122029c08100fa005400380530fa20e04320884f07a5014e00a800b2b1609a41108be30e9e22f402940b3a85209c2040d72900f9000e09683710005017e51d82c1131100ee01d806b020e00ec03593c1057e017c832802b017a00ec0358dc5010254ac4bf4081a85601f411e80b880bf00ec040803b00d64f0401d806b001e039c05980c100be47645c691c90056028ca9584c52d3201f202fc05f0436475a060c03b00d60302059c03b00d602cc060c007014902fe9a385b4816700ec00780bd005601aca1580b900be001ca95804f0b7206ec31182131b525bc405940b980fa5abc1ab8b32807700ec05c94db009d00ee1d980b9017e02d404d80bd02fa00ec00f800701460a4420180af024617448328083106d02fe00383b3017e007c04180370ec600ac094807c817f007c201885f006e02fcb6697372c6e1ad423f800f0146182407487f10ba258d40628436817f11fc1d981a5150e0acc10987970f3e1d7ca6a8c5b2e6e1674a139637056102e600393c11d563adc1c7802a8167039c846823b240d0006000930e81630e1c5408064814f1df403140a5857e09c204cc6b30b0d0246404804e8103093401540798082193a027c08120e2013c17c80788103001c8cb404f81020024003804f11b2384a040c04f005602040039197098a0a340524081800e02441349071000e465c02782f90da247da027c099009e001c04085bb014e186409a8480814f02640278091812205ba04cc081000e004c8cb91f705f241c2040c04f014d01e635f91f6809f001c027919700560a440524075ad6a0a3c2dd82ab005a237a027c00720e200ac8cb824b00623d5414a91e300ea0264040820f0f3a1e943d48771042a432c1318ec1009e03b419e80788133478c01590710062465c1258075013200ac8388031232e092c03a8037015b1afcb2c4099a32e41c4018802b04963d540488099135612bc07680391d810266015824b052a0244040820f0f3a1ea410a90cb04c6087404c8ec0810316dc040409981da0e8203ad1e323ea020c03a4091a0e202b411a80b30132007c08091f50062024400c807523c5024604c801f015a001c13480910da2230a048c099003e02b40038269017253f435085df01be1ad40598101006241c411a91f52aa21e943bb847f1eaa07fc0e781cd01ce0a3487e80910162139c431822b23e502e60038099015a007c00780d50ca902660038099015902ce05680b310a202668cb809904e102ce83880af003e) (ReplayFast.packedGroup 6 0x13c1d78033084200b2014c0290026001c1d786bf014e0a9a019c66f092d004e00384e300260032018c005013100360028007246e00cc405870b098634d2005c00500620014005800c802f00cc21b80138082508a005c0130d661b1400580050b0d004e00382690006002c002805f014e1b54041804f130e5cdc36883b500761314a1c80588017001400386230c360034013800b00d209a2005c005001a000c02f80a7009e0ed401380070c36178c2fb80130016019c313801709ce01ec6d6829100a259644a44017800a00fcabe801680d7190caf74049867a01fa018c00d004f001c018800500920ffc0134059851a1a62018c005009200dc01880f9004f0cf40134031800a36d2013c09d00920b0401380db00d60de402c809d0e960b0427484eb00622e4c03b402780f2009c275837700b3054c02c402d805a46ba00fc1090882007a011c03f08a6116c011400d801a0562010c00d00410206006816e80ff003447d401d801a0072007c00f01a501f600682e8802f003400b4079801a038203ac00f01dd01ce006816480e3003404f406f801a0212036c00f03b501ae00681ae80d3003c2b14067801e217202fc00d03690176007857480b300346b74057801a594a02ac00f15c1014e0068c5e809700344a64049801a025a022c00f112d00ee00690aa8073003c3944031801a26c2013c00d1325008e00689d2803f00344e84019801a276200ac00d1331003e00a800d800e008c01d800d003e003c0938cbe801f007c007803b0046114c018845114a600640068027142e03c2013c00d004d007e007803b0046114c018845114a600340b38341003e054c013caa3020d008e01880230072003c01880270e9600ec05e881710c202ac22b818f2c020644079816b02d2143c98f8b7f16960474a54403980760cf44304031804600c400680a4806300c40ff800d0a3608dc0224031806200e4022c00d2742003c088803a807300341334031801a03e2016d08d05ee4002000c001171228ec013800700060cf41bc802d22290006013937b1476001c000833d0079009e013833d1475009e5c28003004d00b61b48001008e000c51d88b1098d009e06381ac8003000c2758159001a497451d8001004e2a342758515131a2e12013c03b001a13ac0fd80bd0fe500062758001170a1164014400193b600045c48db7004d00064ed837909d60002013c53d0db600041b48826800300ec5c280030001007e00f80190d42008c0138c7f016a02ec5a98079045e1afc0f140278046007c00780b5017636d41174023801a041a00fc0192d5a0036003800d006e00ec00f813f0165003600f80190076008c201847f2b8a00346e887510c12084c5ed84f10456230c4c3829c804700dc05a800d0032007c00380af0ec640bc81e854705f63dfa006c007001a00dca58817d01fe040405e803b0032007c0578763206621bc092808b1a950036a658019001e08946e84009800a00240038f4280133c1c0168009076617040068225008900360048f070b720ecc018802300163dbc0038f4304a6083c3ce875d0b8200ec00a87090e021bdc30d8f6d034a00342b18f1a801b3dbc00483b30152108c0068f5f010601541e6400d801a009a011c00907661afc0114035811216a2016c2f91ee1008eac68028801300247838f7101220c0c77840098efa3d52002c023000a003c00a80070c42187c30c80a7001217f432d865d0d7e0e9c01b872d0142055c09a85d5005a07e444a83ad032622b4194870d09d64d74146803507162d644fd805727be215c24d4035864a259c4354009804600241ca81928013002401c8759000a029c04180030c425c5c02488cd1ad200d2024c007001e07a201cc007001e00240f480090eb2008c39c8005014e020c001807f030a1d4201ace410ea1008e01480a70046001c00294c5015a2f72014c0030055008ea6d80050056000c01c8082800b003c00380232e6e001405092830569008e0118613006d009e12484dd01f5008e01185fd00cd008e31b8009000e0e9c30381f900da496405380a08043045c13d401b80460084826801b0bfa40b482480a7006e000c82183ed1ca5006e00d8757036a412200dc01b00420264826401b80424134310801b0dee1c0400986a32d65006e31080150042413400380270052006c825807b0435006e3048021209a143c6d6885d0baa174c822801b208654ac08c401b80424134310800b1ca60f8c00d402980424134310800b000e40b404f8003014e08fa013c007247e4124823870f0822412a011c01920590086824801b07e20fac72994db2085006e001902c8033006401d801b01ae13c4186401b803221e400c803b01ae000c0c986c7003e25e4a95801a803300ec01081070962003c001845308a2001c03994db00325cdc35a9637284e294c19e89490342320a010c00f004200ec0018453013a114405d80b5017a00a401195c72742294c628833d004e0d0c6f086a101e6088c1754027801e00ec01480232742000c229845114a60cf405e8c512d4629bc010809d1686009c5ae8851285602f40018aa3198203cc2fd85f70dc203146758c66804702d404d801f0076000c22980bd006a18cc011854705220ce412394b107d60b9a01ac101016a026c00f803b000600a406c80bd00b2008c1488339048e0ddca5883eb20c1))) (q (ReplayFast.packedGroup 4 0x642bc81cf039a029c004937b002613ac006808f052201c4007843928e6000c46185cf0b265ad41c08267000a09fc1418015002e00aa002c735014e5424af7805d002200143a240198e1e0032002c0050039005e002803a802b0014011400d800e0054009874f00ea003438840158016036c275808f004e1114009c6af00120114067400d800e01ea001c00700d90006005800d0eae000c0008031000e0094031800928a20014201826b01f2009c19d93ed1579003627487570006002400280070c3a1b54018806d004a1192001c005005d00060058001000a065a000c00d001600040538009000e13ac3ab84e9011e000c230805700f2012c1ba8049008602c403286a1004a0b8c0a785bb0036044c16680388007023c0028007008e00f4505837500860b8c00d848909290006001800d0002001c00984eb1469004e19e84eb028100064668005000201bc039874b09ce008419e801308c62a2c19b8b788027005414d80188007123c0018007001a04f40a0808f089500360058009000a001c3ab84e903fa31dc36a8d69006201b4012842500c10026004800500fa007c00040098012002c003800d002613ac00b40138b820134275800a8013001400380092a5600ac00183af0d7e020cb9b856504d20202004c013001a001c004802929b6) (q (ReplayFast.packedGroup 1 0x4c001803726f6014c01a8753000e00642bc81cf039a029c0048623000a100c02d859d08720154035947301990016266843705060052001c753000e) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35480 : (runProg 6 (evenMask 217) (s35480,get4 s35480 0) p35480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35480 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R Z7154 u104 104),(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4904 u76 76),Z7765,(R (R Z810 u76 76) u96 96)⟩,⟨Z1912,Z6018,Z1912,Z1912⟩,⟨Z2700,Z6659,Z2700,Z2700⟩⟩,⟨⟨Z173,(R Z4010 u100 100),(R Z7264 u82 82),Z173⟩,⟨(R u86 Z1053 86),Z5137,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2125,(R Z6142 u104 104),Z2125,Z2125⟩,⟨(R u26 Z2983 26),Z6790,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z390,Z4342,(R Z7454 u104 104),Z390⟩,⟨(R u26 Z1307 26),Z5447,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2331,Z6291,Z2331,Z2331⟩,⟨(R u118 Z3214 118),(R Z6906 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z669,(R Z4733 u76 76),(R Z7617 u104 104),Z669⟩,⟨(R u86 Z1535 86),(R Z5780 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2512 49),Z6495,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3432,(R Z7040 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7185 u82 82),(R u65 Z32 65)⟩,⟨Z950,(R Z4934 u76 76),(R Z7827 u104 104),Z950⟩,⟨(R u38 Z1942 38),Z6058,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6719,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4064 u76 76),(R Z7310 u88 88),(R u65 Z233 65)⟩,⟨Z1167,Z5179,Z1167,Z1167⟩,⟨Z2155,(R Z6176 u82 82),Z2155,Z2155⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6817,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4458,(R Z7511 u88 88),(R u65 Z447 65)⟩,⟨Z1382,Z5493,Z1382,Z1382⟩,⟨Z2358,(R Z6366 u88 88),Z2358,Z2358⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6939 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z710,Z4765,(R Z7653 u104 104),Z710⟩,⟨Z1659,Z5838,Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6538,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z7071,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R Z7216 u82 82),(R u65 Z66 65)⟩,⟨Z976,(R Z5032 u76 76),Z976,Z976⟩,⟨(R u38 Z2033 38),Z6088,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2850 127),Z6739,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4122,Z7342,(R Z295 u102 102)⟩,⟨(R u32 Z1202 32),Z5240,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 Z2177 108),(R Z6202 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3112 124),(R Z6841 u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4578 u100 100),(R Z7536 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1411 32),Z5643,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2384,Z6414,Z2384,Z2384⟩,⟨(R u127 Z3263 127),Z6974,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4807,(R Z7690 u104 104),(R u15 Z731 15)⟩,⟨(R Z1763 u102 102),Z5875,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6572,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3550,Z7101,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R Z7238 u82 82),(R u65 Z127 65)⟩,⟨Z1005,Z5068,Z1005,Z1005⟩,⟨Z2049,Z6118,Z2049,Z2049⟩,⟨Z2912,(R Z6760 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z4206,Z7376,(R u79 Z344 79)⟩,⟨(R u26 Z1291 26),Z5291,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2230,(R Z6232 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3163 127),Z6880,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4664,Z7574,(R Z589 u44 44)⟩,⟨Z1495,Z5706,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6455,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,Z7006,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),Z4877,Z7729,(R u79 Z754 79)⟩,⟨Z1821,Z5959,Z1821,Z1821⟩,⟨Z2645,Z6615,Z2645,Z2645⟩,⟨Z3632,Z7124,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,Z7160,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4917 u76 76),(R Z7779 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),Z6028,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6672,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z190 u100 100),Z4028,(R Z7271 u82 82),(R Z190 u100 100)⟩,⟨Z1075,(R Z5152 u100 100),Z1075,Z1075⟩,⟨Z2133,Z6147,Z2133,Z2133⟩,⟨(R u124 Z2994 124),(R Z6795 u88 88),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4360,Z7487,(R (R Z403 u88 88) u104 104)⟩,⟨Z1350,(R Z5466 u100 100),Z1350,Z1350⟩,⟨Z2344,Z6311,Z2344,Z2344⟩,⟨(R u118 Z3220 118),(R Z6911 u82 82),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z692,(R (R Z4741 u76 76) u100 100),Z7633,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5787 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2517 49),(R Z6507 u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3439,(R Z7044 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R (R Z7195 u82 82) u104 104),(R u1 Z37 1)⟩,⟨Z961,(R Z4963 u76 76),Z7839,Z961⟩,⟨Z2002,Z6064,Z2002,Z2002⟩,⟨(R u63 Z2808 63),(R Z6724 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z244,(R (R Z4082 u76 76) u100 100),(R Z7316 u88 88),Z244⟩,⟨(R Z1176 u88 88),Z5187,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2163 108),(R Z6182 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),Z6821,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R Z4476 u100 100),(R (R Z7515 u88 88) u104 104),Z455⟩,⟨Z1390,Z5507,Z1390,Z1390⟩,⟨(R u38 Z2362 38),(R (R Z6375 u88 88) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3251 127),(R Z6949 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,Z4772,(R Z7660 u104 104),Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5844,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6543 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R Z7084 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R (R Z7220 u82 82) u104 104),Z88⟩,⟨Z980,(R Z5039 u76 76),Z980,Z980⟩,⟨Z2037,Z6098,Z2037,Z2037⟩,⟨Z2865,Z6744,Z2865,Z2865⟩⟩,⟨⟨(R u15 Z308 15),Z4142,Z7354,(R u15 Z308 15)⟩,⟨(R u26 Z1241 26),Z5251,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2181,(R (R Z6207 u82 82) u104 104),Z2181,Z2181⟩,⟨(R u124 (R u108 Z3116 108) 124),Z6847,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4622,(R Z7545 u88 88),(R u15 Z518 15)⟩,⟨Z1452,(R Z5666 u100 100),Z1452,Z1452⟩,⟨Z2393,(R Z6423 u104 104),Z2393,Z2393⟩,⟨(R u63 Z3272 63),Z6981,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4828 u100 100),(R Z7698 u104 104),(R (R u15 Z741 15) u31 31)⟩,⟨Z1786,Z5895,Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z6580,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,Z7108,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R Z7245 u82 82),Z139⟩,⟨(R (R Z1018 u82 82) u88 88),Z5090,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2084,Z6124,Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6767,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z356,Z4228,(R Z7400 u88 88),Z356⟩,⟨(R u26 Z1295 26),Z5295,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6246,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3175,Z6889,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4684,Z7584,(R u15 Z621 15)⟩,⟨Z1500,(R Z5765 u100 100),Z1500,Z1500⟩,⟨Z2454,Z6460,Z2454,Z2454⟩,⟨Z3335,Z7013,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z760 15),Z4885,Z7740,(R u15 Z760 15)⟩,⟨Z1828,(R Z5964 u82 82),Z1828,Z1828⟩,⟨(R Z2669 u60 60),Z6626,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7171,(R u65 Z24 65)⟩,⟨Z917,(R Z4924 u76 76),(R Z7799 u104 104),Z917⟩,⟨(R u38 Z1926 38),(R Z6034 u82 82),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2743 113),Z6698,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4038,(R (R Z7277 u82 82) u104 104),(R u1 Z200 1)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5165,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2141,Z6158,Z2141,Z2141⟩,⟨(R u124 Z3005 124),(R (R Z6799 u88 88) u104 104),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4430 u100 100),(R (R Z7494 u88 88) u104 104),(R u1 Z414 1)⟩,⟨(R Z1362 u31 31),(R Z5470 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u38 Z2350 38),Z6348,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3226,(R Z6918 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z697,(R Z4748 u76 76),Z7642,Z697⟩,⟨(R u32 Z1621 32),Z5823,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2526 113),Z6520,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R Z7049 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R (R Z7204 u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z967,(R Z4988 u76 76),Z967,Z967⟩,⟨Z2022,Z6072,Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R Z6731 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4098 u76 76),Z7321,(R Z268 u22 22)⟩,⟨Z1181,(R Z5212 u100 100),Z1181,Z1181⟩,⟨Z2168,(R Z6190 u82 82),Z2168,Z2168⟩,⟨(R u124 Z3101 124),Z6828,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4510,(R Z7522 u88 88),(R u26 Z475 26)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5614 u100 100),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u38 Z2366 38),(R Z6398 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3255 127),(R Z6956 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,Z4778,(R Z7670 u104 104),Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z6555,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3506,(R Z7091 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3832,(R Z7227 u82 82),(R u1 Z100 1)⟩,⟨Z984,(R Z5047 u76 76),Z984,Z984⟩,⟨(R u38 Z2041 38),(R Z6103 u82 82),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2881 u54 54),(R (R Z6750 u82 82) u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u15 Z320 15),Z4170,Z7359,(R u15 Z320 15)⟩,⟨Z1280,(R Z5269 u100 100),Z1280,Z1280⟩,⟨Z2203,(R Z6212 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z6856 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4640,(R (R Z7551 u88 88) u104 104),(R u79 Z551 79)⟩,⟨(R Z1469 u31 31),Z5682,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2398 u102 102),Z6436,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3292 127),Z6992,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4860 u100 100),(R Z7705 u104 104),(R u79 Z745 79)⟩,⟨Z1808,Z5915,Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z6598,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,Z7112,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,(R Z3974 u76 76),(R (R Z7250 u82 82) u104 104),Z158⟩,⟨(R (R Z1022 u82 82) u88 88),Z5099,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2107,Z6131,Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z6772 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z369,Z4240,Z7412,Z369⟩,⟨(R u26 Z1299 26),Z5303,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2300,Z6260,Z2300,Z2300⟩,⟨Z3200,(R Z6894 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z4696,Z7596,(R u79 Z646 79)⟩,⟨(R u26 Z1506 26),(R Z5770 u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2478,Z6472,Z2478,Z2478⟩,⟨Z3357,(R Z7021 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4890,(R Z7748 u104 104),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1837,Z5982,Z1837,Z1837⟩,⟨(R Z2673 u60 60),(R Z6638 u104 104),(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3651,Z7134,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7178 u82 82),(R u65 Z28 65)⟩,⟨Z940,(R Z4930 u76 76),Z7812,Z940⟩,⟨(R u38 Z1933 38),(R Z6047 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6707,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4052 u76 76),(R Z7291 u82 82),(R u65 Z225 65)⟩,⟨Z1141,Z5173,Z1141,Z1141⟩,⟨Z2145,Z6168,Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6806,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4448,(R Z7503 u88 88),(R u65 Z437 65)⟩,⟨Z1370,Z5488,Z1370,Z1370⟩,⟨Z2354,(R Z6358 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z6924,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,(R Z4758 u100 100),Z7646,Z706⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5828,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2530 113),Z6532,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,Z7058,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R (R Z7211 u82 82) u88 88),(R u1 Z45 1)⟩,⟨Z972,(R (R Z5017 u76 76) u100 100),Z972,Z972⟩,⟨(R Z2028 u104 104),Z6079,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),Z6735,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,(R Z4110 u76 76),Z7333,Z284⟩,⟨(R u32 Z1191 32),Z5219,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2173 108),(R Z6196 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3108 124),Z6835,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z503,(R Z4568 u100 100),(R Z7527 u88 88),Z503⟩,⟨(R u32 Z1400 32),Z5631,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2377,Z6406,Z2377,Z2377⟩,⟨(R u127 Z3259 127),Z6967,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z723,Z4800,Z7677,Z723⟩,⟨(R (R Z1759 u100 100) u102 102),Z5861,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2551 49),Z6560,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,Z7096,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7232 u82 82),(R u65 Z116 65)⟩,⟨Z988,(R Z5063 u100 100),Z988,Z988⟩,⟨(R u38 Z2045 38),Z6110,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2885 u54 54),(R Z6754 u82 82),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u79 Z335 79),Z4194,Z7366,(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),(R Z5274 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2218 108),(R Z6222 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3152 127),(R Z6868 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4658,Z7567,(R Z562 u76 76)⟩,⟨Z1479,Z5692,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6448,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),Z6997,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4864 u100 100),(R Z7715 u104 104),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),Z5954,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6603 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,Z7118,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z162,Z3984,(R Z7256 u82 82),Z162⟩,⟨(R Z1046 u22 22),Z5130,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2115,Z6136,Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z6783,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,Z4322,Z7443,Z377⟩,⟨(R u26 Z1303 26),Z5309,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2326,Z6279,Z2326,Z2326⟩,⟨Z3209,(R Z6901 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),Z4712,(R Z7605 u104 104),(R u79 Z657 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5775 u100 100),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R Z2504 u104 104),Z6483,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3395,Z7035,Z3395,Z3395⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4897,Z7755,(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1874 38),Z5996,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u124 Z2684 124),(R Z6643 u104 104),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3682,(R Z7145 u104 104),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7155 u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4906 u76 76),Z7767,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1913,Z6019,Z1913,Z1913⟩,⟨(R u49 Z2719 49),Z6663,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z179,(R Z4012 u100 100),(R (R Z7265 u82 82) u104 104),Z179⟩,⟨(R u86 Z1057 86),(R Z5149 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2128,(R Z6143 u104 104),Z2128,Z2128⟩,⟨(R u26 Z2984 26),Z6792,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z400 u88 88),Z4350,Z7458,(R Z400 u88 88)⟩,⟨(R u26 Z1308 26),Z5451,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2338,Z6292,Z2338,Z2338⟩,⟨(R u118 Z3217 118),(R Z6907 u82 82),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z671,(R Z4734 u76 76),Z7622,Z671⟩,⟨Z1536,(R Z5782 u100 100),Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6500,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3433,(R Z7041 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R Z7189 u82 82),(R u65 Z34 65)⟩,⟨Z951,(R Z4936 u76 76),(R Z7829 u104 104),Z951⟩,⟨Z1977,Z6060,Z1977,Z1977⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6720,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4070 u76 76),(R Z7311 u88 88),(R u65 Z237 65)⟩,⟨Z1168,Z5180,Z1168,Z1168⟩,⟨Z2156,(R (R Z6178 u82 82) u88 88),Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6818,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4460,(R Z7512 u88 88),(R u65 Z449 65)⟩,⟨Z1387,Z5496,Z1387,Z1387⟩,⟨(R u38 Z2359 38),(R Z6368 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3248 127),Z6945,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z712,Z4767,Z7654,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5839,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6539,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,Z7081,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R Z7217 u82 82),(R u65 Z68 65)⟩,⟨Z977,(R Z5033 u76 76),Z977,Z977⟩,⟨(R u38 Z2034 38),Z6090,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2852 127),Z6740,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z4130,Z7349,Z300⟩,⟨(R Z1205 u22 22),Z5243,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2178 108),(R Z6203 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3113 108) 124),Z6842,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4580 u100 100),(R Z7538 u88 88),(R Z510 u90 90)⟩,⟨(R u124 Z1429 124),Z5647,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2386,Z6416,Z2386,Z2386⟩,⟨(R u63 Z3266 63),(R Z6975 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4809,Z7693,(R u15 Z732 15)⟩,⟨Z1765,Z5879,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6574 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3572,Z7104,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R Z7240 u82 82),(R u65 Z128 65)⟩,⟨Z1006,Z5069,Z1006,Z1006⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,⟨(R u49 Z2920 49),(R Z6761 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4214 u100 100),(R Z7380 u104 104),(R u79 Z346 79)⟩,⟨(R u26 Z1292 26),Z5292,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2241,(R Z6240 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6882,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4672,Z7577,(R Z590 u44 44)⟩,⟨Z1496,(R Z5761 u100 100),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6456,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R Z7009 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),Z4879,(R Z7734 u104 104),(R u79 Z755 79)⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨Z2647,Z6616,Z2647,Z2647⟩,⟨Z3633,Z7125,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,Z7162,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4918 u76 76),(R Z7781 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),Z6030,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6690,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4030,(R (R Z7272 u82 82) u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),(R Z5153 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2134,Z6148,Z2134,Z2134⟩,⟨Z2997,(R Z6796 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4366,(R Z7489 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1355,(R Z5467 u100 100),Z1355,Z1355⟩,⟨Z2345,(R Z6322 u104 104),Z2345,Z2345⟩,⟨(R u118 Z3221 118),(R Z6913 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z693,(R Z4744 u76 76),Z7635,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5817,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z6511,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,(R Z7045 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7201 u82 82),(R u1 Z38 1)⟩,⟨Z964,(R (R Z4981 u76 76) u100 100),Z7841,Z964⟩,⟨Z2015,Z6067,Z2015,Z2015⟩,⟨(R u63 Z2811 63),Z6727,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z247,(R (R Z4084 u76 76) u100 100),(R Z7317 u88 88),Z247⟩,⟨(R Z1177 u88 88),Z5189,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2164 108),(R Z6184 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),(R Z6822 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4482,(R Z7518 u88 88),Z459⟩,⟨Z1392,(R Z5610 u100 100),Z1392,Z1392⟩,⟨(R u38 Z2363 38),(R Z6380 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3252 127),(R Z6951 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,(R Z4774 u100 100),Z7664,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5847,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6544 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,(R Z7085 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R Z7223 u82 82),(R u1 Z90 1)⟩,⟨Z981,(R Z5041 u76 76),Z981,Z981⟩,⟨Z2038,Z6099,Z2038,Z2038⟩,⟨Z2877,Z6745,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z309 15),(R Z4152 u100 100),(R Z7355 u104 104),(R u15 Z309 15)⟩,⟨Z1273,Z5254,Z1273,Z1273⟩,⟨Z2182,(R (R Z6208 u82 82) u104 104),Z2182,Z2182⟩,⟨(R u124 (R u108 Z3117 108) 124),(R Z6849 u104 104),(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4634,(R (R Z7546 u88 88) u104 104),(R u15 Z519 15)⟩,⟨Z1456,(R Z5668 u100 100),Z1456,Z1456⟩,⟨(R Z2395 u102 102),Z6426,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6982,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4835,Z7701,(R u79 Z742 79)⟩,⟨Z1787,Z5903,Z1787,Z1787⟩,⟨(R u49 Z2598 49),Z6587,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,Z7109,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R Z7247 u82 82),Z141⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5092 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2099,Z6126,Z2099,Z2099⟩,⟨(R u113 Z2943 113),Z6768,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z359,Z4232,(R (R Z7404 u88 88) u104 104),Z359⟩,⟨(R u26 Z1296 26),Z5297,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6248,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3177,Z6890,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z4690,Z7585,(R u15 Z622 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5767 u100 100),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R Z2475 u44 44),Z6462,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3351,Z7015,Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4886,(R Z7741 u104 104),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1830,Z5968,Z1830,Z1830⟩,⟨Z2670,Z6627,Z2670,Z2670⟩,⟨Z3642,(R Z7130 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R (R Z7174 u82 82) u88 88),(R u65 Z25 65)⟩,⟨Z922,(R Z4925 u76 76),(R Z7800 u104 104),Z922⟩,⟨(R u38 Z1928 38),(R Z6035 u82 82),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2744 113),Z6699,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4040,(R Z7279 u82 82),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5166,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2142,Z6159,Z2142,Z2142⟩,⟨Z3008,(R Z6802 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z415 1),(R Z4432 u100 100),(R Z7500 u88 88),(R u1 Z415 1)⟩,⟨(R Z1364 u31 31),(R Z5472 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2351,(R Z6350 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6920,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,Z4751,Z7643,Z702⟩,⟨(R u32 Z1623 32),Z5824,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2527 113),Z6523,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R Z7050 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R (R Z7205 u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5013 u76 76) u100 100),Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z6074 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),Z6732,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,(R Z4100 u76 76),Z7329,Z275⟩,⟨(R u32 Z1187 32),Z5215,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2169,(R Z6192 u82 82),Z2169,Z2169⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6829,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4560 u100 100),(R Z7523 u88 88),(R u26 Z478 26)⟩,⟨(R u26 Z1396 26),(R Z5616 u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2367,(R Z6399 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3256 127),(R Z6958 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,Z4780,(R Z7672 u104 104),Z720⟩,⟨Z1712,Z5854,Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z6556,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,(R Z7092 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R Z7228 u82 82),(R u1 Z102 1)⟩,⟨Z985,(R Z5051 u76 76),Z985,Z985⟩,⟨(R u38 Z2042 38),(R Z6104 u82 82),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2882 u54 54),(R Z6751 u82 82),(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u79 Z328 79),Z4174,Z7361,(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),(R Z5270 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2212 u44 44),(R Z6218 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),Z6862,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4646,(R Z7556 u88 88),(R u79 Z555 79)⟩,⟨(R Z1470 u31 31),Z5686,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2399 u102 102),Z6438,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3293 127),Z6993,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4861 u100 100),Z7708,(R u79 Z746 79)⟩,⟨Z1809,Z5931,Z1809,Z1809⟩,⟨(R u113 Z2623 113),Z6599,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3614,Z7114,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,(R Z3976 u76 76),(R Z7251 u82 82),Z159⟩,⟨Z1023,Z5101,Z1023,Z1023⟩,⟨Z2108,Z6132,Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z6775,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z372,Z4242,Z7422,Z372⟩,⟨(R u26 Z1300 26),Z5304,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2314,Z6264,Z2314,Z2314⟩,⟨(R Z3201 u54 54),Z6895,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),Z4698,(R Z7598 u104 104),(R u79 Z647 79)⟩,⟨(R u26 Z1507 26),(R Z5771 u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2479 u44 44),Z6478,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z765 15),Z4891,(R Z7750 u104 104),(R u15 Z765 15)⟩,⟨(R Z1843 u44 44),Z5990,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u124 Z2678 124),(R Z6639 u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3656,Z7136,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,(R Z7180 u82 82),(R u65 Z29 65)⟩,⟨Z941,(R Z4931 u76 76),(R Z7819 u104 104),Z941⟩,⟨(R u38 Z1935 38),(R Z6048 u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6713,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4054 u76 76),(R Z7307 u88 88),(R u65 Z226 65)⟩,⟨Z1142,Z5174,Z1142,Z1142⟩,⟨Z2146,(R Z6170 u82 82),Z2146,Z2146⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6811 u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4450,(R Z7504 u88 88),(R u65 Z440 65)⟩,⟨Z1371,Z5489,Z1371,Z1371⟩,⟨Z2355,(R Z6359 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R Z6925 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z707,Z4761,Z7648,Z707⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5831,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2531 113),Z6534,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,Z7062,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R (R Z7212 u82 82) u88 88),(R u65 Z62 65)⟩,⟨Z973,(R (R Z5018 u76 76) u100 100),Z973,Z973⟩,⟨Z2029,Z6080,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6736,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4112 u76 76),Z7334,(R u86 Z285 86)⟩,⟨Z1192,Z5221,Z1192,Z1192⟩,⟨(R u108 Z2174 108),(R Z6198 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 (R u108 Z3109 108) 124),Z6836,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4572 u100 100),(R Z7528 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5634,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2378,Z6408,Z2378,Z2378⟩,⟨(R u127 Z3260 127),Z6970,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4801,Z7684,(R u15 Z727 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5863,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6566,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3536,Z7097,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R Z7234 u82 82),(R u65 Z117 65)⟩,⟨Z989,Z5065,Z989,Z989⟩,⟨(R u38 Z2046 38),Z6112,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u118 Z2886 118),(R Z6755 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4196,Z7367,(R u79 Z340 79)⟩,⟨Z1287,(R Z5276 u100 100),Z1287,Z1287⟩,⟨(R u108 Z2219 108),(R Z6223 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3153 127),Z6870,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,Z4659,Z7568,Z579⟩,⟨Z1480,Z5699,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6450,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z6998,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),(R Z4865 u100 100),(R Z7717 u104 104),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),Z5955,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6604 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,Z7119,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z164,Z3990,(R (R Z7258 u82 82) u104 104),Z164⟩,⟨(R Z1048 u22 22),Z5132,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2116,Z6138,Z2116,Z2116⟩,⟨Z2961,Z6784,Z2961,Z2961⟩⟩,⟨⟨Z378,(R Z4330 u100 100),Z7444,Z378⟩,⟨(R u26 Z1304 26),Z5311,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2327,Z6280,Z2327,Z2327⟩,⟨(R u118 Z3211 118),(R (R Z6903 u82 82) u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4718,Z7611,(R u79 Z658 79)⟩,⟨(R u32 Z1516 32),(R Z5776 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2509 49),Z6490,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z7037 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z786 79),Z4898,Z7756,(R u79 Z786 79)⟩,⟨(R u38 Z1875 38),(R Z6002 u104 104),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u124 Z2688 124),(R Z6644 u104 104),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3683,Z7146,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R Z7157 u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4911 u76 76) u100 100),(R Z7769 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),Z6026,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6670,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z188 u76 76),Z4018,(R Z7268 u82 82),(R Z188 u76 76)⟩,⟨(R u86 Z1058 86),(R Z5150 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2130,(R Z6144 u104 104),Z2130,Z2130⟩,⟨(R Z2986 u60 60),(R Z6793 u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R Z401 u104 104),Z4354,(R Z7471 u104 104),(R Z401 u104 104)⟩,⟨Z1341,Z5453,Z1341,Z1341⟩,⟨Z2342,Z6302,Z2342,Z2342⟩,⟨(R u118 Z3218 118),(R Z6909 u82 82),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z676,(R Z4736 u76 76),Z7629,Z676⟩,⟨(R u86 Z1546 86),(R Z5783 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2515 49),Z6503,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R Z7042 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7190 u82 82),Z35⟩,⟨Z952,(R (R Z4956 u76 76) u100 100),(R Z7831 u104 104),Z952⟩,⟨Z1978,Z6062,Z1978,Z1978⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6721,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4072 u76 76),(R Z7312 u88 88),(R u65 Z238 65)⟩,⟨Z1171,Z5183,Z1171,Z1171⟩,⟨(R Z2159 u44 44),(R (R Z6179 u82 82) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3057 127),Z6819,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4466,(R Z7513 u88 88),(R u65 Z450 65)⟩,⟨Z1388,Z5503,Z1388,Z1388⟩,⟨Z2360,(R Z6372 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3249 127),(R Z6947 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z713,Z4769,Z7657,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5840,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z6540,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R Z7082 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R Z7218 u82 82),(R u65 Z70 65)⟩,⟨Z978,(R Z5037 u76 76),Z978,Z978⟩,⟨Z2035,Z6091,Z2035,Z2035⟩,⟨Z2855,(R Z6741 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z302 15),Z4138,Z7350,(R u15 Z302 15)⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,⟨Z2179,(R Z6204 u82 82),Z2179,Z2179⟩,⟨(R u124 (R u108 Z3114 108) 124),Z6844,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4586 u100 100),(R (R Z7539 u88 88) u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5649,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2387,Z6418,Z2387,Z2387⟩,⟨(R u63 Z3267 63),Z6978,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4810,Z7694,(R u15 Z734 15)⟩,⟨Z1770,Z5883,Z1770,Z1770⟩,⟨(R u113 Z2575 113),(R Z6575 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,Z7106,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R (R Z7241 u82 82) u104 104),(R u65 Z129 65)⟩,⟨Z1016,Z5070,Z1016,Z1016⟩,⟨Z2055,Z6122,Z2055,Z2055⟩,⟨(R u49 Z2921 49),(R Z6763 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,(R Z4216 u100 100),Z7387,Z349⟩,⟨(R u26 Z1293 26),Z5293,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 Z2269 108),Z6242,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3165 127),(R Z6884 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4678,Z7578,(R Z591 u44 44)⟩,⟨Z1497,(R Z5762 u100 100),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6458,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,Z7010,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),Z4880,Z7735,(R u79 Z757 79)⟩,⟨Z1824,(R Z5962 u82 82),Z1824,Z1824⟩,⟨Z2666,Z6619,Z2666,Z2666⟩,⟨Z3637,Z7127,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,Z7167,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4920 u76 76),Z7793,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z6031,Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6691,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4034,(R (R Z7274 u82 82) u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5154 u100 100),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2135,Z6155,Z2135,Z2135⟩,⟨(R u124 Z3002 124),(R Z6797 u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4422,(R Z7490 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1356,(R Z5468 u100 100),Z1356,Z1356⟩,⟨Z2347,Z6335,Z2347,Z2347⟩,⟨Z3222,(R Z6914 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z694,(R Z4745 u76 76),(R Z7636 u104 104),Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5819,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R (R Z7046 u82 82) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R (R Z7202 u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z965,(R Z4984 u76 76),Z7850,Z965⟩,⟨Z2016,Z6068,Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z6728,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4092 u76 76),(R Z7319 u88 88),(R u38 Z251 38)⟩,⟨(R Z1179 u88 88),Z5191,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2165 108),(R Z6186 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3099 124),Z6823,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4498,(R Z7519 u88 88),(R u26 Z471 26)⟩,⟨Z1393,(R Z5611 u100 100),Z1393,Z1393⟩,⟨Z2364,(R Z6387 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,Z4776,(R Z7667 u104 104),Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5849,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6546,Z2541,Z2541⟩,⟨Z3501,(R (R Z7088 u88 88) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7224 u82 82),(R u1 Z91 1)⟩,⟨Z982,(R Z5043 u76 76),Z982,Z982⟩,⟨Z2039,Z6100,Z2039,Z2039⟩,⟨Z2878,Z6747,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z315 15),Z4164,Z7356,(R u15 Z315 15)⟩,⟨Z1274,Z5255,Z1274,Z1274⟩,⟨Z2187,(R Z6210 u82 82),Z2187,Z2187⟩,⟨(R u124 Z3119 124),Z6853,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4636,(R (R Z7548 u88 88) u104 104),(R u15 Z531 15)⟩,⟨Z1464,(R Z5669 u100 100),Z1464,Z1464⟩,⟨(R Z2396 u102 102),Z6428,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6985 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4839 u100 100),Z7702,(R u79 Z743 79)⟩,⟨Z1788,Z5907,Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6588,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,Z7110,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z149,Z3885,(R Z7248 u82 82),Z149⟩,⟨(R Z1020 u82 82),Z5095,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2104,Z6128,Z2104,Z2104⟩,⟨(R u113 Z2946 113),Z6769,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z365,Z4234,(R Z7410 u88 88),Z365⟩,⟨(R u26 Z1297 26),Z5299,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6252,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3196,Z6891,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),Z4692,Z7587,(R u15 Z634 15)⟩,⟨(R u32 Z1503 32),(R Z5768 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2476 u44 44),(R Z6466 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3352,(R Z7018 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),Z4888,Z7744,(R u15 Z762 15)⟩,⟨Z1831,(R Z5974 u88 88),Z1831,Z1831⟩,⟨(R Z2671 u60 60),Z6628,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3644,Z7131,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7176 u82 82),(R u65 Z26 65)⟩,⟨Z927,(R (R Z4927 u76 76) u100 100),(R Z7802 u104 104),Z927⟩,⟨(R u38 Z1929 38),(R Z6036 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),Z6700,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4046,(R Z7282 u82 82),(R u1 Z213 1)⟩,⟨Z1129,Z5168,Z1129,Z1129⟩,⟨Z2143,Z6166,Z2143,Z2143⟩,⟨(R Z3016 u90 90),(R Z6803 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4444,(R Z7501 u88 88),(R u1 Z426 1)⟩,⟨(R Z1366 u31 31),Z5481,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2352,(R Z6354 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z6922,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z703,Z4753,Z7644,Z703⟩,⟨(R u32 Z1624 32),Z5825,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2528 113),Z6530,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R Z7052 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R (R Z7207 u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z970,(R (R Z5014 u76 76) u100 100),Z970,Z970⟩,⟨(R Z2025 u104 104),(R Z6075 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),Z6733,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4106 u76 76),Z7331,(R u86 Z276 86)⟩,⟨Z1188,Z5216,Z1188,Z1188⟩,⟨Z2170,(R Z6194 u82 82),Z2170,Z2170⟩,⟨(R u124 Z3106 124),Z6830,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z481,(R Z4562 u100 100),(R (R Z7524 u88 88) u104 104),Z481⟩,⟨(R u26 Z1397 26),Z5626,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u38 Z2368 38),(R Z6400 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3257 127),Z6959,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,Z4781,Z7674,Z721⟩,⟨(R u38 Z1723 38),Z5857,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2549 49),Z6558,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3519,(R Z7094 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R Z7229 u82 82),(R u1 Z104 1)⟩,⟨Z986,Z5058,Z986,Z986⟩,⟨(R u38 Z2043 38),Z6106,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2883 u54 54),(R Z6752 u82 82),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u79 Z331 79),Z4178,Z7362,(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),(R Z5272 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2214 u44 44),(R Z6219 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6865 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4652,(R Z7563 u88 88),(R u79 Z556 79)⟩,⟨(R Z1471 u31 31),Z5689,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2400 u102 102),Z6446,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6994 u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4862 u100 100),Z7711,(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),Z5943,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2624 113),Z6600,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3615,Z7115,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z160,Z3978,(R Z7253 u82 82),Z160⟩,⟨Z1039,Z5126,Z1039,Z1039⟩,⟨Z2109,Z6134,Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z6776,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z374,Z4244,Z7433,Z374⟩,⟨(R u26 Z1301 26),Z5306,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2318,(R Z6268 u104 104),Z2318,Z2318⟩,⟨(R Z3203 u54 54),Z6898,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z648 79),Z4700,Z7601,(R u79 Z648 79)⟩,⟨Z1510,(R Z5773 u100 100),Z1510,Z1510⟩,⟨(R u108 Z2492 108),Z6480,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4893,(R Z7751 u104 104),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨Z2680,(R Z6640 u104 104),Z2680,Z2680⟩,⟨Z3665,(R Z7138 u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R (R Z7181 u82 82) u104 104),(R u65 Z30 65)⟩,⟨Z948,(R Z4932 u76 76),(R Z7820 u104 104),Z948⟩,⟨(R u38 Z1937 38),Z6050,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u118 Z2790 118),(R Z6714 u82 82),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4056 u76 76),(R Z7308 u88 88),(R u65 Z227 65)⟩,⟨(R Z1153 u31 31),Z5175,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2153,(R Z6172 u82 82),Z2153,Z2153⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6814,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4454,(R (R Z7505 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1375,Z5490,Z1375,Z1375⟩,⟨(R u38 Z2356 38),(R Z6362 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3239 63),Z6929,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,Z4762,Z7649,Z708⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5832,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2532 113),Z6535,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z7067,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R (R Z7214 u82 82) u88 88),(R u65 Z63 65)⟩,⟨Z974,(R Z5029 u76 76),Z974,Z974⟩,⟨(R u38 Z2031 38),Z6086,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2847 127),Z6737,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4118 u76 76),(R Z7336 u104 104),(R u86 Z287 86)⟩,⟨(R u32 Z1199 32),(R Z5237 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2175 108),(R Z6199 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3110 124),Z6838,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4574 u100 100),(R Z7530 u88 88),(R Z507 u76 76)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5635,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2380,Z6410,Z2380,Z2380⟩,⟨(R u127 Z3261 127),Z6972,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4803 u100 100),Z7688,(R u15 Z728 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5865,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),Z6567,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3539,Z7098,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R Z7235 u82 82),(R u65 Z118 65)⟩,⟨Z990,Z5066,Z990,Z990⟩,⟨Z2047,(R Z6114 u88 88),Z2047,Z2047⟩,⟨(R u118 Z2896 118),(R Z6756 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4202,(R Z7370 u104 104),(R u79 Z341 79)⟩,⟨(R u26 Z1289 26),Z5288,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2223 108),(R Z6230 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3154 127),Z6873,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z586,Z4660,Z7569,Z586⟩,⟨Z1491,Z5702,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6452,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,Z7000,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R Z4867 u100 100),Z7719,(R u79 Z751 79)⟩,⟨Z1817,Z5956,Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6607,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z7120,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z165,Z3998,(R Z7261 u82 82),Z165⟩,⟨(R u86 Z1051 86),Z5134,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2119,Z6139,Z2119,Z2119⟩,⟨Z2965,(R Z6786 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z379,(R Z4332 u100 100),(R Z7446 u104 104),Z379⟩,⟨(R u26 Z1305 26),Z5436,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2329,Z6284,Z2329,Z2329⟩,⟨(R u118 Z3212 118),(R Z6904 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4720,(R Z7614 u104 104),(R u79 Z659 79)⟩,⟨(R u26 Z1519 26),(R Z5778 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2510 49),Z6492,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R Z7038 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z788 79),Z4900,Z7758,(R u79 Z788 79)⟩,⟨Z1897,(R Z6003 u104 104),Z1897,Z1897⟩,⟨(R u124 Z2691 124),(R Z6650 u104 104),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3684,Z7151,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3699,Z7159,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4914 u76 76),(R Z7778 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),Z6027,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6671,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4020,(R Z7269 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,(R Z5151 u100 100),Z1063,Z1063⟩,⟨Z2131,Z6146,Z2131,Z2131⟩,⟨(R u124 Z2992 124),(R Z6794 u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4358,(R Z7473 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,(R Z5465 u100 100),Z1343,Z1343⟩,⟨Z2343,Z6310,Z2343,Z2343⟩,⟨Z3219,(R (R Z6910 u82 82) u104 104),Z3219,Z3219⟩⟩,⟨⟨Z689,(R Z4738 u76 76),Z7631,Z689⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5785 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2516 49),(R Z6506 u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3437,(R Z7043 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7191 u82 82),(R u1 Z36 1)⟩,⟨Z960,(R Z4959 u76 76),Z7837,Z960⟩,⟨Z2001,Z6063,Z2001,Z2001⟩,⟨Z2806,Z6722,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),(R Z4076 u76 76),(R (R Z7313 u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1174,Z5186,Z1174,Z1174⟩,⟨(R Z2162 u44 44),(R (R Z6180 u82 82) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3061 127),Z6820,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4468,(R Z7514 u88 88),(R u65 Z452 65)⟩,⟨Z1389,Z5505,Z1389,Z1389⟩,⟨Z2361,(R (R Z6374 u88 88) u104 104),Z2361,Z2361⟩,⟨(R u127 Z3250 127),(R Z6948 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z714,Z4771,Z7659,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5843,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6542 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R Z7083 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3823,(R Z7219 u82 82),(R Z87 u82 82)⟩,⟨Z979,(R Z5038 u76 76),Z979,Z979⟩,⟨Z2036,Z6092,Z2036,Z2036⟩,⟨Z2859,Z6742,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z4140,Z7352,(R u15 Z305 15)⟩,⟨(R u26 Z1236 26),(R Z5248 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2180,(R (R Z6206 u82 82) u104 104),Z2180,Z2180⟩,⟨(R u124 Z3115 124),Z6845,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z512,(R Z4588 u100 100),(R Z7542 u88 88),Z512⟩,⟨Z1447,(R Z5665 u100 100),Z1447,Z1447⟩,⟨Z2390,(R Z6422 u104 104),Z2390,Z2390⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6979,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4812,Z7696,(R u15 Z735 15)⟩,⟨Z1785,(R Z5887 u82 82),Z1785,Z1785⟩,⟨Z2594,(R Z6576 u104 104),Z2594,Z2594⟩,⟨Z3578,Z7107,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R Z7244 u82 82),(R u65 Z130 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5072,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2083,Z6123,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6765 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z4224,Z7396,Z353⟩,⟨(R u26 Z1294 26),Z5294,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6244,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u127 Z3166 127),(R Z6887 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4680,(R Z7581 u104 104),Z618⟩,⟨Z1499,(R Z5764 u100 100),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6459,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,Z7012,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z759 15),Z4883,Z7738,(R u15 Z759 15)⟩,⟨Z1825,(R Z5963 u82 82),Z1825,Z1825⟩,⟨(R Z2668 u60 60),Z6620,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3639,Z7128,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,Z7169,(R u65 Z23 65)⟩,⟨(R Z887 u22 22),(R Z4922 u76 76),Z7795,(R Z887 u22 22)⟩,⟨(R u38 Z1925 38),Z6032,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2739 113),Z6692,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4036,(R (R Z7275 u82 82) u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5156 u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2136,Z6156,Z2136,Z2136⟩,⟨(R u124 Z3003 124),(R Z6798 u88 88),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z406,Z4424,(R Z7491 u88 88),Z406⟩,⟨Z1357,(R Z5469 u100 100),Z1357,Z1357⟩,⟨Z2348,Z6346,Z2348,Z2348⟩,⟨(R u118 Z3223 118),(R Z6916 u82 82),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z695,(R Z4747 u76 76),Z7640,Z695⟩,⟨(R u32 Z1617 32),Z5822,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2525 113),Z6519,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,(R Z7047 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R (R Z7203 u82 82) u88 88),(R u1 Z40 1)⟩,⟨Z966,(R Z4987 u76 76),Z966,Z966⟩,⟨Z2019,Z6071,Z2019,Z2019⟩,⟨(R u63 Z2815 63),Z6730,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4096 u76 76),Z7320,(R u38 Z262 38)⟩,⟨(R Z1180 u88 88),Z5209,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2166 108),(R Z6188 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3100 108) 124),Z6826,(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨Z472,Z4502,(R Z7521 u88 88),Z472⟩,⟨Z1394,(R Z5613 u100 100),Z1394,Z1394⟩,⟨(R u38 Z2365 38),(R Z6390 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3254 127),(R Z6955 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,Z4777,(R Z7669 u104 104),Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5851,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z6547,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,(R Z7089 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R Z7226 u82 82),(R u1 Z92 1)⟩,⟨Z983,(R Z5044 u76 76),Z983,Z983⟩,⟨Z2040,(R Z6102 u82 82),Z2040,Z2040⟩,⟨(R Z2880 u54 54),(R Z6748 u82 82),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z318 15),Z4168,Z7358,(R u15 Z318 15)⟩,⟨Z1277,Z5257,Z1277,Z1277⟩,⟨Z2189,(R Z6211 u82 82),Z2189,Z2189⟩,⟨Z3124,Z6855,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),Z4638,(R (R Z7549 u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1465,(R Z5671 u100 100),Z1465,Z1465⟩,⟨Z2397,Z6434,Z2397,Z2397⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6991,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4846,Z7704,(R u79 Z744 79)⟩,⟨Z1789,Z5911,Z1789,Z1789⟩,⟨(R u113 Z2621 113),Z6591,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3595,(R Z7111 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z155,(R Z3934 u100 100),(R Z7249 u82 82),Z155⟩,⟨(R Z1021 u88 88),Z5098,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2105,Z6130,Z2105,Z2105⟩,⟨(R u113 Z2947 113),Z6770,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,Z4238,Z7411,Z366⟩,⟨(R u26 Z1298 26),Z5300,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2295,Z6256,Z2295,Z2295⟩,⟨(R Z3199 u54 54),Z6893,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z645 79),Z4694,(R Z7590 u104 104),(R u79 Z645 79)⟩,⟨(R u32 Z1504 32),(R Z5769 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2477 u44 44),(R Z6467 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3353,(R Z7019 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z763 15),Z4889,Z7745,(R u15 Z763 15)⟩,⟨Z1834,Z5978,Z1834,Z1834⟩,⟨(R Z2672 u60 60),(R Z6631 u104 104),(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3649,Z7133,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R Z7177 u82 82),(R u65 Z27 65)⟩,⟨Z939,(R Z4929 u76 76),Z7804,Z939⟩,⟨(R u38 Z1931 38),Z6040,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u118 Z2781 118),Z6706,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4050 u76 76),(R Z7289 u82 82),(R u65 Z221 65)⟩,⟨Z1130,Z5169,Z1130,Z1130⟩,⟨Z2144,Z6167,Z2144,Z2144⟩,⟨Z3018,(R Z6805 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4446,(R Z7502 u88 88),(R u65 Z434 65)⟩,⟨Z1369,Z5485,Z1369,Z1369⟩,⟨(R u38 Z2353 38),(R Z6356 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3234 63),Z6923,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z704,Z4756,(R Z7645 u104 104),Z704⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5827,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2529 113),Z6531,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,Z7057,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z971,(R (R Z5015 u76 76) u100 100),Z971,Z971⟩,⟨(R Z2027 u104 104),(R Z6076 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6734 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4108 u76 76),Z7332,(R u86 Z281 86)⟩,⟨(R u32 Z1190 32),Z5218,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2172,(R Z6195 u82 82),Z2172,Z2172⟩,⟨(R u124 (R u108 Z3107 108) 124),(R Z6832 u104 104),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨Z492,(R Z4564 u100 100),(R Z7525 u88 88),Z492⟩,⟨(R u32 Z1399 32),Z5628,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2375,Z6404,Z2375,Z2375⟩,⟨(R u127 Z3258 127),(R Z6964 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z722,Z4783,Z7675,Z722⟩,⟨Z1736,Z5859,Z1736,Z1736⟩,⟨(R u49 Z2550 49),Z6559,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,Z7095,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R (R Z7231 u82 82) u104 104),(R u65 Z115 65)⟩,⟨Z987,Z5061,Z987,Z987⟩,⟨(R u38 Z2044 38),Z6108,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2884,(R Z6753 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z334 79),Z4186,(R Z7363 u104 104),(R u79 Z334 79)⟩,⟨(R Z1285 u90 90),(R Z5273 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2217 108),(R Z6220 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3151 127),(R Z6866 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4657,(R Z7565 u88 88),(R u79 Z557 79)⟩,⟨Z1478,Z5690,Z1478,Z1478⟩,⟨Z2401,Z6447,Z2401,Z2401⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6995,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4863 u100 100),(R Z7714 u104 104),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z5951,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6602 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z7117,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z161,Z3982,(R Z7254 u82 82),Z161⟩,⟨(R Z1044 u22 22),(R Z5128 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2110,Z6135,Z2110,Z2110⟩,⟨(R u113 Z2956 113),Z6778,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z376,Z4250,(R Z7437 u104 104),Z376⟩,⟨(R u26 Z1302 26),Z5307,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2319,Z6272,Z2319,Z2319⟩,⟨(R u118 Z3208 118),Z6900,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4710,Z7604,(R u79 Z656 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5774 u100 100),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u108 Z2493 108),Z6482,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3378,Z7033,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),Z4894,(R Z7753 u104 104),(R u15 Z767 15)⟩,⟨(R u38 Z1873 38),Z5994,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u124 Z2682 124),(R Z6642 u104 104),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3680,Z7144,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7184 u82 82),(R u65 Z31 65)⟩,⟨Z949,(R Z4933 u76 76),(R Z7822 u104 104),Z949⟩,⟨(R u38 Z1939 38),Z6054,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6717 u88 88),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4062 u76 76),(R Z7309 u88 88),(R u65 Z232 65)⟩,⟨(R Z1154 u31 31),Z5177,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2154,(R Z6174 u82 82),Z2154,Z2154⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6815,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4456,(R Z7509 u88 88),(R u65 Z446 65)⟩,⟨Z1381,Z5491,Z1381,Z1381⟩,⟨(R u38 Z2357 38),(R Z6363 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3241 63),Z6931,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z709,Z4764,Z7651,Z709⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5834,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2533 113),Z6536,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z7069,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R Z7215 u82 82),(R u65 Z65 65)⟩,⟨Z975,(R Z5030 u76 76),Z975,Z975⟩,⟨(R u38 Z2032 38),Z6087,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2849 127),Z6738,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4120 u76 76),Z7340,(R u86 Z290 86)⟩,⟨(R u32 Z1200 32),Z5239,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2176 108),(R Z6200 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3111 108) 124),Z6839,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4576 u100 100),(R (R Z7532 u88 88) u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1408 26),Z5639,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2381,Z6411,Z2381,Z2381⟩,⟨(R u127 Z3262 127),Z6973,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4806,Z7689,(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),Z5870,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2570 113),Z6568,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3547,(R Z7100 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R Z7237 u82 82),(R u65 Z126 65)⟩,⟨Z1004,Z5067,Z1004,Z1004⟩,⟨Z2048,(R Z6116 u88 88),Z2048,Z2048⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6757 u82 82) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z4204,Z7374,(R u79 Z343 79)⟩,⟨(R u26 Z1290 26),Z5289,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2224 108),(R Z6231 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3162 127),Z6878,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4662,(R Z7571 u104 104),(R Z588 u44 44)⟩,⟨Z1494,Z5704,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6454,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7002 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),Z4876,Z7727,(R u79 Z753 79)⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨(R u113 Z2636 113),Z6614,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R Z7121 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z167,Z4002,(R Z7262 u82 82),Z167⟩,⟨(R u86 Z1052 86),Z5135,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2121,Z6140,Z2121,Z2121⟩,⟨(R u26 Z2972 26),Z6789,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z380,Z4338,Z7450,Z380⟩,⟨(R u26 Z1306 26),Z5440,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2330,Z6290,Z2330,Z2330⟩,⟨Z3213,(R Z6905 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),Z4726,(R Z7615 u104 104),(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),(R Z5779 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2511 49),Z6494,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R (R Z7039 u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z793 79),Z4902,Z7763,(R u79 Z793 79)⟩,⟨Z1911,Z6007,Z1911,Z1911⟩,⟨(R Z2696 u100 100),(R Z6651 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3686,(R Z7152 u104 104),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35480 ok35480)

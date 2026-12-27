import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35659 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 7453286336677250744356) (lf 90117)) (node (lf 57728185999397) (lf 8855364976076177129488) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314800843) (lf 8855446079352376918102) (lf 129207314800843) (lf 129207314800843)) (node (lf 17181843694) (lf 882786895388639240) (lf 17181843694) (lf 17181843694))) (node (node (lf 9887652997286160605188) (lf 878296495806578716) (lf 891803992664358950) (lf 9887652997286160605188)) (node (lf 131403384971407) (lf 8265105201110486532124) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 122607492284428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130745) (lf 990895278289027080) (lf 16712130745) (lf 16712130745))) (node (node (lf 1319061) (lf 1008913530592428078) (lf 8117450199120411656248) (lf 1319061)) (node (lf 11363716799950965997588) (lf 8264925065921484406828) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 68725718556701) (lf 1004410480183771174) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 891806189405683724) (lf 2023647) (lf 2023647))) (node (node (lf 1826959) (lf 1080987068958376032) (lf 909835983359918150) (lf 1826959)) (node (lf 8389107741) (lf 9150548926545760272430) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 107764958199876) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 801722104780570644) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597575) (lf 3375481) (lf 8117414159328276348964) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 9150566924451595370512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556239) (lf 107764958093380) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315699) (lf 990882084149297160) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957193) (lf 1116999920441557020) (lf 882798992432857130) (lf 1140957193)) (node (lf 7583686673) (lf 9297933724652820332584) (lf 7583686673) (lf 7583686673)) (node (lf 64327135158293) (lf 134155384815628) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 108858631045128) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 927848738104918074) (lf 9003002001051137835064) (lf 14698373275)) (node (lf 9076653868811560468630) (lf 9297996777246626889772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1004423674591936554) (lf 778331) (lf 778331)) (node (lf 1056865) (lf 882808885621522444) (lf 1056865) (lf 1056865))) (node (node (lf 319523) (lf 9297861653864642740240) (lf 111057923014730) (lf 319523)) (node (lf 1056825) (lf 1135007169977679926) (lf 1056825) (lf 1056825)) (node (lf 7047258153) (lf 1004423676739420234) (lf 7047258153) (lf 7047258153)) (node (lf 3522875) (lf 9002857866071852417044) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 9002920925262728740900) (lf 4630683653)) (node (lf 3020251149) (lf 8855193845887406506012) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125265038) (lf 105015708942344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138555110105330) (lf 828755793682972680) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10403094675) (lf 1080971124227833896) (lf 9002839868166017318962) (lf 10403094675)) (node (lf 102816619585683) (lf 8855274917277769089064) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 105013293416468) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 7248609288) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506840682645) (lf 981897981551394894) (lf 909830485801779260) (lf 121506840682645)) (node (lf 33539064487979) (lf 8265123224305089069100) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101206689) (lf 122607492726834) (lf 15101206689) (lf 15101206689)) (node (lf 3178761) (lf 1098992666072973324) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284114751620) (lf 7600833256674315042832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839118407) (lf 1080977167783460942) (lf 5839118407) (lf 5839118407)) (node (lf 1126030764498567338) (lf 122609640243282) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3244363) (lf 7748569341049868779540) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2751602697) (lf 927831143100301328) (lf 6936777503711955402790) (lf 2751602697)) (node (lf 59926403915789) (lf 9150368772665060474908) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353743) (lf 120952655151112) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781943) (lf 1098976173398310920) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 1008913530458210348) (lf 909824988512075826) (lf 5838659603)) (node (lf 3422855189) (lf 8265123222106065813544) (lf 3422855189) (lf 3422855189)) (node (lf 138003407790235) (lf 1004411579561197604) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 801730896981164044) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 981902377450422358) (lf 9002902928456405270596) (lf 188431)) (node (lf 9224227824150620029082) (lf 8855274920576303972398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 105015977771068) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 7674584206371291693076) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707295297670) (lf 9297942718657935556624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047012361) (lf 1080981565829988436) (lf 7047012361) (lf 7047012361)) (node (lf 16175194319) (lf 90162369495048) (lf 16175194319) (lf 16175194319)) (node (lf 3424599) (lf 7231871364596804927524) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90119) (lf 3228003) (lf 801730900873592868) (lf 90119)) (node (lf 7046766601) (lf 981863889644453904) (lf 7046766601) (lf 7046766601)) (node (lf 14832722117) (lf 8855446081551400173658) (lf 14832722117) (lf 14832722117)) (node (lf 17181843664) (lf 990873288056143880) (lf 17181843664) (lf 17181843664))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 9002956955159259398182) (lf 5301985295)) (node (lf 1071961176664260750) (lf 9298167905236374257692) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 107764957872140) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018041) (lf 891820483057057800) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 1135014320159031342) (lf 7674737348549831868472) (lf 1269787)) (node (lf 11437233557518980268054) (lf 6863008545114027376684) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 139103322218715) (lf 1004423674323501094) (lf 139103322218715) (lf 139103322218715)) (node (lf 1827007) (lf 828760191729549324) (lf 1827007) (lf 1827007))) (node (node (lf 270365) (lf 1117024662070427760) (lf 9002947965552190685254) (lf 270365)) (node (lf 139100906021021) (lf 9298140893534214635566) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369543845) (lf 1099000917779185732) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 7674674278363839266836) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3506553) (lf 7305793448880598712356) (lf 1335443)) (node (lf 102815948431499) (lf 9298167898639304491024) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858300615) (lf 6375440392) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867123) (lf 765703198936973320) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82209907356971112272592904) (lf 878296496611885096) (lf 909820590197129258) (lf 82209907356971112272592904)) (node (lf 368657) (lf 7895990182247599030312) (lf 368657) (lf 368657)) (node (lf 64327135043605) (lf 1004396185324437524) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 111057922768904) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 963877535123947578) (lf 7305793462074738245692) (lf 51129237020685)) (node (lf 3825655849) (lf 8855364991469339918380) (lf 3825655849) (lf 3825655849)) (node (lf 1827035) (lf 122606955888682) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 1098981670956531724) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 6862945479326081286160) (lf 9003002014245277368400) (lf 1368227)) (node (lf 581699) (lf 9298140897932261146678) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 111063493083210) (lf 8121032745) (lf 8121032745)) (node (lf 3440961) (lf 7748515297854340235284) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 138551552344099) (lf 9002947946860493013028) (lf 13221798021)) (node (lf 59926403964965) (lf 6715389547731715719196) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 107758515421192) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 909820588183601160) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 819749701120606252) (lf 846774593460338738) (lf 14161207443)) (node (lf 837769598262853778) (lf 8265069178910537269288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2040023) (lf 122605479493652) (lf 2040023) (lf 2040023)) (node (lf 141304224522429) (lf 801722100888010764) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990879889489084564) (lf 1080977173353726030) (lf 945859282820808764) (lf 990879889489084564)) (node (lf 11585104750433446281242) (lf 9150593961442522431532) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 827427) (lf 1004406083345154104) (lf 827427) (lf 827427)) (node (lf 3178765) (lf 120953259130892) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120682653817520134) (lf 8855211853688846254096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393151111) (lf 8265105228598277226574) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630956) (lf 122610311299164) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359055) (lf 9002947938064399990804) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5033271307) (lf 963859940119330832) (lf 828753598149492774) (lf 5033271307)) (node (lf 103365704237220) (lf 837755298235498524) (lf 103365704237220) (lf 103365704237220)) (node (lf 15101206673) (lf 14966128648) (lf 15101206673) (lf 15101206673)) (node (lf 66528440393833) (lf 909828284765110280) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237127) (lf 1116999921515298860) (lf 990889781536456754) (lf 1237127)) (node (lf 4094107669) (lf 8855446054063609479208) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956933029609626) (lf 1004423674189283364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 891802890870751244) (lf 974943) (lf 974943))) (node (node (lf 1319063) (lf 1080981565829988387) (lf 936856481612562500) (lf 1319063)) (node (lf 499771) (lf 8265069182209072152622) (lf 499771) (lf 499771)) (node (lf 1990851) (lf 891820491177246788) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 738671709997269012) (lf 3195173) (lf 3195173))) (node (node (lf 22542605918217) (lf 8855256889685120040976) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094281) (lf 1117012562409111636) (lf 7047094281) (lf 7047094281)) (node (lf 16040911055) (lf 103358119641096) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 747687705076613156) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 7674674287159932289060) (lf 1106053)) (node (lf 101166412513444) (lf 1134986279256752144) (lf 101166412513444) (lf 101166412513444)) (node (lf 14765654218) (lf 9298239996915272777818) (lf 14765654218) (lf 14765654218)) (node (lf 7718199347) (lf 747687700647411720) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 89620667334684) (lf 6936777505910978658346) (lf 13892722831)) (node (lf 385069) (lf 6862963506918730334248) (lf 385069) (lf 385069)) (node (lf 1089988771729391762) (lf 111063492804620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615675) (lf 990899676335603720) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 100066497560630) (lf 9002902921859335503928) (lf 10537361555)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 1099000915765919782) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 97863514603532) (lf 8658067569) (lf 8658067569))) (node (node (lf 794657) (lf 6346382602065745772560) (lf 990900776652734534) (lf 794657)) (node (lf 138551150198940) (lf 9150666020136072118318) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 108864469794886) (lf 7047274535) (lf 7047274535)) (node (lf 3408183) (lf 828743702544842772) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3375485) (lf 9002893903664964468772) (lf 872488965)) (node (lf 6862972516324592599178) (lf 6346436651858344083484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 105014366601224) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306045013) (lf 882796790993436680) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 114359947894926) (lf 927848736896958504) (lf 990885383489945642) (lf 114359947894926)) (node (lf 925737) (lf 9297942731852075089960) (lf 925737) (lf 925737)) (node (lf 12544308438262509764628) (lf 1004406080929234964) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329366077) (lf 114356457701384) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 1080971125435793466) (lf 8117450201319434911804) (lf 85837127663781805736280084)) (node (lf 8120639529) (lf 981879282807242796) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450695248) (lf 846774592856358962) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162371) (lf 107759119400972) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 8043537100045640073232) (lf 9003002015344788996178) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1008908577555513402) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 114362027933776) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 9002893894868871446548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 774708755769425936) (lf 990882084955062308) (lf 4764803079)) (node (lf 4094009381) (lf 8855211860285916020764) (lf 4094009381) (lf 4094009381)) (node (lf 62127843434513) (lf 122608834625544) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 828760191729549320) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 927836092177694764) (lf 7674728338052042227762) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 981877083783987240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 1004396186398179364) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 936830091722391564) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224596) (lf 117660831105108) (lf 1098981670956892220) (lf 990895282853224596)) (node (lf 138001394393267) (lf 9298276000423524368428) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 1004418177973239864) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 134148204101644) (lf 3326221) (lf 3326221))) (node (node (lf 127005338443943) (lf 6862972500923845558288) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 8265123242996786741326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314358828) (lf 12818677864) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162451) (lf 990873288862040084) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11476885643) (lf 1008895936393117712) (lf 846767996659007526) (lf 11476885643)) (node (lf 12617883812) (lf 927827290783072284) (lf 12617883812) (lf 12617883812)) (node (lf 1728595) (lf 134148203995144) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515496) (lf 101162049536008) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 837765199141748782) (lf 7231970454783723536440) (lf 14429642899)) (node (lf 7852204053) (lf 9298239969427482083368) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057755) (lf 122606553235492) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 90167201529868) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 1135024764781297750) (lf 945863680867319876) (lf 1269911)) (node (lf 4094124061) (lf 963865983540953134) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 1004413780731969604) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 747678908983590932) (lf 3162407) (lf 3162407))) (node (node (lf 7046766631) (lf 7896044212248988041232) (lf 7046766631) (lf 7046766631)) (node (lf 12175328519692063694914) (lf 1135030259721961556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 6979420168) (lf 1974385) (lf 1974385)) (node (lf 3539291) (lf 7305676355290286866468) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 9002839860469435924516) (lf 1597573)) (node (lf 12349415588) (lf 9150548910053085855760) (lf 12349415588) (lf 12349415588)) (node (lf 44535523139655) (lf 105013293342740) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 846766893925957640) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 981874339434151964) (lf 846770195682263082) (lf 13892706439)) (node (lf 3154452497) (lf 8043555127638289121320) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045651) (lf 12818645004) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599019) (lf 909835981346619400) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 936849884811231288) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 837764094328520748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 1004410480452206634) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 936849882931986444) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319057) (lf 702640712344371216) (lf 1098987168515063878) (lf 1319057)) (node (lf 1564855) (lf 981884780365381686) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 122608834936902) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 7674692292762348781588) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 891802893421166628) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 756690504942682140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 122606686879752) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 990883183660941320) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 1008913530189774888) (lf 7674674294856513683506) (lf 3422724115)) (node (lf 1466419) (lf 8264961092519480180776) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 1004413777510744084) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658288700) (lf 1098993765584617480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 113260637093966) (lf 7748524327043827548220) (lf 103914386186389)) (node (lf 16711622839) (lf 1135001672419541036) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450596896) (lf 1004411580500721714) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3285391) (lf 108858899480588) (lf 3285391) (lf 3285391))) (node (node (lf 774711505958748292) (lf 9297915697060171284496) (lf 1098999263142936668) (lf 774711505958748292)) (node (lf 11953940565910645915652) (lf 8855446063959214129210) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 1004423677276291154) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 9002902902068126203924) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 1098968476817358884) (lf 13355901063)) (node (lf 7315365933) (lf 6862972507520915324956) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192721) (lf 122609505796104) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 936846584397053960) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 963864889196724268) (lf 8117459203021131530290) (lf 10537312403)) (node (lf 7852204083) (lf 1134999473396285480) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357895706) (lf 1004406082002976804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 81371108376588) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 131948912214051) (lf 7748524331441874059332) (lf 778273)) (node (lf 138001260109995) (lf 9150404811357684154414) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 122607895412792) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 6936714443421567451156) (lf 3375389) (lf 3375389))) (node (node (lf 6715398561535624495238) (lf 8043564121643404345360) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047012421) (lf 9298167932724164952142) (lf 7047012421) (lf 7047012421)) (node (lf 7449927759) (lf 134148204068959) (lf 7449927759) (lf 7449927759)) (node (lf 3391829) (lf 1098959680724369428) (lf 3391829) (lf 3391829)))) (node (node (node (lf 24740957921293) (lf 1116999919636250640) (lf 7748515307749944885286) (lf 24740957921293)) (node (lf 3154436111) (lf 1008892084881096732) (lf 3154436111) (lf 3154436111)) (node (lf 63228026216531) (lf 105014500835340) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259417144) (lf 891816085010481160) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416376981) (lf 963877534318641198) (lf 9002857885863061717048) (lf 12416376981)) (node (lf 7852040213) (lf 7600842279266732589100) (lf 7852040213) (lf 7852040213)) (node (lf 68725718605853) (lf 860288695038050342) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 91266444738572) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 1080983770423492698) (lf 9003002007648207601732) (lf 1237135)) (node (lf 499741) (lf 1116988373153251374) (lf 499741) (lf 499741)) (node (lf 7852630117) (lf 1004423676336767044) (lf 7852630117) (lf 7852630117)) (node (lf 3195179) (lf 7231925398996240449556) (lf 3195179) (lf 3195179))) (node (node (lf 3825541157) (lf 9297996761853464100880) (lf 3825541157) (lf 3825541157)) (node (lf 15772278987) (lf 8265123247394833252438) (lf 15772278987) (lf 15772278987)) (node (lf 8657969261) (lf 747678904554258440) (lf 8657969261) (lf 8657969261)) (node (lf 3375457) (lf 6789203550022498926628) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7674647265562168016932) (lf 155653)) (node (lf 57727112224777) (lf 9150512881256066826256) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 9150593984532266614870) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175186128) (lf 891794094777597960) (lf 16175186128) (lf 16175186128))) (node (node (lf 1171471) (lf 878297595318222876) (lf 909818391173873702) (lf 1171471)) (node (lf 131403384938639) (lf 8265123215508996046876) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222074355730) (lf 122607894986764) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249018101) (lf 103361072824328) (lf 17249018101) (lf 17249018101))) (node (node (lf 1515669) (lf 1080959579020197934) (lf 882806689014251576) (lf 1515669)) (node (lf 1499191) (lf 8855220876281263800364) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 1004411579695415334) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023615) (lf 936842186350477324) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 1117015865977405536) (lf 7748569368537659473990) (lf 8191210140627507527822)) (node (lf 68723570745373) (lf 9298122879135705120814) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 107759388057668) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 6936804515414115024916) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3408249) (lf 846766896878944292) (lf 1204363)) (node (lf 102816082665643) (lf 9298140877041540218896) (lf 102816082665643) (lf 102816082665643)) (node (lf 100948774286038799349235726) (lf 115461539487826) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16309182643) (lf 90166933094408) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 1134996726765027356) (lf 9002893906963499352106) (lf 44531361882121)) (node (lf 368681) (lf 6862972514117985091624) (lf 368681) (lf 368681)) (node (lf 64327672045637) (lf 1004392886789505044) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 108858899480584) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 102265520816186) (lf 101162318364728) (lf 8043618171440365453450)) (node (lf 1515577) (lf 927836086876094508) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 105014769811498) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 909830483788398604) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 6346436645261274316816) (lf 1098989367538286666) (lf 352291)) (node (lf 1441222253529727008) (lf 8265105215404137693238) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 8121098345) (lf 111063493050442) (lf 8121098345) (lf 8121098345)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 8117504231320823922724) (lf 4630814725)) (node (lf 7315234859) (lf 9150341751067296202780) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092016033906830) (lf 122607894986760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355885498596) (lf 846770192460890120) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013707411) (lf 1116985077504344104) (lf 7231970451485188653106) (lf 12013707411)) (node (lf 133603213631667) (lf 9150422822457658785832) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 81370840555540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 134148204068872) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719763613) (lf 1008919577168183374) (lf 936852083566051388) (lf 121508719763613)) (node (lf 67623924949035) (lf 8855419034664868462636) (lf 67623924949035) (lf 67623924949035)) (node (lf 9445746397716005126304) (lf 97863783407666) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211529) (lf 990907372917112844) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 774698306382430224) (lf 1368103) (lf 1368103)) (node (lf 6912860231) (lf 1117005965339295822) (lf 6912860231) (lf 6912860231)) (node (lf 68727060930667) (lf 1099000918718709842) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260747) (lf 8117504222524730900500) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740061023700435124228) (lf 927848735286345744) (lf 801732000116785190) (lf 9740061023700435124228)) (node (lf 59927477723149) (lf 9297942725255005323292) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573265) (lf 122610311200776) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577650871) (lf 846777889042399240) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659591) (lf 1080958479508570156) (lf 9002920932959310135346) (lf 5838659591)) (node (lf 7852154917) (lf 8855419032465845207080) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956933029675210) (lf 1004413778584485924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 828752495148040204) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 981902379597906006) (lf 909834883848290372) (lf 778263)) (node (lf 9224227824150619963546) (lf 9150422825756193669166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 122608163815484) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 7748371182666264117268) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 819734302656217104) (lf 1384489) (lf 1384489)) (node (lf 7047094341) (lf 1135024762163740756) (lf 7047094341) (lf 7047094341)) (node (lf 16175194287) (lf 91262015340552) (lf 16175194287) (lf 16175194287)) (node (lf 3473751) (lf 7453232293481722200100) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3309923) (lf 9002812838871671652388) (lf 155659)) (node (lf 57728185999369) (lf 1008885487811330064) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832771269) (lf 9150593986731289870426) (lf 14832771269) (lf 14832771269)) (node (lf 1990771) (lf 81370839941128) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 878304192388087836) (lf 990883184466690086) (lf 9731956875)) (node (lf 1071961176664227982) (lf 9150666010240467468316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361344659) (lf 107758515421196) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153058410315284664) (lf 909834881834975240) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 7748524324844804292664) (lf 3959660571)) (node (lf 11437512781245968695334) (lf 7600878308063751618604) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123709890977949) (lf 105014501376038) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 846774590507466764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830173) (lf 1135039060579942512) (lf 8117513257211776352326) (lf 6509830173)) (node (lf 139100905906333) (lf 8855446057362144362542) (lf 139100905906333) (lf 139100905906333)) (node (lf 134155788124324) (lf 909835989198389318) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424565) (lf 7748461254658811691028) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3539321) (lf 7674728330355460833316) (lf 1597587)) (node (lf 129205167038635) (lf 9150666003643397701648) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967755) (lf 14965374984) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867109) (lf 801731996492808200) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10738606222) (lf 878297596123529256) (lf 936842187961401386) (lf 10738606222)) (node (lf 925741) (lf 8264925063722461151272) (lf 925741) (lf 925741)) (node (lf 12544308438262509879364) (lf 1004400583371014164) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 1098989367538040840) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 981886984287633466) (lf 7453367414664683094076) (lf 51131384569877)) (node (lf 8120639543) (lf 9150512896649229615148) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 1099000916034355242) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 891820483057057804) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400995) (lf 7600815242275805528080) (lf 1098992666073170000) (lf 1400995)) (node (lf 614467) (lf 8855446061760190873654) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 122609103372362) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506497) (lf 8117450179329202356244) (lf 3506497) (lf 3506497)))) (node (node (node (lf 107763146588293) (lf 734172510832263184) (lf 8117513238520078680100) (lf 107763146588293)) (node (lf 33538124898317) (lf 6862963500321660567580) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465169) (lf 122608700391432) (lf 5436465169) (lf 5436465169)) (node (lf 8121147495) (lf 93465468026888) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 878301994438541356) (lf 846774593728774194) (lf 12013756563)) (node (lf 1089973376620322978) (lf 8855364989270316662824) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2040033) (lf 1099000914557960212) (lf 2040033) (lf 2040033)) (node (lf 139104664395965) (lf 828743699054886924) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939732) (lf 1117005970372755534) (lf 9002956967253887303740) (lf 8117414157133615939732)) (node (lf 11585104750433446215706) (lf 9298167914032467279916) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 876647) (lf 1004410481391730744) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 1098999263142838284) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952352403462) (lf 9150359758868735950864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486173319) (lf 8855401038958056620110) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429734148749317144620) (lf 120953527591004) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440975) (lf 8117513229723985657876) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5033517067) (lf 963877532305375248) (lf 7231970444888118886438) (lf 5033517067)) (node (lf 11611226276) (lf 8855274910680699322396) (lf 11611226276) (lf 11611226276)) (node (lf 16174948497) (lf 12818677768) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393785) (lf 936849882931986440) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1499287) (lf 1135001675037114412) (lf 97863783481394) (lf 1499287)) (node (lf 7852236857) (lf 9150593959243499175976) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956382669815962) (lf 105014367158308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889000144529899614) (lf 936838887815544844) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1319055) (lf 1080981569252753494) (lf 936856481880997956) (lf 1319055)) (node (lf 4094124077) (lf 8855364992568851546158) (lf 4094124077) (lf 4094124077)) (node (lf 1990819) (lf 891820484734795844) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 9002749779680795328532) (lf 3227941) (lf 3227941))) (node (node (lf 57727112241189) (lf 9150404794865009737744) (lf 57727112241189) (lf 57727112241189)) (node (lf 1477237857751449608) (lf 1135026961187029076) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040911023) (lf 107756703023112) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 747687705345048612) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 8117396144929766834212) (lf 1138821)) (node (lf 11342758052) (lf 8043744265628499492880) (lf 11342758052) (lf 11342758052)) (node (lf 14765605060) (lf 9150666047623862812768) (lf 14765605060) (lf 14765605060)) (node (lf 16577896691) (lf 765702099425329160) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 107212853379100) (lf 828755797172748330) (lf 11745222795)) (node (lf 3154485265) (lf 7600833269868454576168) (lf 3154485265) (lf 3154485265)) (node (lf 1089990970752647314) (lf 122609103093772) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255266875) (lf 107759119400968) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361547) (lf 107214598209590) (lf 9002920936257845018680) (lf 10537361547)) (node (lf 101717107957911) (lf 8855256905078282829868) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980386013) (lf 1004400584847409194) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 97863783038988) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319069) (lf 6420169578360718196752) (lf 9003002008747719229510) (lf 1319069)) (node (lf 1135011022429847708) (lf 9298239972726016966702) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040911047) (lf 108858631249990) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 9002839851673342902292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 7674737337554715590692) (lf 1409359877)) (node (lf 8633913991695816810658) (lf 6420223628153316507676) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405666967695) (lf 90166329114632) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131093) (lf 909818389160312840) (lf 8121131093) (lf 8121131093))) (node (node (lf 114359947894926) (lf 107213658685480) (lf 93465736970282) (lf 114359947894926)) (node (lf 7583637521) (lf 7600878305864728363048) (lf 7583637521) (lf 7583637521)) (node (lf 12618104422856248672326) (lf 882810540257738772) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329235005) (lf 1098992666072973320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 1116999922454822970) (lf 882808888037507132) (lf 85837127663781805736280076)) (node (lf 8120639529) (lf 1008900880974118956) (lf 8120639529) (lf 8120639529)) (node (lf 12986944728738600452128) (lf 1004406082942500914) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195139) (lf 107759387836428) (lf 3195139) (lf 3195139))) (node (node (lf 95119098552453) (lf 8264898028930557345808) (lf 115455969525842) (lf 95119098552453)) (node (lf 1663171) (lf 1080966172667183162) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 122609505992784) (lf 7449960523) (lf 7449960523)) (node (lf 3195205) (lf 7674737328758622568468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 878296495001272336) (lf 990882085223497764) (lf 11208351879)) (node (lf 3020201997) (lf 9150359765465805717532) (lf 3020201997) (lf 3020201997)) (node (lf 7584096337) (lf 111063492804616) (lf 7584096337) (lf 7584096337)) (node (lf 16712130803) (lf 846774590507466760) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 927848737165393964) (lf 8117450195821876772914) (lf 1220629)) (node (lf 4094107699) (lf 1008898681950863400) (lf 4094107699) (lf 4094107699)) (node (lf 51133398278171) (lf 1004400584444756004) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606779068) (lf 945837291111350284) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270363) (lf 119859854393428) (lf 1098981670956924988) (lf 270363)) (node (lf 103916399583387) (lf 6863008546213539004462) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 105015709335608) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 6125057704176870785044) (lf 3457297) (lf 3457297))) (node (node (lf 100616656707719) (lf 7600842263873569800208) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 9298140911126400680014) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 7248609375) (lf 1957999) (lf 1957999)) (node (lf 3227987) (lf 9003001981259928535060) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13624369291) (lf 1008913528579162128) (lf 9002857875967457067046) (lf 13624369291)) (node (lf 1433647) (lf 7896134290838605381660) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 134155384815624) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943288) (lf 101162317971464) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 878304193596047406) (lf 7305757431078695960632) (lf 12282159239)) (node (lf 4093943829) (lf 9298275998224501112872) (lf 4093943829) (lf 4093943829)) (node (lf 53332555816989) (lf 1099000915631702052) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 1098968476816801804) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 9002956971651933814852) (lf 1269903)) (node (lf 8389107771) (lf 981880382318870574) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 1004417079266902084) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 9002758786880050085908) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174537) (lf 8264979093723850162192) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328513094792527882) (lf 1117024657037197396) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211049) (lf 7247855624) (lf 7584211049) (lf 7584211049)) (node (lf 3244381) (lf 7674611236765148987428) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 7231970443788607258660) (lf 1138823)) (node (lf 1400875) (lf 9298122862643030704144) (lf 1400875) (lf 1400875)) (node (lf 61028331806795) (lf 105015306608690) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 882795691481792520) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 981891931620196380) (lf 9002857878166480322602) (lf 13892968591)) (node (lf 7583686697) (lf 8264916056523206393896) (lf 7583686697) (lf 7583686697)) (node (lf 51132995624981) (lf 14966128652) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 936857579513495560) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 1080971125167358006) (lf 9002947957855609290808) (lf 14698111123)) (node (lf 9076653869361651925158) (lf 8264979109117012951084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 891817740988891178) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056889) (lf 101162049536012) (lf 1056889) (lf 1056889))) (node (node (lf 1843361) (lf 8264843985735028801552) (lf 9002947967751213940810) (lf 1843361)) (node (lf 1564847) (lf 1008906378532257846) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1099000917913403462) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 8117414150532183326740) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 9002902910864219226148) (lf 2483134469)) (node (lf 1417261) (lf 7895963154052764991516) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 105014769303560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028069) (lf 91266444738568) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 1080956277062172707) (lf 8117396152626348228658) (lf 5570207763)) (node (lf 3959873587) (lf 8855256902879259574312) (lf 3959873587) (lf 3959873587)) (node (lf 16577650899) (lf 1004417076045676564) (lf 16577650899) (lf 16577650899)) (node (lf 114852675792889672121417788) (lf 120953259130888) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 113262784577614) (lf 8117459208518689669180) (lf 121506572230805)) (node (lf 16711622825) (lf 8043744281021662281772) (lf 16711622825) (lf 16711622825)) (node (lf 15101305041) (lf 1004423675128807474) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 111057654333452) (lf 3293443) (lf 3293443))) (node (node (lf 1026915284316102818) (lf 6420241635954756255760) (lf 1098999263142969436) (lf 1026915284316102818)) (node (lf 15369543813) (lf 963883575726997582) (lf 15369543813) (lf 15369543813)) (node (lf 16846250187) (lf 115455701016658) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 7748542319452104507412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 878301992559493136) (lf 1098968476817391652) (lf 13356032135)) (node (lf 7315234829) (lf 783712102706954268) (lf 7315234829) (lf 7315234829)) (node (lf 15101206735) (lf 115455096930312) (lf 15101206735) (lf 15101206735)) (node (lf 16577880279) (lf 990889780730806280) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 963877534184423468) (lf 891810589734125618) (lf 10537312389)) (node (lf 4094058533) (lf 8265105207707556298792) (lf 4094058533) (lf 4094058533)) (node (lf 121510733439179) (lf 882810541331480612) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 1098959680723648524) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 131954482479188) (lf 8117459212916736180292) (lf 221207)) (node (lf 138001260109979) (lf 9297978763947629002798) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 1098983324787834936) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 7231862348601457147924) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707362447522) (lf 8264925050528321617936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4765294601) (lf 9150666037728258162766) (lf 4765294601) (lf 4765294601)) (node (lf 7449731119) (lf 134155384815720) (lf 7449731119) (lf 7449731119)) (node (lf 3424597) (lf 6567788577942053109796) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9887652990688889487364) (lf 1134996725959720976) (lf 882796793409601574) (lf 9887652990688889487364)) (node (lf 11142328842320922066958) (lf 1080949679992766492) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 50033618214931) (lf 122606686879756) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710125199416) (lf 909830483788398600) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1237141) (lf 981891932828155950) (lf 7305793459875714990136) (lf 1237141)) (node (lf 11363716799950966112292) (lf 783720898799976492) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725987057749) (lf 1004403883113906214) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 91266713174028) (lf 2056415) (lf 2056415))) (node (node (lf 1564823) (lf 1117012567442522202) (lf 107759388131396) (lf 1564823)) (node (lf 1024061) (lf 1135002771931168814) (lf 1024061) (lf 1024061)) (node (lf 7315693637) (lf 107764958167108) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 7305712375291212873748) (lf 3309867) (lf 3309867))) (node (node (lf 2751766537) (lf 927820693713305616) (lf 2751766537) (lf 2751766537)) (node (lf 13893197963) (lf 8855419057754612645974) (lf 13893197963) (lf 13893197963)) (node (lf 7584194641) (lf 801722100888010760) (lf 7584194641) (lf 7584194641)) (node (lf 3408225) (lf 6936777502612443775012) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 8117369123332002562084) (lf 286725)) (node (lf 3825541129) (lf 9298086833846011674640) (lf 3825541129) (lf 3825541129)) (node (lf 14027415749) (lf 9298167937122211463254) (lf 14027415749) (lf 14027415749)) (node (lf 140753663541456) (lf 936830091722391560) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3154255887) (lf 819744752848519196) (lf 936839988938145830) (lf 3154255887)) (node (lf 855780147877691534) (lf 9298140883638609985564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 103360468844556) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283577) (lf 103361341259784) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1515681) (lf 1080971124630487086) (lf 882806689282687032) (lf 1515681)) (node (lf 31339772796967) (lf 9150368781461153497132) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441811996) (lf 909832139229970470) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1958111) (lf 93465468026892) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 1135030262339436640) (lf 8117504250012521594950) (lf 1318945)) (node (lf 103916399599773) (lf 8265123225404600696878) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443547845) (lf 122608700719172) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 7231952420594004721684) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3424633) (lf 846766897147379748) (lf 1335435)) (node (lf 96218878664843) (lf 8855446040869469945872) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929465358) (lf 120959097626716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 90167201529864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435957261) (lf 1135014318951071772) (lf 891806191687614506) (lf 5435957261)) (node (lf 3020234769) (lf 7600842277067709333544) (lf 3020234769) (lf 3020234769)) (node (lf 51132995510293) (lf 860278798225293332) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 1098987168514752520) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 107214866645050) (lf 1098979471933636664) (lf 1286173)) (node (lf 466999) (lf 8043708252224643252268) (lf 466999) (lf 466999)) (node (lf 778319) (lf 122606955855914) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 103361072824332) (lf 17249050865) (lf 17249050865))) (node (node (lf 417827) (lf 6420223621556246741008) (lf 1098989367538319434) (lf 417827)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 111057654505546) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 7453367392674450538516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 936838889426518052) (lf 11074183301)) (node (lf 33538124898341) (lf 9297915703657241051164) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 103360468844552) (lf 1712209) (lf 1712209)) (node (lf 138554908754148) (lf 882798990016725000) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 7674692309255023198258) (lf 14161191059)) (node (lf 133602945163411) (lf 9297996775047603634216) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711950551) (lf 122605479460884) (lf 16711950551) (lf 16711950551)) (node (lf 141304224719069) (lf 134148204101640) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730837) (lf 1008919579315667022) (lf 936852083834486844) (lf 121508719730837)) (node (lf 11584825526706189451290) (lf 9298140892434703007788) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 843877) (lf 122607492759602) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 115455700910092) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952419553314) (lf 7895981161854204739600) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 47834057990151) (lf 1135020364117213262) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792478765) (lf 120959097700444) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293515) (lf 936830093333495828) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 89619862028304) (lf 8117396146029278461990) (lf 1138699)) (node (lf 103915460059301) (lf 819740899725983772) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178595473) (lf 12818645000) (lf 132505178595473) (lf 132505178595473)) (node (lf 9150697582724241866934) (lf 882806686598234120) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 1080971124496269356) (lf 936846586007912498) (lf 5838921751)) (node (lf 7852154901) (lf 9150566937645734903848) (lf 7852154901) (lf 7852154901)) (node (lf 8191345281055680184474) (lf 1004417077119418404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 846766893925957644) (lf 1007711) (lf 1007711))) (node (node (lf 10551960966120767406094) (lf 1008923975214694486) (lf 909834884116725828) (lf 10551960966120767406094)) (node (lf 9224227823600260169882) (lf 9297996778346138517550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 103361341546556) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 8117306064141126238228) (lf 3490079) (lf 3490079))) (node (node (lf 2751782949) (lf 7896026197850478526480) (lf 2751782949) (lf 2751782949)) (node (lf 5436383241) (lf 1008926169741606996) (lf 5436383241) (lf 5436383241)) (node (lf 16040943823) (lf 93461307031560) (lf 16040943823) (lf 16040943823)) (node (lf 3490135) (lf 7674593222366639472676) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3342691) (lf 6936804524210208047140) (lf 286739)) (node (lf 101716168335525) (lf 1080943082922999824) (lf 101716168335525) (lf 101716168335525)) (node (lf 120960239354052) (lf 9298167939321234718810) (lf 120960239354052) (lf 120960239354052)) (node (lf 7852679251) (lf 81371108376584) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 927831143905607708) (lf 91266713714726) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 6420241649148895789096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113218) (lf 122608700391436) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 936856480001851400) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 927841589735833654) (lf 8117459206319666413624) (lf 6107144219)) (node (lf 11437512781245968695318) (lf 819749695819005996) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16980353243) (lf 105014501408806) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 882803388063301644) (lf 2105473) (lf 2105473))) (node (node (lf 270353) (lf 1135043458626453624) (lf 945864780378947654) (lf 270353)) (node (lf 103916332482716) (lf 9150593962542034059310) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892455) (lf 1004417079401119814) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 8117396136133673811988) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 882795693897973796) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 9298239956233342550032) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300559) (lf 81370235961352) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 828753594659684360) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114359947894926) (lf 878301994170105896) (lf 936842188229836842) (lf 114359947894926)) (node (lf 7583670289) (lf 8855220874082240544808) (lf 7583670289) (lf 7583670289)) (node (lf 12544200348022960848916) (lf 1004403881905946644) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727732019293) (lf 990906273405468680) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569869) (lf 1008913531397734458) (lf 7674728343549600366652) (lf 51131384569869)) (node (lf 466985) (lf 9298086849239174463532) (lf 466985) (lf 466985)) (node (lf 1827023) (lf 860288695843356722) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 936856480001851404) (lf 17248952545) (lf 17248952545))) (node (node (lf 1466531) (lf 756683907872915472) (lf 1098992666073202768) (lf 1466531)) (node (lf 680003) (lf 9150666024534118629430) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1004418179583852624) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 882786897804951572) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 945846088681275428) (lf 1105927)) (node (lf 59927477723179) (lf 8043555121041219354652) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 108864469516296) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 93465736462344) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 837764099630121004) (lf 9002857882564526833714) (lf 14161240211)) (node (lf 1089971177395601554) (lf 9150512894450206359592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16644833494) (lf 860278799299035172) (lf 16644833494) (lf 16644833494)) (node (lf 1153060609606975708) (lf 846758097832804364) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990895282853224602) (lf 1135020368882270286) (lf 990895279094595644) (lf 990895282853224602)) (node (lf 103916399648939) (lf 9150666019036560490540) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 1004411580903374904) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 7248609292) (lf 3244301) (lf 3244301))) (node (node (lf 100617059377319) (lf 9297933711458680799248) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865442498) (lf 9150548944137946316878) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314407980) (lf 122610311331932) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3457359) (lf 945837292588253204) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11476787339) (lf 981874338628845584) (lf 8117414160427787976742) (lf 11476787339)) (node (lf 12617883818) (lf 9150422815860589019164) (lf 12617883818) (lf 12617883818)) (node (lf 132506252353681) (lf 7248535560) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926621122665) (lf 945857082320945160) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1761431) (lf 1135014320024813612) (lf 1098976173398753330) (lf 1761431)) (node (lf 3825508373) (lf 9298167911833444024360) (lf 3825508373) (lf 3825508373)) (node (lf 1810525) (lf 90166933577764) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 990882084149297164) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 1080981571400237142) (lf 9002947964452679057476) (lf 1564833)) (node (lf 4094124061) (lf 9150512897748741242926) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 1004411581708681284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 7231871355800711905300) (lf 3309861) (lf 3309861))) (node (node (lf 3825541159) (lf 9297978747454954586128) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1080987063388209236) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 108856348868616) (lf 16040714415) (lf 16040714415)) (node (lf 3440987) (lf 9002758795676143108132) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 828752498369429540) (lf 1204357)) (node (lf 101166412513444) (lf 8265105194513416765456) (lf 101166412513444) (lf 101166412513444)) (node (lf 14765654212) (lf 9298240000213807661152) (lf 14765654212) (lf 14765654212)) (node (lf 16846332147) (lf 801730896981164040) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 963859940924637212) (lf 7231970447087142141994) (lf 13892706443)) (node (lf 7583686701) (lf 774711500521963560) (lf 7583686701) (lf 7583686701)) (node (lf 8929206034056095482002) (lf 122609640030220) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 107759387836424) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 981884785264377910) (lf 8117504242315940200504) (lf 12550643867)) (node (lf 135802102669491) (lf 9150404810258172526636) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304989) (lf 1004403883382341674) (lf 15101304989) (lf 15101304989)) (node (lf 1056893) (lf 846777889042399244) (lf 1056893) (lf 1056893))) (node (node (lf 10805813393) (lf 6715317483540607893520) (lf 108858899759174) (lf 10805813393)) (node (lf 138551150084252) (lf 9298276001523035996206) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040911015) (lf 122608834904134) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 7231970434992514236436) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 8117459195324550135844) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 6862945485923151052828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532717255) (lf 122606552645640) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566549) (lf 936839987327189000) (lf 8389566549) (lf 8389566549))) (node (node (lf 13959954577) (lf 963877533915988008) (lf 1098971775352242218) (lf 13959954577)) (node (lf 925713) (lf 819747496795750440) (lf 925713) (lf 925713)) (node (lf 12618104422856248672278) (lf 1004410478975811604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792364093) (lf 990907372917112840) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 1135009371618508858) (lf 882808888305942588) (lf 85837127663780156267462668)) (node (lf 12416639145) (lf 1080958476085788716) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 882810542271004722) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 1098986069003108364) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 8855193839290336739344) (lf 1098993765584797778) (lf 125905692598437)) (node (lf 1728707) (lf 1135009369000935482) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 114362027966544) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 7748524305053594992660) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 9003001990056021557284) (lf 13355835527)) (node (lf 7315234853) (lf 9297933718055750565916) (lf 7315234853) (lf 7315234853)) (node (lf 6510223377) (lf 111057050353672) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 882803388063301640) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704491029) (lf 94568939421740) (lf 882803390479368242) (lf 5704491029)) (node (lf 3825623077) (lf 1080956277062533160) (lf 3825623077) (lf 3825623077)) (node (lf 67626206978123) (lf 860288694903832612) (lf 67626206978123) (lf 67626206978123)) (node (lf 1139548161054572732) (lf 990873288056143884) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270359) (lf 123156241842260) (lf 7453376426261984362564) (lf 270359)) (node (lf 138001394393259) (lf 8264961095818015064110) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 101162049855544) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 6567779561946705330196) (lf 3277077) (lf 3277077))) (node (node (lf 127005875314855) (lf 783705505637187600) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 8855446074954330406990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 14966161512) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 81371109064724) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13624500363) (lf 1080953530431176720) (lf 7305793449980110340134) (lf 13624500363)) (node (lf 3154468903) (lf 963856087936303132) (lf 3154468903) (lf 3154468903)) (node (lf 63228026200147) (lf 122605478772748) (lf 63228026200147) (lf 63228026200147)) (node (lf 13872528070710259515448) (lf 1098979471933243400) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 927848737299611694) (lf 846777891995222072) (lf 14429642887)) (node (lf 7852236837) (lf 6715398563727063498796) (lf 7852236837) (lf 7852236837)) (node (lf 68725718605909) (lf 860280998456541222) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 828753594659684364) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 1008926174237950042) (lf 990899677141106756) (lf 1564827)) (node (lf 68723570860061) (lf 1008901980485746734) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 945863686705791044) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 6789203541226405904404) (lf 3227943) (lf 3227943))) (node (node (lf 57728185999399) (lf 8855274904083629555728) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328519691862294538) (lf 1135039055815114836) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 134148203315208) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277149) (lf 765702103586127908) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 7305757420083579682852) (lf 1204359)) (node (lf 32438747504683) (lf 8265123208911926280208) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 105015709261880) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 891802890870751240) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 1008913529384468508) (lf 7305793452179133595690) (lf 7600842263877932630150)) (node (lf 385041) (lf 8855211866882985787432) (lf 385041) (lf 385041)) (node (lf 64327135158341) (lf 12818677772) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 945864778902454280) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 1135014320695902262) (lf 9002956965054864048184) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 8855274919476792344620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1004411579963850794) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 101162317971468) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813457) (lf 8855139796094808195088) (lf 990902975675990090) (lf 15100813457)) (node (lf 499769) (lf 1080963973643927606) (lf 499769) (lf 499769)) (node (lf 1108016365720617126) (lf 936859785985917002) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440955) (lf 846758100785922068) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 909817291662245924) (lf 4630618117)) (node (lf 3020251173) (lf 8043537106642709839900) (lf 3020251173) (lf 3020251173)) (node (lf 8191291231262545068174) (lf 105015306240008) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982863588) (lf 91266713174024) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 1080956280485314600) (lf 828760194950823986) (lf 5570453523)) (node (lf 3691405331) (lf 9150404808059149271080) (lf 3691405331) (lf 3691405331)) (node (lf 16577650887) (lf 1004418175557320724) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792886373586534460) (lf 120953527566344) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730843) (lf 963883583041880142) (lf 891816087292264508) (lf 121508719730843)) (node (lf 136351858475176) (lf 8265105209906579554348) (lf 136351858475176) (lf 136351858475176)) (node (lf 17248821469) (lf 105015306682418) (lf 17248821469) (lf 17248821469)) (node (lf 3318163) (lf 114356189265932) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 6715389541134645952528) (lf 134148204101736) (lf 8412490009117514285188)) (node (lf 125357547602052) (lf 981897974504915022) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250155) (lf 122609640210514) (lf 16846250155) (lf 16846250155)) (node (lf 3457353) (lf 909808495569223700) (lf 3457353) (lf 3457353)))) (node (node (node (lf 891803995751956615) (lf 837759150552727568) (lf 6936741474914936373286) (lf 891803995751956615)) (node (lf 33538124849165) (lf 8264925057125391384604) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948559) (lf 122609640030216) (lf 16174948559) (lf 16174948559)) (node (lf 16577880247) (lf 97863514603528) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 981879287706239020) (lf 9002902918560800620594) (lf 85771907383428)) (node (lf 4094058517) (lf 8855401018067335692328) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139091) (lf 1004410480049553444) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 747687700647411724) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 136352529055828) (lf 891820485338775620) (lf 221199)) (node (lf 7010609527555859234970) (lf 7896044228741662457902) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 1099000916973879352) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 7305649324896429572116) (lf 3473693) (lf 3473693))) (node (node (lf 8486285992611741450374) (lf 8855220860888101011472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094343) (lf 981902372551442516) (lf 7047094343) (lf 7047094343)) (node (lf 16175194347) (lf 134155384815724) (lf 16175194347) (lf 16175194347)) (node (lf 3359063) (lf 6789149506826970382372) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9887652997286160605194) (lf 1135014318145765392) (lf 882796793678037030) (lf 9887652997286160605194)) (node (lf 96218744414351) (lf 1116978477548601372) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222141603906) (lf 105014769303564) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130805) (lf 936852081955274760) (lf 16712130805) (lf 16712130805))) (node (node (lf 1515671) (lf 1008901980485435427) (lf 7674728341350577111096) (lf 1515671)) (node (lf 11363716799950966112276) (lf 7895990184446622285868) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53332555767837) (lf 860290894061338662) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 828755793682972684) (lf 2056383) (lf 2056383))) (node (node (lf 1826967) (lf 1135026965952036954) (lf 1098986069003403332) (lf 1826967)) (node (lf 4094009373) (lf 8265105211006091182126) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 107759119622212) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 7674647256766074994708) (lf 3326251) (lf 3326251))) (node (node (lf 7046766629) (lf 7896134284241535614992) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 9150566962934502342742) (lf 14698504331) (lf 14698504331)) (node (lf 7584161873) (lf 828743699054886920) (lf 7584161873) (lf 7584161873)) (node (lf 3440993) (lf 7231925407792333471780) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3162467) (lf 801730900605157412) (lf 548869)) (node (lf 7046897705) (lf 963849490866536464) (lf 7046897705) (lf 7046897705)) (node (lf 14832771275) (lf 9150666042126304673878) (lf 14832771275) (lf 14832771275)) (node (lf 140753663541456) (lf 945837291111350280) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 945847188192903206) (lf 5301739535)) (node (lf 1071961176664260774) (lf 8855446047466539712540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953375891) (lf 122608163454988) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114361) (lf 1098981670956531720) (lf 16712114361) (lf 16712114361))) (node (node (lf 101165808402580) (lf 1116999921649516590) (lf 9002893914660080746552) (lf 101165808402580)) (node (lf 30239992635415) (lf 9297942734051098345516) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 990896932522786854) (lf 15101305051) (lf 15101305051)) (node (lf 1958079) (lf 93465736462348) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 1135030264486920288) (lf 936857581124190278) (lf 2214830097)) (node (lf 139100906021037) (lf 8855419035764380090414) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547813) (lf 1098986074036666436) (lf 16443547813) (lf 16443547813)) (node (lf 3375413) (lf 7453313349478921994260) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3449251) (lf 9002857874867945439268) (lf 1597579)) (node (lf 129204361732267) (lf 9150593946049359642640) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929432590) (lf 12817891336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 1098968476816801800) (lf 2007157) (lf 2007157))) (node (node (lf 5435957257) (lf 774711505823563816) (lf 891806191956049962) (lf 5435957257)) (node (lf 7583670313) (lf 783718699776720936) (lf 7583670313) (lf 7583670313)) (node (lf 64327672045589) (lf 1004393986301149204) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 111057654333448) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 963872585778118714) (lf 1098979471933669432) (lf 33537050976269)) (node (lf 8120639543) (lf 8265069181109560524844) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 105014769844266) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 103361341259788) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351843) (lf 6715371526736136437776) (lf 990906274210873424) (lf 1351843)) (node (lf 565315) (lf 8265123229802647207990) (lf 565315) (lf 565315)) (node (lf 7584161833) (lf 122609103339594) (lf 7584161833) (lf 7584161833)) (node (lf 3408193) (lf 7674728321559367811092) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 13086916643) (lf 936838889694953508) (lf 13221666949)) (node (lf 24741897609229) (lf 6420241642551826022428) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 107764957872136) (lf 6510223439) (lf 6510223439)) (node (lf 138555110105316) (lf 891806189405683720) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 8117414167024857743410) (lf 12013723795)) (node (lf 133603213598867) (lf 927833887852838952) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843415) (lf 81371108990996) (lf 1843415) (lf 1843415)) (node (lf 141304224719037) (lf 738671705165299724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 846764701413228692) (lf 1080977171206242382) (lf 9002947960054632546364) (lf 846764701413228692)) (node (lf 11585104750433446281258) (lf 8855446056262632734764) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 1098993765584617484) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 8264916043329066860560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 8043744299713359953998) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 120953259155548) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342667) (lf 936830093601931284) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2885787659) (lf 107212048072720) (lf 828753597881057318) (lf 2885787659)) (node (lf 103365704237220) (lf 9297978754052024352796) (lf 103365704237220) (lf 103365704237220)) (node (lf 16175079633) (lf 6980100104) (lf 16175079633) (lf 16175079633)) (node (lf 2039929) (lf 891813885987192840) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 1116987276527599660) (lf 9002947954557074407474) (lf 1237139)) (node (lf 4094107685) (lf 9298140890235679752232) (lf 4094107685) (lf 4094107685)) (node (lf 9224371956933029675162) (lf 1004418176631062564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 882795691481792524) (lf 974959) (lf 974959))) (node (node (lf 1319067) (lf 1008923977362178134) (lf 9002920942854914785348) (lf 1319067)) (node (lf 1548349) (lf 927837186387722286) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1099000917242314812) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 738671709728833556) (lf 3178789) (lf 3178789))) (node (node (lf 31338833174565) (lf 8264961079325340647440) (lf 31338833174565) (lf 31338833174565)) (node (lf 7046995977) (lf 1080983764853276756) (lf 7046995977) (lf 7046995977)) (node (lf 16040943791) (lf 101158827950088) (lf 16040943791) (lf 16040943791)) (node (lf 3539287) (lf 8117315080136474017828) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 7231952429390097743908) (lf 77978150488493595035746308)) (node (lf 101166412513444) (lf 1116971880478834704) (lf 101166412513444) (lf 101166412513444)) (node (lf 13960298692) (lf 9150666044325327929434) (lf 13960298692) (lf 13960298692)) (node (lf 7852679219) (lf 1098959680723648520) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 927848736091652124) (lf 1098969576328986662) (lf 11745239183)) (node (lf 3154485289) (lf 6715389554328785485864) (lf 3154485289) (lf 3154485289)) (node (lf 981902380672499858) (lf 122608834625548) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615707) (lf 945863679390810120) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 927848737836482614) (lf 891813888269008952) (lf 6107389979)) (node (lf 11437512781245968597014) (lf 8043600165833586163756) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14832853149) (lf 1098983323579875366) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 936846584397053964) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830161) (lf 6198808649475800924176) (lf 9002956972751445442630) (lf 6509830161)) (node (lf 138551150198956) (lf 9298167915131978907694) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 828743702276407316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3219847) (lf 882795694166409252) (lf 1089541)) (node (lf 129205167055019) (lf 9298275985030361579536) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967751) (lf 122605478772744) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389599349) (lf 846767993437601800) (lf 8389599349) (lf 8389599349))) (node (node (lf 13959831694) (lf 878304193193394216) (lf 945849387216158762) (lf 13959831694)) (node (lf 335889) (lf 9150368779262130241576) (lf 335889) (lf 335889)) (node (lf 12544308438262509879316) (lf 846758100181942292) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329366109) (lf 114356189265928) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 1080966176089964602) (lf 7748515319844572790844) (lf 85837127537679366701088780)) (node (lf 991289) (lf 963864884029325356) (lf 991289) (lf 991289)) (node (lf 1843297) (lf 1004403883919212594) (lf 1843297) (lf 1843297)) (node (lf 1157563659344281824) (lf 945863679390810124) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1351717) (lf 7895963147455695224848) (lf 990907373722501202) (lf 1351717)) (node (lf 1614019) (lf 981886979388637242) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 1004423677142073424) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 882786898073387028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 878294295977984016) (lf 9002956954059747770404) (lf 2617319431)) (node (lf 59926403964941) (lf 8264916049926136627228) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 108858027065352) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 1098971775351734280) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 878304193461829676) (lf 7305793456577180106802) (lf 14161436819)) (node (lf 1089973376418857106) (lf 963862685006069800) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 1004393987374891044) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 882786895388639244) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 990895282651873428) (lf 117658683621460) (lf 103361341620284) (lf 990895282651873428)) (node (lf 103916399648923) (lf 9298239971626505338924) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 1004417078461595704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 134148204068876) (lf 3293453) (lf 3293453))) (node (node (lf 96218610196615) (lf 6715398548333900709904) (lf 96218610196615) (lf 96218610196615)) (node (lf 963883583311200390) (lf 9298122896727891165262) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788191944845590572) (lf 1099000919389798492) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490127) (lf 9002956945263654748180) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624270987) (lf 981891930814890000) (lf 846767996390572070) (lf 13624270987)) (node (lf 103365704237220) (lf 9297996768450533867548) (lf 103365704237220) (lf 103365704237220)) (node (lf 1080987069898670224) (lf 14966161416) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 66528306077753) (lf 990893079265738760) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 878301994572759086) (lf 1098976173398786098) (lf 12282159251)) (node (lf 7852204069) (lf 9150666016837537234984) (lf 7852204069) (lf 7852204069)) (node (lf 53332555817045) (lf 122606553202724) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 90166933094412) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 1117010368419266646) (lf 8117513256112264724548) (lf 1826977)) (node (lf 8389107771) (lf 9298086850338686091310) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 909834889686761540) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 7748380189865518874644) (lf 3326245) (lf 3326245))) (node (node (lf 2751782921) (lf 837748701165731856) (lf 2751782921) (lf 2751782921)) (node (lf 58829979639883) (lf 1117015860944044116) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 120952453169160) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490139) (lf 6936741473815424745508) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 828752498637864996) (lf 1335429)) (node (lf 12349415590) (lf 8855401004873196158992) (lf 12349415590) (lf 12349415590)) (node (lf 1695823) (lf 9298276037806919712880) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 828752495148040200) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 963877533110681628) (lf 846770195413827626) (lf 11745222791)) (node (lf 385065) (lf 7895981175048344272936) (lf 385065) (lf 385065)) (node (lf 51132995625029) (lf 122610311200780) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599027) (lf 1098986069003108360) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 981891933365026870) (lf 936849884542795832) (lf 14698127515)) (node (lf 135801968418983) (lf 7600896322462261133356) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 882810541734133802) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 882806686598234124) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813469) (lf 6862891436130552741904) (lf 1098987168515031110) (lf 15100813469)) (node (lf 1564859) (lf 8265069186607118663734) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 108864469827654) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 7453331363877431509012) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 891802893152731172) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 7600815248872875294748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 113813078204559) (lf 105014500835336) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389332) (lf 945847186716147720) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 981891932425502760) (lf 6936804531906789441586) (lf 1204243)) (node (lf 11216124825265393434640) (lf 7896026211044618059816) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12618104422856248573974) (lf 1004411578487455764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419804) (lf 115455700910088) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 1135014320964337722) (lf 9002893916859104002108) (lf 85837127663781805736230924)) (node (lf 136901614297257) (lf 1116987273641623596) (lf 136901614297257) (lf 136901614297257)) (node (lf 106390194929471084095471648) (lf 1004410480989077554) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 108858631045132) (lf 3227907) (lf 3227907))) (node (node (lf 125905424130181) (lf 9150341744470226436112) (lf 120953527664732) (lf 125905424130181)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 122609506025552) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 891794097059708948) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 878297594512916496) (lf 90167202086948) (lf 11208417415)) (node (lf 4094009357) (lf 6715398554930970476572) (lf 4094009357) (lf 4094009357)) (node (lf 7583965201) (lf 122609103093768) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 891810587452260360) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 107213927120940) (lf 9002893911361545863218) (lf 10182981046450943836164)) (node (lf 3825623061) (lf 1116985074618368040) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357961242) (lf 1004403882979688484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204125884) (lf 81370839941132) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270351) (lf 123158389325908) (lf 7674737355146901635140) (lf 270351)) (node (lf 102816351084699) (lf 8855256906177794457646) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 122607895380024) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 6789140490831622602772) (lf 3326229) (lf 3326229))) (node (node (lf 100617059360903) (lf 7895990169053459496976) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436399685) (lf 9150593980134220103758) (lf 5436399685) (lf 5436399685)) (node (lf 7584210991) (lf 134153237332072) (lf 7584210991) (lf 7584210991)) (node (lf 3375445) (lf 1098959680724336660) (lf 3375445) (lf 3375445)))) (node (node (node (lf 15944059559941) (lf 1080971122617221136) (lf 7674728331454972461094) (lf 15944059559941)) (node (lf 7449468971) (lf 981870486714220572) (lf 7449468971) (lf 7449468971)) (node (lf 50033483997203) (lf 122606552645644) (lf 50033483997203) (lf 50033483997203)) (node (lf 13872496543863466164280) (lf 882808885621522440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 107214061338670) (lf 846777892263657528) (lf 14429905047)) (node (lf 7852236821) (lf 6862972516317008347180) (lf 7852236821) (lf 7852236821)) (node (lf 51133398294557) (lf 860285396503117862) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 846767993437601804) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 1008926176385433690) (lf 990899677409542212) (lf 1826971)) (node (lf 499757) (lf 1080959575597416494) (lf 499757) (lf 499757)) (node (lf 7047258149) (lf 1004418178778546244) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 6936777493816350752788) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241161) (lf 9150422809263519252496) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698537163) (lf 1135043453861691476) (lf 14698537163) (lf 14698537163)) (node (lf 7584194665) (lf 738671705165299720) (lf 7584194665) (lf 7584194665)) (node (lf 3318163) (lf 765702103854563364) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 7674692301558441803812) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8855419019271705673744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43435743043599) (lf 105015977697340) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 936838887815544840) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 1080971123422527516) (lf 7674728333653995716650) (lf 1187857)) (node (lf 925743) (lf 9150359772062875484200) (lf 925743) (lf 925743)) (node (lf 46734814781461) (lf 14966161420) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 990900775847247880) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 927843788759089210) (lf 990893080071340088) (lf 14698111115)) (node (lf 9076653869361651826838) (lf 9150422824656682041388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 936853737262678058) (lf 794719) (lf 794719)) (node (lf 1056881) (lf 1098979471933243404) (lf 1056881) (lf 1056881))) (node (node (lf 303139) (lf 9150287701274697891856) (lf 9003002010946742485066) (lf 303139)) (node (lf 466977) (lf 1116992771199762486) (lf 466977) (lf 466977)) (node (lf 7584161895) (lf 1004418179181199434) (lf 7584161895) (lf 7584161895)) (node (lf 3506491) (lf 846758101054357524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 909817291930681380) (lf 2483200005)) (node (lf 4094009387) (lf 8264898035527627112476) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092566125297806) (lf 122607492284424) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135043461982863588) (lf 1098969576328445960) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 1080956277062393896) (lf 828760195219259442) (lf 10134659219)) (node (lf 63225878470707) (lf 8264979106917989695528) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430036119) (lf 1004423673115541524) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245789) (lf 1098999263142838280) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914654638229) (lf 981897979403911246) (lf 9002902924058358759484) (lf 103914654638229)) (node (lf 1531963) (lf 8855401020266358947884) (lf 1531963) (lf 1531963)) (node (lf 17248821457) (lf 97863514972210) (lf 17248821457) (lf 17248821457)) (node (lf 3326211) (lf 114356457701388) (lf 3326211) (lf 3326211))) (node (node (lf 1026913085091496068) (lf 6862963493724590800912) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 1008919572671791182) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 115455969452114) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 9002920916466635718676) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2751537157) (lf 878304191582781456) (lf 765703203097755686) (lf 2751537157)) (node (lf 59927477723173) (lf 8855220867485170778140) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448465) (lf 120959097602056) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 97863783038984) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 909824988243640370) (lf 1237015)) (node (lf 7852236851) (lf 9150548923247225389096) (lf 7852236851) (lf 7852236851)) (node (lf 138003542139083) (lf 891817740586237988) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 765702099425329164) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 138551552344148) (lf 891820485607211076) (lf 778267)) (node (lf 9224227824150620029098) (lf 8264979110216524578862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 882810542942093372) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 7453223277486374420500) (lf 3490077) (lf 3490077))) (node (node (lf 8486322021408760414342) (lf 9150368766067990708240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436399625) (lf 1008923970718318676) (lf 5436399625) (lf 5436399625)) (node (lf 16175194343) (lf 81365202731016) (lf 16175194343) (lf 16175194343)) (node (lf 3408215) (lf 6936723459416915230756) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9887652997285959254020) (lf 774708756574732316) (lf 9002893904764476096550) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 1134992876326518812) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 122606955347980) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554745) (lf 945859281344233480) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416458901) (lf 1008901980485607470) (lf 7748515317645549535288) (lf 12416458901)) (node (lf 11363716799950563344404) (lf 8043564137036567134252) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 68725987057693) (lf 882810541465698342) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 846770192460890124) (lf 2023663) (lf 2023663))) (node (node (lf 1564815) (lf 1080987066810892384) (lf 1098986069003436100) (lf 1564815)) (node (lf 8389107741) (lf 8855401021365870575662) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 122608700686404) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 801722104512135188) (lf 3359023) (lf 3359023))) (node (node (lf 31338833158153) (lf 8265069165716397735952) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 9298140915524447191126) (lf 15772246155) (lf 15772246155)) (node (lf 140753663541456) (lf 846758097832804360) (lf 140753663541456) (lf 140753663541456)) (node (lf 3473761) (lf 7305712384087305895972) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p35659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec41e643cf87620f3a249c3b5092513ae29484ea89cf14a427344e58a521392274c52909d1150e2938542a5cb0ec49725079867241e295ac3b525694a760d5929ca5ef161c935527f834e49fa923c1ad248d489e1cc9226a5eb04e40c152f38aba18fa3cac7950fcb200c3f24793904e1e4a978c5e30c014bbe111835ca5db04540a34f7383b2076c0088551037d3db67b68f72a5d7014c97181dca5d3166434552e78e160a0c0c152e580b6166c1ea52e3812e024c01652e18abe00840ee507987321964075831c9edf147c390853489230ed42484f6d9eda3dbc25490789edb128424e8f6ca5bf0e6c047920ea5bb06241b6810b026145be250916ea5b712a42509170a5b31c6429192d108e61fa43f5883d106a1fe43ef853502aa12d296bc71909fa382496ac18b100a04c43b0c7af0ec14b4e96989a3055626d2969c2a9056a2a72968c10f0d2a11cc26b52cf8332041a966c69d06bd14e628f8538a59714ac29384cca593177c2ee856ca58f0e640758318a58b1ff4412c8271049382628f818b09fa14d26f7ce831be2049c7054ddfa58a37bc095812d1bbd37be70481271bdd4b166ff8de902523a020dec589037946c67e99179093e46c295fc6ef0dee1b32248c623092129b695f8a6d06d6294a844c7250d9d3dce7b99089093e41fa8a5cfa12296127c89b4491819e1242961c72524964acc2b652c1876616fc2b652bf86fa0db458f4361872e0d8295ec16702e2041a3bec5b100ce153c10f880d0f461df295dc16f02fa041a95cc0c509254ade37886d2a56b14a4295848ca56716642ca870aa563088c1af52af8326041a956c3b5018a1242955c69d06c1492e392924aa5530ed424847478fee1d1a953c0eb063d4a968b09167083245b2951c1950712146494f4363872e0d8a950c3970d3a0d8a94fc11502994a762df8075046d4a6e387862f0d714a660ca80b085170e6c14541c1834e161c0e05297a516088294acf071dfe090c7934f0784b208fc78351e184ae4782949c287252317ac2f3856c8443068c03382208eef093c3bb528f834e083418e81e0a51b100c2158414a51748043a440a7814a029c6f35289841207bc77c52879c7a07c47605285872e185430c8364a50700f4940c57b07711dde2bd85b1074e068c033803d04421ddc1dc47b98fee1ee293fc589009206fa93ec5870c7d49ee36586408eaf1e8c3ab41bd809206f293cc1970df61bb422d85150a853ad675a8ebf093a3a4293bc55b0aba1aa28f3c59b23cd49d606a8130a4e71c541d1527180ce48d28fec57923f949be92d87230e1549b61d8852d0a560f5292cc19d24b102d6035821e815f02d40b580aea4d7069c02281bea4d30664933c091015949960678494a4c700dc0188f2ca4c300b407782c506391dfe41e877e825f147c29b812f24bf1fec92ec8350eb5496e34c86970ad9496604780b2a4af16dc2f741bd834e06f20eec1a903b9479e0d491e6a4ab1a6c28886d2a4a7043426c443f8a5a026c21f52518f5620064018800a49f1a540878348a49b0e5c352924b8bba1c2a924c529072e1a9c38552478c46033c16641518c2615b432a8642829f053c0b38150a463153c91885cea48b1da43a1c82f0e85490e2f18604a4831a74385523f8e4a1b3291ec8130ed548ee34d86cca473080c0cf52378d5e173a91ac031014601ea919c54f246320444168806a45f09842fa922d8b5e172a915c5b1049e172a3aac6b10b991ce63db87390eaa035a911c7b51027207c4094777a4461dda914c1fd033d489e33180f7063948962ac8555069a0b3a3dfc7bf244720b43d852218bee172a90fc7bf105a1d9a90ec57f008212a41dc521b8c421a9c167521980fe485e3df882d0e9148560948080a4271174908c5e10c09483e2f1828a9bc31a6c27345d18ba209541298df28ba3378412d8e248b9b17442a385cc81ff03fc304c0f90305180e30186f10c1148362d785cea41715b42f786150e15482606080bf0305481e0d3820d037110fe2f6843e85130e6c14446d78a5a17b422146d58daa1bb436b51dd835a4772902c52d087d1f163e28776a40720b43df5201905a1dda8ffc005000216c410f51fd8d62173a407c0ed03051f5639c87d48e6b1cd440751fb8b1247ca8fcc5cf23ef1efc3e2c82d10211dce4178772850b0e6c142473d8e7a1f128fac773105e1de23b8c82d0ee10ef61d783bca3e7069c0e051f1818a03723a9c81b0ea547be0ca8148a3db03c407a802c81df03cc077802ca3d703a4073802ca3d31a6c08b84e6a3cf016c0ef464781860b32320c6470aaa190255ec32f064a0cb455e51e584aa094c11e8f06a3c7416c12d8ef2a3c3096c1209098a3bf17f42fd9122a3bb030c30c82cca3b71bcc37883b10766110a8ecc1150226475a8eac1a90042157c0f041b182d605cc0a6419f833e06c28e7c1a90aba0b0c0f04ffba3aa473c7fd902705aa43328ead1d505d60b4c173900a9ff70b641778ffaa397472c482829d10ed473e8ea91cea3af030c0168569059d47568ea82df05ea3fe28ead01905b643028e9c29f23a30ad44e851cfa01a42dc17190f8a39b17ec2fe914ea3970a7c15a8856a3931bd437991c780a6015c0c151c5853e0ad44ef51c3841a09c28e0d1c1238600c401a8ec6a38747046fb803b1bbd47060198039007e37828dfc1910745) (ReplayFast.packedGroup 6 0x4f3408d82c88393013c0e453b78bda4eda9e7c28502f20c829e6d247279a0b2a35dc68f0d754f3631084e6a79710943ffc7cd0ffd4f261c2929ea78f0aec92753bf81ca4efa9e2c0c305911e0640e8780a7874be49e0d2a70d714efe291865105760c343cb86eaa77b021c0428b6ca7774b8c14553b9876a0ecc27253b781360a2a9dac65106194ece16c924ea6830fdc9d947cba6821f2a9d9c6ed0de213a49d8c17324094ebe37786f127411d6e27f875aa75b089414453ab8f321cfc1a480df05720c729d4c10d09ad4e9e0b984e8a74b1e643e48349084a04241f684e8a73f073414382850dfe4e7a9d1c40709d54e860e6828b273f05e418f539d8b36016c1e952c381364b0a9cdc07b27331d443dd473b8e761dea9cbc3f5272b1f0439b5393888a180a9b1c39726c54e4695392f8a71f05cc059538d8b2e0f4a984c69b261109161228eeaa717045c285814ca713154c2b18642a70f161c0dd53858aa608d29bcc22926f14e0e3f087fca7031fac3fd537f82664df63af87aaa6271c9c989537b8fba1fe429c5379858200b29bbc111022600b29bac1af04e14dce08a92a0a6e31bbc37b86d2a6df173c9b6c751102d4dae3928600a6d31c9c34e86d2a6cf196c38553658bb610929b1c6a106c2187630e870a838301140e05361808a47ca9afd2fb08254d7636a80d90c8600b434b81cf0da61bc4145535b8f56200429c534d822a4d329acc03d00fd1a963528362a6af1a6c28486d2a6ab088c98d817325414d4e27f93518e2614da9a7c2230dda1bc41b1817326354d36111931b26971be41b153498b0a0ef2407c52b101d4d1e3969292a68b20743d347bd8f7a1ffa9a1c0db01b200b29a0c7e1096d4cfe08b9308a67b1c9c28992eaa6770a1414585e7046d4ce60cc9325266f05e4083533588ce490a98bc725262d4cce077831ea6630224213532f8d4e13aa996c46b015d4cae1e093298ca2039425b5327811e4c960cc80aaa64703ac18e532188ce180a98fc01505994c763508119058e0d9298dc223051120e6201840e8ec31d8441c434b821e1a541a544d9821e136298cc23904d54c5e2338513262b066c2a15313832e145c2a153118a26150a949c19725254c3e08b84e8a61b043427c930b8d1e1362984c3f709d14c1e91e85cea60b0654933530382421a9c2745301811e0a2297fd2510a6d4bf62ea92ef8782109a975c19d08d2150a973c19308d24a4a96cc10d0d1e11cc26b52d18bc60a22961c5ed05111d760f88e228ea71d4c3ae52b18d1e135a953c81d0ff54a4e28a8542a51f1ee43b1528d90121fe2940c165101949c62f08440a4c31c4c27f92f8a4a7178c143524b819e188c16752378022007406e521583524b0a8ecc39b25cd1df60d1877ca3af0ecc9464f07a51e0772422c39924c1210e32692d890830e64953483f87364a4a097c18b025d20f60d492ea906b095c78345358e3214d2419c039242920be2bc9236905b06b48ec4827835a475a40fc39725dd206e29092d090071a6492547f787364ac22dac3a7250102d62da80b48fdf093c93847af8a42494a10fc1a3043d14de28f8536839306840e441c5834207120e3c1a1038d072e0d081ca87e70eac1f943b9874e0ee223fc3ad08fd11f61d6847c89070eb424144d98a421362212c52508491eb63d787ac8f431ebc3d047978f5e1e5a3c6c7af0f19059640181648ebf200c3af47cf90061f3a3d1c8030fdd003e3d1800e8edf1e8c3b747518f461d4239dc7f70e751d3e3fb874e8f9b206c3e647bd90361ef23edc8270fb51e2e413878a8fc3209c3f0481d906a20ca3f5c8350fd51f6641a87d88f3720d43cd4789906a1e22404c83d10111cfe41e873e8fd320f43f447dd907a1f723e4c83d0f911e6641e87988f1f20f43c74819903220723fac8190fe91fce40f87f28f83207c3e04785903e1e123a6c81f0e991e0e4178782900f20b44034731905a1cc23e8c82d0fa11bae42286ea907720fc375480d90861baa405c8410dd5202641d86ea8a9f20242a74807900e153a3b2c80d0a9d1d8e405854e82cb1d940b2473f8ec60592007c73f001d1cee39d800e8e6f1cdc00747338e66003a398c731001d1d6e0c5851f0a6e1fec41a875b021604c441986910d721fe441e879905ca0d2297dc4030852105226bc52109ad12ce29184b2896b148c25a44b78a4612da211c5250845109e292842687eb0eac1fa43f187560fc2240c3ad09014be628f85348a63147c29845338a3e14ca7b7c1911edd4b361cb92cc9bc314a46f052b78df24ada960c1ab25814aae1cb92aaa5730ed495c52658c46499290ec3a72439486e0d6921aa41f0e6c90751e98a2247a2903c045240d0a1e1cd8286851b0e6c14641bf834e06fa0dcc1a7037106ee0d381ba888714b42214231835608c211ac1ab046908ce0d5823289c714a427144038766100a323c1ad0c8d10f6296843c887714b421d44418a5a110218dc39906350c7e1cc831e86430e64190448d876a12321b2c39706c90d7e1cb835e86bb0e5c1ae41df8352077a0edc1a903b507860d481e0846f06ac11b42c9835a0b22166c1ad059912561da8494891f0ed424741d9835207621e9c3b107a5130e29584c286330e6418c431d87320c72168c1ad05a10b2e0d682ca859f06b41674239835608e21eac3b107a90f461d883d0879b)) (q (ReplayFast.packedGroup 6 0xec6135235899611ba6d8cdd1193230c463280350afa0984a2e946d1b4601a4a1e87670eda1dac901874f10260fd403f92350b9e13e46d88dc5081636446bd543d986209842be8a67006a067c0f181ff287a354c69e82e102063302a36cc31193209842be8c65006a5134691946503f6067aa32c0670eda1d3c67c545d8b6216bc691944d1b453246648803700623222648cc47007a309a618d465186251746528d7a98fb31f4a268c90a8d715c453385f70b9608ec121825b1a1e31f2a34c5f70b5551765338ca528b9337ea348814986333ac533942919be0f8461854698e9e51427b9c1a91ee5519e1a0877b0e9e510aa32ca67285236446268c649b23299ca1483e707b63642693ca670476343c11e8d26a8c7185c95454618ac608e2a2fc06700d2345ca268d6ea8bb50a46b4cd6907c2311a626c3d907ce3132687c39707320e6c1198d0f0461516e14e8a8ca8b31cd42d544db89b61232a2bc5630c7d515630b92aca87b0e5c1cc839b03b2076c00e943ca8a700740f0545180ce01eaa27c55b03c151361cb839b289716fc03a8238a89316c4403543f841a49aaa1ec55d05a150b6292808902c950a61cc839b27cf166c02d81e09a1f156c00d81e09a1b01a49f3807e99ef01a467b4d0b8bea172a67fc06900fd33f63dc83b899ef1db43a7807e99eb185c31e4ccd819e188c1684ca5809231e62c483bc986f01241de4a67a85250b46668a67005e30dc0da8c79007a50fa61bca67005e50b466691f30b1233fc01e8c7894cf299c6528c3719ee33f261bca6719ea3434383817f0dea05b463c825b186e02ac6858601014217dc4e4838b18f23434652870702fe1bd40b68c370156342c30080a10bee267406a8a0c99eb3434a168ccd072e0e441c781250476099467a8c790b62510c3a888171a16341e2b8922099ef0e5c1cc82f705ba343c67b8d058c320b2a533cd0d14ce343c1cc8397278a33dc6828a671a1e15e46838399072e4f1467b8391071a1aac11d943d19ea31e42d880670b9e204440a92010e9e087c14e807aa88b20442e44d0794ce0e641cb93c519ee1bf437a8d07288a0514366838e9a0f34341cc8397278a33dc533943d19ea08ec0928d0f0b6251140a28c791a0e019c4179447a6da01faa22cd051a1d50f6687942d199a0994682c2df19f9299e1cb942d199a01141cd858723e608ec533943d024a511467a8c7900fe01940348d04a88b049411d8c792887019c03f543da85250f4a20c33b042d50f6a168ccd008a03740118a670b0e47cc1cb839b0c86158c11c8cf5186e08ec63c806719f3028403d4a679a1a51043a888170e92480463c8cfd285a3334022858723e608ec1cc8397278a33dc5338d07068233d4a1e85192852190419d839d19f150f6a168ccd008a161c8f98397073603740118239287a158c355864486830d042d88220a87b08eca1e85cc94cf1bf41cb86f502da05d41cc84ed025a1ad40a686d314ce0aec5375441a85a3334022858723e6099467a823b1a1a16c43a88817287a172c2bd943f877a33faa1ec5f71a1550be3a6876a9a0b34142df8238a85b50bc67b82e1194a0b54a16543b808e4d2215fc2bf100d50e63b487350ed6204c2bb82550bee172c2a585aaa86f12e4956542f872e0e6416593c50c32329417c8d0ea85350bca148ccca86b1aac0928390a867011c1de54318c2e4ae20bdc17b02da041aa17d27f19fe342c1f38c36a85b040c67c5429a85233dc1cc82d505c633e46878687067950ae2c381bea8530e5c1cc82cb05924f142aa8619002a32940df8d0f05f23332938c46524e1509e1bd9272a84b1a44404542382d605cc0a3542186de039432882bb064a0c34939878f0f4912262ae83d10911507e0d581a9050d122624484c2a83b1ca4300461d8c421872a0dc64f05760c9c18554199f12446c17c9010a75b00b497193aca82f0a24145822703a215b29b2c08926c9505637794138dfe18029e5c4f10d1e1c4c0c5935307024f023f1c18f010e4f2c29c47cd832a053236ec0870fc61f743e687f9084e1b74a01541182421a9c27353c38e264f0aa07c08b011a00b2a06c19b26231c9c98852a1870e4a82a05c5130e4e0e1c36954098cc20c82a03c71309e214daa02c7212805472637891c90515500e0c784550a7150063c9879ca7ff1e6c41d53fd89fe2b629fdd2a70d794fe69fc820903f640529fcce7103fa385a9fbc4f909ee2fc29fac64f061d4fce12d82551ddd4fc682b82531e992d1612c825120ad29365268b4509e62952526c4f109fe29329f7c0f709854fb63268674a7d704440a353e9819a03240c153e789f20fd29f1c397022a060a9f0c11506c52f6e37686049657111498993e116562f6c2248bd697b7114c595c44526262cac609844717b54f869f193e0a7cb17b404d8440a7c7111498253e19656111498993e1144e114c51553e188ae115460953b581ca4ed29b9d3c51ff52cae392921316554d761c4937296571114989872524864f849ae829116554f865c6844716d92cae5a4844716554f7e22a844714054f7628c86d2a6bb0e2c222851904da10540d583af03264d729edc11525554f6619289eaa7af186432153d58a2e065c94f53d3821a13dc93a535d8a324f240a681b1029e09b413886d50226161c02292f70c86158c9ae8238a7a3025c0eb828aa79b) (q (ReplayFast.packedGroup 6 0x125c6ab8da71baa16bc02085b50f62480ca6c4c9b979637246ea8db31afe14ac29483b524ca3504a518cc50082129405c85b50f761d5ca5780d6979737546ab8da71b6635fc2d78bcb0a4e14a464d8069007a52f428d812529a252b466294a3028a36f46b1847304c648641fa54d18a4e14a4a5e851b024a36cc6bf8c9b007a355c6d380691baa14ac2da87bb0eae1d4403f82631ac60514662873901ae36f405b848ea97b36cc6bf8c9b007a355c6d38dd50af616bc35594d10d96376ca5e85b50f6a204c12d85cea97b12a424e94bd198953463558db31afe00f46ab8da700d237542bd85af17961bec3798d630d9e098ca5285cf1b7a204440a92030f720fd423985b49b67537420587050de617fc6d992b51b7a2f2ca6884730302149c0b7852d29be2efc5f68451015a282aa6fc7050de617fc6d992b51b7a2f2ca688473030205bca6f844d089e02b450654df8a5a114c5e054d1a9ba4ad46de94d51bb61bcc38094d10942533c66254d1881614b42948bbd0a4e2f9438286f31b6617fca6854dda56a36f4a6a8ddb1baa355c6d386fb0de614a46e486cd09321344a6dc6af17d553666268c9aa56b14ac294848f256a535e00a855507795356a1d94d3a5764b2e34392caa9a311345f354cf8206530e34592caa91315741664c5f849e317a6abc52b0a52355c6de852d2912100c011848ea913355c6de85632569355e6ab8c9aa8cf149c2948a7f17d613cc5f84d57a9962f2c3848705030205f437987010a5214b4a618cc51baa355ca338dc929120a2430094cf0d5e376c2c392f70c82191419d855d0ac61864201821700363c1aa67d4cf08e6304414f8b88a99f2fd414f8b7aa99b030ca60c36507215226a618cc528ce355c37d86f30da61b340e0944187160604a65870505124bdc2c380450e1205f438085290a5a0374011801d0186100c2ad85631e0e51043215467a98633146ea94cb1a4a093c6ab85b1075a519c0a294890d561b2c6ed85790812173c6bf8815093a1ee494154898a4e14a428d54679baa532c37d81771ac60d8ca4494cb1a4a093c03385b10a4e14a428d8409024a03646bf803d00fe519c3a88d41102e0b3c8fe86191bb55226a6586fb0de61b3c13681c09aaf532c6ea8cef04c2355c13794c11ac6375437d86f302de05dc6e486d3029a1ad40968a549aaf00eca618cc51baa09842be94cb1a4a019c2d89489024a051403f8dc90ea21d3c40b876d0b9e20bc0cf86ab1bb619043438d5703fe31a2a44c03b1baa09842be94cb1a4a019c2d894890e921d443a79201102e1db410f85cb0536067aa65c5290a5a532603a85bf0805522601d8dd504c25144a448d7f18d2028c2028db2a9130eb429385292912125c24e8dc91bb6531e365851aa913019c2d8803b04c215f494187b10f7648043b79489043d531630c82cea9873754a6187391afe034c0c0816f02ee31a420484051b9205246d980ad0936028c4cc4739807202ec1d6849f0e724a0aa61c1291b92530620484071afe36cca5a83d71b2952fe8ee8360a97b528c6de54bb904a19e2a5cc34d071d52de2958529294152d629585290a5a0f341e7855b2967006c20154b1869a0e3264ec043193952be0948c9a97972f2ca5794a98302149c0b7852d015611ba5e5c7050de636cc2ff8bcb295152be38286f30c0152b6254849f1bb652946de54ab87161b4a9ffc69527fe4f1aa54c5270a5614b45e4844918012f2e229852b0a5a111c5e554a783221c8434784f106f6509c9a286b8a94714ac29494a2a94b185c95a54a3818a123aa50c3b524c9527e64792e518f51af638986bca93b29fca4dc4f114ed5266353812106c5525e2d78d698af635a29a3c467268d08460d481a7042114d628f84fb0c5a14d49628674a4831c949205495866a0c7aa49d3e925514bae39592ea8f371e6c1a45491a9220b8c1728df6a92337ec17c8e14a91f1534240548d8dfe17faa45d2331a15522614c819ea90f1a6c27154858aba077aa41c38b04e1520620b83f2a8ff01a403d547d820a51ee07e8182a8f3045c2755477869a0b3a1f9c0690b5e0fca110c5b1049e0882a3ac31103bd07262c881c8a8e70c4416653ef8cc64fba8fcc0690b5e47e41f953d587124f523bac1c7056e1e143ba547183ca067aa14c397028a50a2a37c71b074651b66ce8674a8d7345c13a8a66a87b1a1c93d52f3817a4bcaa14c6cb07214bce30884809b6b16c42e74db18d0e190a6d4c6870c8136763d6882a9a3f347c40a85ce9b2f322461383e7193136463b881c69b1716c42e54d698772488c2e54d278c160b2a68fc7b92439327664e819e9a370e5c1cc8d049a1b008c1644cfd872e0e649e24c9d99fa1db263ec261033d317e2d8882e989b01a426883f4986348f42e54a679a4e50f46188db10aee299ca148c9d18be067c626876b102651ac2d885af1a3651346c54c5f9b6207f46184c4d9b623274693943d186215dc0cf876b10260f74a3585b10b5e31f41f08c4d1a3e51346ce4c538aa24bca626c76b10261db43a787672406313420584051a4e50f46188db10aee317c629920d0b5e343264ecc9d14ce50a46cb8d27189a50f46188db10aee07f40cf876d0e9e0f746da84051b5201a403d80a118d531366d88a67285231346c88d68989b36c45339429189a311a693cc3104aa349aa1ecc31006a) (ReplayFast.packedGroup 6 0x2e2a2a7c0030e0a06040be86f30e02135418f8c97193e320c63d86af0d6a328464381c123ba0994640828918fe180418282750bee2d5a26ac52d0a564b94001847b98560f846474477859a0d92110c00500061c143798601044211dc64b42218a52088460844778442149c60a84ef17e908862fb8c9e815b36ac2688dc0800f31d4002c0050006001c1108007000a532c65484d5197e02b46658c5718be32d440a84050e9e32ec3f78c2e815b000c26a8007000a1c140c086f302de529465e8669196a10142ff8cbb185e02b42fa80a308ed088620486691969001e26a8007000a088400194cb19a211ec674854f19ba16c41278571080a339468588150e9e1fbc61a454f8b62093c0338571074e00f462b8cf32946339c24b92830eee1ec43dd87b5067e1f443a88813193601fc2e78cd309f24bca23dc40918de3372110c00309aa00145398221299611ec63794a30df605dc6bb860d0c22362469b8ca706c6326a23dd4a30ae2532c6378d191aae35dc0d1824f0b620eb4a4584071ae5088653994cb04423464a65800307b252d468e4221849e068c53980030ae2532ca518cc90e12153c6bb83ad0442204423d454f800629cca518cc90e1216c41278571074e00f4677854f0c161d346e184970c221ddc6a3833f18d11d362c389690c891c26a6580030e121c140c0817d0e0214a4296858d0b22163c6a0858712d219142b186190806006c9368d0305123c1a2a7c03d074e16c412781a30a9e201c918874d0f62510c280928299df068c02280030a5214b46778dcf0b0e25a4322860b0ac6153c201874d0046510c09280dc999316c40d1857119920e9c62b8cef1b721274306928f250533262d8824f034615c46bb8d571af20eb4357860d246131be1ec83e7296a314262bc3a70946317c911928294e7162402283bc943f18cc5fa496983821bec37994410da51cde13a877489ab000c00294b51b320f8463744798f761d44a2842218b62480440382210c22183419f8d3719363622026c261048e34a2003c003001a1dac40982530aee0014a658007195211e46644007a99606bc13587050de61804001800d0ed6204c3b6874f04a600ec2bb800709aa34a4026945089ab149c29485f7244217345a38b430b6213c4690447b9b0a346423cc5b12441001e38286f30c02000ca518409080e29cc0038d76809b0284637400d807615dc1299228800b003426a80050099001e0c0816f1ae602c42fe847a800b00c463794a30062000c38286f30c0231740028031030205bc20580b10e6e3162002c571007a001c00080050a5635c46ab85af0bee096c91088112406201c1fa847908ea2f8239bc5f508f7029423bc52b0a52287a026c7050de6180402643c587724e6403f404d801a135402694a3000637041e285fd1b6e102c6c283e718dd0f160c0852b02de14a463780ab1b29013626a800d00061c1437986012946315c1e285f700990f162d785710a4e14b412d9221102a1d3ca3f809f014a11bc6d6404d8b5e01a41d585710a4e14ac294825b244235fc40888151026480c3a783f307ea51fc03f80a50142049428d86ab08ee0ee44ac8be108f211ec1e292310e6e16346ab804d24da102c6c644778ae214ac239847708ea25a439b9231009a16342c7926d18a1315ea5181810a5605bc2948d9f0bee02ac62b8d958142287a6bfc5af00d2149c29487bb0f6a1d44409807f0b9e04946b6c6ab0a35358e2c8804f03ee071a50fca0d143e11cc50b4ccf8aee48e265cc577033d329e0a285270a52531a61bc10319ad29ce1f383e318b11f562c8858f0f87333c9728ce089ab1354006466d8be211ba334c3e7185d13560018c2f09aa0f9c65a44d588161f52006c003186e1f0c65f8cb9001a332c65f8cb5094615cc01e83b90f62480c034816f02ee052426a8d6307e9135665384a30ae600f41dc87b710321ec41d5852b0a3a14a426884d5197a0ed49328cab034a183c6b686690cda201c2d983ef101a1f9453983d9096529ce293852b0a5a2f242798a72994f14ac29685910b1e329c9728cb69adb183c31b86af199129f653e8be8801b332c006800294fb2fbc2798a7c801b15cc95a8cbd0c1a12646b68cb70b1e00326b6c52b0a5a0f342c6800d801a358e2d78cc88fab32ec1f48c2e8f8730dc69243c588f60f14398400d89a20eac62687c30e7a1f543b1800d0901355e295852d0b22163c680cd0125ca35b26a0c52b0a5a34449728d9a9a4b1bcc38094ce99df14ac29685910b1e331668492e51b1d30de0018c372876104a61bd4a5197e32e465e8cc51992104c1308585186e328a662ccc90ae216bc62692031022488264dc61918d3030c1674bcb8c3251da405c24f28864e642da47bf8ce22094405406b849e510a001cd571b4e37542d78db31afe2f2c6e48c9b1b7a134424b8d2500d6376c30684810016000c1fa87bf0b6901ae64d8dbd179637246ab8da709a236cc6bf84971baa34949798d41243233148ee8c6900d633ba692c5af0fa61f543e087b707ea00042da4c69a432331497b8db31afe05f429587010a5a52549728d9507b631a2035d219198a36cc6bf8bcb1b92326c6de84971aae369c2688dd50af616bc02185b50f621ed490187d110260fd4979806b1a82349430c80c3059e0d346b186b504be173a90ccdb31afe2f2c6e48c9b1b7a)))) (q (q (ReplayFast.packedGroup 6 0x5372a72c0450371537e54e85f70b0e16242a9855129be101ca7280a100620f9c4d1907d22ca117c2c8804f00d217bc03d82731b221d22a72c3e71e65537e1f3917f0d6645daa63d207298e1624a6f94e383e2082471754df953a53462fb92d3a26a0f9c74252078df21bc4a68920725a61b3c36985850a32537c1048e250bee53861bc8a50a9bf2a742fb94bda05e0f9c71252d3a40e15542a9855125a6082471285f7297a523a969d2070aa6154454e85f71de2389405089a308be17bc14180ab032a533a903c5530aa21be43788587240e1b3c969820929ba17dca47949928ea00440dc54dd9d8a0bdc70652d3953a2a841bf8a31053e4b4c54694d9811e534e0ca80aaa9a31be437894d30b0e1b3ca6854d3a04a17dc54e82091c3153462c48587240e53442fb8a9d169e08247438e771bd2407c6ff803d080e12a4a4b8e7aa9a3481c89a91531f3e12a454a82091d09533e550837f1461531e8128fdf0bee07c454e506da0da1abc83954bda93252d61888b9f28e9527e15789c8a03f3a1c3578e80825f407c0978259293d04be80f86f90de2527c2fb94b50d9e1b4c09785870a32294409381031ec152d6a4f85f7203e52be1bd8b4ea95b45b41f38eb2a93f411c2c4916b07ce3ac280fd01f0b1244b41f38e7ca93b09fc0ee801b0469526637c835f06c209fca4ac0710469524e13f8232a91f2d3c1b78b1c825f1be437886cf0da618ec2c384ed0a32144c2869047203e17dc12c8a5116862cd45a68b47021a1c6406a812ea87304440685417a94a524a9d6d41f27594fce948941697b71be45ed477d849e1df28ebc5b723ad21162b4884499df13bc677522f8afa48ba29ac70f0a69342e2b88d0aa7e307f4a1c46dd88961b723f1c44f0fc536669f993f08eb70dcc3ad4d8d9b3236326bfc0cb1afd34e60c58d3898fb00ec63e5241872e4902a45c03d077148362bd920c868309341a053f789e64fda8e4c09723914d361c2934ca5fb112497e52d989ee4b62932c24f24c937260798dc8a60b117c9824ccf806a333a0e4c1f7039151de0759494a8171a74a05538b832e4e2a9a9c18b26a54c262869308a67f143c99f5283874e4a0a05ac1a3016946fe39091be9a3b116c68e544981a60882938c09124e147a629491e8a71f059c9c7544185220a5c453543f835a06ac979c38f256b0e5408a8364a4db4fe40fc82071c45499603385b1043d49160229239828a0372914d20901b94886327830ca4330e141119498a1bb14dc3ff8426a103045c273504385da0bc47134f7b80b20f3a244c17102d20522078c01d01e212225eace9b1ef6112c22b8bd49ef73a6c4ff844914493a862db84029d37115422984471401376e28784929bab164c1e84dcf80aa060a6e4c1d3063d370e34585871b8308149fc4dbd8a72111c97c84fb13f536de0ca808d030536ce25184a91fa136566d98db71b320f846ca4db79b66363474683dd1d2536ce6db8d991b6636526dbcd8d1d1136ce6cc83e922ad36566ca91689b330f946cc4dad9b5a0f641eb91aa9b5b465c1f191889b5736ac17082f921cd36ae7e482e31ef9369e6d382e305c23ee26d3cf7b05f243726cfcd9f21da0be47bf4d9f85c60b847eb4d9987ce0f6c8c34d9587d20f7c8ae4d8d9b1a3abc1ec8e9a9b1b0f8c1eb8ea09b0b0f9c1ed90809aff05dc0ba8d718c3a0b3a6abc52d0122060a3cac0e50ca20c9415d84b50f2a4ed269cc4f325f11fce3f987d29807147c2918c029a533f0c82182f9235134962f2856c9a3b141c1fb8d19a682150c0b3816b09d21be4902466d87e616bc20b866d0b95340e01d81fb014231f492280629a031bc437c86cc99f747ac0834cef90364e042994cc9831e113ca034cbf85560ad44e34cbd8e324fb265dc2f905ca334a63dc6190c7d312e63d94d5189531fea65824918fd32a6a1980069897312c6084c93a93a29e2647c4d1291e3132643c2232541312e1f08c4a98f70f646084c758aaa06fa62fc5871b61304663a87c3194a304462f47c38a5614b43e14c7598ea350469282f9000d31d63bb80d329a531be1c486d098bf14ac2968d0098a3030c06e4c39879e00441de496995d2111c56547098b22163c3848968973f007416647098e120f9c6ab4709973e2f4c2c687ef0b1e164461c8d410d0e161432186191a720b843844c398b1e164417c87098e12340c615c20d24fd30461f3896897a7040c0034b9f973e16442c78776973f034c95d4777800a1dda4b4c52b0a5a31449728c388fdf14ac29683cc8fab14ac2968d4d25ca33ea3bbc52b0a5a527a3a0c7710e811d360f5820318711c26295852d0fa917262e482d505ce34ca2e4cd4905b634ba2a7cbbd09f62f4a26ac31105950886110800518ea040c001817d0de61c0464184d5063e31ec2a7868b194219bc2e4466998fe532c64945c98a9e3284a518c95008a17245cf83051902030c06e814505d6321a2e4c49d18f232322a7cca723ba321c1698c8088f7068c2b894488443001400186fb0de614ac0bb852d000e088435586cd0da64bdc0e0826503c608ec9508c7f193e326c2d885710bee32042e488110ee2040c641854f18f64b9423d454f8b2209d418281c48443001c00282210a9e000c38281810de6149c2948c97193e1abc35a8ca1190e161c0e08265287e0a2463f860118f609d42fb8b8709e2) (ReplayFast.packedGroup 6 0x1f4a678b4e80fb1be437886cf01fe531ca5790590d6201f2590c64f0cf1020632794ba80fb1be437886cf16410006040800100f92c8612c829f160e0ad44e6808f0df2084c13f80ab203a06541b18a5506da2c82a57c259295e0964a4e94cf8d624162a63c0ff20454a3e947921ca93b0ac45505295889e2ca275ec2b50562268a07fd48f01fd22ee1f2914281ff1be437886cf01fe22ec07f92951d794b1696285389d7b0a7c15a83791d7a459294ac37b01ff454494a80ff169e18bc84bc33b169903fe2c483230bf617e414f82b501fe2734583808f015606140ce83a326b62d2a07fd14322663a0c01b91510d5e453484b949d157640742a985510e0e1c1422f85ef050203faa4ed1510c6a270a84bd097080e450479280b5251651fa94ad295291f096c12c8f24a52b53942c492951dda0ac4a5752d3822a0d8294ad15122663e742548b350bf60ad41588abb154145de84781ef1d852aee8a891331f3a450c3578041243a45343dd84070ea23c94a3f9140862704bc8a78abb06260e748914abb8b0e415a189c12f229e2aec18990569c87023c14243138df21bc436791bd1c8608342aa87070df21c1445d9071053e0ad48b2917705020dec4e6837905ee0b7c52a8fd521d604540ca86470626060a8bbc36302e60a128b2c37b160d390e12b8f4c957704bc8a7905729ca17168de82f71fa904be09785c522ee45942e2812f22ee1be437886cf106a1bfc378868b048609642fb858915760a4494a821704fe390a94acb9120d22e4a721ce4307ce425255dc6ff0de21a2c12182590bee4a541038aef065619bc55d909b01d63f8418f529584b2096c78a51778bee45dc2c392951db2403294ac587040e086454e52079392478614e8b02a2ef17dc37886f90dfe1b3c3458b4f169a41a41ce86b111764062834c62f065e43e22e2c5c520d245962c38834a0d31714097906906ee1bfc378868b0aae155437c915321ee19bc1039165036e0b6417890cb1f3e030c63482cd1b9200b408e8363045a0aac1488b90a2cb0aac57745c5825e1714834d025073a405a2e2c6ff0de2161c34586f90d9e171483488bb06f6168c5a8507d84fe17ba838c37b06d22c82834d15321ee19bc5a6829f064a2c1458a81cd1081171637f86f10b0e1a2c37c86cf20e241f42e2906929d22a72834c1f1040e41a22e2c5870dfe1bc434590710df21b3c7f083630b8a081c1048e72a0fb523c1588aa106de2a42838d15321ee19bc1038a9ea0db15542a985510df2526418882cd003a04640f0827f06c5414e1b48b1ca0730a7c523501f8c6a18cc5a8501d82ce05cc0554feb818e0b327f1c195028d3bb61bd8aa08b8b2a841b78a91022a533a097c12f1dda3f8c41a85fd0df21bc42e285850d9e2cd45a783e90c6a389a2e2c5fd1db217127f1c5891fd609647f14feb8b1217f445d8fe387c60fa473b4eed8bfa3bb441a85fd1dda3b648124eed8b124b4c1bb88ba9db352bc37c86f11dda1b4a2e2c3e3203504be09785c51db2096c12c88350b123c8e79083e71bd13b6609785c5106a162496982571e661dd61f38df28d6717b46ea45c58b8a1dd435985f71176084c45d8ed9295e3bb628c94e09db315542a986f90de21b4ca478b4f29321ad41888eed0c8e053c7b2812714a122ee37c86f10b0e1b3ca5746b38eea22ec359840b29791ace3ba88bb1de21be437886d320a6084c09685530aa23894050803101021d2490083e7205e1614202905b207e1acc76c89cd1def117c2f748bb8aa6154437c86f10b12161c10686cf1176101c77b907d1e663a548b280a1006201a403d87490ee2358c13983e10bde10bc8af4ef787ce040ca6e4e5f885e375245dc1e30aa61544209842b0bde09cc45d8e5f1e663a548bb917f014204b43598ebd939a536452a4e5f8b220f9c2aa856f29ba37cc7628ebd09460b7ca458e5f0f62191c3b8830303893b761f090389db309cc13f80b51fed22ee83e83e71c791dd645d85f70eea3b9410985530aa2386405089c908be17bc0e783e107a240723bac5f703c61be437885890b0e08343678b4f1db2101c76e85910eea37a47438e771cf618d401e94968eeb154c2a8804f1dee02844e4877508be09cc2f74ef79e423ca479180370c6a525a76ed06b07ce38ba76cc5f70aa61544209906d203e10ac2c8804f0bde09cc3ba80a1117f0f9c79048bba04a162496945c59dba171441ac83504b2095c77848359dca096c81245c58b12161ca7285c504b2095c41a8f331ea23b647f0921d1df61ec40f887711fd6358c6f945c5a9ca161c2c485c503e20824742825b252a3f8477b45c58df21bc4367856f1fd63f8c2fb825b117e2bc445d8aad252a3ca47908ecd0b8a09fc90e8ef70f621ecc2c887350b5618a44034fe39e4e44d48a98f9f23c248747f087b120e21dc47f14feb8aa615441398293052a17bc22f89b49fc7358c7424fe18aa61544a4e4edd8df21bc490394c729be539c0f88edd1fd617dc7f086cf0c7616a45a64fe18bee2d3c35886b51fda3f9c2c284071fc23f8c01e85af00d2341c408881524061d3c1fa807f099e049429d851aa9cf2a742fb94e7297953a62d18a9ea9cf1be4378858508161b3c82d90530d662a82a6fc6f90de2161c36794df03e2082471e85f7169e1ac471f54dfa9ca1be437885870d9e2a7455085f729be)) (q (ReplayFast.packedGroup 6 0x90c7fa8ff307d2384aa8ad4ed17d9287e3178a1eaa27193c29a533b82e64cec14242939d4a3b0c1ec8e96851f0a4c4da828f13b90a4e14982a51559544602c84bf07a51e363c686eaaa1f0d3c1674e9b9d3601f42c3935b071e0e5408a81970a2a3bde08181489d37543c03e80ff1fb63a6c2a985511dee4c9c74d550f80fa03fc7ed80af1d3554361488b8aaa170aa414889dc9d370d9c19182a9144a064414889dd1db217b474d54eb85520a8c4da53f9a35617dc8d64fc78bee45aa6e1cfc71b854d6e37c86f129d53f6e15580fe9b673eb46d98fd69f8f17f42fd8fd49b873f1c2fb8fc481ff03fc7ed935b04322a746e18b4d06664fe26e1c6f10dfe370c93655098e1e18bc33a548f9dd6028470f535b80fa03fc7ed935b0aa61544109833b169a0cd4a0d85ef1606078414e8053291e2722a0dc3351626084c0e183230df20a0c13f941b031a4c944e4541b8c9e1c6c1b383a30f521eac3c9875f0616506c15c8b1d06ca04540908a5116864f4c59a535b9fb64d6a945d04905b2400a7edc07d01fe4a2c7ed54dd865e0c9458a4fdb8432537475e94f1011e1c1437886ff065e0c94a5d94f50d1618ec0cc80eb071e4f8c1ca4f539ea60b947ed55078f9e20a2a81d50305360acc4dd5223a44616d28fad1f5038d541615a89c4aa07268c1508a8ca9f7540c2fd94faaa07415c2fe9046aa0314ec366528b81fe4a2aa7fc42f00b60f42945d4e115763af410981cf0bda3754a7e85f71c4640dc1ed902d0b0a4a2c82c54fda0ae3b7471254fb8bee4112a47c199291d53a614f8b04a9bb405c2fb9014825f04bc54947bd8f7a14e292cc46924b1524e0ce85530aa24964a6e430f8066386a0aac82110561e3c3d6830f02aa0e8a99dc35300e24cea84bc353046d04be1e08a9681ff03fca7485870de21bfc097868b169a0cbca499124825f03fc03e94e906ce04bc5a6935b066a2c4c3278b4d06460d9c84b871b031a0e8c3d48825292619caa73cf4f01423b0a097c323067604bc54e40ff81fe53a4a7094e6a9ef1eb41d154f585622a3aa73c5870dfe1bc4345949d065e539c89245f98e0e1c1416682cb069e031c0c140ffa9c201f407f94e929ea53dc19185f906ce2aec2f682b513820cd44de864f056a53ec33c8157032220a44e387cf098e4bf44e254fb87461ea441294e70cf553dea7a94f706760a7c9938b04a9f30f0425b54f786765272a7ad4e11d7953c614f82b1151953a607f85870b121bc437f85f729d21a2c5a6832f29e217dc19794931ce953ce3278674a9e317dc1f39493220d53be2d48a9ca9d7144c36654e980fa03fca7485f706762d3419a8b130c9e5384a7554ed83223b62a75c71b0bee0c8c1b389c9031a0e8c3d48825292619d2a74c5f726b72a741579097a9c22722097c2af139202bca578445030a425a07fc5870de21bfc07f812f0d16448c9ad832f16994d6e09791230b0e46f42ab935b036e53a416c82f121d63f54061940f264953a62c386ff0de21a2c891832f29394d6e89181b9008a0bc47ea412fa9d204ba84bc19d26b504be0978587237a524c84b54e9a9c204bc2c391bd25170cec94554e78c660ad44e1412f8b0e46f42a894e503723f540088f4d1d82028409794e1833252ba097c9a303de0b94846947521d503fe07f812f29c1441688283e71ce553862c386ff0de21a2c5a6832f2926449a097c0ff0b0e01f41b386f90de20c8c09780af088a52bc0c28195033a0e545a386cd0e4246fc27692fea95f52bca6fc1790155537605980910bdd533e1f083e722bd531e93485eea4a33dbc92891bea6b72d1c76cc72126b646fa097ced9169a161c2c4812f292718cc59a4ed993920abc19d8a9c81ff03fc37f85870de21a2c76c9492a9770ac454f54938b0e1bfc378868b0bfa1be455d85ed293a524ca5d86cd0a7611baa5dd49d0b860cbc3179126a93b0ad44e55493a23219bc8d6528d8d2a4a32758cf3f01423ac2a47c45f01654ae659c862f166d03fe2c3858901fe4ae476cd3271db14ae6097928b856a272c31989c29db30a7c2d18b0481ff0cec07f4abb853e0ad44dd45c3856a2732189c209250d04be8bf83e71d8903fe75e829f05624c9c546407d825e0c4ca47812f062601f407f9023073a40521a0c1cd28ed03fe37886f90dfe161c367868b01fe2d3c5a683410b0e41a207fc5870dfe1bc434586f901fe170ca4e829f20e22c1c1bc8a5527c209fc10b45c38de2161c37f868b01fe0d06358839d224903fe87a80ff065e2d4207fc5870bf616242aa85c3056a450c8a886af229a3c94203914100d244cc01e8abb28fe1d243a892030f760fd494184cf093a4ae48a4407d80fa161c811825901fe161c76c902281ff03fc1a0807c89ab1d3ca3f43418b0a161c8168eef007a408c12c85550aa6388c10980a120da1354a4990071fea5144945834081ff01f407f858720460964a4e863b1d7a0cf40758199295f154c2a88707203a02ac6ab808f0bdd03fe07f858720461ad482885fb208a09642c2902d0aa615447118213006e101c777903d014251fc3a4920307e6105c1ed85ef206e073c1e840ff8b0e408c35a90510b861aac12c85870bf641142c2902d0aa6154415a8ebd08d2101c22f903d0bde023c77780691c4600dca3f87490156480c0ca83f5099e146a03ec6f90de21b3c07f94c704b2) (q (ReplayFast.packedGroup 6 0xcbc5804b098a1a13a2580cb010df21bc414e94ed06ce0de4a974b01865e0a744e6882386f653b23c4c78900fa4e4c197921e8f131c6403e85e10bc61be43788a8d065e1e24301844529da0d9c36785870426086419a8b088f130cbc2979165160253b2339c2bb0c9e0bec339878702b65542339c2fb0f0e1e243cc882306921b64339555588da180aaa9c63501aa12baaa8c78f2441553e996807caa9b18cc3178ad8aa97551c2985549888e2702aa3c7fd0ff6209440e86750dc24a6aaa2c06d0469550e14b925115355506275817109852c0657c8447160154fe04487cb81ca1f2aa9ec6b90ec204c2a9dc62f0c6a2de23e5c3c10ca21f2aa9cc37b24a154de54f8297160954d66c2907a83cb07f40f28e3aaa67445c88483d921f936b66d6917d07ba45827f2cfe5208a07948424fe583fa07c47f251e5841207bc0fd8fe89c4b479471255318522276aa97d3dd13214c3e288930eaa5b0a7457c552b853a2c1aa94c29d1601549e327852127fd54961918218868f1c6429c43098f1e1e641848275068d548e92f8532aa43516ca8e951f85460a5c4dd551da8b6268c14889a4a8b70abc154945aaa3703dc190539183f63d9a35ed3910d7954668d581fd2091545e6cf82a707c2424aa87c0e509694fee27f935307024fea96ad2d50a6d4a5694a89c8aa071c645774da7841207ec6d34d9f9b3e369e6d3950320b136ae6d590491ec20b948015093a1265462a81c2e505f2401aa7dc71309f64be23e5c7cb084d53c60b094f8a9cf13fc1bf92509577446455d54e188a62c042f68449164d527e6d6916ca8cb40b40fd8e92a5ff4bfc10481fd1c3d506e27484e302364aa297fd04503f63aba90fc37729d9481e39092ff237d1e562398794a3ff207441150ad8e3a14e2855c71d0a61369e6cf8f66854f369c153506d8c6619d2584c1c306460644a76853906ce1ff48368793104a42ac1b48b08a157193c18582df0ce9414e1bc94eca05305842134f3da2322aec9034f39a9f63a6ca78829716053c061f383e120513bee70f902b07ce4112758d33b03053aa622394ec80fb1564a70807c99f70de492845cb8ab2155c67d4283853e2c0203ec07d1df6172c2f691190bda0a0c90345cb80fa3bec0d785530aa217bc2e5941b23c9379607b831e8b9701f477d82831392154c2a885ef04e6078c2b78ea91d62172c6f24e498b0a104a6f2c1e3035e15bc2a8821304fe53fc6f28c7d01421dac7258e471026341c1ec85af1c8a10147244de59bca3c041f08f049d6301f477d82831392154c2a885ef1df601f40d7905304313aa614189c91652112c2a985510bde3ac413981e3035e15bc2a8821304fe53fc6f980a11d5239326c8c453138d340e6c88766850706bc14191e5283644622fcc62d0cf50a0e2b78abb0bda540c79c85f7035e084c0e78dd504fe078c79e846f05063c1472590a500a2340a141c5f7035e084c55d828304fe073413981e30aaa15bc37c91ff0d5642aca4f837b1e4a0e541c78197022a17e41b250ab83c62aec13991ff0d5617dc0d7821906765274317864129cd3cf67578f3d215600d4a328c7c9e7f0ad44e04f398bda09cc0f181af0426070c13f81cf1baa3cfc6f98ea9243e543a754c03b033e1d9c900949f01423b0475183d9016a3a542028ea89be73d346f983e11e713cfe0f181af1e7e42b4758949eaa1f393413f8e3ca3ff16c48ff85cea15b084c13f90ad0bfa42ca8cacec122f60f6c8ca550b87121b4a2e5c5b10b9647fe408881724021dbc8ff819ea83709fc10950538bda2ca4225833b169a0cd458985552836084c8368b1d0596414c15d90c4aa07115c22489c0a9fb0ad44de54bd8196543a77dc07d297a079477d94bd1d7a0ac414b9327160552f6a5e94fb9d3653c454e54eb833a11a405854bda64e3af2a4fc03b285e5142a48c03b000250bea17819ea5af43ac1708fd4a43f429c1f090b2a12706bca488e0f05c239820a9d0931c1504de90f83f4826b04d40a981369fc313b43694efb84aa47941298fe11df5424e1708e5c9e3b035496b4f1385c63c4a128c25104aa094c793428f851e540c54e89c905322c0a75ecff51d7a527c54e4efd87a2025c14246b39fe2016c35940ff97e60cac5ce407d80fa03fca5e821729c244640e6827f05563bf4154832513d13bf677e8f1d0482424aa63cf1f04b6449aa5ed4e11fe93bf612d82431df9524e4da89ab224711344d951198556542a882d1df223217dc88b504780ae077a81dd03b1ce207c4716503b841207bc8334fffa97a415a7fbd00f1c2e0f9c80a4f5da20a448a712d51b1c490a9e81d8f5d05ca3ffa14ac25b1dcd0a3e14782ad052a0a9c4d24fdb8a1a1b3274dc2ab208d01f67fb8e9b01fe01f42a985511fb617bca3dc09126493f6e2a8821329d6154c2a89517298d25a6090836480fb3f6c7fb8e9b01fe01f44b4904785460a445564ff180b607724b4c7070e0a17b4047896926760664a3d475d8eba38424b4c5511fc23fc4a499047054625a27fbce9b01fe0aaca7d85511fea084ca7f8ff72a1553aea7f8ff784fe384a7fac2ab29d53fc6a7f8e139c2653f41218ff507c23fc2712cff704823bc2709ce250486384aa8dc25b04863b7aa8cd4911c4d411e823825b1dd553eea7d950b2a2e53aa33cc3a31b3a19e2a8bc5ed0426073c13f8dd529fa) (ReplayFast.packedGroup 6 0xe3487c4a8d872a190452a837921f1291e097832f151a54f414b8a46951b28c454684fd06f2550aab1c12f265a5472a5dc15d025e2d345a38b3523c22724a9e8a51169a2cd41979539169e52ec057955d86ce1114a76553989f654e2a9ec4fd19f70cbc67d553183120dfc9398d9d230d54ae2ae85630bdd214e2ef85dd025e01f4429952b053a2312a95c5df0bba04bc03e885325920a74463551d95f60a744e154f5aa5627323b0c1310ec24a6aa74cdd5098552ee28c901d0f994b9e28c8d00a4db292c1b385dd0df24b9c936949586f22202936c7070df21c1437f92c9242a06ac0d6926c94970de41b48a4a86370e3c83890f881e70c7418d80f303b94b9e161835f292a0d8294ac1790165232e46588c9259149b6a988320a07323ac476856c95f31404a9e4abb8e1e53d20aec15d09961bc455d815d025e4b9c57c4b0784324d8499c4af9a9d2168c99e926d29d218cc81c8b07072a19041c091508507078410b415d825e0a0c936815d252a04bc2f88f3915761324a5d833b00fa1bc437f8af92aba40e257cc71d157604bc70487f90f924c94041809125fa2be294ac12f252a0a0aa7ec0ed09994a56097926d29d21c7455d863329fa55a4414951d025e53a494a8abb033217c479c807d2ac555a638e88012acf064429c551daa3a559619794f2a52b17c479c8323066a19d4327951c82bb04bc936828315762c1c27d9295099252ec22990ab0ff21fec3e4925d2aca057481c5565850613ec85587f90f924c1457c94d301064bf20aec4fb03160e0493a815d25fa4c940488af8a52b04bc55d926d160e53a427d94fd21561ff43fd8825103a0cbc94a556381d655860839361043153d60c594f4aabf15942f7555d832a1a2c10c9361203a051c36591eeaaaf042c1b89274aa6305c41b2551d853e2bd2a7ec445015d2be614f8af8a9f306a40d6831aa9eb0e0427f862f29df551c97c54e18a464b64347883b8fd620eaa5dc29f15f95266a078182960f0a7c58352958e3a18b427d91870cee1b842fb86b6a4db0a7c57d4abb8be204bc55d4d258bd234922f5c1910bd504be993812e96434b9c52845eb8e420cac29c88a90ff904be2f185eb139204bc59051878e1e18b433a412f8bd604bc2f685e31652021c2e986ff0682131c5898b3f1e7f112c3e54b21825e17ac59085e30bda2d1c94a8b291392021c2e986ff06821324a8e8b12964317b42f18b47252a272459a8b4d031e1c6429c87fd104a1bfc1a08b130656193c83645eb8bd6132c2f592590bd604bc2f686ff293a0d04a7e864f0e2e168c79f832f164220a43f282b5197e131c4e24cbf81ca53e2454c8251152189c9f645eb8bd64c9c65f5053839e01724dfc32520a5234e28d84128bd74c9c03e85eb0bce461c2f685e308de09cca70812f0dfe0ad40c890ad0ffa1fe43f087990f9252644df84c911a526fe79f81cd066e49b418d939f079a271415c86190586086c1e092fd231226fc884815d05d60d12a4cc27329c2064485687fd104a1c7409786ff293a168ca94834129f949b60e683371bc9461e15a885295270da4a7648e1835a0ed4311856c91a727044de932b1389234647388e90ad9229e46888d30ad9058646f88e10ad904be2f1812f1d7a01f40b09259168d05866e085e311ca4a442f68b290de2174c37f84470e4206444538b3f078214e43fe87f90fc21f24995842716260584a7c864d2a622d32453c1910e4217b42f18b29088e2a742648b4d066614e43fe882529de2cd2097c2b10bd617b42f188a7098e0f34265812f1526112475e94bb24da461a453c2b1114d369e3e792fc952f369c84948a784e6538445385ed0de21bfc54d8a93032252642648a97215a1ff43f0932b29ea54c619c90790c321a2aa4cca9b03221c7c13994e1114e178c75e94bb24da42b43fe87f9104a1fa4a9494f51536064454a9499099954a61958b20914f01f415888a6aa3f141c27154998bce03dca8f93ef2932188c1b3922706463b62a8fc5e70bd617b437f86b307a2390c190801b058608da454c65101ca1be437f87e10f2622a2a4cc6ff01ee4fbc2388623090a0c8454c949909de2a4434a810f09ad54763e58b3ea9e340dc1ed902ca30f11a48c354efa4da18cc33b526d8b4653ba6e0c1ab0352390a454c4b5276a11c415c86248cf7185c32146778cf61b6c33b485390a621442b648a7914e22a49484dbd9b8249b2152d32d2a4101f603e932d1b7a0aa4152807d0bc64c84a984dbd80fa4cb4152807d0bc64c843c44b0593960a745824789aa52271a152c07d272601f42f195570f120a94a8f478980fa4cb4aab829105520644390878900fa17842f186f10ba61bfca8e89d313be0cec34586270c7613241bb89e113aa36f44eb84fb0ffa0f049e187e121ba1b84a78555b822e124aaabc07d0bc6555c157951fa65a547aaacc32d284d555e03e932d03221c843c4807d0bc2178c37885d30dfe5474aac829d1396270419d80890d1618ec26489cd1386555c4e255598de2174c37f8b0515f226ec19d80870d1618ec2648b0715f62bf4aabc4fb2a9f0f0486e545b822e05223c4c78900fa178c0f1945b2a9e547aaa8c0eb2646041c0619244aa970cd410c4789aa9e1e22a97c36706f641c41bc8a5527c22c0611a806d26491e263c482911601459631787192a952c0603e87892726))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6600981b32631527e01182cea933164c1e653ff82d2537a853c551214d4f3e00f801b0022074c077805ca6ff0a7c5bc50c185ba43029add0f91f060b9485b529580b63752422cdc9108929be1b4837906f629ba949c16925294a361358271070a08e2936c1b50b1543ce0d581a704d541a6136836104713ce60618f38950f41a454350a78aa617ba834c29f14b93ce679c940ea0530dec8344ff583120de49bf8a469e7315a41664c1381d203f479c46738332055c37f932502f202340458091265a2c0c0d381b3182600b4339833526460b04413810694b30de41b48a5891a70de41b48a6a8ce74c9404680af265a0664a578b030ce6407445382170206051c0ab81b3012254ac04581790c860ef423488d29827157caaf48d390a637540d386ff099a130c1da802d090e3a844694a6386f20dec5314b038e0e1be438286f11fe9229e38386f90e0a1bc4581467383324cb49928091011602340bc901d015e055c37c81a703660994453867313a6041c2f78565005a4d0ca664673a64a02440ab8265036606bc0d3808b011a05e4191833506ce557423486729773168c75d8baba3220f6c8ba46739baa1be42e986ff099a130c1da9247005a0d9424386731755229e378932501224cb4a958199295e055c32186f90d9a02bc1c58367070e14ec27693250122055c0d981af011a05e42e986ff1baa133428684c323e24ce41918335114e49445d5cc13053e2e32453d2510ce71c6c453863317560a7c2d18b550ce62d7a5d5cbab1812549c5dc4ff58432084c19a8b029e73274c1414eb1a3ae104a5b5c61924f91f7627f8cfa82af1f740ab812f16d6178c7fa4e4d8e0e1c1413f82811d61384e0088013013936b64d98447135534e6065834f059132fe02a83d096d7055c3ee9520940319341e09029096d1f7699681990fba1f9e04780aa8fbb055c79c43019c2608f412a90b3214e0f8472642c58156023c79c42a580e2060a0abc7dd025e0aac18082a914561bfc88c834113d217b43f3807d058a0a94948864f06561c6c50086f10ba6131c1bb8a1702ae22a422287a9148e4a4c4ce47e7825e1f7418091190dfe0d042f682a9055628ac4f48a01118e0cac8f041578f9632fc0ab94f70fcd0c061808b2d88d202ba581d2b303c10c06993812f055606643ee807d2a1a0c0409782ab05221f745c88b57065606641bb921f1d5211149338b6a93a7165410b47dd825e01f437f85e10bc6177c2ee8d3924da2c0c26383cd0fba0cd407594f9063a0aa41488dad13a6275c2b683c1058618641bb832f222243cc946838e8fbb131c2f185e105520a44596871b139e274c4eb864f197e1f7441093ed251a27848c389d4a51b189c9ad526daaaa34e62f185e1025e4cb458182911a720aa44e98377065e3aa28f0c447243d3f8612a90989b5b0aa442b4d398552276a596c2a90656273a595c2cf06411d860c480d50ec12ca60ca938f02912c860b9836491e323cc47892c8963f006c1e84b0385220aa44ef4afda7da193c4f249bd877e130a46cc51f251a34e23b0c68f09f204343b048cb8c5e1c64a7748c785522892453cb9b177e2ec45f2864f0a4a4ffa429c6f90de21b3a162c2ab055221d2152c2ab055221da0aec1ab035206b49e7412f80fa04bc16282a509960cec0ae8b070f11057616282a50dfe1bc419d868b025e01f40ae86190c722c1c83c94f52a3a54e419289bc82bb0b140ae82a50992177c2f085dd025e01f42e988a7118e214c46c831b03320c04465485390a60572152c2a502b9236646d88d92591231e46388c525910576162815d025e2c0c8f089c915fa2c062658b4695fb132459f85d303221c843ff947b16512a362c994fe8fff111c1e085390ffe4cc24e2c4552a91270600f83d08637022422387ca860303ac19a9560858b057409782c506022d34aaa8b0486030c6c1629555060123a637c86f12a010c6e09782c5060254742f08633098e0c6c19789c086370c0447482c5025e1784a8e8633098e271419786ff26463724a3b819b025e01f437884670a86214c8e786190636145c9369542938b0c8c19a89c18e3626f4327867510521f944e0952d053a32fc57e49c1938232fc4e24a4783120de41d148e9858a0c0409795552a4122066d6949e86030b140ae812f0de23ce48f089c9166a0cbc59086330e36062406a837907461ea43c58825060219d40d7864f04320cd458942c5a97622045a48b37025e01f42ee85df11a22c14a9b8a4714a62c0447488e7058a5374a9c8b2d16564d74a768369163d291e37f8721032213f470483790ff6494492e832329ba555c99182c3163d2206a5d812f11024cb43c442c583261c1c38286ff01d60cd418e92af1b920b1406d882d293122061978a472976558c31988812a722a34596932d0e3204bc37c86f120720d9c4de864f0cea20a44008fe11edd26f657a829d137940e69c994ec965b17842ee812f0df22cb4a7a952f1d512a36a5d85df0bba01f437f80eb066a0c74546932d10a618649734a8d8c8240e4161831a948f52ec152c12f05492206a5d9563025e01f44408a469493189c3674881865e18cc38c86f90de254e4440953d149229543278675105220ac40087ad1ede46fc27683670da52206a9c86330bbe177437f80eb066a51dc18e94f91b922a34a9e88810ada49b430c91cf2a87) (ReplayFast.packedGroup 6 0x58c60987a127b20bec2f0939303221c6cac186f913c227b4502864f2ada541c92392d32afd0bee33993d90f42058c2f081570ba61c6c41382fb070a266c52387ab13ca1f3cacc42fb8ce6209c50a89e701ca058c2f08c130f4228a41bd862f13b627fc9ec81570df21c14acf827104da06bc11482fb030a06244cd93e3022a02741b0805527ae550489f42fb86f6509c3d487ab0f1650b4ab082fa904f19cc3d093d913ca209a503c36729d927969c98162904f06444138a1b13ca544c5034827832255b43c847a182c617840ab90f30ce61bfc5ca87a106464f6499182c31b921ef6ad887bd25911e86acd837b2aba1c4c0c891bf0f564f7c40093530a6e064c1c284ed253d1e4638c92c5197917ae14e8b5b0bd62e0a28bc6910dd5118e13881b301d6039c0b890f304da0d8411482cd0ad247aa0b1c7a12b1e058c33991c52b121e84263958d142d058e3d0819b0ce6055c38387050ba61bfc23192a723da145caaa83730d22058c19a80eb264637243cb826d04d606cc957813918d2209c0c180952a55058e8e2871b27b227a415d86eb02c6057c3c89220a3db19cc23187a10336563c95391c50e36055c2e9955507221a44136879701da03ac50b93d9277e27a2231c6730de2471438d87a10336472c0ab90f30e0e1be438295ad2b4e56a49ec89e929560e1c367827104da56140d981b504520354231952b0c3256d41b0820d02e60464914802d23da285c454958b0f52550aad4c19b0dfe0cd407593231b920b04ad8826b0366037408354ab8ce647140ab90f3239656b4ad3871b27b2291c8e295550c5e1c6c3d4882529551e8633991c502ae56a4ad587a10f3619cc8e295a92b56451414e82b511a62d8452f810b1e3a2dda3dec1b504d51e868a295b32b111e5e38387050b7208e43de806d03051bae327832705761bac3cb87a12b6f48841a4c15b069156ce0c7829d056a0dec5b086912b4a2ddaad5c6732396055c87995ad2b560e1c13881b3036a56cc23195b58df21bc436787070e0a18641b0816702e648a495e55b382ae43cc33991cb2b5a56ac1c3826d045209c40d991eb0b7206d437c91c32b660d840b98119005a01742c985ef086a10bc1de840eab671bc437c93d70d9d56b637c87050dfe064c08a838527c2051c1b0822901b603649a191eb2b5a4f8aad5c673238a56a4ac495ab228956c616190f3069a53bc0d98270ab570a7415a832f1576297aac4c2b52b1156a6339914502ae56a4ad595550f3619cc95391c52b4e042c1b88f1d2b0956be2768cfaab5719cc8a291c5254e1a441b981912b4a5612ad4c673228a472c0ab90f30e0e1be438286ff2b525554ad58193022a0e149f0814706c208a406d80d923d64d0c0c195ad80a60264a3b952b059956ae8e291450fba569aad4c6730de2471438c91cb02ae43cc37c86ff070e1b3c369827104da189c27681b303224be43fe88252b5252ac9918dc926f152ae8e293d9295556a61918335295719d432789e8a7b71be437883870d9e4f6c30c94aaab4f55e44ce466b8d22147c38a85370ff21fec4029425103a1eb435c866b237d569631695a389f64f0a953d1d313e94a6e953929aab430a74441559f836a09c26cecd9d0ced56766ce9508932b193c4ca40a7814e3c640508e6a96db06ac0d382669407280c14e8b6cab371d4c51755078ba61bfc26183bf0cea541c9985353933e28bc9ef9352a7bb0a745c74b5b853a2d6a3cdc38b0df21bc49ee47918f361e42ab0c2b902120d824f4d56113d11e363c682faab33276c4ff95412661265e1bc8369132d565e439829d12015656043808516d1564e14e8b54aabb557451355918bfa17ec8de4c1381d6304aac7c6f10df25034289845b0d9a429ea9590a70c855636317870f031a0cbca138d9d27d946ee8d6853b2375562e37c86f10da614ec6e15587856a561aac4c29d1725561e14e8b76ab0b283414f89d495fb1c6437c81910a721ff441295812112189c57e8674ab031c640c88539100a1eb4ac0557f832255faac1c37b1db1560676c942706d227e2abfd56b1db155f61e884c2aac30ad4ab0557b853a53b41b48b62aad32a4c4fb4b95aad221e23a9c29d172902a63a980a8aaf30a7c4c95577819e124aabac5090d9955ce73a83db220d55c6a06864096b30a741928b58a7b30cbc9ec556f997e130aaafd507084d27a6aaf89e8aadb18bc3198a1094c30a74aae93df14c226fc5ac556b86f60de44d05569853a241aab1c87110e64b22ab0c29d16ad557e14f89cea3db02648f683c987920172aaac9e1053e28b233cc1890cf1285eaaf8a1713ad4516aaa9144aabf0a74aaf5555856a5552aafc2b516fd45168a28a24942f0a7c50b555d853a2e32aaac29d17154716aaa91c5053a2e42aaad1c51455550e523899caa8327fc1e08a14aa6f0de44cd467986f219e28a2c29f13b5211637f8845063a4514964552f8df21bfcaa0552d87660ebc235840ea9571be4378838b0339145e37c86f10a2e52aa231c6f90de2067632186ce8163067404884630161549e38f83a28f7b01c4a5743eb8f7a0faaa86c5610ace17baa80c71b074553fe32186cca9ef0a7c5ba514580560b3a8a1d1450bee450aa7acf6905ca4022a77d379293e52baa6fc61905995336048843ca9770b8c7c046798e3619e25d2c64d0c9e2e92a57c5b90471)) (q (ReplayFast.packedGroup 6 0x3a0c73b83e31cf9209e41383e907ce44b2413c8bb22651e3621a92568ec3098498346238c4655da3adc5b1049e019c9b7807a8e7f38940974693a9fa041a339d53307c60f7487d466b9e4a098481142479e4e426412390248a2f4fa42474309861229441b58a6a88c73f2c24e8faa8617193c185442587b63cda1a7c3f708790c261be836d16390bee1118115070a0d8a0b1c223070e09a2071c68f021a13e426b40e18c5e18cc14e8b7a811306cc10c407782c64c840b185e10bba055c87986f10df21bfc04482fb066a51dc07593231b92118c98c878d2496145c1a78673061221140328023298a4224366836709da19acaca85d30dfe0a740c6871b065e2d7c47e88ff16d229745be8a470a4a042c3d587a527561cfc7fa87cf0d261a5407080e3014a01dc9cb84248cd703ac33543098aae0c22335c29d08aa063c197866b1db119ce1a786ff05f651dc0b185e101d60cd499184632496145c0ab80890bba4c646e486f10ce61c1c37c87050ba62e54aae93df14064ef418492150c321b34276818f053a1c84aa78b80869f055c04482fb01d6118c3c681630bba4c6419a86ff26463724a3b86f10ce61c1c37c8705069e1d6cacb89f3133654dc18492150e360cbc0c4861907461b343d584ed0ebe555c505475b869e058c17d80eb08c6055c3398761065e40e2231c2fb066a1bfc991808902c6055c37c83870586567c3219088869f0bec19a86ff2646372407594770112058c2f085dd0de219cc0ab87070df21c145ca955d27be0d3c390819126321e344fb899f0612485430c86cd09da14dc3fd925d2aae283a184d0f30aaa06d4a77826a85f70bec18484630eb6209cac9478d83260e2c3c64827864e193c14e818d0e362d7c1b483a30f5220948368b748eb7055c0b182fb0612118c0c7875b053a0cbc22a882701da53b4335c3670cd62962413c7191db214e41b487fd16ba2d4c45488f08f1b1e5c136446386120bec0b185e10ce655749ef8b592af50c2617d867327b20c2423189db13ce27cc38d864f05760da450586330cea193c38d882102aa1e3c3cc82752442056c1a24463861219cc9ec82fb02c6055c9c9846329da1d861b389970cd719ac136446381da118a3adc5dd036a09ac11c801b1605118e0c88afd06ce3b62184c67327b20bec0b185e12aba4f7cab442fb8112058c2f0815721e619cc37c85d3070e567c844827104da118c9ed8627036608a417d83090eb6565cac992c90c9e0c9cada8619041a4aac301817302321114016805d077e565414e871b16d2557c33a475b82c60bec0ab8089070e567c9ed83090e32063c37886f9070e1b4c27690890c4e0a7419793930a6e1ff440288250f5a291ca798a5686130bec0448157070e058cacf93db0bc219cc53042fb8112058c0ab86f9070e4224313959f27b6118c2f0867327b20bec18489ff13b6279cab1899b0e3627943278617148e541c3d488a914290c2633986f102ae02240b183872b3e4f6c0c882fb0e324f6437c86d309da422431389e50a6e1ff44128cfb132a19d217dc67302ae02240b183872b3e4f6c2f0955d13d64f7c4df899e8113058c0ab86730dfe304c04483090ec20bec19a932316d6180c222875b0f1a4f74317832f0f791e3614e832f0f1a18bc3dece7501423c7a3c6c32f0f191d6eaae959b053a1d6a3d0c63527851d6e0c7837b16c61a445bc953b2b450bee044867305f61d6caae42fb861202240b182fb053a0cbc9c988230f1b2a4c5b242fb82c6178433982fa8613022460981630bc219cc0ab86ff06120cd4a3b93231b920d3c1da8b950a2e0a74484958d11f10d3e16190f30f790c260448309069e1d6e9ee95930c9e0c9c0c685ebab3a509a1a7c3090112304c0b18157069e0a7419784551046063c38c85e116de021c2f58a6329d917ae37c85d30dfe064c1c2929f022a0d842769247137a43721a7c08908aa0224184832f02ae43cc0b1882308aa0a7419785eb12124b24503959e861302240b185e10ce6557417dd3df2b362d6441140899826058c2f0867302ae174c37f82fb06120cd4a3b93230572492c28b834f0ec206bc04489ff0e3628a44f98a150a4a0cbc1bd862f0d2219343c6408982c61bfc184947718260bec3018445069e178419a93232496145c15c867301121d6a3b0c27104d60e44335c1930f2d02262f086f90ba60644317832f06f6529c3c891bf1426275c4fe89f10f4a0224348866b09da4e923adc9f9140a0cbc1b48ea8869f058c2f08c1306121bfca3b82fb066a4c8c92585170ce65574acd8a1927be0d3a28bc6ff252a130a1a7c7130ce606444fb83350dfe4c8c92581570df21d6c4cf81930f2e09b41359551210228846778a0e861319cc17d830902c617842e9871b069e27fc51489e713e614941bd8516869f19cc17d830927b2058c9c9958086134f64aae959b13be0dec4fb89eb237e1a4415d87a50f320d2418442fb82c6177c2ee815721e619cc37c86ff0f420bec19a932305861d841c2834d069e09ac0da95630ada238430183b310fa213427584450c5e4f2c4374761ab3e15b463d902910f90bee17d867327b21e84609816302ae209c51489db2726279c327862f0bc227fc38d9507248e1d841c2899b28da291a3b0c37b0df20d8408a8121133628743b08a0a904f19cc9ec8163104e0d9c81c48278ce6) (q (ReplayFast.packedGroup 6 0x393426593470a4e0ff483251398aa206fa832d27f20ca46d400880130826100c2ad81dd227146d693f81bf0aa2154c2098403003607748da5065822e052406d80fb037e060c2aa86fd255a42021fec1a71b6e14540cb8527036a06cc1de9065022e05249dc841307fa47ac0c1906794ce070c8335065836606d41de84cb0c8236dca758e4d268e41949ce820d238a03841979110a3db0c9c4f451db877a1052832c1b3036a0ef428a8197209636dc10b81a7020603f40a4811302223b642098403005a156c1e6805ca09736dc72681970a2a132c293845b0a864c4c37786f1088248149ce83fb07f2412c00880e927c608e4832826b18f21052833c103042d4196320838f029e040c18f93c5042e06e47fd504b88b636dc28a81970a861bc490283fb23b611041e9856126860524088802d07f2393408a8239029e4c4c68e838f25f601241354db7832e14540b981b1029236dc93c845b012a0264989841120960ecc9a181a704d650fa6dbc5151b6e01bc20981970a2a05cc0a4810301b636dc0368027165a03641de8c790aa20864135883d20cd36de5968e4d013a014c0bc81730a4e05fc6db8515098e065c0a484cb036241941c5904b01b639349a3810304d646d48f2c217037d0386070956ca22355cc88851b5836a44e63208a17238a44e415885a9143e45da89fc4130b1240e289cd11d136a5634578511d856a0a7c4d25065a0ca14540d88e4d071e4cf404e805302f205cc293817f1b6e14540cb81490206419a84cc20f1d79419e9a382171d79419682581970a2a05cc0a481b1268e0e1476c906720ca100ca0886a706ca131c2485065a68e14540d883851db2065c0b9814901b6036484c83bd0ab2162483250998a2a104a833c0db01b2154c2b3936120cb4d0ca07805304263af2825c1970a2a05cc0a480db036239347f383852a8a154c2df90389fcf08e4a25904a9c9b145472680d901b63f9c84c8e4d01f6131c0cb85151fce06ac06d839b0a4e4f8c0c18117022604e483282271db241b486e902920a6100c8338270a1bb4e7414585ed293142660d58ed925c53f9e72681031fce09ac72680fb1fce036c06c839b032e149c0d39099037e155c97192f504d9426672681a701f6065c28a8527042e073c76c906ca0fb125c25191b4a0db036c06c839b25c641b27f3ce4d01b603641cd81970a4e03ec08184cb1fce069c9b081b90aae085c97181cf20db060c08993429fcf3934081934702ae0a2404782191d7939367f385ed032e14540a48113022e3a842448107099639340ab8173050a09ac1069067a4fe104a726cfe70bda065c28a81490226045c7508111098e123c24484cb203a04540a793471c9a29747fa826503ca084c793cf271f16168c5788add2b1a26d2832d29d046e412e2a99039877a104a7f3c515032e052408a811302e60a2c14484c7273a40a4265814f1fea3f9a814c45b27c93fd628a8727071608dc7f8c5530ac61a64a7f4fe7832e14540a484c702e60a2c9ce8289022e132c0898115029e0e3c13282270806104429f8d7f1fbb1904a8b4fcb856a21e26d9cafd25b636ca793c6411e4e3eaeaa68ad70c6a2bca7c5c9b71ecb0ad45774f37a53a104a797c1a905193c9e8da8fd71dfe46e424d8ad09e2f15441de4effa34646e426891b49dbf11cc1e0918a9db30ecc1d784129d7303ac0834e7d88b610fa71ed12f22920f9c73f4e118aba190a703c7e50f9e28026f6c3b3075e103202ac055087531f663e82b505522cd26f2ca2b05522d32677c37706d22c6263eca0d0556270a57ecafd22f927062b089c09827157465f4b9588e60f0489c405587a60154902434987161b52186c7a90f4a1e4c3cc834906192e0e37c86ed0c012e06075832096fb312c0014b6f8e52181a5b4c1fb16b92d962d782551a0d2d8e519829f148128661d88a1894c32b8457684f9147d27e627e89f891fb298447e4673aa6619cc88183d7221d210e277884294bb16e452e49bd8b0626f232dc5db266103c632d80f096bb15f463e4b5b8d364c3a5acc6631bc92d4e2cd8ff08d6716543594a198b2615b20fac1f504023f9a126d065223e07ac8094247849a091a12fc96d12f211cc4ad424d9432098c126825f1dbd286650c8ee504923bfa50cc26114312c0e2508f2e95fb46d424f8fd695270a5c1588b7694d716540ed4a61852e0ac45c54a5d8b2a41f252cce4b03ea38a252bcdf103ea378a510ca9f06562a3a50dca1b1d8207d471e4a1b841607cc8464a19849e098c7f74a078b2610bc2f74a059bce0f9c78b4a039bda0f646f849ff87ce0f6c8cb49fd8946125c75c49f989de28f247fd04b1eca128482a475d9eda07a447f41e5a3ca07943ae49f7954e0a7c56a49f1806e525a4f6cf851f2612747c549e58aee46f24cbc9e5132e388c70881f51c2d265e4cb820103ce38ea4cbc9971ce127964f2820b03e607fc7f449e593ca3f740fb901493cb080c0f49066937b15ec2ba9056933f15dc2be858322f5265e0f58e2c932b2654254849f2239265688384a121fd24164828e011c0e12747074905920a12a424f8eb8920b3a5c2508e8e91ff3db40fb905925b63d9a47ecae9053e2aaa478c8f105620a5c48248f191820a7c45548e1a5264e3c0598d57197d22ee26688a981da130a437d0fd1cd60f9c88b48459f5a0f947054827904e) (ReplayFast.packedGroup 6 0x302426287d307e2185c30c860b09051f4e3e08521181e16a403b8ae28f830fc430b86190c1617f4241c5210a46369469f8dbb017a120c3e987c1189112161d98585077a005c2424bcd823600b2509c3f7240910de0b9843709d526162658bfc91c34df41d1448587f215b21f8c5210a3e284c1f8852317f2121463886330992302a23ec43b087a1bfc0bc84c287e32f5c509847d07e2148c28f8c55179e0ed460a88e1180a26145e648e197ae11f422288e10a1a313a470c47d17ae284c62a8bcf182a17842f487070a46147c22284b91802115c50a819911c13056291851f088a481421d817309724c246024bcf98aa2f5c509847d07e2147c2228c5b0d460ec45e79205178e05cc4c2869b09d52f3e23e86f909d611145eb8a1318aa139428f8c1508ae14345e78a28982b11f45eb85e11426315422284e50a3e143460a4c5b888a1394291851f0a1a301262ac4850c6a31c2627c43b087a1be49d344e589c6139437c93b0985b04849974bd794261214638851f0a4a148c5e484c90c662f5a5fdc50d09c52f662908bbb8a3e2f92242ca130a42147c5f28a130a4a147c5df844507e211f45098bbb0a3e121421d83b112aa2f1a242c5e10df211141f8847d14262eec28f895512ae2fb46928457090a282c2758bcf82ce499a5e6c4851a492eee50985230a3e2f7a509c4cb098e31c450985070a42148c5fe851317ba18b45ff4a13898e284c23e84451a32131c63885250a462eec2928523179a18b45fd8bce978f10ec90284b9078e05cc29e84ea8d4754bc21d453d8d3e1a8c2b6447d8a4a148c23e8bd907ee14f45e38bcd0a3e2f246388bfb179e18b45dd4bc78a46147c29284cb179111f65ec83f70a7a11f41f88c71098e149428f8bc7177d2fee393923a97b314f450984c70a7a11f41f88c710a42147c5e38be497a3364c1eb8d7c978f371c25184a71afa50cc6614a138a42148c28f844517f2284c5fd872d2629284e2918521088a31c45098bfd17ba148428f852317f218b4a068bfe9427148428f852317f24bac22b8a128a7b149429085230a3e11145e88bd9178e2fe429e8c2d01632fec22b80b1142530b629085230a4a48445e34bd98a4a148c28f850707ee2f225e8cc2d08122f6426385250a42147c5e88c8b088a02949348a1c985b131c5ec8c710a42147c5f283e5093a316c23e8c2c98671bfc21a84c2985b0f5c6c94c2987ca319a5eccc710a4a147c283850d07ee2efc31a8bd88a071c94302447d88fa31c41f883bd008e01241f48c2d05f230ca23ec3e30a050fc663887f307e2374c1f48c6c87e316241f88ced05f2330c17781031aa90fc61f4847d0b1230cc62a83f1240620449178c2888fb0fa41ee847d0aa21554627920707ee3182903c3cd18b712e462d4c6198b612e4246447d87d211f42048c60a3f71494291851f1792300c2f08b6ea3b7098c3aa51c78c6a47e2624c3f11ba51fce3f983e507c6319a3f9cd7d0a070fa4624447d8a42148c30684990a061fcc23e45038a42147c35784990a050fc629285210b5e0fc26ecc72d242131c663883e91bb10d2628c8348a36b16bc1fa513f8b0651c288ec04923f5427638e8536a133064490350658c7218ec692504b873219643854ff580b63fd281cc6570d153f9e8e381e09e033f9c17c82e31ef1391684e90a107c2391270ece1d1e0253c27fec1032a2d3fd62cd83d09c3b388c70d83d91c393f9e7ad82e51ff93f7630e82ca9e4f3c9c4af863313193c9e31a862f12b9186e30f861b0e153b86233860687071854309870a8267061c1c1807902653b1e2c386449c9b1a741b246b78d1e13d435b4e498e52490a6dbc71309f618d434893c10a6135fe32a86530ad9356e19c88409a5b51fc90b83f299ab19641a04b3f8e3a2cfa63cc7230d992cfe0c784590a712c8e2358410962f0654232926696173b1c1728ee08f2b17349b680008d33122c2754697a23a2ab414e89b481c3131c07043fdab0e5612153c3cd29320a3e2cb870a81c314542938197268e132c7268db729d6412c070872727aa0a3c0a7814902263fd408b81750716419476c8ff108061a5c2098e250d320ff415392bc87fb16141de8643002e15741fe4699879e0f34008855120710a9e15383351d790a9e15386992a0a2cfa34cc3c116162c9458b879516451a5e89f804908250a3e07d8103051e05340c1838b0dfa1a5c0e086cc8d2f299c0e19098851f045c0898139051d0ff6309920a851f1b4c36a86990d2e100c724864281c3412c6db8515032e149c1fe80e1051e14fc1c7938b029a053c08980db0822100c2a991da81c34d1c28a83fd1db2412c6db94eb1c9a065c26585270c820a3c1c7814d029e040c0ab80e11afe3fea147c11527c603ec0a440e1834e065c2658527071e4e2c0a6814f02ea044c06d8103051e33549a18c79279e038266ac3cd2932165c93b870a891f04e413843fd87fa14540cb93c91b6e132c2938641091e052406c810301f6060c1cc8a670592070c1078abd19aa356c1718d2c891f0ff428a81972792412c6db94eb09964d1c0b881170226044424782710272041c7ee82c9297a0cd4188856303ca100c7934fdd87fa09c408983fd0a2a065c9e4904b1c9a132c09c826b1fce00441e78fdca0cb35fca9594bc81c319048e280e113d20c9c88843fd8a2a065c8258db729d6)))) (q (q (ReplayFast.packedGroup 6 0x26544f646bd889217543e546a3828a09c22a2c1af1e02435c1708fb08a234e6400044e58af615d42bf91bc89ab06ac79742fd865e0dec31782fc857f4b2430040b99b2e02e468b8d8128d6499490088110b620afc11d84d48173322428882bf1912517c11d80b9192201ea05cc0b90e921dc427240b9852e322405c85118142311a03fc039024e01fa26acd071af506862be8c3116b902e6644839b072e512c6b782bf0476360405c8cdb16ba00ec05ec4d50ed902e61cd8397289635bc6c08c890b5e0afc11d82651abe02f469a8c91017251fc6c38751102e47f205ecd1b19fa361c17b8cb281730e6c1cb944b1ade3604644945f07560afc11d8a670342311c648804f28fe1d249018731236a02f405c84cf1aea50c465942bf8a8a0a7c1cb839b0a2208cc2b183990462008c1688d351b02322412d929d1ade0eac2d68a6703421c1c37a8d7b0c021644683857116262c7415f88108a8b0e6c6c085111912096c1cc8af5072e08cc2b1823100460b4469a82bb15ed14466c0839707320e6c68b946b04862bdc57a8511278a1512288c39907362bd41cb8af7196614442a2c2bb1a6914461cb83990736333468d8d751b0e128457d44e594ce311c6b18d7a892b176ca9f421fa6da510a007c003001e0fa4631400f9b5e003c2888d78839351441508d8a801f000c6318c97043e33a4110803909ca37342b88709080a36842d78069075614ac294852d0a8a0f846c78c1103420f341e78733001e157400e87730eca12540e48db9060618441668d3a8a231474631421f98c6325c10f8d8f07c2000a10fc1fb0a8a00ec288852b0a5a4b9468486a31b42532c6908275043d1a8e03480a10076144403d874f0eda2da46e645458a5614b40278051198914761f380028a2309546e644e5817602e469d94b71b71121638986bc843f019c24285470a8a47d410f4485833e12143b3854b2402087a242cd03033d0c9e19382bb0c9e1a4424288212a1112163c787992b6d10e65a9809b1fe910de27f818b2785100627a881a87e313dc9d4434f8db61b6423984b509ae0c163f587de8147111405183f1099655c208fc5091bc102c608f8bcc81471fcc22280af01460d3c18283bd00220f442ae8dd507e211145ea80b10bfd0d3e28f80a30a4a0c142918bc907e20d3c2648642869f147c29285231792185c30988a8860b0fc42c287f281631ca4392863c814702c405183f1088a1a0c9a081598d8a1902058c305065e02c405185210a3e0d3c0ac8c0d0e4a17ec6044159860a10dc41587ad02b2509a1a7c305086e02c4051852102b2147c200834f181110063928401181910de1f886270dd21b7c33a440190561eb4a13434f860a168c6e940b181461484291872d098e02c2182c0a3069e131c182434f8a42148c28f8bf90e562ff2182c0a307e2148428f86831815032635c93452a01028e1f8851f088a028c0648305069e185430b840108fa2f6421b92050bc21f045f644018192028c290851f07ee2f921a7c3050192028c28f8445069e10044aa84391a4a0fdc5e34439869e0fdc1f88585088a103a200c3b507660ec4351434f819214840518bba860b0324291851f01462f7a064c4c7014614842918d1d17b9028e22280c9262a028c28980c882bf0caca9840a387e2028c33386408193028c33383f10c82148428f8523060a2fe41f884450a1a148428f852317f21a6c1fb941b0c2e1392051c30507e2189c37285210a3a057c0ac86df0a46147c1a78bf912ce259460180c915020354051836715f2301434d90650c7218ec3658485283651542008c190871121634d90650c7218ec3658de1283605d4200843982a21c2a051c34f0a460c1428f80c915020354601852117f20fc428e8379183e32bca2a84850872066450a8c4501463212242c5210a3e148c5fc8ba323ba34c415d8bb70907048435383608873196483c80eb0c3231a40908c2d249210e40c140c9869e0c14291851f07e214845fc8c03032614446028117019212143e9864506f6120a3e9c5230a3e186430a907906c22e8c5db8373057634c2242c305069e147c29183f10a422fe40c9851101920d9c24186450c2a147c291834f060a148499f8bf889070fc4291851f088a161424291fb180217ec6df849f1b0503260c985210a3e148c5fc811718060fc428e84450c2e1244954864520f203242a991fb1802120c353836106ca4f8c1c2809b2a89144608b91e90a2251540a4448587e2148c28f84450b0a47ec60085fb1b06331c6b29455028a36fc24b8dca8907148c28f8bb717460b2c15d8d3f0bea350a1a7cd1d060a14842918984860b0d3c18284c70a42147c0488a1d08ae484c604434f860a05cc98484c90c820fc2182c305088a284c182834f09720fc422284c9086a13942868640869f11141a74305888a0c142419205087a131c2f283f10a42147c2228975143216142074483860a11145e783f1090a120c25c87d28907131c2414bcf8bd20f1c22047d397a20f8c1ee8d6a89070c1426483f10a42147c2228c0b01da30cc22083c7090a147c290844501da30cc2ff8c090b4630a46be430589060fc43e986170c32148428e851f098e03b461983830732299c60d8c19174e0c140818c1c8fa70fc430b851d01da30cc1c18c23093e126c61084091849120e222843f240a1784290851f0f82) (q (ReplayFast.packedGroup 6 0xec41da813106ce33a4367496f8056006406e44af887625ec2b485570c7a263428d952d0d1e10ec4c1895d09de36844a58879031e33243fe87f90fb61fa44b784d7021212bc74e93c306ce3a7e0c981469d3b18d44ae44af92ba034c31a84ae92df36844a5843b130633243fe87db0ff21a3c389895d09de25bc21d8983031e257474e849d06f64f0a74ec0d312ba18d4258496f9b42252c21d89830a3e25741d783b107660ed44b784a1093e459c8b0841d1012192445d496f92ba36844a5843b1306147c1d783b107660ed425688bb0c92202420e8fa5093a3efa21dce9f1a76144c283897b098e10ec4b744ad875e0ec47dc849d1f4510ee74f9347114225744c685010ad2155c31e84670876252c1d783b1076a11cc96c87ed0fb612b474e83c1231e12a48ac4e9d87620ecc1da8fbb1f8210647da44ad9d3e119c21d894b12ba0ec41da80d3095a0f048c183e51d393a7e74f898924b2241e14f89069d3f21e415a8988999b0ebc1d883b519993a467488e9f07b23aea8a1c3db22c5111e2238453129142de392905595ea18026d7c3b1076a19346d74ced99da114c4c55031900a1eb4817c37b065e46fa440c445075e0ec4440502587660ed440494250d1e376a803c7ff1b42218a676c445088e33b44a647ff8bb61ffa478c3b11a3249c44784dd392ce374c802c5a30f7d259e1d883b50c9a193c4b34fc78a4614844b14ded88d237b26cbc3b10766365a487c3b1076a243c9f7893c9af70ec41da8d7a9f170f848ac4f2f8e320ec41da8675197a36be3278dae9e03168c48d488787620ed4326864f110d245e4b193ef122d379615a88729b970c94a1349019b9624026edc977185a24b26e9c5d50bae251468c89009b9b24046d08dcb853e26026e3c929185a258a6dfc68f0e2a1ae264ec32911dd04d608a835c816b15d42fb80b4815304d40c380a88b07160c64e4dbb8e92480c6264c31806a15f4618819e9b270284034807b0e961d0e3a180628fef023c11187f71b260a126dcc8b5078222c26d9c5d70baa252c68c89069b5f24749f789729b4b0ebc28c84149b431174676c3b1076633b26cbc45f299935ae27f818b0e264b649c092f888770ec41d985e108c210ea236c5e308d9227644e8d6b1149358e2848d6282c7023c2b4802b0aae0064111838702c60a1496681bf1b2707341664d8f875e0ecc6c3c5190825360e28f85230a4a2514263893c916f1bfc14348af915e30b445b496792324fbc4b34d818c9220226bec445248535ee42d93ef10d535e638c85309aeb0ebc1d883b52322457424b918c9adf35bc4c1871d131135be38b8719130135ae6b58986910f221c9f788969ad713cc4be4d65a0aa401416c90129ac70ecc1da9486913b227427c84ff12ed227644e84f11135357e6af850109fe255a6afc89309f622726adc22304d93556237840e9a870ec41da88ba9a7f1cb499a4d3b88ce37b257cc0d50c6a2be269ac5690056155c1d78019076a03743218db299b70ebc1d9840e8a17142c66d4bfb87660ed434d8bfa9a63143c66d4d198bda3462690c3c10dba4caa68cc3b10766026c2214d099a120abc14b88569a13213c14e88aa999b3ad46848ccd093a0f6c8c54d09875e0ec46844d17a23e0f9c7374d09a3260f6c8bc4d038992259a676c5e1087533a637b88ba99b7045c9dc4ccd875e0ec48ba8e91198f0f848ad4cc5875e0ec4898913b07b63a02657c3b10766174c2ea844312750ab64ad82ad11ad02161d883b3010a021c6574cc381361b5a659c91327de2542657c93b0dae23da64bd4c52496032c6f04c918aa2157415f4c8b8c3e1232644d1e7276d321615489b298e3064c9f14c6d8326516a633c45d1fe9318e1b795a498c33fd462dc45d0c0531566ed814898931ca49784a619f3e409417c915293f327e45304c47a76e37541454c4588be3fd2619c801280530a6111839104e13096557829d136d308ea25841298430a745554c1f865e53b260ec38525d92c6e58d83271621306e0c584f325a930662de8355047115167808544982b539c4c74c0f8c2e1912605c2af14590a8e4db82a3139530262a9945698072b2c2278ae89803267414e8a5e816b362c3e280b497fb1b2c20a49bd8c2e124a4cfc99f137a40bc2b8902c97f318e431d856c8bfb2fe42fe8fc697f345a42fd917a97b30fe41ea4a2b9f160ac41578a2a97af3794155949c97a328341578ad4979f0e6c049807303052f368e6914297934a0c01e939a978f156c201475584b21d525ddc8130b990296052812700012ede14b82af13a92e8e7b382dd200d2bee1588297055e277257ac5e300ed2a0619589a694331bbca464a159dde04a47b34465812217842329204868f063c1a349ed8e4a4bc24cac0eb208d261609786008ef3198ca8d45458a8a40c23b9c37305764f1ca0093b48b571de43c182b6838b07c42fb85910ae21f6413a87790ee61cd40e2832b0b5525d62148ff492cb161432249558cb2356a454c5530ac619123f9c2b1056a26e23f5c6fd0dea1b4a3efc4a329151f6613a92648fa70aec85b47cba6f64caa3e0c52b26cd18163968ee088db1cb42368604868b042c1a24765a412037407d92f48e67125c2c1948a8e634be425886e98fb21fea372c69d0e4e542a36fc5510aba1912193c373064d0a96118806d0549137626e848c8db7) (ReplayFast.packedGroup 6 0x108223acd191212365c6d0887d0542262a236c081126223cc150885e884304c41d883b51176133432493ef0ce2461c1958f0088330e9405483f1010204c41d983b5129a24844a28c2d09f635e44a087fd0ff21f8441287e907de243c3268473096a056c95843ef8c9e0cac8c343a599b602a42b485570c7a020409883b3076a119c22d8949129a24842d1862d185a250429d8efe815302a449d8d191b2e368447b88670542256a054c3f1076611d423e85690aae18f40548f27233502a625783f10262257c38783b5076602044928c2d12a61a3c23a847d0a4212b442385690aae18f41d283b107de135c31586290b66460c26891850a2a224c26c85d50bb2176c210895b100e106447b846d0f62219c1dc948b06fe00dc05444d9876a0ecc0408925185a254c347852102621c3c256880d0fca1f3c50084d88b670f0426cc4c712a1135e1d89189083a0f643df44af876611d423e85690aae18f41d783b11e4e4a9223ec46708d21eba23ac95f076a0ecc0408925185a254c09883f112ae13c421dd0311af110663158629251d0fc679385690aae18f444041618766466c29d919e821f1a741c39088810b15a42ab85650abe24b404282ab02c1021634e856900560e1c15a82b1120221cc3fb88b88103020407083f08103043c0988085112618b42b48557010218f419f802b075e00641da80dd06e612ba1f8c3f1021e04c421d8419064e244a21dc131021e1006348819118c50fc6087813108320c9c48c430587e20c14200441987620ed436c410f810a020409883b1076a257c452810f27de25cc0708987108634c44be410f81020214452868d0bae020448e8085114a10640988daf12be147c38c883b12fa043c277843b0ff21fa440484d909ae11d44a68d1908f911d623a85b309de10ec3fe882510920e941d783b10bb210741b5832b1e5e18c424e923122bd175e0408085114a34c42eb483b8102021469888a48baf020404288a50bae1a3607089868baf02044be891d0262257c277843b100a1eb419591be88fb175c484443b8e3233b4298441987660ed4346869528f225f2042c085010204c423e898703161c644af843b08311b669f784cc8baf176c2eb894d1b42262a23ec1310102021436c871b08f91b661d983b50d1a1a54a8f897c88fb04c4040808512be10ec6d783b107660ed441d894d1a32368422d8d1d1212262c23e8fc712fa175c36c8972907704c4040808512be10ec6d7883b131634ec283897d10f234fc48448798a4a176c40687a310f120ee2928131010202144af843b1b5e175440687a3107621f46f6850712fa21e640d84c712e520ee2928131010202146d785d5101a1f3c04384c725fa25ca21dcdaf07620ecc1da84ed09ee13f44be89872772138c68e8ded1a7605c437b868d129a21f44c584c30a4a1754228871712e6381c4064085824a04c41d883b3076a1a44387843b09da357c27c85011bda34ec4a984ad10ce256c9dc84e31a3a05c40b986f71276021465784c30a4a20346d3895088770dd4098870f0d22020421d84ad1e4e1ae441b8825065e19d221dc5690aae020431e813106ea18b4092833f075e0ed421d84af8722452a21dc12512dd02065fd8081095e4cf4233843b0f5f219c15a895a8db320ec40d443b810210ec36c851309ee15a42ab864319991b6636c84af010204c428984670f5e0384449889f112e168c1e08d748f5f131c04046d9895e020436c845b0eb3038444746d9895e10ec0408131075e0ec436c893b09ee144c2338bb912911b66257845b010117ce239893c895f103404044ad82620ec41da84ac887702042068131087625e44a980810a26116c4a085a31aea0f04263896288770204233840d875e0ecc289840c8103020439283b1076a504c45d408182620ec41da8d6f0102256c4c08979108613bc4b693ef123610ec29887fd104a193c19592510cea0dac1b6862711ca0d2444f443b87620ecc1da844508fa111a040cd6f0102254c4bb8d8f1136062c27e84199c121fec92e955681031a5404085211ade04c44ab86331ba50fc6239950e810335bc09882b50832365c1f885d51276210c277890f06563dbc3fe85f301010fc66b7813107620ed41f8843b095b19343278cb2887723646c7889287e335bc15a84190876113434a852109de14c41f887f88877365c34a8521026224ec42184ef121e193c40488d90ff2223c29884451b49106634a852102620ec41d983b510ce210c277886b1af6193c20c88090ff235e4222844d08fa218a20cc5d50bae218c68c885682c70ec41da864d0c9e245a098c43b1306147c20c87f9026235bc4c48db302c60fc640486491a85058e09889891f9612b41f8897b0d2a24cc347898d026226242b485570aca157c155816311a112b609889071311106621d898312ba0fc44bd84ef026235bc4c48b3f0a6221e42268d9712950fc61f88d3111410fc64ae843b13062fec4c683b5076630b44998691026226246d98d6f0a3e0ec41f88e08826310ec4c1895d07660ed40988c2d17f624cc4c686910e26106428788a103160dd40858af8883310ec09883b507660ec467484e287e322ec6c087f882633b644bd85690aae12bc28c86431142043421d8983031625742778da1129625bc06a81310eb249743f487fb1c1214cc36c83f10f5e106425641318e4a))) (q (ReplayFast.packedGroup 6 0x53b414f836706f60de41b4802702c624244528937011e4d320b1ced90a3209b444182231115009ea4a88ed2546233a010c02102c604c403c83b3076a1324265833b1302256c17f953904be262c61683a516b6234a010c07902c6009c010855f06760ab41414163804e058c010855f03be0fc20b1c021004e157c0ef88c1115a0c6c42780790992058c45a88b91a420e7c458431ba5be22ac1d892711162176c03c84c9099622d418d88b8881b176c18d43f18aae00640df81e487d754d46c283e120e90e7e1d98d1908ca34220cece6707b239c2015c3db07ce443a013c19d073e01e44aa802725c2178c26587290cb20ce483c80eb03860e64098856900560ebc1d892af25761c2c167921b07e249041a8851b113a44447c682f719890e7e015801901ba01e419c82ff12aa009c97085e31a32132c32c907903860ec41da93ef026215a40158557075e006416781bf073e0fc4888840d093a0faa206c13112ae24ec8f088d687e315a42ab8b7d248219121f5c131075e0ec487d8e65201e07ec6dc439f870a099e1118266804f01e483c83390cb215a401580270aca006466a80a907d603741cf82191d8e08d43cd941c87d701e419c80eb259e04c41d883af00f20ce4339844501d63354265959729da4abc1bc95a110990e7e2b4802b0aae006406e8c9b26ba19120cec07906720ec41da93ef073e04c41d783b1076a097c0ce439f80f241e42b4802b07660ed41cf43a582620ec41d994ed24a2111422384ed189d0e7e61682ce85ff04c41d783b1076a067688590ff07b639b20b0c53b0825056e27e9556826304c40b0815b109e0bfc158887682b705840ce8d191b060e841cf832300f20e741d983b5055e22c426484cb0896021c6dc88b5117222cc36e8d210a7222b43fc86590f92109c37386e3096e12cc0ad8473275622ba17fc0790e5204c40b0819d1a320e841cf884f10c613242658207040a21ac43983c11afa0faa0b0c16102c7132c03c4161833a346409883a1073e01e417f8bd502c20ad44a484c919aa058a0b0cd1917aa01e4431887310ee132466a90ad10d6058442d42ff833a0ab66248078833b04c403c91cb033a215c26484cb11f2565c22a94050ff21f246d088f5010e0f0421385d32839067609891cb07420e7c03c829d0992132c435900710e504c61d0839f00f204c447893270992132c0ce88b5116222e43ff88aa833b04c499392e100f2255414b8c9c82630c8c2ab8019026247cc10c4163923626043e5896c82c34e0c9954131a64e01e40cc83b509920c8c1ce85690056008400c83b1076604c447c88f7064a23bc1cc907901d63ae416780dd105a30b41c28d5711f62e5447a413180f2132c0cc84c907420e7c191839d0056008400c829f064a04c44c0896d12361ffc1cc907901d63ae44a480dd105a355a098c079033215a4015855700321ca410c8217035e070c8ea865920f23ae434582b9059e034c06e94490c4e1914a69924105fe4d7404185d30f0e086c3bf827a81531ca434540858df21b42040c3e7214901e60b1819d00f204c40548081074a02144c041319b2e0e942238131055a01e41d883b511761bbc0b084ed1af220143d680a90d3a15a401585570032190c06e86cf06ce46fc191933882c302a434e8160874b01e41d883b508d60e9437f88ba874b140c05442ad80f202040988925125a54f4445419d9b1e02a20b1c079099a01e405485690aae009c2b283b107660ed49f780ed09861bbc37f86f702c6336c2378d19088611b40b982ad046a0e1c0ce42ad8ad200ac23b416387620ed40769415098505862b4855729fd01e626380a9081a01e40b080a91ac604c41da845b0a26119c49d87591282252427b85a3235d058603c80a91ac6116c49d85f3128101e60548d63010201e499e851308ce097c0708161124a219ca0582ac82c304c42d18d3480f302a4040813102c20f044a884751252502c99e851308ce236c43586e512da225c2d184f700f23d220b0c3b5076214ec8c580a91ac604c423380e1231a168c4ad897909ee227a054c08102620ec41d983b501520e9420c8161126e261c616897d02c625cc2398cdb08ce262c2d183c12319058e0b08419098e261a0b0c0a9010210ec0b085010842058c21d816101521404070889a82c704c42b485570c7a0fc4054862d087613d40b191ba8877058c05481310c5a1c3c20c83a50a4a15a42ab863d01020ec41d983b5125a259c61689770d6e46644189025083a46920b1c419015202041d983b502c213d46ed816109da02a427a86ad0a0204c4316870f074a14940408d3b0842058c4bc85d5200910861d983b5185a142c445416186f615a42ab863d07e202a4098862d084210ec263847d0d1e058223ec3a501020f0423ac3b3076a371a0b0c4210ad2155c31e83f1015204c43168161074a10ec20e870f0a4a1ae4418880901520fc42b485570c7a04c401583af00320ed407080dd110e46c406a853b1f9110ee1d891930a764622210c0a9026218b4387841901020ecc1da892d12ce30b44bb868f0d7220dc412832f230d106609883f10152106427d843a88333c9c05483f1010204c41d983b5126e30b44be84ef1af21ff4412832f1e5d0e960548131074a18b423a894c874b0e9420c8d191b9a10641d280a907e204c438c847509f635e43fe88251b42) (q (ReplayFast.packedGroup 6 0x2ec24f847e8c5b491c616462b87a63652314c3f323ee48b230fc2f91ee917e634d8fda87e311846ec425da1e609741f888508be7143c08b91ee8bd701646e745bf80ea16fc11a45db8326052a2ecc193257a051a2ebc099005916ae0c795a48483114489140bd84a6028401a80bd16d1087612085ab24c9055638d821d0656193c0aa45b38dfe1bc4345457f84ca4472147c593051d15b619785ea803300645fc4569803232422b3c019277514f600c853c857f006415f40b1803202c22b2c01926ed157e00c8d7e8aaf0064836452580324cca291c01920c9148600c93788a3f00649e7450b8032349226ec0192759136600c940e89af00649f944d580324d0a25bc019252112d600c883c8967006496444af803220fa256c01924dd054600c815088fb006492d40ef803203ba23bc01923d500b600c802c88eb00642b64447888e478a236cb0b1de511ae35785cc88cb09fc135873e889b094c12a8f32888f094c12a8f50887718d427d86b882cb0594207431b86fe0c6a0adc18b02b510861c393548833010c89f43b5812e414a1d2c7212acd0e7e30f84dc86eb1a6c584436b8afe1f7a1a7c11b0d310d0e00c8273003e4b8a183c70f2a8d09e60c592d484ef0cbc33c424b835a3ce2123c71327f5091638785f8847f185ca0b421d8e3654a20b2c4150a1e100a012c1ab034e08fc00f8421004a087420c402596da009412e8850804b0dd4122872502ca495428c80250ace2c5c2018b22848b2db4122824b11c50916123823f848a111411f816506ea14649c787cc848b0914125c29f003d09165b681ad03560dd4966824504ee0d3a122cb6d035a06ac1ba92cd048a0da44664245834e06ac12582451e0509de235823f86d206b40d58375259a097442e416596da09740d681ab06ea4b340b28851074a091a0b2c165267a0dd211ec72726ad05965b6816504ee08fc11e83b484ef007c0b28277035a06ac1ba92cd034e06a446688df0a3e51041b58721073e0d0c10783350676232437588e684bb0a7400f416584ba0fc40d381ab02ca09a446f416596da0fc4210851f035a06ac1ba92cd003e069c0d4887f06d60644390810b20ba424413c830702ca1eac1d18323041d0c1e0d681a901be0c1c4648427866a0c62210c3f1035a06ac1ba92cd16da233220ccfe11fdd0dd61ba83f18522007a1d8c369064a1f4a1bac1ad03562db447583b106ea0dfc1ae811510fd0ec612e8419067615ac2ac863f07e20ec220cc21104b90ed600f81a7035206ac1da43b1803e06a40d583b087e30e7c00f81a7035206ac17183b59fde09d47ef43b1a0e609d484d439f803e06b40d481ab212209d4830437d8f9e4d92182c03d288509760d381ab04d2510400fc39f035206ac721801e82bb3da416b9008803f0e7c182801f02ba0ed4237415d873e0fc40ae8dc106fa097422783b510e905761f8839f076206a40d58dc1283e494c37f887502ba106415588508833216420c832529d910661b38b6c87630fc41d8839f08320ad419f81a703560ed445e842106ce09a41a74421a9da0c8c1084419873e0ad40d681a90356507c92982850df22c84497425d860a06a40d59253128d092e0d381ab049609747f943f1803e0e7c1da897f1b820ad443843b5835206ac92943b1873e06a40d5925307610ece726838c87630e7c1828dc107620ecc1be8875089e251a1d9c1a703523f921d8c39f1b82007c4bf82b310e10df600f839f060a0ec41be88708763007c1cf830508b211444a143afa006404416b8f60874b21741b6884a86fb1134430437586de23321b5c36b10fe0db4466436b86d60df4444434f91c60dac4974305813617b426a401f81c20e7ca0f81ab03520a140b986f9276e15ac01480250ace007c201850709ce131c954401f873e3704a0f81a9276e06ac929828501061bfc0ae817902e61be42b58029003e0c142748493074a0d3c430887510b21af4434434f873e507c37881ab03520a140b583050a86007c9db86f902e6397c27480830dfe05740d683650ba60dd429183af030e0ec44868939123e24fc32880e5021613dc34a834f25010ec62b5802909263cfc48a891109ee3b7a1d7c88d1e7e22121bac39f283e06a49db81ab050a0c1437c8173003e05e42b5802909d2124c1d2839f035206ac92982b512d50c161cf8dc1283e06a49db81ab24a60a140b586ff02ba06b40b986f906ca05e42e9856b0052007c29d93110a0e124c1d2837510f6216442e886d10ca0c14434437586ea0ebc44288891132224418288a2875f0ebc495890b124624bc49a86510e2253821d7c1a70356389487988dd11d6232446a83058ca20c121bac94f12e2249c44a896b12c21a3c1ba87110216061c57c43a58dfe53a21cfd0f3118a0aa41558855265a240a123c1a70356091a18dc4f91b7d0bfe25c939c855b19f4341870a8507090c39b425f82d605cc0a4413189ee140427e8c0c80f32bec34b402797a20ad415889ac8043008473b83e1226500861ed83d91d05006600c82ab0041006666d80790996009c4ab80791a0601e400c833b0261006612f88b90aae00640df819900f20ebc1da81310fce1a1c08192e10eba241212fcde5004104c609885690aae0ebc1d882ff08e625dc5fd89870c8a18d48884027804217c4013846f1a32472a0b1c3e121f5009e22280210262) (ReplayFast.packedGroup 6 0x14007817d0a561c04296861900062df40e1831f23ba0b3400e81c5089e1b2c15c85510b0a0f542688d4a8573186432241c582ee001c69786190e0205f45be81c3063e0b3400a858723c9001e0bb800705ba0b6c5e980e58442335a003c177000e0b940728d492596359a072c00701ca07140014249802206fa0e2c17705ca35741708cd71896070c0bb8c4307ce352c10b927e81cb001c06982b9000a003c072943d0cf103960038005001e50f400182e5057231cc07281e3041a344465080a107ce362488e82651a561a3413a85f70439039600182e524fe0392003c1c50492001a186c73b0fb10926002800f194e05dca2481030d2e35720e2c1771a92040c658417782ee000c11082f1038a2df460883e118e507160bb800304420bc412482e91ace071419186f302fa070ca24870503020a2c96786011e7907161328ca11a5607146ee424982ee088416b82e90006070c19182491a66320418682651a2607146a2430da23a34dc1f38c3e8493161c380817d063e1864166801523c905de002800f09e6153c28e824901860c3467982eb19b2051406e804702ed0c362a7851d0492030c27982ef05ce35046b38005001e051406e8c73008e0f6c6c4424984920c346a3454f96fa13ce27983230e0205f40e1831f0646113c002800f0a3a1b2ca5285270a52146c003812505da0b5c63b8ce719a600e430c864505961614678834d19ba334424f880a8a3b147467982f11945147617682ef199513ce191870102fa070c18f86f329860c8c002800f23ba329c2e48cd305a63362269d2030fa2323a227c44f09a632b41738cb089a70bb41798d48889f335c65182e919b10c361778cd284930b6416a8cf282ef1f0c61a83db19b903961f38d8881670604293816f0a5a02cc5ea8c58815b11bc20a404d8b46169c5214005809a2df40e1870102fa02b434382490b0e4f5c19084f302ee113c1918627000a1c140c085270a5614a4296828b0e365594414882b0fca1eb45238a7914ea29c453b8a5b0322039433984d3285909260268b7d0386000c1868213049102b60268b7d03861c040be831f09e60c9405644f382ee0014293852914ca2e642798b9a815b02b46a5800307ce310a268c3d91a99113e0bb80050a4e14a453e424982ee0014293852904910c360e1874d03ee30d2124ca3915a613cc5684177809a09242c28177093632a2124c177092e126c026817d0e0232d40818d4b16fa08840e18cdd063e477416a8d3682ef0134a5280ad1aee147462e40ada9aa013602684ed0df61bcc366404d800a02b40269466815b149c2948131015a13bc27a8a88815b14a42938131150a13ec541404d800a149c294804d293629e2026c5270a5213fc27c8be4800b13b40bb816f029202b4a2494a301a613b437d86f30a52001463b8249061a0134a1985850d9a3284a6d8c9e861b13b42098c7f193d0926a5180d3000a325463b8499092e32846468b7d0b0a040c0e18c830c620b5464040ad815a13b40b78177029102b6124854f01a6528c056838b09a21a52056d4a301a602b418684f50492113c34a430d849213b40c0852702de05dc380852902920c34192832d174e2b841a09325170a0a7450e4695800a3252186c0d302060bf60028c82849302b42a784fb09de0924295852917fe0e2c59d4249815a13bc2a7836704920e2c294852d164a3aa4294852d164a1c840c88701064a0cb45878a9906821ffc57f4249815a13bc27d854f06ce060429482fd29da0c8c1968ae7264a0924186832517510c3629487050e024e8414e8b8885fb06042229299061902b62a784ed0a4e14ac0b785290a5a02b45f28b31177a2f749e4838b175e2fac0c8942117320bf4568832d0cd22fa44aa833903860f043ea4669832219342b642fd8a4e14a45f2852b17ba14b45de870128ee1c840c881cd0ffe2dca056c54f06ce13b40c0817d0a4e14ac0b781770e020bf4334869916722f8c9e48149176a1a540c88721015a2e843568323065e0cb418e8bf715b2326c1a0932501520ff2356c52b17c61c8434a8191015a2e840be8701237e1e943cc924f05720c7435b83208d3313b40b781770292153c1c583670a562cbc29382fd0cd21c841c48b190d2a06440568b0d09da1bec0be86f30e02034c34c831d19361b3234cc52b165e1c8434a8191015a2c3419191bf0f521e944128799249e0ce459b8699197a0b8c356466996660e2c5f842fd8a9e0d9c27685270a5605bc0bb84f116662f7c9e481491762034c334877317360bf40e180d30eee14ac2938bdf0a5a0f045df42fd82fa149c38083210572493c3ce878b05fa25545f746b781a6070c1888b7d2892001463b8ca105c63202334c52703021c04192832d17362b4c1a0932516ea0a74505454f89da05bc0bb814c89a3149c2958529167a2d042398b32889f149c2958529180a30342398bf0861b14b418684ef09e22f142278a10861b14a42968249089e153a124ca0909f6288a056c651064a0aec18683a2809b092405694cb009a33c41278cd0815b02b413086b68493327c63b8c950492134433446b799c6134467346ad986e328a34cc16f02ee51240a4469785c6335a346cd4505ca377233cc6791996328c1718caa8cf332ec6a382e119e519ce328950e8c7f53d417c94ba8c7b0a741578aaa8c634f5c4aa91dc88ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ec223911d04e6007c0e881cf04fa135430484892a221b5a0dbc0ad03264c9c11d844704e6007c12883670646083419d933b10ea055c5eb82ab051618bc0bc80970a5a052427680e1060e3dbc42b40ada64e111c0568217088e4c9c056823b04a20e34117834d072a09cc00f839b03a209fc26d8045036e1f0c23a8bd7065e21b443144db84fe09f40e78447264e02b4128823b071a0d541a9822d069a0e5488e8273003e0e6c8f9885908ee00b42aa858704760404068886510c60cbc5eb84c90e46136c36640ad84a208ec1c68355072a44741cd820d06764edc0ab8877015a1b1c1c18c5e90ef144c28694c91aa902b69db86cd0e4e02b243ac23b04a20e2494e911d1b0d218e43194c690e75324286841490e3144c237486390c60b9485f825b1e1121b6363838290cb094420986c9030214ac432486b893e12a47a348699d9e3b6c24e8ed290cf1b240c04865897617e424648639d96096c7c846d79b2a14ec23784070dad0aae15482ab1459218614783d090bf217c7d68e0b07b63eda42fc85f07ce0f64701485f9c020f847d1485d9cd6445c1f0910890b7198432e847490b309cc00f839b045a0d4c23b817c8b7716ec0c0444784320cec1098e2504fa0864993839b04a208ec2ab835300e208dc2a9856304762f5c63e86430c66111a42bc2ab118d215617090be889b4b0c7fa8300852b36642e883e7089a0a547ff48519c3a095441f47c18f824b02342c33b02ad19fe33f86850301213e2518f4e909b151484983e71b3d212e3328180905b187406847af81a20d0a3bac25106ce0aaca8a42598d021a240c042518476094488e87af04b2095c3ba47af8f5e20b2424cf231e491dd679987751e991306a0e8f3c80b30164260484780da0272421c6f50e0e180241fd195299e3a541ec8ea28103391441f80811c8d20fe1ec83db1c9520f625c83ce8f5f1ebc12d88bf1e491ebe3d7914e8abf157c34547d381f604040be402180421f4c894483b9fea365241bca051e3520d62058602906340747f1482d9d0a096c6f4482b8b665072406c6590d15200e392860100fa055c25986390b651e1e3c38f248fef1c8c36747ef8dee1bb434547df9df61f7c70d83e920591f7e1f183e51c451f5639b8f608fa744f41f38e788f9b43e417c8f82858f0b1c23a47cb81b2052a3e1c55f05f91efe1c1847484a3094441a47af87ce44d23cec31127cd1e2e17890268f0f19bc794477f861a07823bbc56502f91dce061802c8ecb1614607475da52e51423acc11502911d3623e86cc8e13158c16547058e121c1239fc4030162139a39dc2871e79138e29e84e28e6f0bb417890488e230a5c4ed470b84d60d4c1384709938a112c5934705aa92271a2d6d23d08d512062a685ad0902133c2014701807650bc01d947e8df709842d781a0826f16bc09b46f389a20b32270c4e10dd716ec201460d8b5e0eac2bc860d246648b208ec11d00591b9e37382ed05aa3df2373cf8905c242e2372c11d023200b236ecdad0896115456446d1806233e2260c4c127190e9622983a48d7b05ac99b46b9873203ac0be46b7a75e4bc2356d2b506bd1a660cc808f02f91a5e116811d26960a2234ac1fb03fa3b0a346c34d249519e60c080031cbd0a361a1828c8ce7015c029817c88c7118c3398fcf09463ea2339c49709323ec2231c4631fa518c62f0845d240a10fcaa245eb80e205f2001c0030bd50a3e001828e855b000c156461d80063f7230dc003179d18260018c708b93000c3b24557800651f2152c0030549145e00185168a9f000c6b8452d8006155a295c0030c350e0e0018382854f000c153452980063f9a293c00320951476001922889e7000c92044d180061872256c00327c511ee0019362889f000c8ec43ad8006200a186c00325650bf600184ac8443000c92641c5800618220c1c00324110606001870a82fb000c0c1416f83120db447092dc81cb000c2f583d0816717d4915400f86fe4262003c459159100160868c1a8007001438286f30c0252a40b781810156000c293852d17aa02cc1f38d72800b32940038103000a003c072817d00060f7467283d9081633720bec0e500060f840e240e585fa039400181c504420f9c0be42218a5614b411042fd8a5614b46708003186a0f9c66e82218fde154461c40e581ca32dc17c8d9a838b039463982f9185d05f60728d8905f232d20bbc81316c90396965800782ee05f46ae80071a920bd417b80e48347019c0d1804f0619001e0bb85290a56001c69794a11aa205f46ae8003038a0bf466b82210942320c2278d151ab205dc0be8d5d0e1214a429580071a5e52846a8860d075a0014007847b049e16c43d888111a164a0c6a7840b1a95113e13294b885fb05dc0be82fd1ab907160bb817d1aba071466b82fd85f20bf20e2c1770a5214ac0038d2f294235440be8d5d089e352c24e8d59038a000c384860d075a320c94187b108f63454132834d23e6004c00a82370ac60b3a227c1771ab21aac0be8d5d000615cc38485290a56001c69794a11aa218341d682fd05f2335c88e823b04ca34542fb847b0b6251120e2c17d02ee35740038d2f000a003c0e28cd70b160be41dd8cad018648e20e2cd590aa6000c38485290a5652846a8860d075a08842c48d4b243a1ec423d8d1504ca0d349128023046d05f60bb80071a5e) (ReplayFast.packedGroup 6 0x118a3cbc79704d515a60fd9050875b08443928843282a15a441583ad003122d668b910091673b1c10c48b18c3203ca457c7290ad122b63178d9d205d181e03e87290c0d22ae39286d2914b387442f82f30041228e2f18a6a914301f43948984913f0d44165489d8ce6077244dc3510a9d181e097860691331c9428186f90da5225e1ee8ea4912b0dec1bc8a549127337c91548919122224c81181ff1d05224e100820b1c31224687a900d0406398a447c4a9094244ba1d9c3b3072922361998329162902b6a08849101590c36533830c91172a6c55094e7146117fe2ff92111d4122261f08e1e910f4ff451c435f86c60464379835e910b39bc88f82032025220e27e84fb148922069818492890b13fc242487f8cbe1672245c48b1bc121ee1cb817c90eb009400c86ce90df1324a4c48518dea1c1c2ff44ef89de2a1241cc86f10720fa41f29102907339941f18e708fab379c70b82611ce508ce89a8e8507ce453a0e3c1c704660e5c147823306a60392119c2330462156c58f473786760862356c7d50e6e0bbc7e4463190b64c8a223c071212d0aa60708394852b141c41c42918b8211d212dc103041d055e37b815684a34ba4345865903c1071e2de887a82af170442d40ad8d4e25a203ec23b038e21d412e8603015a1c94300807d02ae17842ef85dd003234042058251015a071c39286010bbe08ec0ab887504ba177400c8d010c06102c14a40ad838e21d412e823b10a202b439485690c0201f42f0911d04a347cc00883d104b502b642881c70c0621d40568251047654841488217071e44741548c6704850aa611d911d015a09441a6887f04b50a4643a80ad038e08ec0ab86012a421bb4428860304a20e3c88e82910d5a090c22e83350b190a4611d885104a244740e38157071e02b443a9521041a18043968603108616fc148834d04b60aa43bc83d3079e156c31842a984a208ec1ca8193071e0454191844508ba111c1544851815a21d411d81c72a4208643018251042611747fa885108160e541c7811510f121fe9f3887da44e4e7243dc355046521e60828ef690ef0fec9024875a65a071a436c16d02fe02aa223d3610272111a433c38324f9219600183d28eeb008c04e444d8706190c2a88664860319cc0ec41c784760c0488e81c7015a552c74d4301838e02b488c80af1d36096c1808c45042d0c0619a8e9a838f08ec0e3911d015a446480e8e9b0476084c9f38301037a4c920e3c0ad22323a6c128823b10ca071c12d844d203a02bc22f858d1c9a0e34a698519197e47bc2a893608b1b16348f98011002a52241e8458d8aa215545cf83d0889b08ec1289119015e16fc226838d072e1a74148841308be1b2443042918022006c9c291f2838f02b474d886504b64f9c056911904a208ec74d8217072a0e3c1cb825b203a02bca698431032a03942a8936123e600bc00a858d0aba0c8c222809f03c611a462a8ec70eea0a440e3425b907e096c2124865815a084c9f3885086431bdc1a8832090c70c34294424b808a092a359d4530599057e327815e889b4ffca698195071205fc15242538d86219a0decd0f02d655142ad8528815b1134129925304a64b0c056823b1fea06f2226c253015a08ec75e93011c861acc0dec44d037a090a42cc85b0301215637b835106391f0e1cd82870512014c3a046d780a6077a2e8d0191ff20b947ab44478aa20392212c6d714060f9c212439380060f3a129c86325e21c9437782510476094c0758395071e0d343e1860884a702b443192f10e522164392872d0c0611142f18273003e094411d845d04a606f41c98447051605ac0bc8097072a0cf429692ae87270d4c94e8393027a104a223c23b10c64bc4394872d0e4a09f41cd82510fa6155c223839484a702b412883671b32174414a8209190a094c8f3828b197e1544a19885484a7366412985d090ab1af419194ec84ab405c42a8f9084a7094c1f08df304aa3ba2431c23b015a3af442cc08f29a6094442c823b0719094e11d825304b620fc0de8d991dba174242cc199011e0e6c1a993ff02f9215e074805c8f8709f41904741861a077a36bcf2b1e620f846f54685894a118a1f7c463095246c2056c0ad13da02b41f792d124a6014c0498273003e094411d839509aa1af4106844c87df02b44f683ee8bcf0f9c1f0915922c212648ad43ef815a09cc00f825104763124978872d072a0e3c0c9822d06a6472426a869304a208ec1ca8273003e02b4978819323921354a6c86ef06821cb4301844506460aa6128823b072a064c1b3814909da143c15483ee8a6b063c2d586e10a690fbea768a29144e279c50e8a0b0c660fbc8ff8dbe888f064c34941c7920a3db402781c70e82018a183ca0f0656278a0dbca11141e278c19389ee815b08ec22380ad0d0a5364139801f04a20c1c10b81d1039e06dc36b82890df201f42d984b70bce186497946d78d7a024c139801f09a906de11d911d036d090e0408243107d1a1611d8447223a02b41cd8251071a0e5434e8307273e085c0e885e726020a240b98365036e1c8c37980c30d7906de11d8bd7065e06da2f3c273003e055c2f384db803216ca183c23b088e02b41068685050d0aae7ea8faf07ce38320dbc83704b63d72056c44704a208ec88e80ad036e0e2494e8d86836f06dc11d8251071e085c11680ad264e)) (q (ReplayFast.packedGroup 6 0xd9c4c684ed03263ae460e821724a227bc463417b82f64cb412e880282f7085c32d816302f6064c996825d005603ec20c814502720e3c1cb84ad000613540378412883320dc0bd80fb1eba00ac0b180db01b2064c996825d0832085407a936104c615448388397022a260220cd4e5132e25dc07a417b82c605ec0c992bd0d7a203c4bf43c980de1352124c86910d62c0c79a4163911a058c1e482170832117432d821704761c9435585f1106e00ac7ae85cd102e1dbc29a888b1706092491f488d868e058c10b84190a761c94978932d08ba133444686c30d962af401584b90a6a218491b8984911b058c1e4821708322af422e821704761c9435585f1106e00ac7ae85cd102e1dbc29a888b17064224124c8610b0e0922445c99716ba3fda29ac0b91aa60f9c62044198e4a20e46ca9211128a2af21e4d32d04ba200c0b14347a82a21020b1c217282a210455e82171116180c22e844502c64cb42f8903b106e00ac1e480a1077e38b420c834724a6088c13289c4868f0f24612834713c510660508e651ce23d7411d82711fee0d9c0d084190b5e1db43b593f11cd21ee440984072506173445a85350a0228fa445c9f708ce222c10b94151119222e10b903b00fa222a4fbc217143220e4446c84100fa22324f7c53b1071278e61083c8938b29bc07a465ba82a210455e4347868e1fe43e4865b053a539c55846dd932e1b724c6c193257a05224c5c0a11a590016390800493131c64338447b88f60bc416c8f7688f73e8416b90cc848311ec4ab8240930f01b43e949858db623824c1ce7701423c824c0c00302fa039404a802c92ff4d1c266497d88ee01724b3c85b10810cae586832b166d214691185cc8d4b11dc95745eb80da17aa120c47b0d490676061854e82c71cb4233840f2422286442889670b6e006c120402b82c600ac0ce489988ce144c44c494387ae380a3e2c7c52455195632a894292f74aa436d49798d820ab226dd32d04ba17742ef84da92ef0ddc776494b86b2252a4b9cf9512e30f9c7ce40f5a1ea43c41f38e62813303d404c496fa9da26ca1e4c9b3182a26e204cc099079125b605088c082c7440c0b18e6492d700f46b449698b6235a24b3cbdb1b2a484443041f394b2082c0f9905e92c71a741c64961829e070436a495f85be0bdc7ba47c1a89a1f0232dca370cb628ca4aece7505f237f2295c52b0919256e4ad82ef05b238524adce6105aa389a4abc22b08e9254e0f682051c612546652826a929f0a74557494d8bc6159a2d6c57d0b5a067a49fc01d127d22364468a20929716f435449459fea251249cc93921710ec603e8a8f07622a424a4c3251569016602c8442928f2a044db494596b20f347bd8597063d250e32b83d28d4b1a9423a493d927a295c10581f31df10a461ff8290928350cc207493f8036048c339493d9e36379c0fb8ef485a3031c168493b86ae048a49cd11b05c6404249bce6f0d5e39ca3e6c7cd201924d606382ce89df04c427d84ee8cd719ac8a744df882a103c26f86ea92674394170904492633b5c1708f10925f3d447898ef091af12441f74873a2da0b8c86846859202408a0b8c873081d05a60b881688287050c09e817c88c702c427541578dfe055a063c0c711ad0fbe1f78463094e1a12496cf8f202a0b8485e492b985209aa494cf5f20820b94800487b8d7e1a6c37584128197032c063887b0595249e2db8402924b0de453d49238e461a2a490c26b04e20e1ca25491f8032146a2ddd52b070516de2db85ba923b1bac75085268ebb16c43ae4195832a307248dc22307210bf631d82fc9233236c167429f853e2a8a485c0431215245e391855e90b30e6442c491599124f92484c90905622d8a489c35728c20b42488cadd15962ba43ff8aac8f2b1ad40968794921f19843318bd910b5243654989f6921700ec01f8ece852b1bfc37c86250a15090614a8414809b013454585a91481001ea498c0329260904003490996c60a5c52f4907a4ee0c32481c85b0a49240648082f305b63dfa480d0c905c23e7247dd03d21be0b847de416982d2051a059c571016523e6280955291ef03ac595443b8e2610ea05ac07d016914b60c9852c91eb0ddc525489586ee22520dec27d0379159ea0f856691e701f44c2480b807a202a478c07d1a0d135e47784d6895f23bc25742b780fa0ada46ec04511b9227e310889e8d3f062c930469781261a5a34cc39b0d31106603e8418876b03a41da434f8d3e0d3a477cdc104b923b61a6855504ca154ca4f8236861b070c186425787022be2052c2570149068613081a091d70dcc6db4521835a1482097c07d025d239e54a82af1385239617982f51f250b1e016811982320b1a148d32d04ba0a42470cbb711c1238e356941891c326b414e8aa681df0c74a7c80ee8e1709c4385839091bf09ac46d823891bb31d4634468589361a148b948db84d60d3413840c98e1e0322292d4f90a49236613294c086c70e1c11c42c7804a0b1c1b148d7819605f246ad47f26da48b2206cacf158e2ad42068aa691a3009426c48cfa1ea082473148cd957a53b446348c9a4a253b4276844516510a0e02785910505231e55c8aed15d60c9c55f48c587d638c2460c275043922fe16480f1059522f65c78b55171a0c9c5af42c784560b1c1b0429189660a4245cc07104710fbe8d883ef22de) (q (ReplayFast.packedGroup 6 0x39bc1f0910c8ad327cc2b44b379662415c2bc9058966315dc2b9857120b52cbe8d2903f05c6438249dc07112752b2682891b905c643a255cd0d9206a0b8c8c9404d86f20132384c8db0e12237a24acaab15b62ae424a8ac8858b4cb4162450582521412595cec31c160be471148af82fa031c4574afd872a236c1c841e7a0a2079c8454a4d949a2bf2594d13721860b947ca40c98ada1b840644b278e2614e2592c17325a128b6516946494cb299410481f11c712c1603e8b04964707349db4b21825e3cf41cd818096372c6c5a44b1f9dd63d04545c2f91da11bce54586f2963301f4a8e4b17a9da2cca1d4c3a70752455258ac8e305de0b646349002961f388475f82e31cb515a62b48eba961b3acc0508f4096170c340f041198046046411c4b099d0607bc83749d7852e275a423c1fd041237da41bc27d108d200e6ff8f9d04063d62100c8371005017602e8ebb04023882105cb09041604a41708f0a9613408417090c688a32f0c507845117e52c0e91b9323114d2bfe8c28ead07c2469a562c78b18d23fea141c1ef0505244e9b9878a915f01c448948758dda21d2245c37720e1046e08d848a878f17a41e341bd82e606f2456c561115d16e62dc8ac489c301cc2704773835a1dca226c6ef08990a0e2fb8282834700c40d1489b865e22b243ac6f9113513ce391887489df324c27784f295fb2d2c5a084f9149d170e2e18b4e95f71e2c3238ffa95f33b547a584a11e851e1e3c38f1495cf0ad44c84ad1825e1cea567c9c7056a2d1a562c2812a89239619a8eb88f9b4f440eb86ff0a491e2e3e68acf11ca1e2c7ac48e585d60ba47b547cd8f9a239480c82f71ead25de4bb8ac506e22912567c2ed05ce0bbc7d047978f2e3ad2563ce751cca1274736447b88f64d6a55fc0450a3927ee06382c8887b481421e85e907a525fe8f38cc312fd1126506844913f52ad66cf8dab07d2424a557c7f318162bc2556c1cf09b9216e42d833c9533005454bd4730aba51d254ac53f0e5d2a4e2d185349523063c3c84351862a0d440c04a8f9f2a0be489b487390e640aa545c397059105ee058817a90ef00b404a887695133eb417090d48727355c1c949f980421094093885e89eb27e427a4035806a018a542ca0327cd2a0e17c885e95030f6472b4a7d9d323a9c1ec8e8a930303841c8494d929a26041f183e51d8529e6ac4955494074b0c5014a77a1ba025c04d83ce895f12bc98e8a4a94eb3fd40104a7181423812535cfa71f8a0f9c7024a659d7607bc8454a0394063fd42a88efc8c5b18b41654a5b81425242163c025289601d4163497d92fa00b252cc1e506222a5a4f3c9e7144d295e094812d1f39292e1a1828493ff27fc7cc914705ca431251bc1f1041238fa51ac18b0a7127ce10481fd1c41279e51489e7064e27ca518c7190ce91dd691b851d0eea0372516c20903fa386a45cc9050142092228acc17056a28ba0cbc1970a2a053494f88b8944700dc0208df6944316ec3214a1d84260cd49f34a1986d228d2505c213066a1dfa42dc85b10fd281625c849094074b0c7fa84af18260a124ffc9ff1efa0bdc87349ff85ba0b7c7e449fd839a084a3d7c28502e605e43d749f782d6051a34ac6951c4e082482c49ef86860a224f1c4d9264925de1c08976938b3b0c0f4908e930b080c0f58e3e93033a5c1f4917c92ff2d4c0ec8a6b00a6110a4bbc373146917be22a84531369175e2f78180812b02542eb494da95a46aa042c6f1010921fe5c0833c8ca32e945d68651180d0f1e1e3887e869f0d3c1644141828204ec0be45ef861a17ba483ca1106fe2662466d3c50c8e18849f0435b82fa0d6c49a488d8d36322a445ca7b08ae2662443c1271e9121ae48381dc90d33a0489883e7229920de83e9171093245f2401d1b922ea12748d7479793fa3a3c24c8e968e170dec1b48bb489eb221c56944f3951213d454144198d3a18721f5ce2720b207dc7f640cb81960b32105d0211eb204a477241ff83ae03ac29692ae82c71354957410f8aa2156c2ae8c690c6101760ff820b20a100be02e802f09b65072017c05d100616cc2f0886f0832085c11d810f09e60e44092816304ca161c0df802f107e109404094430b621d243a89201102e1f6447883eb1c75058e20c810f09e60e440c9805d1006178443785e302c63874176885f01f61e5a279c05d10061784437880f02c5043e02e84190e16136c087867d09e51c2e20c805d12aa1c2c1c281150bb2200c37c94bf0b651c2e20c8217072e058c02e8729265a4bc4264883710061be42f085b3054e21a470e82ed10be48dc135870b045202743e9486984ca3b1c97b92bd250920de02e84c90e520e5c0b188030df21784153880f873a0082401d41d00b9196e17882928a6b2bf496d8fcd093a3eb220cc8a100b90a4e14989ff22c20f848be417b8a7a13aa0b1c05d0e5218042f0886f0055017610b865b083205ec10b81630a6a4bdc02e838b068f2e0c844405d82f6085c0b1805d06ce0e1481d83470c0611149a388cc80bb4cb412e8163042e106429a926b0aa603ec06d8193100605340d88113022e15949af805c9007058c0bd8217083214d493585550aa603ec06d80d9032604ec1a38b83108609b44a682cd20d201b40be453582f6058ca418997042e19047d59107224a0f9c73a4419a07605ec0b185d90716) (ReplayFast.packedGroup 6 0x27ca026c04d0d0e0ce426480fd0206018c0aa8199265a1f9c05583930116121c10844938d3a1fda243cca50e123ff2195c3cf079a004489c4243879e0f340088f16809b01340318155033251ec3f3901d165a02ac43684cd01160234879824304e209ac2438640848750ac62f8587174e00442b1861903ba216a108c90d037a2422026c0fd203a1a6459684cd065632940268211048510e62a8855b0aba06fc98f90688487040c031932d09250846108832b194a055459684cd01fa4074996806302060994397824286eb0dd4149863516bd090e057886d033202ac04f833d0722198c19f8243064310e41908678842301341958ca502aa2cb4266947b01fa407434c932d00c6040c1088493892612e44fc44938a6a2432108c6ab194a13340cc80ab0206027c1328387067a198c1ba8cbf087215442ae81bf002a23da026c0af088a2cb407e901d0d32018c9968323009a0842195c155015e111459680fd203a1a641958270890f0e1c19e82390ab6077407287790d1a4fba195c3670646018c9968211a9da23f2078c5b11729018e0319325011a022c0bc81990676041c07880450ee641e46528091011e05fc0b9932d04221a0c2dd82171d8e21ec431421182aa018c992808d011605e40cc833b020e03c4022877320f2023c0b98211042e1fbc0f0855b20d108460aa932502e602340318199067605e4108808b01e2041c0228773015e06d413287ef0abe2362124ca6f004103c639b8063a64a0244047808d011605e40cc8063020e2cb42668219008a1dcc8f89227042e07847fa85991175018e0578b2d264a0cd40818091011e022c0bf817902e60554266832b081643cc24981b313c603c462f8063097212ec24382490943217c01082f70525092628d807704a5018e0aa932502e605e40bf808b011e0cd4266832b0122102c24990f30366278c0788c5f041a101c22281030646078c06888bf0c5a146c355838702aa08ec99684a1013e15cc29a82491eda24141f38031009e2e6403185f717761d122b9d32d013e24942b985a326fd15ce2e28b6916c91286a768a870942241406a8972894353dca8a4493820605540258b6d04e209ac38480d1090e12ec28d8253070e52ba195d3250122133419a8103011e02340458155065608340f08ff50aa2156c2ae8599117612840258b6d04d6124c20944a1880a0ef41358015110208e2249c48729910cae9928091265a133419a8103011605fc0bc817302aa027c10981a7194a06d40d989e301e2104c62f832b09261cbc25084bb090e249a250c4cd01a222ec45f86f70dfe197c19f87c10485124e652809f0d561b54132837590be109401c8b5a865705e40b98cbf0972156c0688403282222fa162c5a30ced0a967b89087093e41ea118c32b162d05560cc82c502aa0cec9ff8199020e02ac047808d0116086410b8b07008a15443b9907903c106f606a885e82ab2cf40cc80ab011e21b405781552a8a16e42ad85530ac616f45838335037a131c29f884a837b06640558155011e55142ad85bd0aa6158c04585bf046240741918103066a06f43218213223a47cc00a82cd06c20d9c1ca8199015602440578445203a32fc1ba849300fa2c5c482853510be0a4c1f384a1054905560578469033202ac047808d01164ffc80e886d099a05540838573008a4d8410b87730aa2489c294457382aa08621d9cbad09fa13ec52a4155899a0c8c081833502aa083465281990156024480e809f076615cc5b1858d174e32fa2b9c33f0ae60d722c6c0af088a01f4996809f16c612e42c68b171c7a2e2424e914a8b1b33bc5368a9311a50ece652901d013e0e341d9833f0ae716341214155833213340558091011e02bc9ff932d141601f41918445143a0cd40818213114a070c20585730daa2254a76815494170664055808d011e287419a901d10da0e541c683b30d3a491c45d86ef14152ec631f90ef20b60b847ec4baf8352016c0164bad969614045274ba9889a0602152cf8b1d1d047607d81ab03061f4c08e82a492c7070c5338eb9257a14a2442c6cd12c61b5202ec05d1109157e39185b30fde157c36684070b812d665ac8955099910362068ad2974f15447084ba590be0ba40104ba38d4e2e8a0aacb1116922e940aa427989fa09e25d2cb470b462d225d1d3a3282115ce2c28641077a190c9b880110aba185cabe44e589ca15cc8be857922f515ce2b8857297132e2489a45738ae645fa5cccb991f5d2e8676081ef21192e7e1ed8fb2816b0f9c7278e3f1d8a02d47554b9ba0fe45f474b828321452e6617b917e972b15e468f4b89a26639dc835828321292e16081821897030f9c8694b7d864a0cbc5d64b7396e639741f18e5496e70fa41f290d4816b09d405a46e7978e0f321d7c6e7075d24060158e1d05de0a4a342c90117461a125b6d01d13c606ac0d6802504d60eca1c9c86d07252da61318b69250600f43dd875128fe00040938fbc96d33eb417b917c93f327e44844393a03a0e4a2e2c5c5229d2d9676b82f71e9d2d8e47a802096bf0204212885f107e00e42d894510e921d4490087bb102e1f6494188f120f5090e212885f0072090a5adc83f052615e45ad424384860204212875d107d2d6e41f84250eb602025a0c6b1107d2cf60cc82c492770e6435c80c71275079e0f3824c96774e7410a49f3a23e)))) (q (q (ReplayFast.packedGroup 6 0x4a1445946098dbe4ba22f9c193183a132c01488a108dd027608a8397032600a412e8405080e21e40a480d901b61f4c1a1809500de02742378053005d179e06c80db08d1171673a82e31ca116f61588a248b77233c10382051d0516368f691c48ae7049c0d841779cc243b42c690e321de15cc80590ed00fa333c0bb876a8b73489c1e9458d87ce0fa42c645a18cb2248a2c6d0d7080a439a2b9d0ed1cc20f9c65290d680c32d740d087690a96516202fc2930ade3fd420b894d12ea01f42b991bd1d86468c7a7806100be34b22b9c07d041216842d38ec51d5618a46fa456f946e45da2b5c7251d791596377887e8abf0604156938902a11566034920d26da4d62295c95f21823e4a26fc4df28760d2227ac0d9287113ae196894889bf0e2c18944d98716520c1a492f70625134631c82be89832e9c2c387be8977156c2a993890e991256295882c888f111c0a4448788b65322234c0950fa5117e1f0915488731fbc366424d807633dc11a41f58d0e4f5a02cc17900b1079e12681f503cd10662aa855129691036923941127990f5609784c085fb070c53381a905f906c60d88a4f07aa2944396812f1dc106c629781b1005226440c7840d14aa2c9c40287ad07aa294452a88a1205e294a206c3d514a21c9447943d580522b9a0d8c1b1149d0e8632086c1175106c60d88455265a26421c9c3930e3a540a1c9cae90e2e2baa1bac4df081e495c0c04315a65a0dd44d78315099226da18ac32f265a4c844d98603088a25bc90f831513450dd63018467265a0dd44db89b30e320e844dc87250c024bc42f0839313490e8699689b306ea19a44db4375a65a1ca430092f1134a0dd44dc84cb13661c4c99685e1072726ac0c887fe86eb1ca430085dd115a180c2228b83265a097426d84f300320c8c1b388e912dd0c56996831506f626e218ad32d0e4a18041bc879b131d08de0c083150c3908d601d819e835706ac23b8234823b036c06c81ab005a15944c3406d81f6036c06c8193035608d400d806d0a5a047211ac237046a0d0c304432194ee330a189c519029d08063cb85e704010c06a768b46853f0c4c5d0424ba9c62c22108ce87226e0f9c8a841f78a321b520f9cb731cb243941f390d0838f1c8c42984190fed07167e291ab05f241120d8c45314a10666547901a832b164c3c640e581ca0fa444b40e5a32e0f7c76140b59d6646ac1f09188813f41248d682611e8102465418292811f13444a58180811b23641ca402990da00a2041c139038900a605780290106036c06c808d286615644f1408d813e00a404180d901b603ec0468029265a534c4f1808f012206c42ac856b2a1a19144bc8642813f00a404180d901b6040c98294d309b2069c4e08900811b05144688140810700a4418802903ee020c19d832300520d9ca6c84cb265a232447e40838052066404192bd0d2614ec8f74083805220c4046809f01fa00a40cc932d29a640740f991ef0a76020c28c840b099a0d9c1918445067a0e3c12586630641023604f8029265a0654a6c838b067a2a54014819929a64074046809123de14ec2f984cd10d61de4331924b27de039493b8678813f00a4418821106ce06643f38323088a00a499694d3203a07cc04891ef0a76020c26685190816101c1258ff50972071c04f807d162e407c29a80b5173645fa125c07d162e407c1494211833200a4092932d013e0654992838b203a07cc0468091152a47bc2f9840b0422039493b8860842308ec0f18425052620fc2bc94911c3a0834132837484070d344fd41f78d7a534a0f9d01d106250f48f7415b8afa1d845ae4155a126367c10181f71ea60faa067c28f07a502ae3bc940907a9022e2be8b3681071b2439740638a6a08244824029805202ba026c7ef0fed00a6067804d00c605540cc93ff0fce4074055886d020e022c014907912aa3144243889c805301340cc93ff020e020c00b802901b9020e0cc815500c621b4108809f009a033c22f87e7203a4ffc2648393020e02ac045808d0602020c2658445265a0e84203815b132e011497b824b24d624f481d91f10fde15bc2a98953143613ac834803d0a360994355875b03e5056e80e932d081a13b422284950322548c484815b053e10e41bc851b00422e8c353849128aa236448044398d3a4a841c3822b04e210e4279429f853e2b021d0c3a1132e011497b926b23e21fbc20985530e7d0e862068495032200ac48484fd0a661fe43e483a1137e244455992fd156d0c0626584c9194a102c202943b008e50cc6de87ef18f21dcc2aa941b09ea2ae456483e1161d08463f3901d0601033e026845f08d213349938199042212ec5ac8945244e4fbc0d480cf1b7a1a4c02289e289774c9c1088063009a4c9c0cc901d10da0c0455e903a842311a4266815500c601340cc901d015621b4349808b011a08445ac9227113a1dcc243c55b008a237a108c155009a018c10881990156023423484cd08161a4c436845f265a2af40158cbf097a37542a8926b04e212ec1298a948423018c0aa804d033202ac234869308be08446528abd24d600ac2a88cbe84230664055808b203a11a422f932d0422121c48688fd11062af445a44bb833202ac046808b10da09c41358c19157a218401544879242104a108c693080a50cc138826b0aa2154c60c8239157a32fc274838709ea) (q (ReplayFast.packedGroup 6 0x8ec84f85fd1e5a45ac74692630142230410e907704e645a41f0915700b6166c9f385b90c3231a419f875c828f14840e98146857b3e741838f59057a3e547cf880306363e6c1828f991d9a04dc2028f9686370c6c7cc830710063e7c2fa836c86373e7c2fb830710063d647cf831b057a10147ca436d860e3d6415e8f951f3e102418dcf970df63b32183c2bd194a3e52182c3e91bfd0af64b88dfe84574edc53b84c508dd068e01780788267128c0ad410d9b22272207fc223095d028e99080a281c700a447040a381c200a444581a3088a5034051845717e9028e0d18187032e132c01480a3021a2fcc387837f0746009c07f8b2301c5043622b81a28147068c0cb80a308ae068c5f38d1d01c7112c5e040a38f4e20743d587a30ebe1e9422284cb0052028c086868f09f24c2c071813307da10fc228870f08ae25645e0837f0636106c35d88090c9618320d1c029088a08ac504940d142203844cc8197089239f41f6930d0fe21eb40148a111332241c0d1422b8052347422441a3805206242659273004e0c1c5918448832f00a41fe417f9a7e37645b3417580522f520a3c22b0452240a05cc0b914ce070c109866881733294014817507360e5ca2587070dea051c30080b9082613b42078445073227a41ec853b228a064429987fd0fc220949948a1709920ff42c691c50c66193c5184175828e02e40ba83e7187505d638386f5028e180453382750b2202e42ba83a7072e0e641cd886d0c5227a415d8175184e31ac61e8d270ef905d60a383e70171051e05c817f028e348c64c839b072e512c6d1807d0e0e1bd46e886010af605d435587eb23f2105c0148871081d05d60bf83971ac229bc05c817f028e348c6e887070dea18041cd83972896368c64c80691ac201f409293590ab21d24322920311520fcc0cb8417081e05b6014846e828f197c10d8a6704ea01f40bf839702da05d41cd826d028e2bdc0d8836d1ac105fe05c8c990dfa33f469e817f034633ac08182d51aa5068ea148dc5007a01f453381c11ba21824132857b1a461f643bd92010e9e1ee44088305077214042e7417f8dfa33f469e8c9901720e9c53387070dea0e641cd870319d618046e8817f04ca00a46918c6513d20af40d1458d80521632381cdd70dfa33f41718d3c8dfb1bf46758cc10e06375c68d82e11a791c0e37e8ceb05f2330237ec0b9193200f403e8a67072e05fc1328dd11a4615ec3ec877b24021d3c4089443286a36d20bfc6fd072e1c1c0bf86f50e060e34a6986011641216e01493d890a7185ca1b484b8972518a046cb25011921162fb80a111a904ae422812b02523c92422c887229920de01c883690871054209845d299120de01980411bd520c6447914a87c729ac4228a6b07d20f8a416c82d07ca2e7a416c9431c091ffe7058e5d05ca3b0a23ec47d0da51e5626f911c889b1bfc22641378afa04da28fc57b24590d6e37e835a89eb1c9c28f40e781ce13d202cc6ff00b11586029883687531bf443a424187560ea2012c02504810d7e1cb835e889b1c0c226435b8c420d6a087c561021d1a6e13187948033006463c43cb836608ac29082c30795147e34d9574879706d423a83cb0a3d039602391f0816b039405a44a7911240ca1efc4a7221e0f7c73844a787ba0fa4733449995f212640ad849b1e8d126624c84a71da51f9e47f87e71ed6126c82747e78932129c7b147c1897a29da3dfc37b06f229121d9c1b107662ce427f8b328f2f01f447343e39c160f8c700478d8aba15446d8477985f245f21b1c27106c609aa3b4c00b01ad056e707815b1fad1cfe130858282b7056c39f4761805226ea3adc04f00fa364a0adc75b1c1d04de0348b5d026e16bc130824d09f2056a3adcedb1fae3f642fb8571014200c403e88d51f7e10141f48fc88e8b15ec449473f87ce3ec2397c407198518b616a8176869f146c20492470c5a30b41a747058e5a4152353ca1520a11a660a781b08d1b1be48408ea0852b0a5422146798dde1bdc37f855e8cd3210c1cd8663805201e232fc02910860e6c83380788c8b375c3588dd08c530e5c1cd91d116c118760148b208c1351746e84607a89e08e2241c48314de143c0a745f3872e059c0b98115157d179e0ea8966878b00f41e24281850209aa1aed22d00d2511a056c115119a0d7204eca7727c901b608a806d0052064c0568e9f183a0e5c2ab809d0992132c2f38a7727ca01f40978705051236541a68ca5075d179e03680290326307404e86071e7902b604e806d015a180c35e8321805204d619d8ebc815b0e14a11406d813a132408a8397032600a412e80fb0206036406d87d30686025405683210a1e04d4a64811d0bd601b4029822b12aa05944a08ca52876155457d41358992027406d8115072e1f4c06c83430052097404a80ad0206064c9f08135119a255433984d500de1fbca1d840e80db5324036855312810c86264809d01b604541cb87d301b20d0c014825d012a02b40c9929e815b0e140a2841100de16fc0568403082a09462a99432813b04541cb802904ba09442f3825108ba00a40c98115028e02741c28f3c813b0944265809d09920c82128c4cb022a0e5c0c9802908de1ca42f9810301b2036c3e9834304a218740178673096a20dc9ae86088c3b50ec4154251842e11bc3948115072e19cc41b825126ba) (ReplayFast.packedGroup 6 0x2dd401489d516f2115460f85e10a0609a20bfc45916ee118420b817e88b300a415a89d484d30dec5bd41e5943e2fca0cfca3915a6003c56c40bf899602fa0b3c57d260e067a08fd3710b3a11f205fc459281a116c08f84f7017e144c39386430aae0e0c95b836703c9047e22c87270a26119c9a480130822150c0b380bf267a097428182690bfe177c2ee811f003219ea27bc459017e1c9c2658643025e0e0a271c12f05123cf222cc0bf0a261c9ca06845b194a50cc1de86cd1a02131c00a869d04861164a8b443d802210f21a5c5d10696056c24ac2e102ed0d2e171861e84ff0284419426988ce2f6a12dc189036102fe28987270b0a1b3434e86d506ce16241dd855301c20e341a5827f01ba02fc060819b02fa0c0c13e825b000209a213fc5510aa615542c285890a261c9c366869d0daa03841c6834b09c6104422d84f71a024afc2fc83bb04fe05cc0bc827d06860004263849528ee15442a985550b0a162428987270d9a1a7436a80e1071a0d2c271841108b613dc1b3826884ff144c39385850d9a1b541a584e3082215042a885530aaa162434e80e1071a116c27b827f0a52545a27bc2390036008c1e889192a2d138e28987270b0a1b3436a834b0d3a03841c685f90b122484a64827f20510d2e28985850daa1c9c366869d01c20e342c4826a84ff131c53b41e592a2161416890f3044e1c9c3608151030209fc13281e5042609a2168cca504e109a62898d3f24b209a447784e3099613dc16882b5069626c227bc2b51351138e56084cb0a260b44571834b89ea161433d8ba7023e138c0b3840526210b4627b821b09be0d2c16884f704360d2c3cc87a509be16341978a2a8b1b549c15a8189131d13de93f826a85a31e7c3d18ad5148213dc40d84c715b909a61c3822324fe09a205cc0b905a115be05c86788abf02e42f5449581721252260c0b909810e8605c83a08ab302e42af41c78172071a11bc0b9046d033e05c80ce823b02e408e455781722882041c0b90105080e05c8202811f02e4047454f817227ea1a8c0b906a1153605c88ae8a9702e42eb414181720502299c0b90ee9067605c819c8a5302e449a4521817224fa063c0b9018d050e05c81428a3b02e42db42538172094a28bc0b910c9144605c88668a0f02e43e945018172218227cc0b90e8113be05c867e84b302e412c44c5817219ca001c0b900050a3e05c828e855b02e415644af8172172223cc0b90aad11a605c851688b302e42a7438381720e0a153c0b9054d114605c8528889302e428e423f817208fa20dc0b91e0d060e05c8182830302e40c0417d817205f220cc72d08ce141c98a43df87be2172098c4ef27ee04c45f584ff17c904ce252813287b30354319815a87630b541768f7e8237008c9c486430236100a1cdc2ef02b50dc61b882bc873305e4ab74303817217ac11c413580520c0c09a8922864317bc4d9845715d10c0e19080b90e460acc181812f030225e434e8d050002085c1d84303860600a417e837503a23af21bac0291e790c0e05c8639099618ec39182b30052097437c85950a4612dc237877f0022006c1de837485670c0c19c865901520aca181c12f01720ab45c182b285bf0e54036838e856700a475e8cd51e790a961fb8cc2853f0abc15889cd265a2d3a14dc29316820082125c1f102ee0bdc7bc8dfb07ce3dfa0f8c2dd05be056a09dc0b901b2036c09d846883df004c01181ca81ff08340da81b301fd07b605c81930eed072e5568566801f13fc0074127802a0b0407740a5861a085a03fd3911c1501ee5078bf308b22fba000c1e303ca01f41ec839b007a07b4093800103e201ec14f85f712d238a413294e5270e06ec6fc856f11da0b94715407b800207c41ec8575024e07b41cd803d00fa07940f1824b053e17dc94194970f761edc3da8e330ea2206440983990b9a15bc35a92f714ca37e405284071c69000609381ed07360f640f281ef250e092c71d807d03c64a0c3d887bb0ee21d4403d856f25ee50ac7058def002a01fc000800905320acc4b582dd0a9639740e5830329bd01ee94187b510261eec3a887b10ee200f403e81e305ee1d548fe82df1c160acc14d854b1cba49ac03d85550012191c18181ca83df07940938e3b03da0e6c1ec81e3053e4a0c3d892010fb2392c13294e5270e06ec47687fe824f07b41ec839b007a01f40f281e3041202840f784190ade4e1c0938265211a417c23c9282824f08240f780a1054a3dc403e824b024e42342889282883308240f781e507b20e6c0f680a1054a3dc403e841905ee092a20cc03d211a4a0c3dd875128a251fc82f908304ca4a741a682e520c50a9601e807d03c64bdca72908d0ade4a0c3dd87b50ea2204ca28800128fe417c841826504961d5409685fb14ca101c84241ed87b207940f68205041207bc81d82a502063dc2152c3b701a612a415283970add07b61ec81e5083238ec0f6903b0206382c254849f0ade0e5c75b441987b2079410381f1207610640818df8883312a424f856f072e38da1ecc1e503c60f6410481ef24fe41ea1ecc1e503c60f640f8927f1c610f660f281e324fe3a4a1cdd2891be24a240f88de287331ac48fe85cd0a9a169431b43978c2e317a1b6c26323f90cfe259941c8637083420c81be860b040c0e090fd060a0994183c39d22590c1697b81e30382))) (q (ReplayFast.packedGroup 6 0xd64a38333065100260d7809f1e82546401d91ab19721db43a3874f1e823acc58686d1001200d2261c52103bd12ee26492a8865326dc19489ea843f087c6c542cd807204a416644b78546102c8909127080a3c7c8929113007204a42d7807d19fe1d4440b88f085473b2c25b82a31f1210147c38f9100fa3e3c2b88dfd0062211225bcf851f1e0f9c6fe44b380520972151c445054511d6363838288cb00a412e85510ab6179a151cdfd1f1e0fa47c4429f805215ac14f812f283a3af214fc07d053e2a843cb84651d7a11d403e8a9f1346063481894fa853f119475e807d08ea0a8c199829f2a721e5a23ac4670ba10a7e03e829e85470abc15144658c063af20edc1db0001115e22b82bf12b9115e70b90431bed01fe423807e889f1afc3628180888f18f438889b288730114763808301b90ffe2738de10dbe14f21cdc0470c32314428c896484ff01f413f439980520c821c4c72f08dd0d462328076869b0634a3743499baa180218fc6f70cae033a189cee71d9e0b84786430182ae31ea099c1330b050b36269874919fd0b06261843107310afe176839a80af014c02b429192ea104a143c29d144d099e15a9578845b0abc4a7420386ce080c110c1f70562234a101cebd04ce01e20fbc3791431055e014861902ae0e1c11082ce82af1864365815708260a4411686c70d8206b40fb858726c24e1c10182bf11ca150423741f783ee00545e586cb02ae104c148822d0c3252f436386c101d60b040b5842d1c260b34143810300950b3618b844e8583141c025429182ae2ff2116c0290c320b34110c01503ef055c30c86cb082610541108553045a3414166840d070e0d3401181f7080508b6110863b02ae1b2c20a84130c3252f4116930908b610a431186d8845b055c36584130d8e08b41c3834d05820a441a8814b062e0a340178f3c85231b2c0ab8413052208b636586c70c320b3c64b822c85230e1c097422182ae1b2c20986c70d8218640d6822104064f5c32c85270a3a12dc259854b12a908860ab86cb0826186436386c1035a0b34206802323ae15620fbc42d08ba138a0abc61902ae07dc167415782ae07de00a934882af088430c8585035a055c285830103ed055e0fb8619059a0d342c281ad02ad08860fb8619059a0d342c281ad0966055e0a5840502ad07de3658619059a104411083870b0a52f414881f71bc20acc33d42918d96186416685850d8e1b040d6852709762162110c5850c321b2c36386c1035a0a44186831708ea052c110850b06020c4a148c3870d8e1b04148828f0cc204bc2ce42918c32161436581ad08ea0a44189c3ff08210a460d686190d8216141a6829108ea0ffc2e0850b060302fc2374291852211d2143c8b7063d093618681dc845b008c201891d0aa6046a101c50b07f221620fbc619035a475c75085850a1506ae21783cc82c74cb412e84b2803f09cc00f84b68107020c2eb414b8d8e1b040c040f9a4ae104a041c5190326052c041802901f207043ca8961131a052463686c70676044c12e93891d62130207cc51901f226340c981490222020c0a7833b18da052c014825d01c226f49c4844702c6012c2c28151067622ec5018a1c82c703e428c814b029e064c041898d06764e242238149022200a40d5814b025d03e60a5812f0296036406d821901f2020c19d938902c600a40d5c9ef0bdd058e0c9855f0355052e0c984df071614640a784d90f364f24136841301b2036c0e5944a81070d2404140858ee603ba041c0290106093479e40838296064c28c80830bae0e2c0448085039604443e5414b8a32020c2eb802904ba34040a582870512073c0bc809302c5052e2eb80830a32052c94e8413223a08620a5c1930a3200a412e811526ba0e2411681f70296472426a41f78d3a31ba09fc7230871020e28c831306020e241c5813f010634040c9814902e60a2494e8410827f0c4c126830107120e2c0fb80830bae038428c8d01032611141b3832303c604940a4817326760a240e6929d0406367c598813e862700a4126830107163cf2086c10d08aa115c5a3430181060c4a0fbc1f7049b1c94973860083ef07dc1c485191a020d243ca85d7041a00a4209929d0e7504fe03e83010bee24bc31f8b2f049a416a041c1f7027e146468083490052036406d8083068617be9b58f3c8bd7036c0f645d789b200a42b5cebd0ad623ca2e8c9c7055e2a6a2e7d12120260b8c85d4147834e161c2b7814725ee07040bc804502060c742e7923701ba008c136821702e609f40f0860725561b7a2e7c029034e040c97b81c1008a036404a826d0ac2085a2e4c029138d1346394863b265a097426845b980fa1b422dbc43108f1169643e8a848b2b2e9c1e8458d805200bc2374337808a08620a3cc9b0c3247740d6858725ee07040228ec70be64f5c19b81472541155e1cf80ce8a9b20444784529818a4912130c57904c2471a281c03100fa262a27bc3f323ee147a23bc4ad0a51015e02b81d30a99118684c8b4a88b300a412e8343044a11dc0be426980060f3a013c029004d05fe0bf845916ed05fe0bf84cb16ea1c8401489d508aa1324a018b710ff250743e485d30bc22d9c04392ee82ff00a44ea817f16ce112c5bc826916ea1c640c78539100a1eb40cb82af154e2bd49b5902f16f509a6014932107f905fe0cb845d02fe) (q (ReplayFast.packedGroup 6 0x36c0c980cb091e1162065c0cd0196015c07680f504a24a3207ac01b0239032e0658c22819b015c35180ec80af032c076805701b2036c0c981bf0aa6033407d8140819b03b406d8057037e15542a9927f0196036407a814d0272044c066826d0472159c9db868d082505360c9814d01b2015c93f80db020603b407a8265149600a40d140f581da040c04180db00ae06fc2aa85530aa24bdc014927f019603640c9825d132a12d40be81ed0272044c066805b04da08e4295820109d61c2c07a4141828a050413683430605032e081826901da0e1408a80d901b6064c1a182fb103e1ae435080ca84d303b41c2826d01da0e1408a8057032600a412e822909aa131403c802f027749fc13840ed853e015e08185eb0a5a17ac02b80ed1056085ca1d83c881db17ac2648139032600a412e80d901b612bc04a826900da03842378bd51b2a0f7ca198ca52876155458a80b480af09bc1ea85eb010601b42f980570b663294a0e813b01da008209dc70b0bf218d409d894c84df17ac014808308a216cca0e8a7880af3fec10a805704dd17e614982eb005511462f5806d193641e404186df032617cc09c8451042d17ce2f5806d032603ec04188a9060609b41eac02907aa17aa296c0fb099229dc29645ef853a05fa02bc19300ae04721e4c0db032600a412e8145027212bc20984c5079103b6076821682770384014825d08de04ec2dfc429082503b69ce80ed0b7d17ae041864101b6064c03e8219042e329407d85bf00560a4c2e085eb095e203a2f5c029194a036406d825d012a014c2b084d500de104c922826c8b7f036406d802904ba016c7fa80950bd514b6014825d076a14b22b9c2630ae50dde1bc83770361164e13e84788a5700443e6444b807a112a232c4e30a5506ae2c981aa824f008c09343cb866a11920d6c1ad0795120e1b38482898329646de420b8dfe2c0a069c0d304150b1e16385be834f069c260459982422e8a2caca1d0431112e1278744884301f43c441ff855e275a0d4c1a903fd106616c82f11ea90cde151901505f2449217ec15b02ee0b5c1a5425789961902116d3b700f1062e19b818b15d608b49a38a42845b049420c818b831601f454f418b845a2bcc17e8ac30d221654521810b0e26062c12b8ad685fb0bf419b932d18490bf61168af304460cdc22592d0845b0bf47b2859514862b5c27e829f265a26dc0c58f6f0ff64974aab8ac3045a178c2104595853e10c499689b7045a16540418af315ae17bc9a685988b2b1654996845315dd106620c8aea8b2b11544db441995ae290c2338419281a2b9457984c715be4b6423987ed0fb623e2225c5ef14864cb44db809b159a112c69f8aeb001e0c8c2ca86bc8bdf4d1c575808315e64cb44db809b159a112c04b817902d62b5c14f88c30a5a30742ccc8eb1585165604980970646005c3b98abd244e34fc2664431805228aa19bcaef056a0bf601489b6849b0e3c041838c83bb16140fa41d985fa248a087c4c90c5502be4d482b5158102a6395880c802f040c05480170c0502a60548017015e0cdc2f78045008e01e46ca88390fbe280c177822319362532054c017015e0cdc0ec8047244e02a403c8a771b2902a60ec9227008e00bc9ce8d95002f0cdc0ec8047002200a407580a9002e489c963831d273a1bbc37b824d25e228ac197802a802f02a406d8029066e07642f78045008e005c008810f00f2009c5158dbd0c66236c64d8c69249607dc48085630aaa188410889451cbe10c42148a03020221641c8893b0d92521a087c5ef008a236c023802f01b60cdc0ec85ef008a004408781dd09b3178c9b5892a8153076432c907909b2165464d80a88b2b17bc02288da89b3076483c8029066e17bc022807911b641e402280471936132453b890083b307640228b8483b3040c0ec85ef008a09ac02380150b3217cc8f38997005201e411193b70592165426c89b51352269c7ae82bb0bee42f22cac5ef008a09c400885950cfa0f442c9814b0dbd16660ec85ef008a09ac1388599157917ce0ec85ef008a09ac13885f30b3300a406d84cb00f2166448d45f3808e077e55e802a83b301142f7827106ce09ac0238011020600bc45181df03b24dac3028dbd0c0622b411188c7088a2af4a764599802201142f98047066e17fc9db85ed03be17e42cc814a8bff11bc0b845f9a3ce24022f9c21900f117be0818337053d067637b8855033a0c722f3c26b053d027e04f89388b9f161430c81628a3b14742e745d780522f5a2e8d4ed162114e6014829f0a720cec5eb45398052174429c85c28ba300a42e2832306f646fc0c887ab100253ec63e4539805201f438d85c50646020c0d8825b021a14e440287ad148d171603e8ace863f1c8c9ce831f05fa40e22e1c07d0b850b1631782c48b83407c95c459d81a613b409486988ad709c4097455b80520432030c57d00c1156634186c519e9152e5a2866a87f711bc1fd84428a7b161433d4439818a185c21c452781d63faa290c6410c6a056a28ec323013e3592271c2eb05d2056a26fc4cb17a90a96152846e89b30c3c3de80a11e120b8c771430f8b8a385a021c043144500fe020803f061d070613281c089a709c414f44b785f20afc25b40cd819a556a199cfc3222a0bc48d44329803a4aa217ac2f305ea056a04fc2ef0c5900ce01c80331bd1) (ReplayFast.packedGroup 6 0xedc20580cd00120d342058ca5019a13241218355094d0336265802904ba137c3948e4916de2f6c06685cf0bba4d242c286310022229c0f886dc86ab102c264824306aa44241f08e6a86ab102c1db80090992090c1768250869b445c7e282ed20890d2e204920500aa1af42a89432860f005c042408d84ca0232182d27f005d02b61118385022a4d3405689f6860700a433642eb90620af2174c2530286146a16ac38709250a0e7398e650606379a103c5af1b7651fa102c5a30b4e062a100c5f701e907563a785b8801300340ea8a73287600220eac103001a011c0a68627001a329404f41d392560e520d1c1a3040a081c75741a39cd6082488b41718402255c1674165802e1dca087cb530345003630185fd1e5a043c8b48d9500520d2c0e98a03044e08940ea800d04ca08348968e8d276e02840b881652ad500360e981e31e5a09cc815800d0ed61e1415b80a11d1907560878d9522d2280c0e982190696099418390fc83a703d41048e8c821f043c1a58271021e40ac6ca834b082a103c13581952896236c1aa90d105aa21cc87e84ef24f5043e1a5834d22d645a46ca802905d244b41328f2d213e0a0c87e821727ce074c0ea832f021e4712141c20d1d1a0a0c83b42e986960d340da82e921fa0bac7d382f705ba45b40fa90d085d70ba408190fc85d30bac174916d060a3e9a1a6cd9516a600042fe80f4869745ac8b4860303010a0e0508282868b16bc47843438ae200c403e88448653146c20384628637015c4c6415d82ba405a18cc2ed05aa3e0210ac02d0abe292a0f8cb0b042905de59481f102ee0bdc7bc430ba28a47143c88a16807f00fc7ad43099c020b8472a430390163902166c0bb05990bf600e923712f5060e080818283cb148c0a540a3804e028c0bf8029053a2832051c0a3061233541928b9c81470c6c5f983190f562004181831b17e60c643d488250e360bf45f080a314f64fb40f283790a260c2a18dc0a314f60de40148a0d09962fb422a94ec85fb13245f983190f56131c5f9871b10022fb40518a7b05fa28d218cc71b0146291c53d40a380522834051808317ea063438a80e106322fb42768537100a1eb4a13831b09920c2218dc029141a06340418bf50e2a03845f680a3063213b429b88050f5a0c6caac80f4863703845f68be1005228340c6808317ea1c54051831909da14dc3fe87e106362e74690932917820efc2f7838901390c6e01480e1099a33541fe431981c22fb402b819301060c6c18c8c6d17cd0c6e07082fc86332fd40148a0d031e501c27887f90ff620143cc881d0f5a01f459a93c90e162ecca1393b31b7d028e05182fd85fa2fb2181cbed060600a4a018a0c86170c0c0148a0d031a066c26587270a86131c2228be1017e116c184841317820e8c1f6808707821eac3e7842286130cbc5f943038e421c6c5f684cb17e50bf60148455141907b602b92ae8097015c0f681b30095039602b80e482bf12e40af42efa91e2c7c17c8a7085870e0c6d842bb91ea1a7444a42b98d561482134c4c9246e0f4a128cfb31f8a0f8470241878c86185c25d4117822e2a0472e411787b60f9c86d41098b0e0ae207acad5021229040708ae901ea2b8c01489b5022e2bc4347818703160dec2d54187822e2bc40848a4100da2b0401480e115d22b5419088ea822f042413440f58212290408b81870a1e03d20c3cad5021229040708ae90052020c57884fb136a063c1b3829f00f2486456086910f4104261618add0212062c3268ad5005226d40c3863306f20cbca37410984a22b541618add09962ba401489b502122bc438983811ad618d415d8ae3086e11c461686e307da0fdc3f18aca8213094456a84cb15d213f401489b5030e3dbc03e83790ff62a7492e807924ea0424643425195aa132c57484fd1582035412842c3898e2b5457484fd099233ec0c542bb8d3e1ba447c426f86f2307a134c0831481099e329862484a34b7492f8f6e83af004400d81d70a4908e61338c008437474c5b0829d13e908062b182c3047100260049048830317dc03e80a482fb15f44f2415f879a0f3c2ae8328829b030c02b80dc821b0c6c0088a98814b0a7c052833506ea0a7c05281cd025e0a2c0bc8319021a2d1c01489c9031a4e8437b8649273e4ebc0a68b4d065e15b45a780e106ee52c4524834c829b043458040a5853e029419d814d02fa1a740868b47169a1c6c07081b1031202941918377148e057c3d58b350a121d7c9e98b4282fb2d340868b4701c206c40c480a506462c4c1848b1d2a021ea43d282bb00521e4c3cc830b068a070c10d8ad082bf04bc0868b47029a1c9c0c0864901c206c40c480a50646057c5a6817d1669057e09784ef18f10536052829f06762d3c1bd832316262d34327862f00520d344e440a596260c940868b47005205340d881891626131c2658b35169a19440af8b4f0e4e02940bec63328dd029614f836706121a7459086cf0c260294332414d821a03845a341419c16028476b410d828204341598325162505065a6832f021b043459a84fd09f605040d8410d805214bc086909906ee0dec0a0c083169d027e49c809f251504e61a582fd05de106208ec46508f503ee4e283ea81eb015c2ed40ed80ae176206dc64d069903660418640819b16cc5b740cb895a153a02bc0ed00ae09ac02b80ed01b2))))) (q (q (q (ReplayFast.packedGroup 6 0xb341994147846a38641db8147057a12a424f8e871cfe161c1814147846a386402291f101ba39fc0c1849d028e3a1a1a5ce63046a3864740834b1d0e0d342528497057a10e473f434d9cc603b41a58e87046a38641a68045069f04040a38448869b37a401a857529161eec3ab807d007a0af46ef876907890d2e11a8e1905b2394c19682f105790b3616684071cf50b366f48069059a3a12199c0350aea522c6f4432d808a0532181c5590042212c25c801d0aad0b362d787b10f6a480c40983f5241a133c6b6423f9bd20a0420b8429059908d603e81af047e0edc6f48035050208d43b6876f0f72160c01083031d02101c29d8e85040e39ea181cde906d61ccc2528e8706060af2190c4a51ad10c0e4298e7e8303060401a42cd87e639ea14ac02924690a064138281194a3862140d3750c0600d40c08e8484bb180c07a425185c20af211fc03503fa386211ac577199e08d46f4422d8b0a190a0f8c32d065e062a0f3c9bd1175045e08b90d5219e0f8472a418781d607b2095c4091cd103be89381812249035e3568157075d02ee31386af0daa29fa05bc49f072e39fa020c103057900d601a914d229e3c94020913303ce3a0c29d8407228201a403e82070ea216e201ac0b7057a00d408190f4816f453c79280412266129494187bb0ea209fc74140419e4a453c0f380291d06102c8a68041029e295c05b91510daa1abc05089a0816f00d487a8f2503ce102c8a684052282010415e80b7026a452205bc49b059a08ec88e854a8083079c2029141081645347928e830062453c03e80a1017a07c48114035845a45348a780bb226600d415e8041094a16d43dd875702560b5c86480ef1e4a0bc48a885870c321ce406b9149016e061a116c07d017644cc79281e7080e450429d914f040e1d4479281e7080e450403485b91d05081e2bd87c7102e0c0a077c035057a0bb481140bba29e079c205914d03ce0c8c7928405228232948118891026d01e603480bb272a313201ac323006a01e4077914e82c3058423740ef9d063c9401881e7042e01f405080ef229a07c48a0840503eb25d401041f19e4a16bca3f82070ea2452440b8439105e4542077cf2503ce03bc205913281df3a0c0f383b7080e4504281841714e901e6a92803589a60c8c2dd8a73004200a47928e8303ce028418a829f04da0114191807904461f0411288dd01de479c115803483cf079c2a5860304e22f3405241e7994a209a0eec2f72249071e3e29264834f026c0a141598bda0f420aac1592712069a086c20d0219002600481c71dd63cb476881550b0a077478c81f505c23c3a0eeced1038e0bb477541c7994a3cb20aacf2d02aa329477541559e82002454541358d0e14f2074c50f018d039e9ce83d30b2e2102067c72708b64c52063c05718d9027e748809597560f9c663405d9b1a002412840598202015602a81030052015419d84cb00b211bc02e9079080a25fc116405980aa0cec93f805d20f200a403c891509be1a1c6d5405580ba03342658055080a016402b943b099250cc65285550fde04fca0d81310a39016604a80550052132c237842f00ba1014652810700b2544409c82ad0dbe1b041388134812b017401480cd0996015423784050d7a3294264844520f20edc12e8cc308861bc437c85e50bd2006404a8627269208fc0088107257a258c27381f10912265c09880f5004e027c3eb87db0fd21ff48558a3f15b62bb496c8ae0813f12c404f80d51475027e25884ab01aa11cc51e409580aa03342658029080a11bc02e86bd08861be4264825d038e0a5495e84e908d1015602e80cd00aa00440098015008e01240838489027241e435e92bd012a1324265802928c6027c220939d1676265c19083ae813f0ab42c292bd019a00a412e83ff0dd6104204ac4c9019a132c01486f10df216cc067946309ce02547508410812b16cc37c86f104ba4f9429188a703e204c40f3832115fd015602e80cd00aa32949a4851c80ab017406684cb077a4d242a88555027e16cc2648095013e01541fb848d01ce04c204fc023077a0edc01484df0012172a04ad349194a132c014809509be027a04ac02904ba025443b8a1301d207b4098405d80ba02e6023814c80bb03342658155194a077402e83390d1203f420680b9018e04c412f80ca818f1b3444f86d481730cec06684cb005234a42b4832080bb033495e8149019a132424886bd257a3ae405c81dd194a05542658029018e094c199805d0641094e6528218818f031c0ee80cd0996094c09840b989ce504431080b882ab05540eec1dd0c32149c08342538daa0ea463c4155994a0554063825306721a2423c86f31a7215aa129c155080a1324129810684b312dc15142538052132c23780e90b66110c1e9855d0a4d071e01484cb257a13242a883bb0a2e16cc1fd85ca82ab00a4265846f086632940bc810706760ce412c889f09a5033606681550672071c03682c929ae0b2a0e3c4cb106a0554066833b24fe0ce41a786810d0e0ce40e3813504a634e41c3847905920b2c14080230ac60d8a0bec58102f90556066834b0206132c41a833b24fe0ce4014840b081236ac26f832112fe05521a5c6870199090e4998fc484531c2413582291a19033620584c9019a090c35e834b0b664d24204843c848750cca1d8551081216cc02a40cd994a) (ReplayFast.packedGroup 6 0x9c42ef8138813b032c0718299054203d4a0a8063001202740d1927f01e6043c14d41a380c6134a079cc5316d603ca09cc5871162190a071c0cb052e0c5433140cb8012038c16686630196018c2d48139069622641a6816b86f600d209cc00901c60b34331806302720d34041936b256e56bc1b141398012038c16680cb020b16a444d40e3855e032e065809d075a04145558009031640c4a0240cb820a2aac1d680090316020c09c845504dd018e031829700c60abc331829f01960e149a38447010600241a683bb059a10040bf40cb80c60abc03180cb02d6038c00482cd06620d34317870f148e1ea441293ed03fe131c55d834a81c7018c00482cd06620d9c14f838707761c6c523810b0f52209407186331e3a4fb41a584c703fd05ae14b80628197018c14b836280c7032c004818b053e04e4041838501c2027403184470802038a09cca33053a0ea2082d3210cc5032e331812501c6035406583f1262e038c004809d0572066c00b842e8197038c004818b2a7a111a04ecab1053a0a02031caa3053a0dc2004c0870012198a02fc2651405002600480cb010e1a1c04e829f004e018c04184630c6a017c1498a03044609941b28373015d018e04380270012032c343809d0206018c07a81db01aa0f8c155885f045617dc17f853480c70004031805f021a0bfc24940cb827200243438087067203f426480c3020a29dc0658ffc82730024043813901ea076c081809d010e13240138a77037904e60048139013a28b40438027020612a403f401d8446007209cc6870d2902a615a83ae813b00240438055820a015202ec1db01e90076537829f07220d92004c01d010e0a7c00493b72586089c11184cb00ba1bdc30a84c9273a027466182a5080a1aa404181e50442008202ec0090bda0ab400e4009810e132c26480a914ee05b424481931b2a01746c681a3019a002407a8aff0252076a061c16b013602a200ec5b3010e00749db828b02d602a626584c900aa29dc042c16d1b2900762d9829f003a19640eb85a1010a04e4054878b05960e42054c087003a16cc32c81d7053e0214054927f099241e424e939d018504e60d4801c81870e246ca401d8272015c14f87ef0b6604e400b80c3003a47c413382fb044e123c5628391027e1144066858a891f021c14f82650fee29bc1b2c209091d0bee3e182890e461b5c1c8855124d6244a061c2fb044648dc4f7846901860d9209cc5b3053e04e4165c6bd263504e68f380870b661fbc14f801d023a04e493f82651b2a4b0c3e1872b02d9007616482cb003a521224ec8d7004d126e15a830283b70ad41d4408783b6021c18a449180ae040421741db83b60ce42484493822e0b9442f44918e5218044568c4903b6505441584db01e604246de41db915a31240ed4087810e132c14e88ad0e520a7c6248b830c02111c55885dd0bc2136c04184f3070e2a9419181f71d51021e265818d053a1c542648729189218043018447155205fc2e985e1088a13ec55280872a9d123e13880f524fe0994246d4d1006908d61f38032841300cc1048034805b015c3b9802d01825302042c01709ba008c042411f831a08d2021d2b7023d00fe021890b007d11661578458864f086c21983bf064e0f5219fd59127f102de259833e805300a405b4161805205820f2c4b303c9122601484de865312cc1944171896605c2087c029021d08562598214843700a410d430b80520c2a025c4b3009511fe259897c88fb00a42e2447b8052279a057c029015d11ce01485c2871300a41c442a580520a92101c02904050ffe25983fe888f00a4223428780520a1a08fc4b3023d01ee014807a88e312cc352422b805208aa237c4b308f90066259801888d312cc3724465896615ba11cc0290471118e0148aae88b300a42de44518966245a210c0290841110e259874c888300a4582443d80522c6221bc0290ac107fe01481fe886700a453c417b896605ea217c0290a65108e0148514883300a44b743fd8966243a1fdc4b3123d0fde2598630836f00a40db40078052001a1fac0290fe502c625980b087bf00a463e43d5805227a21e7c0292ad50f360148a16879300a48a243c1805255b21dfc02923890ef6259850a82a312cc0a843bb80522742016c4b300590ebe01489ae875b00a44d243a98052263a1d1c02913850e0601489cc86ef00a44e54371805226a21b5c02913b10d8e014899286ab00a44e7434d805227821a5c02913b50d1601489aa866700a44d643198052283a181c02913650b3601489de850300a44dc4255805228ba11fc029133908d6014899a830700a44ee415d805228a20a3c85f05c2045a072d00f05f2441a05dc2550632057205bc23907fa086c06a837080830eb485b40339d0a00d42fb807d0ae2010473b8de90502102c2028e811cf616bc9168811102a480c3a78c4d1cfe039415e8ddf006633fa020cde91d0a010494187b124060edc010823f1fea00d471785911bd23a1402092830f661cd405d8575000251a2020c1470082051c11a8e19095202dc74340bb828e040c0c18e811bd2051c74292830f6e1fd43d887d10cce08d470c8323050200a422282bd029e377c05d89991d0e161c32083970c861aac73f860b0a0a2a4423f41839bd23a1494187b5102600d41408407068a39ea0a3c07d050203b41a5853b028e)) (q (ReplayFast.packedGroup 6 0x17a03dc0c71b52000c0708057194a017c03d8ca5018e02b497f806280f7038465280c7000636a40ba80d3081210fc2ca80b480bf017c211863500f60bbc18c405f943e0ad41e040599b5232944a68d9500b2017c08740d381c2000c0ba80c71b5203f406981430136198a069c05700320b44065c94d07c60bdc41340c7810e0384001816d088a03f405680c7034e043a063c0ad00060384063816d0676016408791c3276d031e02b9423066a064c976854f067619044ff40ad8676190407e8003066a0c8c06384ed06ce050c92880e100b20f24056809b08f605b458640c78676190419a805703264fac97682c9000601641388ca5018102961bd815c810f018c00180e10862118c082845880c7000c19180e101ea0e64004818b0726020c24d83f506f60b1420c8c331051000e06380a500c601f404385190c8217c402b81250c06102c2728003107e217c1498425106e087c04082f904ca3872001c063018e04f4301845d01c2102c22280a5070a021c28c864106ce13b402b83230326000c7fa883d0002032c19a821304ca280c06b40cb8c0611140c5831511722b648b28ad2818f031c043c33b010d031e00c80c700c620d403185190326015c19e942301d61904060831106b611dc2ae85630aaa483c0658270818f018c28c864100ae064c19a860327d64bb420582c90183092c0bb80b1846a00d2031c06300ae053a031c0b100ae064c060838b0292097c088811300c60cd419d860301a64b44135820d036611fc3208ca5018d035ea7688bd053a11ea063c0570326052408980c7082610a437384b907de17bc0db40d38182018c19d838b0c82030403183350162015c132819302920444164821318c2545a031c057032603040a4811104be0e2c03185e31892180c19e92d127a2483c1328a970c82319ca8b40c1849a02c602b81930eb1006614f8019066a0cec02c8705014a02c4060814f053e04bc9b5807d112a00cc15e803507c2034c434913b223a318410940d383621674526840d1092447406940c182060062058c019020601f400c8323053e0cec02c8705025e4dac301844509da02c444a8461014a00cc12d80c1014236a42e08f2881830ddc46585c88163064c27680a500320a7c02c8603088a04bc9b5833b0e0a0cd4191807d25da122c2309099163502960528019053e0164301845d025e4dac1ca824d022a064c02b8367088a0cec3828335064601f40a482310c8213b4205829308c2057c45c837722ca1722052c29f00320164097936b067601f42e04059853e006403e853901c206c419d83750206131c53b83df01aa0ae442f80bf08e5006614f80b10182085c0e882b3025e037c041872303b21bdc00c836711ea13cc117835e80330304097829f042e02c40e880df03b21bdc0e7831f283a01f405284cb0ab6038c00c91051b2a016488e80d680330e240b6801907f2330a071d37107122f3206fc0c1025e507403e80a505be11cc06f81b1112a473401a85f7099611f4123863507bd037e06082df01d90306058829f00fa030430189ed0e0a1adc22294dd01be2d244118b5081bf030403e829f01621adca6e92f10e1a180c222870513da038c02b81ed042e037c0e1816906ce174432793f50f1e20842e0867481c7030403e829f01621adca6e89ed112a0e5401a90f70ae2085c01a86030be20a7c10c8033223a0f9c09140c180fa030404181b101c611f403e85d70ab609ba071c0e30182175c041807d014a02c414f872707be18cc10b85a3039a00d4a6e82bb224a03bc30e40e38182175c041807d014a02c414f838d0d3a038c39383df0c3a18cc10b85a3039a537489280ef898e1132071c36708fa01f42eb855b183d030603e80a50182175c07180e1112a168c01a40e3818211cc2eb862f053e01f423e813b00ae064c32080e301dd04ee239807d0362225412d818109090306154847d08e604ec03e80a506ce156c2eb871d0a621ff4412862f0b4603043708988827713b403e84ff063606c2060d29b1af102c6058812f053e01f41ba941d0c061c1422084450842030402b8187255e4af410b80df038605a40a4836709da35e43fe879301c64fd42e84123806601f4424823303ea260c895803111a903061ba829f00fa06c4097941d0e0a1084301844504de1102058c12f00fa04040c9837503624dac1ca8895057a035421e4071802e015c2838071018202c42348122823f2e0487441198312064408f410f886618bc1df40f385e20f8a071c8e529b9007600b852b0ee5001e00e860301ea001c00e829f013a088c4bb829f013a088c1c88bcc803b001c22280e3053e007404e40e3853e02740038223249600240c583150f7e24ac1c88b6b24fe237417580e30646067a071c787014200ca003c007013a0a7c07192d124a6025c0b2826b021a1af2071c5e724fe02e604e92c314060212003c09d053e024c11292c325a2001c07a809d01260a7c11292d125860024501816d040a365432080b924fe0712065c1bf04da04640098170813b002404e833d01c6018c07980cb00022d4c18885a9006a043c08b41398206217a087c10305ba217a065c0cb0cc60a7418a40f38196002414b818a81c70a7c031813a813b018c14f82710196038c14c82a101ea02747b98304813b032c0718299054203d4a0a806300120a7c04e936b068e) (q (ReplayFast.packedGroup 6 0x3d24212803712ea084c132803511561ad4039884f10a10196023823b0be200f40328265006a22ac03580a10d3601cc8dc82f702063f42039c1030d0e2dac241406b9d761ad442884a50206382a032c1e30426318470e809f0e7e129409c4047847617c40f18e931e6245d4050869b006a09944cf902d292204a40818fac8017006411d80670be2180c20381e304d60834005907b1d26011c798400b80163d248588ebb0142112a005c00b1e0a37c421285b1006e35a424b815f1e89002e01e806b1c960204050807310a225ac9418bc90d5e1ec40058065216a1f442408397215d01ce24b815f215d01ae01e85b108960c84081814080cf00647a680670c06101c5c1883f1d8225d4050821304ca00d445583cf0206053a033cf4d03c617c413590b3041a019c760908d0b72028413a874b0f060ada023c96d214100e60508ec0806739cc03a8e650066329470b4033835e36f46f380331cd601d473280471cd204dc01c4047806639ac03a84051cc900e62058e6e806711147398e710bea021403a8e65007215fc0194039807239cc2228e710bea021201cc0751cca39cc7208047088a162401c82a31bce49fc05381e30bf6230410e84111c5a09cc73883dd1cce4f9c02d83fd060e01cc03785068073011c7378e73015a20543a78de7025200e403540ad9ce639c40598de6810b08646de825c806739c401980471cde39cc22285f5010a379a023c0751cca04ac6f38047054600e47398e710bea15c422280a700fa2352023c04700ea39940568033019a49ea056c0751cca011c1cd8e51194a0b6c70b4047818601d47328047018a053405640c580ea329473240c3854601d47328e731cea15e42228de70072102473480a700fa17ec46a40759ce6044c03a8e6f1bce00f409780c51cea10e40618e6d2406125c3d885b4818b01f403a8e6f09460312061c3b70186379a062cde7007a01d473785b50f6a204c088846a80eb01d41db8de725061ec490180c3821a04b203ac0c3022615ec1d380c51bce046c73a80751cd216bc08a832d248a394401981a50c1e098c35891f92462105c1e1815f1ccd045609e80751cd20edc08d8e75024639ac6f38e17022a0984017841702c104f60918e6b023639d46f3811325061ec43da84072406204c73480690b5e46d41b684cf0066188c29480ac824711141db8075081d046e08983b70872048a061c075076e103c1db8ac700ea39a46f3803d022615ec1d3853b0056030c0198263040e1d4467f812502361aac8fc84171fea163208dce711cda16bc034851b0b32133c64d91b51ca2480c39e81a50c2220443b1859f2459030e365814524f61b7c1344075880e0edc08d8075022639ac0978045025a030c0628baf07ae399a097c3b70247385c08a83b71bce385c0178997041e2d7473880f50ece20e4102802b240604bc14a4113876e0a8c0968de702464a0c08987b0827725d4015412d805e04b2097c41708520fcc734412d9ce2000410b820082473994254849f094a39d47368e6f107200ac29d84b9099a0e7c0d582ac8237379c72085b11ce2046c93292010a99046e7328de71c82093c01e857b02361d2440881c8823739046f39201240604343ec8e2c822b06bc6f38e170faa399401e8e711b7a32e43b38113a4060436015883912ea3fd4a408e688187379c732803d00fa044408680c312d23902088c5f71ce1030e03e8de71cca00f4736810d2506525c05188510f6a39a440980c31cea24dc3aa84070066029c13283a28187030c30184071cdd04367328e6d092e39bc41c807d1cca101c73484f7082e03e67fa802a8187379c732803d1ce2161c24b80c3025a04a401982a326c2070411d8e410bee25a2061ce651bce125c94187b510261ec43e884ed082a104c2b8828300ea01f42fb88f1078a028c005845d09010216053869a80bf178c49582232636494c13686bd021a2e0c046404d80be007c415801f027e0334391868b0ca616842648083009a021419282fd0caa00aa042c01f001200641ea926d0186135a026c2b50145010e004833b009a007e00f80298e6e002200fcca5003e021439186d30d3a007c31d86390d0e03e402181bf23e6134404186bd09ae00a207cc04301060d3a00fc63b008606fc26880850c7219f40a581e5003e1a1c4e980f8808719f4021814b001206cc0974049a57a139a021c0850092011439186d30026020c34e863b08de134420a841310f610a4021800903a200a2042c0cd0c7218ec0888163077a132c437808482231afc156410586d20de453440ef8326038434940e38562126a05ac6ed0169033e28980ce81bf015c74f40d3801210c203bc0770139031e08d8640816b1be40ce40ad92b60c3a045c179058101ee394856480b3015c238404b8106000c070805900be012c03d816d080a021c02b81930292053c19a8d39022a0e3c11d81e30c82000c0928327276e330c10682ff1762424c6cf808b0bee028c24c8a5b0fcd01ee02b819300b2052408a814f04be017c02586410006021c19a8d39156a0e3c6158265050a0c9a025c07b00b203f400180e10326015c20a816d029e052412f8413022a044c21483f9071e012c1da8857041a4a3203dc05f010d016602c805f8676002202ccda9018e01ec4a6807b018e36a4001805700be0164065405f818e36a400180e100ae) (ReplayFast.packedGroup 6 0xe62013c003004d021600180d280f7000c1ba40798006297203ac003140d01ce00183d480e3000c0cb406b80060f32034c0030791019e00183be80cb000c92b405f80062dfa02ec00317210166001818280a7000c5c540518006297a022c00316ad01060018b92807b000c5c3403b800605b201bc00308660dcc10d402f8006034c013863302b60354016c02d00060ac4157823e805b000c02e4029800608e40cb83d9077d00561a88474801709f40384003805a000c014803d00160cf41888015013a2e0c4f68395011a074a016c00b013a4bc400a802f00521bb43788725072a0e4402082232636017c0298093002e00b2017c03d0076051407740298c0600dc017840b001649fc028803b005100de0058015006e01441329253013900de005829f0006002c014c4d90139005601c800b00ce01a4022800b24fe005442f8425004220fc01b857300ca00a404e403782d200da00ac069002a004402c860308ba002c1958ff507a203dc05585510aba0b3c0dd806b269e0272035c0690022180c22e834880d3019402c860308ba002c990806900d60cac7fa894501ee01ec0008037000d01ae034800b0372019493f803d013a00a404380ec80d3002c033d2f1013901961a387250c061174005927f007a4c842c3942b0022004c00a887b11561404286846503cd016601e800b067a014455e860308ba09c493f80f9005d0146005829e809f0f9c01a404987d6261407d40478336041a020c00b013900f6005800880534d3c124400b8016040c020803d0016312469f8603003203fc5c189ed0052083492981b30bc6072c907817302f2025ca0a826501be0d04023924b0c820302023c0d10652019c209400b807a178c00c81ef0082022402c8217005227b41398603001617c422e8ff5107e10942b881c70102088c13282488083006410c803d13da000c495403d808e013c01e882b0e5223cc10c81b5016e185c020941d0212178410b8ff500524c845c18603080e0c6c04f820b009204c2027c03d10561ca44798219036a02dc3058041115a50742ee81090bc2085c7fa802900fa4c8400585f10826090441f8425022e15c402781a5068601a491685af1022205440392030e9e163c8da8e89099e4d6409283fa809f29f41f3845e808f0cec01ec60308ba180c2229321008e01941f6832315ea4dac0148019066a00f4a76836700d609b201ec019007a014402780d700e6061408c8057183901ce2b694270c9e1eac5cb837d16a901aea25860300d60484203884280d70cd45c1860306c2491c62d94c9080e139a033c479080e10b420694c880cb00a4023832315ea4dac9908603088a0194a76800314c60a741e74065882613b4191803d00a2013c317800302320322028d3dd02b9013e1bd93dd0149011e0238029042e318457a936b0c06002c203809f107e04ec02786410525013e33786af0ea60952023c029042e08646308af50016104c0aa802b052619bc178844110be0b640d9814d022d00a60238ca50051011e301845d04a6006485b8003008e32941094047841a470c1358391086e0d4c23c403d850e2e3201dc003063500de00181ec806307848e793228017316c01880370016085c7fa8eef194a1092018c00b042e3fd430181c308ce00ec2f8800b008e13b4203840b00fa00c47538e9300d215ec28f803d06ba20440929203236a133c020851a806301f400585f1005600ec0f180310142014402780690a0651fc46a87490e961d442bc857b24061e0c40b915d236a0adc2e6841d083e0e746df878104f5013e8a19180808f002c10c80471d76329404a4047801608640238ca50055011e005821908ce0c6c023804100fa00ec2f8804f00ca0284028808104ca06c42e484ff07010146018803b0be2078c225945122ba1d2c028874280cb3a4c01e83b304ca02042d88c5712d20c8476184971c1610e475b404f873a00d2023c00b04a500ee01b800b20ae180c10b845d1fea329441f403984e2006201bc00b035e0862005c047035e366401b85f103c6011c02780650df646dc01d800b0072151c0be943b1faa04a467f874905c20bcc90190eb006a31340ab8765236500e62f881e3008e013c03286fb00721c02032c047009e00ec01b800b03c617c40328603080a46748d085ad16ba468c3b588130b9a1aac6d44065835e3662027c00b00ca013c79d4065808e37c47a681af03c617c42d78d991861011e0058047194a3bba023c0471c463294005404f880a180a023c00b194a00dc00585f120ae4144301845d080a40f403485af009e011c59b90590d5e171c0ea8814809f014402790371fea3fa2023c00b28763d9c01b86a720ae180c202903d0b5e0eac2f890510062006411d835d0a9201e409a904c806f20d4005c1e30be2002c01b917b1e62458c03485af034240b41068e9320f6028403e80190b7223043a890a1102e09940b585cc806f002c207845d003200dc0238065020614d40af885f09520a4a032cda90d0e42da023c23b0be2011c7a68f3b13e237c2023c20d03c617c401e8047234242343ad8ec0808f00f411d949710a216d44b486ab0f6a42a46d4881304ca468c8ed8034806f006413885f10016104c0f1821318c220fc2128e1d0342040ca1e85af16560f6c8c0400b98b6006400594c90476019c2f88603080e2e0c02380651be2)))) (q (q (ReplayFast.packedGroup 6 0x52f40ab81af10f22bf2003c00d0c32055c0d782191b7a009c29381ed000d003603e800d008e0244024879d1fea0c4404d8d3908f1012604881af00b20f9c02e858301260be4024405d940a14d202cc1af165601642c1804903d60be46fc4059940a2412028c01315f900360238051019202441f4800d035e014c10983111fea34e42db4053813e0212028ce0105f23a5a026c1fb03f200ca023c1af08ae0afc15182f901ca0f9c89240458a7a007c3b2404385f21252020c33f05f2370a01ec2e7008d00c60d783b11259008605f8302802f4b0c5018070801f2e940154005802e003c38f80210026001419780950142291c3d4882505890016002806680430014010806b1719008600b832f001e1c7c0508a470f5620041d28068802f00140708017010601cc5c7401781c200140108068800b00f400280830081001601e8043009a01140028017069a13fc1b14005807a010c0268045001e114c0c8871f213a20143d68005002e0d341b1836b1b960d540008030809b003c03e82b50ec100160218045001e00f422982b5069a00141b14045803e0b52021c00f007a114c38f80b3018a010c026836706c6042c069817e808301b4062403d801e0ad4265834a802f0ad4007c17f001e0104009805300b2005c028953d009a017200bc00f01060102007c6ab001e01cc02980e100a20dfc039805300ba016426380b7065e036c02f400f813a003c02283350e2a1aac02c818d0996031c32c805300a203140938455000a00f400b80318cb2027419a8127079625546e4803109fe132425d80e702fe166406a8635105a1cc200bc01701b9003e02c818d001e0174327856c801f132c35580c700a201640298455064a003a063c06d01c2014c062c0c500820ad41a640c58166031402c817f08a623aa062c0b302fe0dbc0c7869108aa13ec9a887fb103a10ea035c05d056a01aa039c06b00420ad4020406b859a016438b832f00d60d8c52387ab10020e92035c02101060d32010c021059a18bc19794a706d603a455d83628043008415a805c804301ac35584550042307a035cb3f0ffa20942d180c50e261aac05b86710cee193c326832300e601ac07b81ec818b031415a8050818b1f7403340939ece3dc40f48e0a80af09cca25402186f60102000c02100022e12010c103000236f400481f10016021438d8057005a0de452380c5015a002c8ef841880170abc15a80ac8003040c000832d0042131c539800b042e4e74049400b813a29dc04940018016040c0638057065a4b1c10b8009000202740568abd0152477ca7680e2818f085ca72400b82060cb40108a730126169402d939d0b36544425e800b08350086081858725ee10e41968217004e00842328103002e03649c483f71176040454293e704fa1122010ca73003e1a0c7638383004236542078435107500861968a8d007600ac08b842b0bda0b4c209820b028a0082053c0a7066d03160f880bf80260a043d48825013e091419940b5857e0962054c3671ab607da032c0651b51029e15f80cc813f199c076409380560a4c16c8116811316fc01d407b81e6253203cc023005501c601d8d9480df217c01582d7022d019600986c72692161429e84650f1a004416181591175011e17682bc804f004c12b40238cb6217a002c379001e4f2c17880048027144c0118013281a02fc11e826d090e104a011c0130086503439386d50da64adc9b48ba708de161403d845b1e6e0a24049887a8027008c00987270d56132c2638103273a033c05f807d004e078c19a820d007e387441f885f05f2059c14985b1074201e404040278026008c05f84c7273a040c0708027037a00b2011c4cb0e4e004c01186cd09ea033c05f84130dd6138403784788047503422d87270026131c0cd8103281a02fc36082a70c4e0c8c22280010046052c1d0864911ca062c05687170cea20a43f287cf008e175450080a8808f02b415a834480472e9c0ab80fd0dfe027c43f8213076a317c2c38413018e186c10a81b300c9004ea068727008e132c26380bf0112116c00986c1054e085c0ef4013a81a011c22d80bf0e4e131c3668d0109ea104c37584e1090e004c011806f0a0e0a3406b807081134b1c4208157257d011ea0680e1008e029c09f80bf08b6031406881d101c202242488028814f02fc05384c7273a00aa053c01f016a029c15a885a808f02d439380e101be1b0418684f9208e48dc02340df816a1c9c366869d09ea479c05f81df281a1c9c07092e90a82130a05ac0eb0169034639380e1088649b444240b581a20c740ab87270d9a02d402340d181c2192432c831701be0344016827701db16a405c40dfa57e037c2c3821881bf4afc32c865d0c85035e366888d07dd034e06a827881a3021403381cd084d03367b382f120b103263bc8fac818b1c9c44240658d8e1b2c1c1861723ae10ac032933b07fd02e610280ac8037007c9c48ba70a1a02e4062844f003612f41e9401b8d8a1afc286801f271202e400d851300b60264266401b8806006c28040c5886a52cc6ea40b98812101c6ca4003800602e2061c00306c901560018054816f000c08740b38006086a057c0030615028e00180a2815b000c07a40ab800602ba053c00316f9029600182028143000c11c409f8006429a04bc003032902560018432811b000c54a40878006) (q (ReplayFast.packedGroup 5 0x367c5d8804f212625d41a18006803f132400f8217273a094c015401f8432329410b800109924e74011806f003e0422007c001001d01b627182ea80af1a7435f8057082501ae061826c800b356c00240698152001200bc017000900a61398028806f09cc01b406784e60272032c2730d65018e13980b680c309cc057405f81fe001202ec7af0009016613982c680ab280c002405184e60252003c0071251013e003846c809b311c002404994ee0012023d3b7000901160038e1c808709cc03a404184e601da01fc27300d100e61398066806b001c3ef4033800e4052018c273239d00760039056801b3d9c003c001003a003402681af000e02b401885f701750076006829f020600cc0fd81fd003900ce019800d015a000401f80390bee00d2019c001006601040068367064650f40138415088a002c20c4041801a02b438f81af04d60c8c03e800700861514099809d009600b4005816f04460dc2019c1030066010402a80648083001c0d780411b3d00ce04e800d835e08640068033006b001c0d781030d0900ce0008047001a001c0d78213003a2a24022803507ca02f4121803312ea23ea023c001001a06bc0038d9f002a084a022c00725ad00d60038930802b1a1c6d48015006900fe16d82508073001c86582f31f01003600681af0426470c00c400d83c606bc109800d00020114a1e803905c20004019829107c500e603e81af000200fc65c876d0f7215dc0038047007237ec72d84a50771011e0d7807d000200fc65c876d0e9e001c0d783e7023e0c4c13f8f78808b001c0d7884c801b00040f180410d0e36a4a1e8045006a004c3638ff10c2600341c1404180fa06bc8e08cb90ed6204c00380431762056c2fb82e31d92018431785cc8073001c1844033800e051a00ec00702a50036a1e868700ca22ec03a80970821001e01c8007035e134a003c007009200e400381af00660a7c04e826b11b60894006801d278900ce01c8007035e00040198311098202b404e8041276e00ec0318050807306bc02380388093186401a4047835e08641098019007b0c4469c82290b2609aa01ac965003e08b2019c055067900360d78457057e02d415188e305f20fa48924007835e001c0198103001a0824179807e801b00d414f8035001a001c1368d5b01560da40614035800e003401a81af13fa34146ad8018806b001c01e8001035e0bd4104803514c217dc056403d801a001c0d789fd0426073c01e93c50d2e0592019c007000200ca006c09d000206bc006800704261e74452403d835e0bd40588198806700f401982a305e6013c878400d835e086404e400780020034003943d0c32) (ReplayFast.packedGroup 4 0x32940048217002e003c00f8415081e006c320401f994a0024546897502aa104a00bc005000e085c65281b50012099418085a500dd005600486412712190c0a880130c2e22ea002c007002a001465280ca800b001c0028009002e001c1328005002a329400484151b2a0f8c4a6805505ca010403181f30d921b0c11b4015800e32940038005041a005413681b5001203042508023011a007c02f835706b201041478024804700240098083007600a4023401f8942002400f80470092131c01d401f806e018c1084015800e00140048015002f017c1c28028802b001c652800704ca00141068323002a004c4c04015801208ec00b803f0072005404482930102217c41f862f04ea03c44624015801200e41b3844509da45940288083005100160038ca5000a01ec41c4005800e085c0d981b500f2016c4ba939d1fea0bfc2cd84bd011605ec00a826d023a007c0d680050062019200fc007042e01e417f8975036a016c0d9859b02f6005401a811d273a12f4546826d0012007c0418022806b01b436d402381460414246401f811a023a00ac07912ea104c29d939d097e0bfc2cd84bd01162a341744007800e00d400f800784e208641098015000d007e1388219042601144ba8413287a001a004c0090676007a003c00104e2084c01e8ab52a2e))) (q (ReplayFast.packedGroup 3 0x19c35e88390056007c026400b800a02b4042871b001600240f8800f003a00cc2fd804b014a00b4a768021148d003e0028052800f009c000c001000e0014025802e800f0004003800524fe019c004807900aa09940f8805300d607741514007800200240028dbd0172029a002c001000a001c652800f00261054207801b1b51004e2228007002a09b4007820d064600146528627036606d400480170026020c08c803b008e015c020806102aa02641e380590825005e0078da9000900560028007001e0e5c1068ca5036606d40048265060249ec02e8415002a002493d8ca50112004c29f8c0900861442007c005000e) (q (ReplayFast.packedGroup 1 0x240f8800f0066040c025800d005a0354051400b800a021403380ad00160004003804b01c6021c0348c1e80030004002942b002249fc97b800903e2) (ReplayFast.packedGroup 0 0x64002800924fe0004003804b000600b4132837901850026002800b0562)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35659 : (runProg 6 (evenMask 217) (s35659,get4 s35659 0) p35659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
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
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h36 h68 h70 h76 h88 h90 h96 h100 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35659 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7219,(R u1 Z4 1)⟩,⟨Z985,Z4880,Z985,Z985⟩,⟨Z1911,Z5857,Z1911,Z1911⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6738 u68 68),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z273 u38 38),Z4128,(R Z7367 u116 116),(R Z273 u38 38)⟩,⟨Z1171,Z5179,Z1171,Z1171⟩,⟨Z2108,(R Z6052 u70 70),Z2108,Z2108⟩,⟨(R u108 Z3107 108),(R Z6835 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4356,Z7648,(R u108 (R u76 Z604 76) 108)⟩,⟨(R u26 Z1314 26),Z5323,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2367,Z6256,Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R Z6937 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4712,(R Z7773 u116 116),(R u79 Z755 79)⟩,⟨(R u26 Z1519 26),Z5497,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2550 49),(R Z6562 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,(R Z7105 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z7244,(R u65 Z27 65)⟩,⟨Z1048,Z4896,Z1048,Z1048⟩,⟨Z1993,Z5915,Z1993,Z1993⟩,⟨(R u113 Z2956 113),(R Z6760 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4184,(R Z7450 u116 116),(R u24 Z365 24)⟩,⟨(R u24 Z1192 24),Z5207,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2146,(R Z6100 u70 70),Z2146,Z2146⟩,⟨(R u127 Z3163 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4484,Z7684,(R u79 Z660 79)⟩,⟨Z1393,Z5362,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6336,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6982 u70 70),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4767,(R (R Z7815 u116 116) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5637 u106 106),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u36 Z2663 36),Z6616,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3596,Z7127,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,Z7271,(R u1 Z44 1)⟩,⟨(R u24 Z1079 24),Z5070,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2028,(R Z5982 u68 68),Z2028,Z2028⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6781 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4244,Z7577,(R u65 Z437 65)⟩,⟨Z1273,Z5255,Z1273,Z1273⟩,⟨Z2235,(R Z6158 u116 116),Z2235,Z2235⟩,⟨Z3210,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3210,Z3210⟩⟩,⟨⟨Z710,Z4632,(R Z7709 u116 116),Z710⟩,⟨Z1452,Z5408,Z1452,Z1452⟩,⟨(R u108 Z2498 108),(R Z6440 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3351,(R Z7021 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R Z915 u90 90),Z4791,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1770 36),(R Z5820 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2750 u118 118),(R Z6668 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3665,Z7152,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4018,Z7321,(R u36 Z160 36)⟩,⟨Z1095,Z5100,Z1095,Z1095⟩,⟨Z2064,(R Z6015 u68 68),Z2064,Z2064⟩,⟨(R u127 Z3062 127),(R Z6817 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4300,(R Z7610 u118 118),(R u15 Z525 15)⟩,⟨(R u26 Z1296 26),Z5303,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2341,Z6200,Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z6904 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4674,Z7740,(R u15 Z735 15)⟩,⟨Z1496,Z5451,Z1496,Z1496⟩,⟨(R u113 Z2533 113),(R Z6522 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,Z7046,Z3458,Z3458⟩⟩,⟨⟨Z969,Z4812,Z969,Z969⟩,⟨(R u36 Z1828 36),(R Z5840 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2840 127),(R (R Z6714 u68 68) u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3719,Z7178,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3769,(R Z7225 u118 118),(R u1 Z8 1)⟩,⟨(R u24 Z989 24),(R Z4884 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 Z1955 102),Z5863,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6744 u68 68),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4142,Z7387,(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),Z5189,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,(R Z6062 u70 70),Z2125,Z2125⟩,⟨(R u108 Z3116 108),(R Z6839 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z618,Z4368,Z7653,Z618⟩,⟨(R Z1362 u31 31),Z5340,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2377,Z6280,Z2377,Z2377⟩,⟨(R u127 Z3262 127),(R Z6959 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4724,Z7781,(R u32 (R u15 Z761 15) 32)⟩,⟨Z1536,Z5502,Z1536,Z1536⟩,⟨(R u113 Z2577 113),Z6568,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3564,Z7111,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z7248,(R u65 Z31 65)⟩,⟨Z1057,Z4900,Z1057,Z1057⟩,⟨Z2004,(R (R Z5955 u68 68) u70 70),Z2004,Z2004⟩,⟨Z2966,(R Z6764 u68 68),Z2966,Z2966⟩⟩,⟨⟨Z375,Z4192,(R Z7465 u116 116),Z375⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5216,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2156,Z6112,Z2156,Z2156⟩,⟨Z3175,(R (R Z6861 u68 68) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z689,Z4492,Z7688,Z689⟩,⟨(R u32 Z1399 32),Z5394,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6344 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6991 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4772,Z7829,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5646,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2667 36),(R Z6622 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3616,Z7131,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,Z7277,(R u65 Z71 65)⟩,⟨Z1083,Z5075,Z1083,Z1083⟩,⟨(R u36 Z2036 36),(R Z5991 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3018,(R Z6785 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4262,(R Z7585 u116 116),(R u65 Z447 65)⟩,⟨(R Z1282 u90 90),Z5288,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6164 u118 118),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3219,(R Z6888 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R Z719 u70 70),Z4640,(R Z7720 u116 116),(R Z719 u70 70)⟩,⟨(R Z1470 u31 31),Z5413,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2513 49),Z6452,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3372,(R (R Z7031 u70 70) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z941,Z4796,Z941,Z941⟩,⟨Z1809,Z5824,Z1809,Z1809⟩,⟨Z2775,(R Z6692 u116 116),Z2775,Z2775⟩,⟨Z3680,Z7157,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4026,(R Z7341 u118 118),(R u1 Z201 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5131 u106 106),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u102 Z2071 102),(R (R Z6020 u68 68) u116 116),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3073,(R Z6821 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4308,(R Z7627 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1300 26),Z5307,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2345,Z6220,Z2345,Z2345⟩,⟨(R u63 Z3242 63),(R Z6908 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4681,(R Z7751 u116 116),(R u79 Z743 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5484,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2537 113),Z6534,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z7051 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z973,Z4835,Z973,Z973⟩,⟨(R u36 Z1837 36),(R Z5845 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2849 127),(R (R Z6720 u68 68) u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,(R Z7185 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,Z7231,(R u65 Z19 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4888 u106 106),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5867,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u49 Z2932 49),(R Z6748 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4162 u106 106),Z7412,(R u79 Z335 79)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5196,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R Z2133 u106 106),(R Z6070 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3128 63),(R Z6844 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4442 u106 106),Z7659,(R u79 Z645 79)⟩,⟨Z1369,Z5348,Z1369,Z1369⟩,⟨Z2384,Z6292,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R (R Z6968 u70 70) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4752,(R Z7791 u116 116),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5506,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z6590 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3574,(R Z7116 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,Z7256,(R u1 Z36 1)⟩,⟨Z1070,Z5057,Z1070,Z1070⟩,⟨Z2010,(R Z5962 u68 68),Z2010,Z2010⟩,⟨Z2979,(R Z6769 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4224,(R Z7483 u116 116),(R (R Z403 u70 70) u88 88)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5221,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R Z2162 u44 44),Z6128,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3195,(R (R Z6867 u68 68) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z694,Z4504,Z7693,Z694⟩,⟨(R u26 Z1409 26),(R Z5398 u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2475 u44 44),Z6407,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3317,(R (R Z6998 u70 70) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z887,Z4779,Z7839,Z887⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5689 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6642 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,Z7136,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3986,(R Z7287 u116 116),(R u1 Z92 1)⟩,⟨(R u24 Z1087 24),Z5085,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2040,(R Z5996 u68 68),Z2040,Z2040⟩,⟨(R u63 Z3037 63),(R Z6806 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,Z4282,Z7590,Z455⟩,⟨Z1287,(R Z5293 u106 106),Z1287,Z1287⟩,⟨Z2300,Z6176,Z2300,Z2300⟩,⟨Z3226,(R Z6894 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R Z723 u70 70),(R Z4652 u106 106),(R Z7731 u116 116),(R Z723 u70 70)⟩,⟨Z1480,Z5417,Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z6472,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R (R Z7036 u70 70) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z950,Z4801,Z950,Z950⟩,⟨(R Z1814 u100 100),Z5828,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2779 u38 38),(R (R Z6702 u116 116) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3697,(R Z7167 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R Z7351 u118 118),(R u65 Z237 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z5165 u106 106),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2083,(R Z6027 u68 68),Z2083,Z2083⟩,⟨(R Z3092 u44 44),(R (R Z6826 u68 68) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4322,Z7633,(R u79 Z551 79)⟩,⟨(R u26 Z1304 26),Z5311,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2351,(R Z6228 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R (R Z6915 u70 70) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4690,(R Z7756 u116 116),(R u79 Z747 79)⟩,⟨(R u26 Z1506 26),(R Z5488 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2542 49),Z6540,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z7065 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u24 Z977 24),Z4843,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1892 u38 38),(R Z5849 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R (R (R Z6728 u68 68) u70 70) u116 116),Z2859,Z2859⟩,⟨Z3741,Z7193,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7237,(R u65 Z23 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z4892,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z1978,Z5883,Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R Z6753 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4170,(R Z7442 u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1188 24),Z5203,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2142,(R (R Z6090 u70 70) u116 116),Z2142,Z2142⟩,⟨(R u127 Z3152 127),(R Z6848 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4456,(R Z7671 u118 118),(R u79 Z656 79)⟩,⟨Z1388,(R Z5356 u106 106),Z1388,Z1388⟩,⟨(R u102 Z2394 102),Z6312,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),(R Z6975 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4761 u106 106),(R Z7796 u118 118),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5633 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6596 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,Z7121,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R Z7263 u118 118),(R u1 Z40 1)⟩,⟨Z1075,(R Z5066 u106 106),Z1075,Z1075⟩,⟨Z2019,(R Z5968 u68 68),Z2019,Z2019⟩,⟨Z2992,(R Z6775 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4240,Z7571,(R u1 Z414 1)⟩,⟨Z1235,Z5243,Z1235,Z1235⟩,⟨(R u108 Z2217 108),Z6140,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3200,(R Z6873 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z703,(R Z4622 u106 106),Z7699,Z703⟩,⟨(R u76 Z1430 76),(R Z5402 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2479 u44 44),Z6416,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3324,(R (R Z7007 u70 70) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z911 u90 90),Z4783,(R Z7850 u116 116),(R Z911 u90 90)⟩,⟨(R Z1737 u38 38),Z5702,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2739 113),Z6660,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7144,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R Z7291 u116 116),(R u65 Z129 65)⟩,⟨(R u24 Z1091 24),Z5090,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2050,(R Z6004 u68 68),Z2050,Z2050⟩,⟨(R u127 Z3051 127),(R Z6811 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4290,Z7601,(R u76 Z486 76)⟩,⟨(R u26 Z1292 26),(R Z5297 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2319,Z6192,Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4661 u106 106),Z7735,(R u15 Z730 15)⟩,⟨Z1491,Z5441,Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z6488 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,Z7042,Z3451,Z3451⟩⟩,⟨⟨Z964,Z4808,Z964,Z964⟩,⟨(R u36 Z1821 36),Z5834,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2823 63),(R Z6707 u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3708,(R Z7172 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z261,Z4044,Z7356,Z261⟩,⟨(R u24 Z1135 24),(R Z5174 u106 106),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2095,(R Z6038 u70 70),Z2095,Z2095⟩,⟨(R Z3096 u44 44),(R Z6830 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 Z594 76),Z4348,Z7642,(R u76 Z594 76)⟩,⟨(R u26 Z1308 26),Z5319,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2358,Z6246,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4700,Z7765,(R u79 Z751 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5492 u106 106),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2546 49),Z6556,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3519,Z7097,Z3519,Z3519⟩⟩,⟨⟨(R u24 Z981 24),Z4848,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1900 102),Z5853,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u24 Z2874 24),(R Z6732 u68 68),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3758,Z7215,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7220,(R u1 Z5 1)⟩,⟨Z986,Z4881,Z986,Z986⟩,⟨Z1923,Z5858,Z1923,Z1923⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6739 u68 68),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z300,Z4132,(R Z7374 u116 116),Z300⟩,⟨Z1174,Z5183,Z1174,Z1174⟩,⟨Z2109,(R Z6056 u70 70),Z2109,Z2109⟩,⟨(R u108 Z3109 108),(R (R Z6836 u68 68) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4358,(R Z7649 u116 116),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1341,Z5324,Z1341,Z1341⟩,⟨(R Z2369 u38 38),Z6260,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3259 127),(R Z6939 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4716,Z7776,(R u79 Z757 79)⟩,⟨Z1520,Z5498,Z1520,Z1520⟩,⟨(R u49 Z2551 49),(R Z6563 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3546,Z7107,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7245 u116 116),(R u65 Z28 65)⟩,⟨Z1051,Z4897,Z1051,Z1051⟩,⟨Z1999,Z5931,Z1999,Z1999⟩,⟨(R u113 Z2958 113),(R (R Z6761 u68 68) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z4186,Z7452,Z366⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5210,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2153,Z6104,Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R (R Z6854 u68 68) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R Z4486 u106 106),(R (R Z7685 u116 116) u118 118),Z669⟩,⟨Z1394,(R Z5390 u106 106),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6338 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6984 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4768,(R Z7816 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5639,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u36 Z2664 36),(R Z6618 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3613,Z7128,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,Z7274,(R u1 Z45 1)⟩,⟨(R u24 Z1080 24),Z5071,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2029,(R Z5984 u68 68),Z2029,Z2029⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6782 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4246,Z7578,(R u65 Z440 65)⟩,⟨Z1274,Z5256,Z1274,Z1274⟩,⟨Z2241,(R Z6159 u116 116),Z2241,Z2241⟩,⟨Z3213,(R (R Z6882 u68 68) u116 116),Z3213,Z3213⟩⟩,⟨⟨Z713,Z4634,(R Z7715 u116 116),Z713⟩,⟨Z1465,Z5409,Z1465,Z1465⟩,⟨Z2504,(R Z6443 u118 118),Z2504,Z2504⟩,⟨Z3352,(R Z7023 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z917,(R Z4792 u106 106),Z917,Z917⟩,⟨(R u36 Z1771 36),(R Z5821 u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2755,Z6672,Z2755,Z2755⟩,⟨Z3666,Z7154,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4020,(R Z7329 u116 116),(R Z162 u12 12)⟩,⟨Z1096,Z5101,Z1096,Z1096⟩,⟨Z2065,(R Z6016 u68 68),Z2065,Z2065⟩,⟨(R u127 Z3063 127),(R Z6818 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4302,Z7611,(R u15 Z530 15)⟩,⟨(R u26 Z1297 26),Z5304,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2342,Z6204,Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z6905 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4676,(R Z7745 u116 116),(R u15 Z737 15)⟩,⟨Z1497,Z5452,Z1497,Z1497⟩,⟨(R u113 Z2534 113),(R Z6524 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z7047,Z3460,Z3460⟩⟩,⟨⟨Z970,(R Z4831 u106 106),Z970,Z970⟩,⟨(R u36 Z1830 36),(R Z5842 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2841 127),(R (R Z6715 u68 68) u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3721,Z7180,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,Z7226,(R u1 Z12 1)⟩,⟨Z990,(R Z4885 u106 106),Z990,Z990⟩,⟨(R u102 Z1961 102),Z5864,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2912,(R (R Z6745 u68 68) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z4144,(R Z7392 u116 116),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),Z5190,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2128,(R Z6063 u70 70),Z2128,Z2128⟩,⟨(R Z3119 u116 116),(R Z6840 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4422,Z7654,(R u15 Z621 15)⟩,⟨(R Z1363 u31 31),Z5344,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2378,(R Z6282 u116 116),Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z6960 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4728,Z7783,(R u15 Z762 15)⟩,⟨Z1546,Z5503,Z1546,Z1546⟩,⟨(R (R Z2593 u116 116) u118 118),Z6570,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3566,Z7112,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,Z7250,(R u65 Z32 65)⟩,⟨Z1058,Z4901,Z1058,Z1058⟩,⟨Z2006,(R (R Z5956 u68 68) u70 70),Z2006,Z2006⟩,⟨Z2976,(R Z6766 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z4196,(R Z7471 u116 116),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5218,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2157 u44 44),Z6120,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3177,(R Z6862 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z690,Z4494,Z7689,Z690⟩,⟨(R u32 Z1401 32),Z5395,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6348,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R Z6992 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4776,(R Z7831 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5647,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,(R Z6624 u118 118),Z2669,Z2669⟩,⟨Z3618,Z7133,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3978,Z7279,(R (R Z87 u68 68) u70 70)⟩,⟨Z1084,Z5076,Z1084,Z1084⟩,⟨(R u36 Z2037 36),(R Z5992 u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3023 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4264,(R Z7586 u118 118),(R u65 Z449 65)⟩,⟨(R Z1283 u90 90),Z5289,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6168,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3222,(R Z6889 u70 70),Z3222,Z3222⟩⟩,⟨⟨Z720,Z4644,Z7722,Z720⟩,⟨(R Z1471 u31 31),Z5414,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2514 49),Z6456,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3373,(R Z7033 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z943,Z4797,Z943,Z943⟩,⟨Z1810,Z5825,Z1810,Z1810⟩,⟨(R Z2776 u38 38),(R Z6695 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3683,Z7159,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,Z7343,(R u1 Z213 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z5135,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u102 Z2072 102),(R (R Z6022 u68 68) u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3075,(R Z6822 u68 68),Z3075,Z3075⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4310,(R (R Z7630 u116 116) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1301 26),Z5308,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2347,(R Z6222 u116 116),Z2347,Z2347⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6910 u70 70),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4682,(R Z7752 u118 118),(R u79 Z744 79)⟩,⟨(R u32 Z1502 32),Z5485,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2538 113),Z6535,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,Z7052,Z3491,Z3491⟩⟩,⟨⟨Z974,Z4836,Z974,Z974⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5846 u106 106),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u127 Z2850 127),(R (R Z6721 u68 68) u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R Z7186 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7234,(R u65 Z20 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4889,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5869,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6749 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4164 u106 106),(R Z7432 u118 118),(R u79 Z340 79)⟩,⟨(R u24 Z1185 24),Z5200,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2134 u106 106),(R Z6072 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3139 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4444 u106 106),Z7666,(R u79 Z646 79)⟩,⟨Z1370,Z5349,Z1370,Z1370⟩,⟨(R u102 Z2388 102),Z6300,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3267 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4753,Z7793,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1550 u96 96),Z5507,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2632 113),(R Z6591 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,Z7117,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,Z7258,(R u1 Z37 1)⟩,⟨Z1071,Z5058,Z1071,Z1071⟩,⟨Z2013,(R Z5963 u68 68),Z2013,Z2013⟩,⟨(R u26 Z2981 26),(R Z6771 u68 68),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4228 u106 106),(R (R Z7486 u116 116) u118 118),(R (R Z404 u68 68) u88 88)⟩,⟨(R u24 Z1201 24),Z5239,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2210 u44 44),Z6130,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3196,(R Z6868 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z695,Z4508,(R Z7694 u116 116),Z695⟩,⟨(R u32 Z1412 32),(R Z5399 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2476 u44 44),Z6408,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3319,(R (R Z6999 u70 70) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z902,Z4780,(R (R Z7840 u116 116) u118 118),Z902⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5690 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),(R Z6644 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3633,Z7138,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3988,(R Z7288 u118 118),(R u65 Z126 65)⟩,⟨(R u24 Z1088 24),Z5086,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u36 Z2047 36),(R Z5998 u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3045 127),(R Z6807 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,Z4284,Z7593,Z459⟩,⟨(R u26 Z1289 26),(R Z5294 u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2302,Z6184,Z2302,Z2302⟩,⟨(R Z3227 u118 118),(R Z6895 u70 70),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4656 u106 106),(R Z7732 u118 118),(R u15 Z726 15)⟩,⟨Z1481,Z5431,Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R Z6482 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z7037,Z3395,Z3395⟩⟩,⟨⟨Z951,Z4805,Z951,Z951⟩,⟨(R Z1815 u100 100),Z5831,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,(R (R Z6703 u116 116) u118 118),Z2806,Z2806⟩,⟨Z3701,Z7169,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,Z7352,(R u65 Z238 65)⟩,⟨Z1129,Z5166,Z1129,Z1129⟩,⟨Z2084,(R Z6028 u68 68),Z2084,Z2084⟩,⟨Z3093,(R (R Z6827 u68 68) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),Z4324,Z7634,(R u79 Z555 79)⟩,⟨(R u26 Z1305 26),Z5312,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2352,Z6232,Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R Z6916 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4692,Z7758,(R u79 Z748 79)⟩,⟨(R u26 Z1507 26),(R Z5489 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2543 49),Z6544,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,Z7067,Z3500,Z3500⟩⟩,⟨⟨Z978,Z4845,Z978,Z978⟩,⟨(R Z1894 u38 38),(R Z5850 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2866 24),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3745,Z7195,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7238,(R u65 Z24 65)⟩,⟨Z1023,Z4893,Z1023,Z1023⟩,⟨Z1980,Z5903,Z1980,Z1980⟩,⟨(R u113 Z2952 113),(R Z6754 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4172,Z7443,(R u79 Z346 79)⟩,⟨(R u24 Z1189 24),Z5204,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2143,(R (R Z6092 u70 70) u116 116),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R Z6849 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4460,Z7672,(R u79 Z657 79)⟩,⟨Z1389,Z5359,Z1389,Z1389⟩,⟨(R Z2397 u106 106),Z6314,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6979 u70 70) u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4764,Z7802,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5634 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6600,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,Z7124,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,Z7264,(R u1 Z41 1)⟩,⟨Z1076,Z5067,Z1076,Z1076⟩,⟨Z2024,(R Z5970 u68 68),Z2024,Z2024⟩,⟨Z3002,(R (R Z6776 u68 68) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),Z4241,Z7574,(R u1 Z415 1)⟩,⟨(R u26 Z1236 26),Z5244,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2218 108),Z6144,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3201,(R (R Z6878 u68 68) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z704,(R Z4624 u106 106),Z7701,Z704⟩,⟨(R u76 Z1440 76),Z5403,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u108 Z2491 108),Z6436,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3325,(R (R Z7013 u70 70) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z912 u90 90),Z4784,(R Z7851 u118 118),(R Z912 u90 90)⟩,⟨(R u102 Z1757 102),(R Z5817 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2743 113),(R Z6663 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z7146,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R Z7292 u118 118),(R u65 Z130 65)⟩,⟨(R u24 Z1092 24),(R Z5095 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 Z2058 102),(R Z6007 u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3056 127),(R Z6814 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4292,(R Z7602 u116 116),(R u76 Z496 76)⟩,⟨(R u26 Z1293 26),Z5299,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2326,Z6194,Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R Z6900 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4664 u106 106),Z7737,(R u15 Z731 15)⟩,⟨Z1492,Z5442,Z1492,Z1492⟩,⟨(R u113 Z2530 113),Z6490,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,Z7043,Z3452,Z3452⟩⟩,⟨⟨Z965,Z4809,Z965,Z965⟩,⟨(R u36 Z1822 36),Z5835,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2826 63),(R Z6708 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3710,Z7175,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4046,(R Z7359 u116 116),(R Z270 u38 38)⟩,⟨(R Z1155 u31 31),(R Z5175 u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2096,(R Z6040 u70 70),Z2096,Z2096⟩,⟨(R Z3097 u44 44),(R Z6831 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4352,Z7643,(R u108 (R u76 Z595 76) 108)⟩,⟨(R u26 Z1310 26),(R Z5320 u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2360,Z6248,Z2360,Z2360⟩,⟨(R u127 Z3255 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4704,(R (R Z7766 u116 116) u118 118),(R u79 Z752 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5493 u106 106),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2547 49),(R Z6558 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,Z7098,Z3524,Z3524⟩⟩,⟨⟨(R u24 Z982 24),(R Z4876 u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1901 102),Z5854,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u24 Z2875 24),(R Z6735 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3759,Z7216,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,Z7223,(R u1 Z6 1)⟩,⟨(R u24 Z987 24),Z4882,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1951 102),Z5859,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6741 u68 68),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z4138,(R Z7380 u116 116),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z5186,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R Z6059 u70 70),Z2121,Z2121⟩,⟨Z3110,(R (R Z6837 u68 68) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4360,(R Z7650 u118 118),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1343,Z5325,Z1343,Z1343⟩,⟨(R Z2374 u38 38),Z6262,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3260 127),(R (R Z6943 u70 70) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,Z4718,Z7778,Z758⟩,⟨Z1534,Z5499,Z1534,Z1534⟩,⟨(R u113 Z2575 113),(R Z6564 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3547,Z7108,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R Z7246 u118 118),(R u65 Z29 65)⟩,⟨Z1052,Z4898,Z1052,Z1052⟩,⟨Z2001,Z5939,Z2001,Z2001⟩,⟨Z2961,(R (R Z6762 u68 68) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u24 Z369 24),Z4188,(R Z7458 u116 116),(R u24 Z369 24)⟩,⟨(R u24 Z1194 24),Z5214,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2154,Z6106,Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R Z6855 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R Z4488 u106 106),(R Z7686 u116 116),Z671⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5392,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6340 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z6989 u70 70) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4769,(R Z7817 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1659,Z5640,Z1659,Z1659⟩,⟨Z2665,(R Z6619 u116 116),Z2665,Z2665⟩,⟨Z3614,Z7129,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R Z7275 u116 116),(R u65 Z69 65)⟩,⟨Z1081,Z5072,Z1081,Z1081⟩,⟨Z2030,(R Z5987 u68 68),Z2030,Z2030⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6783 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4254,Z7581,(R u65 Z441 65)⟩,⟨Z1277,Z5257,Z1277,Z1277⟩,⟨(R u108 Z2274 108),(R Z6160 u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3215,(R (R Z6883 u68 68) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z716,Z4636,(R Z7716 u118 118),Z716⟩,⟨(R Z1468 u31 31),Z5411,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2509 49),(R Z6444 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,(R (R Z7024 u70 70) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z939,Z4793,Z939,Z939⟩,⟨Z1783,(R Z5822 u106 106),Z1783,Z1783⟩,⟨Z2762,(R Z6690 u116 116),Z2762,Z2762⟩,⟨Z3668,(R Z7155 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,(R Z4022 u106 106),Z7339,Z194⟩,⟨Z1107,(R Z5120 u106 106),Z1107,Z1107⟩,⟨Z2066,(R (R Z6018 u68 68) u116 116),Z2066,Z2066⟩,⟨Z3068,(R Z6819 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),Z4304,(R Z7615 u116 116),(R u15 Z531 15)⟩,⟨(R u26 Z1298 26),Z5305,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2343,Z6208,Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z6906 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4678,(R Z7746 u118 118),(R (R u15 Z741 15) u31 31)⟩,⟨Z1499,Z5453,Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R Z6527 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,Z7049,Z3465,Z3465⟩⟩,⟨⟨(R u24 Z971 24),Z4832,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u36 Z1831 36),(R Z5843 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2846 127),(R (R Z6716 u68 68) u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3722,Z7181,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3774,Z7227,(R u1 Z15 1)⟩,⟨Z998,(R Z4886 u106 106),Z998,Z998⟩,⟨(R (R u102 Z1971 102) u118 118),Z5865,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u49 Z2920 49),(R (R Z6746 u68 68) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4158,(R (R Z7395 u116 116) u118 118),(R u79 Z331 79)⟩,⟨Z1181,Z5193,Z1181,Z1181⟩,⟨(R Z2130 u106 106),(R Z6064 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R Z6841 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4438,Z7656,(R u15 Z622 15)⟩,⟨(R Z1364 u31 31),(R Z5345 u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u102 Z2382 102),(R Z6286 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,(R Z6961 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4732,(R Z7784 u116 116),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5504,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2594,Z6576,Z2594,Z2594⟩,⟨Z3570,Z7114,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7254 u116 116),(R u65 Z34 65)⟩,⟨Z1063,Z4902,Z1063,Z1063⟩,⟨Z2007,(R Z5959 u68 68),Z2007,Z2007⟩,⟨Z2977,(R Z6767 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z4204,(R Z7472 u118 118),(R (R Z401 u68 68) u70 70)⟩,⟨(R u24 Z1198 24),Z5219,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2158 u44 44),Z6124,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3185,(R Z6865 u68 68),Z3185,Z3185⟩⟩,⟨⟨Z691,Z4500,Z7690,Z691⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5396,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6402,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6994 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4777 u106 106),(R Z7832 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5650,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6632,Z2700,Z2700⟩,⟨Z3619,(R Z7134 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3980,(R Z7280 u116 116),Z88⟩,⟨Z1085,Z5083,Z1085,Z1085⟩,⟨Z2038,(R Z5994 u68 68),Z2038,Z2038⟩,⟨(R u63 Z3024 63),(R (R Z6791 u68 68) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4266,Z7587,(R u65 Z450 65)⟩,⟨(R Z1285 u90 90),Z5290,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z6170,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R Z3224 u118 118),(R Z6890 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z721 u70 70),Z4648,(R Z7727 u116 116),(R Z721 u70 70)⟩,⟨Z1478,Z5415,Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6460,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z948,Z4798,Z948,Z948⟩,⟨(R Z1812 u100 100),Z5826,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2777 u38 38),(R Z6696 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3684,(R Z7160 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4030,Z7349,(R u65 Z232 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5136,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2076,(R (R Z6023 u68 68) u118 118),Z2076,Z2076⟩,⟨Z3082,(R Z6823 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4312,(R Z7631 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1302 26),Z5309,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2348,(R Z6223 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z6913 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4684,Z7753,(R u79 Z745 79)⟩,⟨(R u32 Z1503 32),Z5486,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2540 113),Z6536,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,Z7058,Z3495,Z3495⟩⟩,⟨⟨(R u24 Z975 24),Z4837,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1871,(R Z5847 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R (R Z6722 u68 68) u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3737,Z7187,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R Z7235 u116 116),(R u65 Z21 65)⟩,⟨(R (R Z1020 u68 68) u116 116),Z4890,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5870,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6751 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4166,Z7434,(R u79 Z341 79)⟩,⟨(R u24 Z1186 24),(R Z5201 u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2135,(R Z6080 u70 70),Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R (R Z6846 u68 68) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4450,Z7669,(R u79 Z647 79)⟩,⟨Z1371,Z5350,Z1371,Z1371⟩,⟨(R u102 Z2389 102),Z6304,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6971 u70 70),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4755,(R (R Z7794 u116 116) u118 118),(R u79 Z786 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5508,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6592 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,Z7118,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7261,(R u1 Z38 1)⟩,⟨Z1072,Z5061,Z1072,Z1072⟩,⟨Z2015,(R Z5964 u68 68),Z2015,Z2015⟩,⟨(R u26 Z2984 26),(R Z6772 u68 68),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),Z4232,(R Z7487 u116 116),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5240 u106 106),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R Z2212 u44 44),Z6132,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3197,(R Z6870 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z696,Z4510,(R Z7695 u118 118),Z696⟩,⟨(R u76 Z1428 76),(R Z5400 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2477 u44 44),Z6410,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,(R Z7000 u70 70),Z3320,Z3320⟩⟩,⟨⟨Z903,Z4781,(R Z7841 u116 116),Z903⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5692 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6646 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,Z7139,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,Z7289,(R u65 Z127 65)⟩,⟨(R u24 Z1089 24),Z5087,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u36 Z2048 36),(R Z5999 u68 68),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3049 127),(R Z6808 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4286 u106 106),(R Z7594 u116 116),(R u26 Z478 26)⟩,⟨(R u26 Z1290 26),(R Z5295 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2303,Z6186,Z2303,Z2303⟩,⟨(R Z3228 u118 118),(R Z6897 u70 70),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4658 u106 106),Z7733,(R u15 Z727 15)⟩,⟨Z1482,Z5439,Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R Z6483 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,Z7040,Z3417,Z3417⟩⟩,⟨⟨Z952,(R Z4806 u106 106),Z952,Z952⟩,⟨Z1817,Z5832,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R (R Z6704 u116 116) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,(R (R Z7170 u116 116) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4038,Z7353,(R u65 Z239 65)⟩,⟨(R u24 Z1130 24),(R Z5172 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2089,(R Z6032 u70 70),Z2089,Z2089⟩,⟨(R Z3094 u44 44),(R Z6828 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4340,(R Z7640 u116 116),(R u79 Z556 79)⟩,⟨(R u26 Z1306 26),Z5314,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2354,Z6234,Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z6920 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4694,(R Z7763 u116 116),(R u79 Z749 79)⟩,⟨Z1510,(R Z5490 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z6546,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3501,Z7095,Z3501,Z3501⟩⟩,⟨⟨Z979,Z4846,Z979,Z979⟩,⟨(R Z1896 u38 38),(R Z5851 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,(R (R Z6730 u68 68) u70 70),Z2871,Z2871⟩,⟨Z3746,(R Z7199 u116 116),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,Z7239,(R u65 Z25 65)⟩,⟨Z1025,Z4894,Z1025,Z1025⟩,⟨Z1989,Z5907,Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z6755 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z4176,Z7444,Z349⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5205,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2144,(R (R Z6094 u70 70) u118 118),Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R Z6850 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4468,Z7677,(R u79 Z658 79)⟩,⟨Z1390,Z5360,Z1390,Z1390⟩,⟨Z2401,Z6316,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4765,(R Z7812 u116 116),(R u79 Z793 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5635 u106 106),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2645 u116 116),Z6602,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3593,(R Z7125 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R Z7269 u116 116),(R u1 Z42 1)⟩,⟨(R u24 Z1077 24),Z5068,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2025,(R Z5978 u68 68),Z2025,Z2025⟩,⟨(R Z3012 u106 106),(R (R Z6777 u68 68) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4242,(R Z7575 u116 116),(R u1 Z426 1)⟩,⟨(R u26 Z1238 26),Z5245,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 Z2223 108),Z6148,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3203,(R (R Z6879 u68 68) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z707,Z4628,(R Z7702 u116 116),Z707⟩,⟨(R (R Z1442 u90 90) u96 96),Z5404,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 Z2492 108),(R Z6438 u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3326,(R (R Z7019 u70 70) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z913,Z4786,(R (R Z7852 u116 116) u118 118),Z913⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5818 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2744 113),(R Z6664 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3656,(R Z7149 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4002,Z7296,(R Z139 u68 68)⟩,⟨Z1093,Z5098,Z1093,Z1093⟩,⟨(R u102 Z2059 102),(R Z6008 u68 68),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3057 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4294,Z7604,(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1294 26),Z5300,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2327,Z6196,Z2327,Z2327⟩,⟨(R u63 Z3234 63),(R Z6901 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4668 u106 106),(R Z7738 u116 116),(R u15 Z732 15)⟩,⟨Z1494,Z5448,Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z6492,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,Z7044,Z3455,Z3455⟩⟩,⟨⟨Z966,Z4810,Z966,Z966⟩,⟨(R u36 Z1824 36),(R Z5838 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2834 127),(R Z6712 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3716,Z7176,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4048,(R Z7360 u118 118),(R Z271 u38 38)⟩,⟨Z1167,(R Z5176 u106 106),Z1167,Z1167⟩,⟨Z2104,(R Z6042 u70 70),Z2104,Z2104⟩,⟨(R u108 Z3100 108),(R Z6832 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4353,Z7645,(R u108 (R u76 Z601 76) 108)⟩,⟨(R u26 Z1311 26),Z5321,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2361,Z6250,Z2361,Z2361⟩,⟨(R u127 Z3256 127),(R Z6934 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4708,(R Z7767 u116 116),(R u79 Z753 79)⟩,⟨(R u32 Z1514 32),Z5495,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2548 49),(R Z6559 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3525,Z7100,Z3525,Z3525⟩⟩,⟨⟨(R u24 Z983 24),Z4877,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u102 Z1906 102),Z5855,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u24 Z2878 24),(R Z6736 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3760,Z7217,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R Z7224 u116 116),(R u1 Z7 1)⟩,⟨(R u24 Z988 24),(R Z4883 u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1952 102),Z5860,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6742 u68 68),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R Z7385 u116 116),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z5187,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2122,(R Z6060 u70 70),Z2122,Z2122⟩,⟨(R u108 Z3113 108),(R Z6838 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4364,Z7651,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1355,Z5326,Z1355,Z1355⟩,⟨(R u102 Z2376 102),Z6278,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3261 127),(R (R Z6944 u70 70) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4720,(R Z7779 u116 116),(R u15 Z760 15)⟩,⟨Z1535,Z5500,Z1535,Z1535⟩,⟨(R u113 Z2576 113),Z6566,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3563,Z7110,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,Z7247,(R u65 Z30 65)⟩,⟨Z1053,Z4899,Z1053,Z1053⟩,⟨Z2002,(R (R Z5954 u68 68) u70 70),Z2002,Z2002⟩,⟨Z2965,(R Z6763 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z372 24),Z4190,(R Z7459 u118 118),(R u24 Z372 24)⟩,⟨(R u24 Z1195 24),(R Z5215 u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2155,Z6108,Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,Z4490,(R Z7687 u118 118),Z688⟩,⟨(R u26 Z1398 26),Z5393,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6342 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z6990 u70 70) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4771,(R Z7827 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5643,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2666 36),(R Z6620 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3615,Z7130,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3946 u106 106),(R Z7276 u118 118),(R u65 Z70 65)⟩,⟨Z1082,Z5073,Z1082,Z1082⟩,⟨(R u36 Z2035 36),(R Z5990 u68 68),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6784 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4256,Z7584,(R u65 Z446 65)⟩,⟨Z1280,(R Z5285 u106 106),Z1280,Z1280⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6163 u118 118),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3216,(R Z6884 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R Z718 u70 70),Z4638,Z7717,(R Z718 u70 70)⟩,⟨(R Z1469 u31 31),Z5412,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,(R Z7026 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z940,Z4795,Z940,Z940⟩,⟨Z1808,Z5823,Z1808,Z1808⟩,⟨(R Z2774 u38 38),(R Z6691 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3670,(R Z7156 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4024 u106 106),(R Z7340 u116 116),(R u1 Z200 1)⟩,⟨(R (R Z1123 u70 70) u88 88),Z5126,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u102 Z2070 102),(R (R Z6019 u68 68) u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3071,(R Z6820 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4306,Z7617,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1299 26),Z5306,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2344,Z6212,Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R Z6907 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4680,Z7747,(R u79 Z742 79)⟩,⟨Z1500,(R Z5481 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6532,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R Z7050 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z972,Z4834,Z972,Z972⟩,⟨(R u36 Z1834 36),(R Z5844 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2847 127),(R (R Z6719 u68 68) u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3724,Z7184,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,Z7228,(R u1 Z18 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4887 u106 106),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5866,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u49 Z2921 49),(R Z6747 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4160,(R Z7396 u116 116),(R u79 Z334 79)⟩,⟨(R u24 Z1183 24),Z5195,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2131 u106 106),(R Z6068 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3127 63),(R Z6842 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4440,(R Z7657 u116 116),(R u15 Z634 15)⟩,⟨(R Z1366 u31 31),Z5347,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u102 Z2383 102),Z6290,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),(R Z6964 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4751,Z7786,(R u15 Z767 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5505,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,(R Z7115 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R Z7255 u118 118),Z35⟩,⟨Z1064,Z4903,Z1064,Z1064⟩,⟨Z2009,(R Z5960 u68 68),Z2009,Z2009⟩,⟨(R u26 Z2978 26),(R Z6768 u68 68),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),Z4208,(R Z7476 u116 116),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5220,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R Z2159 u44 44),Z6127,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3194,(R (R Z6866 u68 68) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z693,Z4502,Z7691,Z693⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5397 u106 106),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2454,Z6404,Z2454,Z2454⟩,⟨(R Z3316 u96 96),(R Z6995 u70 70),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z864,Z4778,(R Z7837 u116 116),Z864⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6640,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R Z7135 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,Z7282,(R u1 Z91 1)⟩,⟨Z1086,Z5084,Z1086,Z1086⟩,⟨Z2039,(R Z5995 u68 68),Z2039,Z2039⟩,⟨(R u63 Z3025 63),(R Z6792 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4268,Z7588,(R u65 Z452 65)⟩,⟨(R Z1286 u90 90),(R Z5292 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,Z6172,Z2295,Z2295⟩,⟨(R Z3225 u118 118),(R Z6891 u70 70),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4650 u106 106),(R (R Z7730 u116 116) u118 118),(R Z722 u70 70)⟩,⟨Z1479,Z5416,Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z6468,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R Z7035 u70 70) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z949,Z4800,Z949,Z949⟩,⟨(R Z1813 u100 100),Z5827,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2778 u38 38),Z6700,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3686,Z7162,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R Z7350 u116 116),(R u65 Z233 65)⟩,⟨(R (R Z1127 u70 70) u118 118),Z5137,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨(R Z2081 u100 100),(R (R Z6024 u68 68) u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3086,(R Z6825 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4320,(R Z7632 u118 118),(R u79 Z550 79)⟩,⟨(R u26 Z1303 26),Z5310,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2349,(R Z6224 u116 116),Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R (R Z6914 u70 70) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4688,Z7755,(R u79 Z746 79)⟩,⟨(R u32 Z1504 32),Z5487,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2541,Z6538,Z2541,Z2541⟩,⟨Z3496,Z7062,Z3496,Z3496⟩⟩,⟨⟨(R u24 Z976 24),(R Z4842 u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1885,(R Z5848 u106 106),Z1885,Z1885⟩,⟨Z2855,(R (R Z6727 u68 68) u70 70),Z2855,Z2855⟩,⟨Z3739,Z7191,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R Z7236 u118 118),(R u65 Z22 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z4891,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6752 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4168,(R Z7441 u116 116),(R u79 Z343 79)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5202,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2141,(R Z6088 u70 70),Z2141,Z2141⟩,⟨(R u127 Z3151 127),(R Z6847 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4452,(R Z7670 u116 116),(R u79 Z648 79)⟩,⟨Z1382,Z5355,Z1382,Z1382⟩,⟨Z2390,Z6310,Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R Z6972 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4756,(R Z7795 u116 116),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5628,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6594 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,Z7120,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R Z7262 u116 116),(R u1 Z39 1)⟩,⟨Z1074,Z5065,Z1074,Z1074⟩,⟨Z2016,(R Z5966 u68 68),Z2016,Z2016⟩,⟨Z2986,(R Z6773 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z406,Z4236,Z7567,Z406⟩,⟨(R u24 Z1205 24),Z5241,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2214 u44 44),Z6136,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3198,(R (R Z6871 u68 68) u116 116),Z3198,Z3198⟩⟩,⟨⟨Z697,Z4512,Z7696,Z697⟩,⟨Z1429,(R Z5401 u106 106),Z1429,Z1429⟩,⟨Z2478,Z6412,Z2478,Z2478⟩,⟨Z3321,(R (R Z7006 u70 70) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z906,Z4782,(R (R Z7849 u116 116) u118 118),Z906⟩,⟨Z1712,Z5694,Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R Z6648 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R Z7142 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R (R Z7290 u116 116) u118 118),(R u65 Z128 65)⟩,⟨(R u24 Z1090 24),Z5089,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u36 Z2049 36),(R Z6000 u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3050 127),(R Z6809 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4288 u106 106),Z7596,(R Z481 u12 12)⟩,⟨(R u26 Z1291 26),(R Z5296 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2318,Z6188,Z2318,Z2318⟩,⟨(R Z3229 u118 118),(R (R Z6898 u70 70) u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4660 u106 106),Z7734,(R u15 Z728 15)⟩,⟨Z1490,Z5440,Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z6484 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,Z7041,Z3420,Z3420⟩⟩,⟨⟨Z960,Z4807,Z960,Z960⟩,⟨(R u36 Z1819 36),Z5833,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2815 63),(R Z6706 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3707,(R Z7171 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z258,Z4040,Z7355,Z258⟩,⟨(R u24 Z1133 24),(R Z5173 u106 106),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2090,(R Z6036 u70 70),Z2090,Z2090⟩,⟨(R Z3095 u44 44),(R Z6829 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4344 u106 106),(R Z7641 u118 118),(R u79 Z557 79)⟩,⟨(R u26 Z1307 26),Z5315,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2355,Z6242,Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z6921 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4696,(R Z7764 u118 118),(R u79 Z750 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5491 u106 106),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u49 Z2545 49),Z6548,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,Z7096,Z3517,Z3517⟩⟩,⟨⟨Z980,Z4847,Z980,Z980⟩,⟨(R u102 Z1899 102),(R Z5852 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u24 Z2872 24),(R Z6731 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3756,(R Z7200 u118 118),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,Z7241,(R u65 Z26 65)⟩,⟨Z1046,Z4895,Z1046,Z1046⟩,⟨Z1990,Z5911,Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R Z6757 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4180,Z7446,Z353⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5206,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2145,(R (R Z6096 u70 70) u118 118),Z2145,Z2145⟩,⟨(R u127 Z3162 127),(R Z6852 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4482,(R Z7682 u116 116),(R u79 Z659 79)⟩,⟨Z1392,Z5361,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6322,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6981 u70 70),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4766,Z7814,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5636 u106 106),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u36 Z2653 36),Z6608,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3595,(R Z7126 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R Z7270 u118 118),(R u1 Z43 1)⟩,⟨(R u24 Z1078 24),Z5069,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2027,(R Z5980 u68 68),Z2027,Z2027⟩,⟨(R Z3013 u90 90),(R Z6778 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4243,(R Z7576 u118 118),(R u65 Z434 65)⟩,⟨Z1248,Z5254,Z1248,Z1248⟩,⟨(R u108 Z2224 108),Z6156,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3209,(R Z6880 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z709,Z4630,Z7704,Z709⟩,⟨Z1447,Z5405,Z1447,Z1447⟩,⟨(R u108 Z2497 108),(R Z6439 u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3327,(R (R Z7020 u70 70) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z914 u90 90),Z4787,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1765,(R Z5819 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z6667 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z7151,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4004,(R Z7304 u116 116),(R u36 Z157 36)⟩,⟨Z1094,Z5099,Z1094,Z1094⟩,⟨(R u102 Z2060 102),(R Z6014 u68 68),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3061 127),(R (R Z6816 u68 68) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4298,(R Z7609 u116 116),Z512⟩,⟨(R u26 Z1295 26),Z5301,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2329,Z6198,Z2329,Z2329⟩,⟨(R u63 Z3235 63),(R Z6902 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4672 u106 106),(R Z7739 u118 118),(R u15 Z734 15)⟩,⟨Z1495,Z5450,Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z6494,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z7045,Z3456,Z3456⟩⟩,⟨⟨Z967,Z4811,Z967,Z967⟩,⟨(R u36 Z1825 36),(R Z5839 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2837 127),(R (R Z6713 u68 68) u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3718,Z7177,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4126,Z7361,(R Z272 u38 38)⟩,⟨Z1168,(R Z5177 u106 106),Z1168,Z1168⟩,⟨Z2107,(R Z6044 u70 70),Z2107,Z2107⟩,⟨Z3101,(R Z6833 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z603 76),Z4355,Z7646,(R u76 Z603 76)⟩,⟨(R u26 Z1313 26),Z5322,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2364,Z6254,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z6935 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4710,(R Z7768 u118 118),(R u79 Z754 79)⟩,⟨(R u32 Z1516 32),Z5496,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2549 49),(R Z6560 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R Z7104 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z984,Z4879,Z984,Z984⟩,⟨(R u102 Z1907 102),Z5856,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6737 u68 68),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3761,Z7218,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35659 ok35659)

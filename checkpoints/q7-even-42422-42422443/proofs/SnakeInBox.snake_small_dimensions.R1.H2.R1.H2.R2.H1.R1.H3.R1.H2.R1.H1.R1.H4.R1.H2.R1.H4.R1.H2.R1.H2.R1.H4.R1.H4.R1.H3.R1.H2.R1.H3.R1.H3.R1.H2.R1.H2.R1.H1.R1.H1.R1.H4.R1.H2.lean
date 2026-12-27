import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s31191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 7969885242734605287460) (lf 57349)) (node (lf 11745419399) (lf 9150566924451595370512) (lf 11745419399) (lf 11745419399)) (node (lf 1053962173196812426) (lf 9150666047623862812768) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 1062970465587028060) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 107214061027372) (lf 7453331383668640809016) (lf 11476885643)) (node (lf 131954281660560) (lf 1116992771199516716) (lf 131954281660560) (lf 131954281660560)) (node (lf 46734814781461) (lf 972882532268441612) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708208312) (lf 6936642381429482881036) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1237139) (lf 113263121031246) (lf 1237139) (lf 1237139)) (node (lf 136902151184567) (lf 1117002670965456950) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057755) (lf 990896932388569124) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 8707754992490189996044) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 927820693310373904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 981902379933450326) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 945859282216828988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 7969876226739257507860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3539327) (lf 6936741474914936373286) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 8855220867485170778140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 761869) (lf 81370235961352) (lf 761869) (lf 761869)) (node (lf 17248952557) (lf 747678904554258440) (lf 17248952557) (lf 17248952557))) (node (node (lf 85771571798148) (lf 136352529055788) (lf 8117513249515194957880) (lf 85771571798148)) (node (lf 3825623077) (lf 1135012667535654956) (lf 3825623077) (lf 3825623077)) (node (lf 135804250415303) (lf 1004403881905946644) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 7453223273088327909388) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808402580) (lf 1080977171206242382) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916399583387) (lf 9298023806540972556346) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 1004413778718703654) (lf 68725718556701) (lf 68725718556701)) (node (lf 9482761497348356702400) (lf 6936714443421567451156) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564833) (lf 9297942718657935556624) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 1008919572671791182) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1004418178778546244) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1062930883168501780) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 927831143100301328) (lf 8707691958588081111082) (lf 11074183301)) (node (lf 59926403915789) (lf 109961632448540) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998018190) (lf 122609103093768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1024121) (lf 972867685371379720) (lf 1024121) (lf 1024121))) (node (node (lf 7600842263877932630150) (lf 837769597188259894) (lf 7969939299124273365052) (lf 7600842263877932630150)) (node (lf 499749) (lf 131948912214060) (lf 499749) (lf 499749)) (node (lf 12691900407449987498068) (lf 990873288258060308) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1153060609606910140) (lf 7453250294686092181516) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698111123) (lf 1008926174237950042) (lf 14698111123) (lf 14698111123)) (node (lf 4094124061) (lf 1117002671636545600) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 860288695843356722) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 6567806583544469602324) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 864770298930003984) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 9298276019115222040654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098148) (lf 1004421477447696454) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3277139) (lf 765702103586127908) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188959098322862084) (lf 878297595318222876) (lf 7231952437086679138354) (lf 1188959098322862084)) (node (lf 11745419407) (lf 8855401011470265925660) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 860285394758287372) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 990895278289027080) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1008908582051905594) (lf 990899677141106756) (lf 12013723795)) (node (lf 135802102669463) (lf 109962840408110) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 846766896274964516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 828739304229896204) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 6420169578360718196752) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472891) (lf 9150593972437638709312) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 1062972119552196658) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 7231952420594004721684) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 8855364976076177129488) (lf 1351843) (lf 1351843)) (node (lf 13490503876) (lf 8265123247394833252438) (lf 13490503876) (lf 13490503876)) (node (lf 7584194667) (lf 1062960569982378058) (lf 7584194667) (lf 7584194667)) (node (lf 3490145) (lf 828752498369429540) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 8117477209723059650596) (lf 1138821)) (node (lf 8486322024707295297670) (lf 9298167898639304491024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 893003) (lf 105012756471820) (lf 893003) (lf 893003)) (node (lf 16175194343) (lf 129757338239080) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 102259078152236) (lf 8707709980683172020280) (lf 1155085)) (node (lf 3959840787) (lf 981886979388424236) (lf 3959840787) (lf 3959840787)) (node (lf 5973385285) (lf 1004423672578670604) (lf 5973385285) (lf 5973385285)) (node (lf 8389615707) (lf 7748299120674179547148) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 117661167542358) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 1008906378532257846) (lf 1581241) (lf 1581241)) (node (lf 51133398294557) (lf 90166933577764) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 8707773006888699510796) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615890572) (lf 1080943082922672144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288241696) (lf 1008926176720978010) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 990896933999181884) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 7453376399873705295892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 102265520676922) (lf 7231952430489609371686) (lf 1409359877)) (node (lf 1053944579064422562) (lf 900822190524940316) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315431437) (lf 122606552645640) (lf 7315431437) (lf 7315431437)) (node (lf 942131) (lf 846758097832804360) (lf 942131) (lf 942131))) (node (node (lf 3154239499) (lf 864786796906020910) (lf 8707854095871248138296) (lf 3154239499)) (node (lf 4094058517) (lf 123158724870188) (lf 4094058517) (lf 4094058517)) (node (lf 118211661586583) (lf 882786897200971796) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389501021) (lf 738667311682322444) (lf 8389501021) (lf 8389501021))) (node (node (lf 118759605141652) (lf 119857706909780) (lf 118759605141652) (lf 118759605141652)) (node (lf 138001260044443) (lf 1008908577555513402) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766813) (lf 1062940778773078054) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 7748371182666264117268) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 8043600150440423374864) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 8043744299713359953998) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1004423676336767044) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 7453232293481722200100) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 981891930814890000) (lf 7969840210036866383914) (lf 1105927)) (node (lf 11068532865973856059404) (lf 1135017067730141212) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 647185) (lf 12818645000) (lf 647185) (lf 647185)) (node (lf 1024085) (lf 1062942977795899400) (lf 1024085) (lf 1024085))) (node (node (lf 10035172900632860393480) (lf 107214598209590) (lf 1062952873401057340) (lf 10035172900632860393480)) (node (lf 1499191) (lf 1117010363385823276) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 122605479460884) (lf 15101272279) (lf 15101272279)) (node (lf 1153060608667254972) (lf 765688909446594572) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8043618171440365453450) (lf 1135026963804553306) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 8855365002464456196160) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 882803389875388466) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 765693307493105684) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 9150449830861283524624) (lf 12953329821) (lf 12953329821)) (node (lf 113812943986823) (lf 1117010363385823316) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 1062958370959122502) (lf 7181262891) (lf 7181262891)) (node (lf 3490135) (lf 7231925407792333471780) (lf 3490135) (lf 3490135)))) (node (node (node (lf 145136608681988) (lf 864780749122306076) (lf 828760194950823986) (lf 145136608681988)) (node (lf 131403384971431) (lf 8855446047466539712540) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 860290892316508172) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 972885277557686280) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 109964250579008) (lf 8707773038774536716358) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 981880382318870574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 1004410480049553444) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 7453331359479384997900) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 7600761199080276983824) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551351550138) (lf 9298276011418640646208) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990885) (lf 882806688410271800) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 7969822183543728963604) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 981863889644453904) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8855446079352376918102) (lf 1663051) (lf 1663051)) (node (lf 68726792429613) (lf 990907373118521426) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195235) (lf 7453331372673524531236) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 8117513238520078680100) (lf 1138823)) (node (lf 1515685) (lf 837755296490553372) (lf 1515685) (lf 1515685)) (node (lf 5033730061) (lf 105015977697340) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 828739301008310280) (lf 16040911055) (lf 16040911055))) (node (node (lf 3020136461) (lf 10939433004) (lf 8117450199120411656248) (lf 3020136461)) (node (lf 133603213631667) (lf 109964048203820) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820693) (lf 1062926485121916940) (lf 6241820693) (lf 6241820693)) (node (lf 8255135803) (lf 8707529812508821061644) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 131954818441328) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 9150548930943806783542) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 860285396503117862) (lf 6510321749) (lf 6510321749)) (node (lf 17249050849) (lf 8707836057283482812428) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 7084333429808762830864) (lf 778273) (lf 778273)) (node (lf 141300197728441) (lf 1080987069293920352) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1062952873400983612) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 7969939277134040809492) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 783715955024183312) (lf 7748515307749944885286) (lf 2483134469)) (node (lf 33538124898341) (lf 900825489059872796) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731143) (lf 105015708942344) (lf 7449731143) (lf 7449731143)) (node (lf 16846315731) (lf 990873288056143880) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 95668451049518) (lf 7969876248729490063420) (lf 9731956871)) (node (lf 417813) (lf 113255335444524) (lf 417813) (lf 417813)) (node (lf 9076798002144061571222) (lf 909808494965243924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067180253) (lf 6936723446222775697420) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107144219) (lf 131954482479188) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 9298167921729048674362) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520860) (lf 1004403883382341674) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 8707601874500905631764) (lf 3318163) (lf 3318163))) (node (node (lf 1826967) (lf 7084387473004291375120) (lf 1826967) (lf 1826967)) (node (lf 125357748953282) (lf 8265123242996786741326) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781959) (lf 1062957277017636932) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 6789167521225479897124) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 1008913528579162128) (lf 8707746001783609655338) (lf 4764803079)) (node (lf 61026049810471) (lf 8855364982673246896156) (lf 61026049810471) (lf 61026049810471)) (node (lf 925793) (lf 129757338238984) (lf 925793) (lf 925793)) (node (lf 8121147447) (lf 846777889042399240) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 8707773037675025088580) (lf 1204243)) (node (lf 65424633159703) (lf 1080987063388209196) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 1004393987374891044) (lf 136904298930377) (lf 136904298930377)) (node (lf 974943) (lf 8117369110137863028748) (lf 974943) (lf 974943))) (node (node (lf 51131384569877) (lf 1080987068958376032) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 1008911876090396736) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474265) (lf 909824987639660594) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178789) (lf 7231925398996240449556) (lf 3178789) (lf 3178789))) (node (node (lf 1843361) (lf 981894679593959440) (lf 1843361) (lf 1843361)) (node (lf 8486466157489772093634) (lf 1117012562409111636) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 972888576562495562) (lf 15906726059) (lf 15906726059)) (node (lf 3293529) (lf 8117369123332002562084) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2885902347) (lf 981874339434151964) (lf 7969840214434912895026) (lf 2885902347)) (node (lf 1433745) (lf 9298239962830412316700) (lf 1433745) (lf 1433745)) (node (lf 1089990970752647314) (lf 882782499154460684) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121032761) (lf 972892974139195400) (lf 8121032761) (lf 8121032761))) (node (node (lf 5704491029) (lf 107215269298240) (lf 1062960569982451786) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 9150593962542034059310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 909832139095752740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 8707709956493916209164) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638221) (lf 8855139796094808195088) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551351550108) (lf 1080977173689270350) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990887) (lf 1004418177973239864) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 7231970434992514236436) (lf 3457327) (lf 3457327))) (node (node (lf 125355399856260) (lf 1134986279256752144) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033081278475) (lf 9298239994716249522262) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 1062972121699680338) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211625) (lf 8707709969688055742500) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 8707836070477622345764) (lf 1204363)) (node (lf 58827026571307) (lf 1008892084880769052) (lf 58827026571307) (lf 58827026571307)) (node (lf 761925) (lf 129755190755423) (lf 761925) (lf 761925)) (node (lf 1974385) (lf 990868890009567240) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 123156241842220) (lf 7969903268128231079992) (lf 702640716170477700)) (node (lf 1089971177395601554) (lf 981890277923356716) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215052822) (lf 1004392886789505044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 6789140486433576091660) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416458901) (lf 963883583041880142) (lf 12416458901) (lf 12416458901)) (node (lf 94905178124558541550600218) (lf 900825491073138746) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 1004406082137194534) (lf 6510321693) (lf 6510321693)) (node (lf 17249018049) (lf 6125057704176870785044) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 8043564121643404345360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 1135039060915486832) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676933) (lf 909834889686761540) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 8117540251321749930004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 8117369126630537445418) (lf 4630814725)) (node (lf 59927477723179) (lf 8855301932278463594524) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 122608700391432) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121114709) (lf 828752495148040200) (lf 8121114709) (lf 8121114709))) (node (node (lf 13892706443) (lf 1080959579020197934) (lf 8707755018878469062716) (lf 13892706443)) (node (lf 3825508373) (lf 1135020364117164076) (lf 3825508373) (lf 3825508373)) (node (lf 53332287348821) (lf 1004418175557320724) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224653501) (lf 6789167508031340363788) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537361547) (lf 981902377450422358) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 927851487286640704) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 990896932791222314) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 7231871355800711905300) (lf 3293449) (lf 3293449))) (node (node (lf 2214830097) (lf 9150422809263519252496) (lf 2214830097) (lf 2214830097)) (node (lf 125357547602052) (lf 9150593980134220103758) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860044900) (lf 909835982755938374) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244369) (lf 7453250307880231714852) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 1116999919636250640) (lf 8707836073776157229098) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 1080949679992766492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271053890732048) (lf 738667311078342668) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16712130775) (lf 990893079265738760) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 8707809066472044118084) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1135039055815114796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867454570696) (lf 1004400584444756004) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105591) (lf 7305739392490930634764) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 1135039058432458864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 8855401031261475225664) (lf 8389107757) (lf 8389107757)) (node (lf 9445746397716005191840) (lf 105015306682418) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326245) (lf 8117369114535909539860) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 1135017066924834832) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 1135030259721961556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 111063493050442) (lf 16846250155) (lf 16846250155)) (node (lf 3539291) (lf 7231952429390097743908) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11476770955) (lf 1080971123422527516) (lf 7969876243231931924530) (lf 11476770955)) (node (lf 1581201) (lf 837769590141796396) (lf 1581201) (lf 1581201)) (node (lf 51132995625029) (lf 909804096918732812) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775325369) (lf 6124985642184786214924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85771907383428) (lf 1080969474624847936) (lf 8707854110164899299410) (lf 85771907383428)) (node (lf 66524816023607) (lf 864791189650931766) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 945846088077295652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 882782499758440460) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 819734300642869264) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 123158724870228) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 882810542942093372) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 8117414150532183326740) (lf 3359031) (lf 3359031))) (node (node (lf 10847144912193109418018) (lf 9150548910053085855760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129206509461643) (lf 9298167939321234718810) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554573168874) (lf 1062968266563772504) (lf 138554573168874) (lf 138554573168874)) (node (lf 3244397) (lf 8117450188125295378468) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155655) (lf 3178869) (lf 8117459195324550135844) (lf 155655)) (node (lf 15503581351) (lf 9298140877041540218896) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478159274122) (lf 9298240000213807661152) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1062972122370768988) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 100066497314860) (lf 7748479288848530505784) (lf 13624369291)) (node (lf 1466419) (lf 864793387331960876) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 972854491702034444) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315055288) (lf 7231790286609372577804) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1237127) (lf 13422460963) (lf 1237127) (lf 1237127)) (node (lf 1515703) (lf 927841584434233398) (lf 1515703) (lf 1515703)) (node (lf 53332555816989) (lf 990882084351082532) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 7748542315054057996300) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 79170474704912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 1008923977697722454) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1004418178241675324) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 8117450179329202356244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 89620667195420) (lf 8707628905994274553894) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 7084369465202851627036) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 892941) (lf 122605478772744) (lf 892941) (lf 892941)) (node (lf 140753663541484) (lf 765693303332175880) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 138549404860460) (lf 8117540271112959230008) (lf 1171471)) (node (lf 3825623061) (lf 13422460972) (lf 3825623061) (lf 3825623061)) (node (lf 119311441649815) (lf 846758100181942292) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 7748371178268217606156) (lf 16846119099) (lf 16846119099))) (node (node (lf 118757994446996) (lf 1080977173353726030) (lf 118757994446996) (lf 118757994446996)) (node (lf 138001394393259) (lf 1135017069743407162) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369885) (lf 1004418176765280294) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 7231862348601457147924) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 7084369458605781860368) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 1080977167783460942) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 972885278027612228) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 6272640672762163413028) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 89619862028304) (lf 7231970447087142141994) (lf 13221666949)) (node (lf 59927477723149) (lf 981894680399265820) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 122609640030216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 991333) (lf 990882084149297160) (lf 991333) (lf 991333))) (node (node (lf 1187857) (lf 864791194952532022) (lf 8117540273311982485564) (lf 1187857)) (node (lf 499733) (lf 136347495596076) (lf 499733) (lf 499733)) (node (lf 1549304248956297302) (lf 1004423673115541524) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153060609606779068) (lf 7748398199865981878284) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550627467) (lf 1008926176385433690) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 1135017070146060352) (lf 8389107771) (lf 8389107771)) (node (lf 1843423) (lf 1004403883919212594) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 6789167512429386874900) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 8043645186436697161744) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 981902372551442516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 990900776048754758) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 8707628904894762926116) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1188959098322862084) (lf 819744752848519196) (lf 7305739413381651562546) (lf 1188959098322862084)) (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 801717705861644300) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1062952873400696840) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1080966176089964602) (lf 8707854102468317904964) (lf 14161207443)) (node (lf 100617327796375) (lf 1117002670428586030) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 1004406082002976804) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 8707691942095406694412) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 6862891436130552741904) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021021) (lf 9298167925027583557696) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 860290895269298232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 7305739396888977145876) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 9150512881256066826256) (lf 1368227) (lf 1368227)) (node (lf 118760746303684) (lf 8855419057754612645974) (lf 118760746303684) (lf 118760746303684)) (node (lf 8389533805) (lf 1062972121162809418) (lf 8389533805) (lf 8389533805)) (node (lf 3514795) (lf 8707691955289546227748) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 909817291662245924) (lf 1204357)) (node (lf 1368229) (lf 9150666003643397701648) (lf 1368229) (lf 1368229)) (node (lf 614413) (lf 122606687084582) (lf 614413) (lf 614413)) (node (lf 16175194319) (lf 666609712007053320) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 105564055535660) (lf 7453367412465659838520) (lf 24740957921293)) (node (lf 32439284424723) (lf 1008908577555300396) (lf 32439284424723) (lf 32439284424723)) (node (lf 5973385237) (lf 105012756545548) (lf 5973385237) (lf 5973385237)) (node (lf 8389615675) (lf 7969660049559096819724) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 119860190797914) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1080963973643927606) (lf 16711688377) (lf 16711688377)) (node (lf 8389369947) (lf 1062954526426628132) (lf 8389369947) (lf 8389369947)) (node (lf 8657838145) (lf 8117513225325939146764) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 1116971880478507024) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 1080983770759037018) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 990895278490615868) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 8707754996888236507156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 734172510832263184) (lf 7969822193439333613606) (lf 2483101701)) (node (lf 1053937981793255562) (lf 8264979100320919928860) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7315628045) (lf 122606686879752) (lf 7315628045) (lf 7315628045)) (node (lf 7718199347) (lf 882786895388639240) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239495) (lf 109962841055278) (lf 1062950674377801784) (lf 3154239495)) (node (lf 499763) (lf 131954818023468) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 1004410478975811604) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389500989) (lf 8707601870102859120652) (lf 8389500989) (lf 8389500989))) (node (node (lf 1269787) (lf 119859854393428) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 8265105217603160948794) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218653) (lf 1062972118746890278) (lf 139103322218653) (lf 139103322218653)) (node (lf 3252619) (lf 7969732111551181389844) (lf 3252619) (lf 3252619))) (node (node (lf 1826971) (lf 8264961079325340647440) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 8265105228598277226574) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 107764958167108) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 7969741127546529169444) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 1008885487810928656) (lf 8117414162626811232298) (lf 1006706695)) (node (lf 11068532865973856010252) (lf 927827290783072284) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7584096335) (lf 6980100104) (lf 7584096335) (lf 7584096335)) (node (lf 13724936103172049240148) (lf 828760191729549320) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 9731956877) (lf 981884785264377910) (lf 7969885260326791331908) (lf 9731956877)) (node (lf 31339772796967) (lf 1008926169741606956) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 1062930883168428052) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056879) (lf 8707628891700623392780) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 1080987063388209187) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 9150512907644345892928) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1004410480989077554) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 8707628896098669903892) (lf 3408159) (lf 3408159))) (node (node (lf 15100813469) (lf 9298023783451228373008) (lf 15100813469) (lf 15100813469)) (node (lf 127008023060679) (lf 1135024762163740756) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1062972120894373958) (lf 16040960235) (lf 16040960235)) (node (lf 3178841) (lf 7305712384087305895972) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 927848736091652124) (lf 8707691962986127622194) (lf 1138699)) (node (lf 131403384971407) (lf 9150593952646429409308) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970954113218) (lf 846753702135431180) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147497) (lf 1062957271447273480) (lf 8121147497) (lf 8121147497))) (node (node (lf 7748434236364146507923) (lf 927847087293972544) (lf 8117513259410799607882) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1008901980485746734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 891817740586237988) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 7969840193544191967244) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 702640712344371216) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 113263120121934) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 1004410481391730744) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 8117396136133673811988) (lf 3457325) (lf 3457325))) (node (node (lf 6778363941) (lf 1008885487811330064) (lf 6778363941) (lf 6778363941)) (node (lf 6107553867) (lf 9150593984532266614870) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 115455701016658) (lf 8389500973) (lf 8389500973)) (node (lf 3309923) (lf 7969840206738331500580) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 8707809048879858073636) (lf 1204359)) (node (lf 12349391012) (lf 864776894657429532) (lf 12349391012) (lf 12349391012)) (node (lf 7315628107) (lf 107764958093380) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 846753699786227720) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 13086916652) (lf 882806689014251576) (lf 86321394720907)) (node (lf 133603213598867) (lf 927847081589604396) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704818709) (lf 1062972117002059788) (lf 5704818709) (lf 5704818709)) (node (lf 16980599027) (lf 6125057699778824273932) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416376981) (lf 131954818703472) (lf 12416376981) (lf 12416376981)) (node (lf 33539064487979) (lf 9150593966940080570422) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 1004400584578973734) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050817) (lf 990868890815528972) (lf 17249050817) (lf 17249050817))) (node (node (lf 221207) (lf 900815592649768976) (lf 221207) (lf 221207)) (node (lf 12953559201) (lf 1117015866312949856) (lf 12953559201) (lf 12953559201)) (node (lf 827461) (lf 1062972120223285308) (lf 827461) (lf 827461)) (node (lf 3473729) (lf 8117513229723985657876) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 819744752043212816) (lf 8707836071577133973542) (lf 4630618117)) (node (lf 24741897609229) (lf 7600923335263932383260) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717255) (lf 122608163454984) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 1062930883167813640) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 107214061338670) (lf 8117450201319434911804) (lf 11745239183)) (node (lf 4094107685) (lf 1008919572671741996) (lf 4094107685) (lf 4094107685)) (node (lf 9076798002144061472918) (lf 1004413777510744084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067180221) (lf 7969741114352389636108) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959644179) (lf 136347495596067) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 9150666026733141884986) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 882810541734133802) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3350935) (lf 6272640663966070390804) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 837748701165731856) (lf 1564815) (lf 1564815)) (node (lf 109964384813188) (lf 9150566958536455831630) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781927) (lf 1062957271447494724) (lf 16577781927) (lf 16577781927)) (node (lf 3195211) (lf 6936741473815424745508) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 1080953530431176720) (lf 8707755008982864412714) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 9150512887853136592924) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 794641) (lf 666609717040283660) (lf 794641) (lf 794641)) (node (lf 7986667575) (lf 882806686598234120) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 7969939303522319876164) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 1117015860944044076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272265) (lf 860280998322323492) (lf 15101272265) (lf 15101272265)) (node (lf 909407) (lf 801717706465624076) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 1117015865977405536) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 1080969471202066496) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890961569) (lf 945860937054306354) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 7305712375291212873748) (lf 3195173) (lf 3195173))) (node (node (lf 15100813457) (lf 1008916277358231568) (lf 15100813457) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 1135026961187029076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 1004421477716131914) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 801730900605157412) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033517067) (lf 1008895937198424092) (lf 8117414167024857743410) (lf 5033517067)) (node (lf 1974447) (lf 9298275991627431346204) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 1004410478438940684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8120901689) (lf 1062968266563715080) (lf 8120901689) (lf 8120901689))) (node (node (lf 10182981046450943836164) (lf 981890282822516800) (lf 8117540285406610391122) (lf 10182981046450943836164)) (node (lf 1515577) (lf 9150666020136072118318) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 909817291058266148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1827007) (lf 7453367388276404027404) (lf 1827007) (lf 1827007))) (node (node (lf 121506840682637) (lf 9150287701274697891856) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 1117005970708299854) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1004423675531460664) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 7453331363877431509012) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 8043744265628499492880) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9298276023513268551766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 990910671653404760) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260777) (lf 7453367401470543560740) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 990882084955062308) (lf 1335435)) (node (lf 58827831877675) (lf 1080949679992438812) (lf 58827831877675) (lf 58827831877675)) (node (lf 892997) (lf 105012755791880) (lf 892997) (lf 892997)) (node (lf 7584194665) (lf 76972793364488) (lf 7584194665) (lf 7584194665))) (node (node (lf 79174300680324) (lf 123158389325868) (lf 8117477220718175928376) (lf 79174300680324)) (node (lf 1089973376418857106) (lf 1008911876090232876) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311441748167) (lf 860278798225293332) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 6936714439023520940044) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563942549) (lf 981897981551394894) (lf 14563942549) (lf 14563942549)) (node (lf 103916399648939) (lf 864793388674187322) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 882796792805621798) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 6272631656766815633428) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 8264925050528321617936) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 1135043458961997944) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 909834883244310596) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 8707836061681529323540) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 109962102702096) (lf 6936804527508742930474) (lf 10000375941)) (node (lf 59926403964941) (lf 9150449837458353291292) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 122608834625544) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 991347) (lf 846766893925957640) (lf 991347) (lf 991347))) (node (node (lf 11745222791) (lf 1080971124630487086) (lf 8117477222917199183932) (lf 11745222791)) (node (lf 466981) (lf 117653516222508) (lf 466981) (lf 466981)) (node (lf 66526426882133) (lf 972882532805312532) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224522429) (lf 6936741460621285212172) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550643867) (lf 1008923975214694486) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 109964048367680) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 1004423674591936554) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 7453232284685629177876) (lf 3326217) (lf 3326217))) (node (node (lf 4362346525) (lf 9297996761853464100880) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 9298167932724164952142) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 1004413780866187334) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260753) (lf 7748398213060121411620) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355901063) (lf 1134996725959720976) (lf 8707854088174666743850) (lf 13355901063)) (node (lf 11745452199) (lf 1116978477548601372) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1004392886252634124) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 1062950674377408520) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 102265520816186) (lf 8117540277710028996676) (lf 10403094675)) (node (lf 101717107957927) (lf 1135043453861691436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 860288694903832612) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 7453313345080875483148) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 1135043456478969976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 9150548936441364922432) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564941984) (lf 122607492726834) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162407) (lf 801722104512135188) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 927820693713305616) (lf 319523) (lf 319523)) (node (lf 119310502125765) (lf 1117024657037197396) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 111057654505546) (lf 15772246187) (lf 15772246187)) (node (lf 3318163) (lf 7453313358275015016484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 1116982328255512604) (lf 7969903264829696196658) (lf 13624254603)) (node (lf 1974465) (lf 864791188308672556) (lf 1974465) (lf 1974465)) (node (lf 6241820755) (lf 1004413776973873164) (lf 6241820755) (lf 6241820755)) (node (lf 141303956054201) (lf 6272559594774731063308) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237015) (lf 1080971125838446656) (lf 1062968266563846232) (lf 1237015)) (node (lf 8120705081) (lf 8265006136212335362102) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 1004418176631062564) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 8707745985290935238668) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730837) (lf 837748699420786704) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581247) (lf 131954818023508) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 882808887433527356) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 846758100785922068) (lf 3424567) (lf 3424567))) (node (node (lf 10847144907794593103878) (lf 9298122862643030704144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173398212802) (lf 9150666044325327929434) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 1062972122102333528) (lf 138554371817700) (lf 138554371817700)) (node (lf 3285391) (lf 882795693897973796) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 8707755005684329529380) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 8855446040869469945872) (lf 12282290311) (lf 12282290311)) (node (lf 614469) (lf 9298276029010826690656) (lf 614469) (lf 614469)) (node (lf 7449731119) (lf 129755190755432) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 100060054863916) (lf 7969840217733447778360) (lf 13624500363)) (node (lf 3959873587) (lf 109963645501484) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 1004421473555382284) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754200232120) (lf 7305577262904345001996) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1499287) (lf 13423108180) (lf 1499287) (lf 1499287)) (node (lf 16711622839) (lf 9298086854736732602422) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 1004423674189283364) (lf 6241869909) (lf 6241869909)) (node (lf 8658034753) (lf 8117477196528920117260) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939724) (lf 981863889644126224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806208975238779568160) (lf 1117010368754810966) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 972882535489667132) (lf 7315726437) (lf 7315726437)) (node (lf 3473723) (lf 882786897804951572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 10939293740) (lf 6789203551122010554406) (lf 1089541)) (node (lf 102816082649227) (lf 8855256896282189807644) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315628101) (lf 105014366601224) (lf 7315628101) (lf 7315628101)) (node (lf 1990771) (lf 801722100888010760) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 819750800632234030) (lf 972878681561825336) (lf 3154255887)) (node (lf 466995) (lf 117661166649388) (lf 466995) (lf 466995)) (node (lf 135804250415255) (lf 1004406080929234964) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298289549712696230074) (lf 7969732107153134878732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118759605059732) (lf 1117005970372755534) (lf 118759605059732) (lf 118759605059732)) (node (lf 102816351084699) (lf 8265069188806141919290) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 1004421475300212774) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 7305649324896429572116) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 819734302656217104) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 1117005965339295822) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1004421477313478724) (lf 7986815079) (lf 7986815079)) (node (lf 3162439) (lf 6567788577942053109796) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 107212048072720) (lf 7305757423382114566186) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 1008916278163537948) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 794703) (lf 118753631862792) (lf 794703) (lf 794703)) (node (lf 991317) (lf 1062939679260966920) (lf 991317) (lf 991317))) (node (node (lf 1140957193) (lf 109964250497078) (lf 8707836083671761879100) (lf 1140957193)) (node (lf 303125) (lf 138546787287084) (lf 303125) (lf 303125)) (node (lf 1549304248956297300) (lf 105013293416468) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 9445872513899808129212) (lf 7969759128750899150860) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 1080983768276009050) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 927847081992372288) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827035) (lf 1004406082942500914) (lf 1827035) (lf 1827035)) (node (lf 3490077) (lf 6936741465019331723284) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 8265006115321614434320) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 1008923970718318676) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 108858631249990) (lf 7315742795) (lf 7315742795)) (node (lf 3408215) (lf 6789203550022498926628) (lf 3408215) (lf 3408215)))) (node (node (node (lf 145136138895364) (lf 878301993364799516) (lf 7969822200036403380274) (lf 145136138895364)) (node (lf 16040452239) (lf 8855419025868775440412) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020455122562727954) (lf 1004400582834143244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 909834881834975240) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1116994973108994106) (lf 1062957271447568452) (lf 12013756563)) (node (lf 135801968418983) (lf 1135017068938100782) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 882810541331480612) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 7231970430594467725324) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 7084252365015470014480) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 9150666030031676768320) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892581) (lf 1004406083345154104) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 7453313349478921994260) (lf 3326251) (lf 3326251))) (node (node (lf 1400995) (lf 9298086833846011674640) (lf 1400995) (lf 1400995)) (node (lf 14497161414) (lf 9150566962934502342742) (lf 14497161414) (lf 14497161414)) (node (lf 68727060930605) (lf 972892974609006674) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539297) (lf 7231970443788607258660) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 8707773020082839044132) (lf 1335429)) (node (lf 12416508069) (lf 9298239956233342550032) (lf 12416508069) (lf 12416508069)) (node (lf 6241738821) (lf 105014769737770) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 738667307118723080) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946296333) (lf 13423108140) (lf 7748515317645549535288) (lf 1946296333)) (node (lf 63225878470707) (lf 1116994970222805036) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820741) (lf 76972794044428) (lf 6241820741) (lf 6241820741)) (node (lf 8255332411) (lf 8117234002149041668108) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159239) (lf 123158725419104) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 1116992771199762486) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 1062939679261450276) (lf 6241869853) (lf 6241869853)) (node (lf 17249050873) (lf 8117540246923703418892) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 1134986279256424464) (lf 270359) (lf 270359)) (node (lf 11806492703664705568800) (lf 1117012567778066522) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 893029) (lf 1004423675799896124) (lf 893029) (lf 893029)) (node (lf 3375425) (lf 909808495569223700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 878287698908119056) (lf 7231970444888118886438) (lf 4630585349)) (node (lf 1053944578863022218) (lf 9150422815860589019164) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 105014769303560) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 909808493555515400) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 927837191689322542) (lf 7453367414664683094076) (lf 5301985295)) (node (lf 3422855189) (lf 136352864600108) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002144061571270) (lf 891794096455729172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389369917) (lf 6272640659568023879692) (lf 8389369917) (lf 8389369917))) (node (node (lf 1946378251) (lf 123156241842260) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 8855446063959214129210) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295962) (lf 860285396771553322) (lf 138553499295962) (lf 138553499295962)) (node (lf 3285391) (lf 8117306064141126238228) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 8855256889685120040976) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 9150548944137946316878) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 107759119622212) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 8707610890496253411364) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 1008895936393117712) (lf 846770195413827626) (lf 1543577607)) (node (lf 1433647) (lf 8043708243428550230044) (lf 1433647) (lf 1433647)) (node (lf 6510206993) (lf 129755190755336) (lf 6510206993) (lf 6510206993)) (node (lf 2023543) (lf 846774590507466760) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1008913531129298998) (lf 8117477227315245695044) (lf 10805715085)) (node (lf 30239992635415) (lf 1117012562409111596) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 1062972117538930708) (lf 14564384969) (lf 14564384969)) (node (lf 1007727) (lf 6789203536828359393292) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 1080987066810892384) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575901) (lf 9298086860234290741312) (lf 4362575901) (lf 4362575901)) (node (lf 6510321753) (lf 891817741525762098) (lf 6510321753) (lf 6510321753)) (node (lf 3440927) (lf 6789203541226405904404) (lf 3440927) (lf 3440927))) (node (node (lf 1319057) (lf 927851484065415184) (lf 1319057) (lf 1319057)) (node (lf 118210990497927) (lf 1008926169741606996) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846266603) (lf 945866978798223434) (lf 16846266603) (lf 16846266603)) (node (lf 3211609) (lf 7453286336677250744356) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2885787659) (lf 107212853379100) (lf 7231970451485188653106) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 9298167905236374257692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 1004406080392364044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440295481) (lf 945866977925742600) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220629) (lf 927848738507571264) (lf 990902975675990090) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1080959575597416494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 891802892548751396) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 8117414146134136815628) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638229) (lf 8043483056850111528976) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 963883583377424462) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 1004411580903374904) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 828743702276407316) (lf 3359023) (lf 3359023))) (node (node (lf 10773348923200854310916) (lf 1080943082922999824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7181295691) (lf 9298167937122211463254) (lf 7181295691) (lf 7181295691)) (node (lf 110016824881924623630630956) (lf 122609640210514) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342691) (lf 8117414159328276348964) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 8117540260117842952228) (lf 1335431)) (node (lf 1400875) (lf 109961632120860) (lf 1400875) (lf 1400875)) (node (lf 6241738765) (lf 122608834625599) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 882782497342062600) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 117658683621420) (lf 8707746009480191049784) (lf 86321394720901)) (node (lf 837769598262853778) (lf 105558753935404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 860277698713649172) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 6272631652368769122316) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563860629) (lf 136352865214584) (lf 14563860629) (lf 14563860629)) (node (lf 67623924949035) (lf 9298167919530025418806) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 1004403883113906214) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018097) (lf 8707854071681992327180) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 7600842263873569800208) (lf 221199) (lf 221199)) (node (lf 17248559293) (lf 1135030264822464608) (lf 17248559293) (lf 17248559293)) (node (lf 827429) (lf 891820484734795844) (lf 827429) (lf 827429)) (node (lf 3506497) (lf 945837292588253204) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 837759150552727568) (lf 6789203553321033809962) (lf 2483200005)) (node (lf 59926403964965) (lf 864776895999770652) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 107764957872136) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 765702099425329160) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 1008901984982138926) (lf 882808888037507132) (lf 13892722831)) (node (lf 4094107669) (lf 1080977167783411756) (lf 4094107669) (lf 4094107669)) (node (lf 9076798001593970114710) (lf 945860935041040404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 8707610877302113878028) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 136352529055828) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 9298239979323086733370) (lf 1548349) (lf 1548349)) (node (lf 138553297944732) (lf 882798991828877354) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178761) (lf 6567788569145960087572) (lf 3178761) (lf 3178761))) (node (node (lf 1826959) (lf 8043618164838932889616) (lf 1826959) (lf 1826959)) (node (lf 1026930679425286276) (lf 9298140911126400680014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 1062972120760156228) (lf 15503777959) (lf 15503777959)) (node (lf 3178833) (lf 7231889378995314442276) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208351879) (lf 1080971122617221136) (lf 8117477213021594533930) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 981870486714220572) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 925713) (lf 1004384090159480844) (lf 925713) (lf 925713)) (node (lf 16712130803) (lf 909828284765110280) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 109963646361658) (lf 8117513256112264724548) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 1135030259721961516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950553) (lf 1004396186398179364) (lf 16711950553) (lf 16711950553)) (node (lf 115457138689183988937637950) (lf 6936804511016068513804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 1117024659922944112) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 1116998268757901376) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942040) (lf 972882534818578482) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227941) (lf 7453286327881157722132) (lf 3227941) (lf 3227941))) (node (node (lf 15101075617) (lf 1080973871396290576) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 1080987063388209236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 990902975072010314) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 8707664933691781955620) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597722763) (lf 1008913529384468508) (lf 846774593460338738) (lf 9597722763)) (node (lf 12953444497) (lf 837765192095219756) (lf 12953444497) (lf 12953444497)) (node (lf 48933972369477) (lf 891789698409218060) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 1062970465587003400) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312403) (lf 1008911880586788928) (lf 8707836095766389784658) (lf 10537312403)) (node (lf 4362543159) (lf 9298239972726016966702) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675162) (lf 1004413778584485924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 7748515293456293724172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719763613) (lf 9297861653864642740240) (lf 121508719763613) (lf 121508719763613)) (node (lf 516155) (lf 117661166649428) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1062950674377728056) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 7748479269057321205780) (lf 3522863) (lf 3522863))) (node (node (lf 30239724199943) (lf 8265105194513416765456) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 8855446081551400173658) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 118754235899992) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3309929) (lf 7748515306650433257508) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 8707854084876131860516) (lf 1597579)) (node (lf 58827831894059) (lf 1116978477548273692) (lf 58827831894059) (lf 58827831894059)) (node (lf 565261) (lf 122604941836296) (lf 565261) (lf 565261)) (node (lf 13577380161132323242088) (lf 1062926485121237000) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798154) (lf 131952334995500) (lf 8707773031077955321912) (lf 85771571798154)) (node (lf 8929061901273685835922) (lf 1080969471201902636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 860285395295158292) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 7231862344203410636812) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139157) (lf 1008919577168183374) (lf 14564139157) (lf 14564139157)) (node (lf 103916399648923) (lf 8043645209526441345082) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369941) (lf 1004410480183771174) (lf 8389369941) (lf 8389369941)) (node (lf 17248952513) (lf 6567779561946705330196) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 8855220860888101011472) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 963883575726997582) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1004413780731969604) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 990873288862040084) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 109960827002896) (lf 7231952432688632627242) (lf 11074117765)) (node (lf 33538124849165) (lf 9298023790048298139676) (lf 33538124849165) (lf 33538124849165)) (node (lf 999912930287337614) (lf 111063492804616) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1024115) (lf 882795691481792520) (lf 1024115) (lf 1024115))) (node (node (lf 13892706439) (lf 1116988376039227438) (lf 909830485801779260) (lf 13892706439)) (node (lf 466965) (lf 119852807913516) (lf 466965) (lf 466965)) (node (lf 66526963769431) (lf 972858889748545556) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104127525053) (lf 7231889365801174908940) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698127515) (lf 1008923977362178134) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 1008916280579457088) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 1062954526829281322) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 7748380189865518874644) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 900825488254566416) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 9150666037728258162766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361843598311524) (lf 945864779774967878) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162451) (lf 7969759141945038684196) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 89620667007004) (lf 1062942977796407338) (lf 13356032135)) (node (lf 11745452175) (lf 1134992876326518812) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 1004393985764278284) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 882808885621522440) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 107214866645050) (lf 972885278631592004) (lf 12013707411)) (node (lf 101717107957911) (lf 9297978763947629002798) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 1004403882979688484) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 7969822179145682452492) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 1135043458626453624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 8855419045659984740416) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564909216) (lf 1062954527366152242) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211559) (lf 8707664924895688933396) (lf 3211559) (lf 3211559))) (node (node (lf 352291) (lf 8043708236831480463376) (lf 352291) (lf 352291)) (node (lf 118760746303684) (lf 1135039055815114836) (lf 118760746303684) (lf 118760746303684)) (node (lf 9224444023324234301610) (lf 122609103339594) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375457) (lf 7969822192339821985828) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11476787339) (lf 1134996726765027356) (lf 8707854092572713254962) (lf 11476787339)) (node (lf 1974417) (lf 109963377033260) (lf 1974417) (lf 1974417)) (node (lf 51132995624981) (lf 945832893937762316) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477912) (lf 6567707499954620760076) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5838659603) (lf 1135012670153392192) (lf 1062970465587101788) (lf 5838659603)) (node (lf 12953526455) (lf 8855301946572114755638) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817045) (lf 972882533879054372) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067553) (lf 7453376395475658784780) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730829) (lf 864770297587662864) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 136352864600148) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 1004410481660166204) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 8707709960891962720276) (lf 3506487) (lf 3506487))) (node (node (lf 10847144912192639614982) (lf 8265123208911926280208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982089117834) (lf 9298239996915272777818) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168868) (lf 120953259155548) (lf 138554573168868) (lf 138554573168868)) (node (lf 3375473) (lf 8707745998485074772004) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 7969903257133114802212) (lf 1106053)) (node (lf 15503646887) (lf 9150593946049359642640) (lf 15503646887) (lf 15503646887)) (node (lf 761931) (lf 9298276037806919712880) (lf 761931) (lf 761931)) (node (lf 16175194347) (lf 129749620686943) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 102265520603180) (lf 8117414170323392626744) (lf 7453250302387237781643)) (node (lf 3691405331) (lf 102260219002924) (lf 3691405331) (lf 3691405331)) (node (lf 6241853525) (lf 990868890211549196) (lf 6241853525) (lf 6241853525)) (node (lf 2056315) (lf 7453151215494289850380) (lf 2056315) (lf 2056315))) (node (node (lf 1761431) (lf 13423370324) (lf 1761431) (lf 1761431)) (node (lf 16711622839) (lf 963870381587464246) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 105014367158308) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969249) (lf 909804097522712588) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414155484147122316) (lf 1008885487811002384) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664705601592) (lf 1135024767264325718) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 860261) (lf 972880879981101116) (lf 860261) (lf 860261)) (node (lf 3506491) (lf 8707745989688981749780) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 95668450910254) (lf 6936777503711955402790) (lf 872488965)) (node (lf 837765199679471754) (lf 7084387479601361141788) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241689613) (lf 90166329114632) (lf 6241689613) (lf 6241689613)) (node (lf 942163) (lf 828743699054886920) (lf 942163) (lf 942163))) (node (node (lf 5301739535) (lf 837765199141748782) (lf 8707836081472738623544) (lf 5301739535)) (node (lf 4094058533) (lf 119860189937708) (lf 4094058533) (lf 4094058533)) (node (lf 135804116164807) (lf 882810540257738772) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 8117306059743079727116) (lf 2072701) (lf 2072701))) (node (node (lf 118759605141654) (lf 117660831105108) (lf 118759605141654) (lf 118759605141654)) (node (lf 138001260109979) (lf 981886979388637242) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977949) (lf 1004423674323501094) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195139) (lf 7453223277486374420500) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 7896026197850478526480) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 1135020364117213262) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 6936723459416915230756) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882795696851353733) (lf 981874338628845584) (lf 7748479281151949111338) (lf 882795696851353733)) (node (lf 11068532865973856059428) (lf 1080973872201596956) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 925775) (lf 122610311200776) (lf 925775) (lf 925775)) (node (lf 1024101) (lf 846770192460890120) (lf 1024101) (lf 1024101))) (node (node (lf 2214731785) (lf 927848737836482614) (lf 8707854098070271393852) (lf 2214731785)) (node (lf 11363464596172407341076) (lf 1008923970718318636) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 123709622509769) (lf 81370840555540) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548160517701820) (lf 8117333081340843999244) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14698373275) (lf 1080983770423492698) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 8265069192104676802624) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827031) (lf 882810542271004722) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 8117333085738890510356) (lf 3522845) (lf 3522845))) (node (node (lf 10805813393) (lf 8855301925681393827856) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 1080981565829988436) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 1062958376529264710) (lf 7315742763) (lf 7315742763)) (node (lf 3424599) (lf 6936777502612443775012) (lf 3424599) (lf 3424599)))) (node (node (node (lf 145136608681990) (lf 837759151358033948) (lf 8117396152626348228658) (lf 145136608681990)) (node (lf 96218744414351) (lf 9298140883638609985564) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 1004403881369075724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 945863679390810120) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 1135009371618508858) (lf 7748542346939895201862) (lf 14161240211)) (node (lf 135801968320663) (lf 8265069182209072152622) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139083) (lf 882795693293994020) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 7305757406889440149516) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 900805697044971536) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565801365660) (lf 9298239982621621616704) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925349) (lf 882810542673657912) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 7748461254658811691028) (lf 3375405) (lf 3375405))) (node (node (lf 1466531) (lf 963849490866536464) (lf 1466531) (lf 1466531)) (node (lf 14497161412) (lf 9298140915524447191126) (lf 14497161412) (lf 14497161412)) (node (lf 7584194605) (lf 1004421478253002834) (lf 7584194605) (lf 7584194605)) (node (lf 3162467) (lf 7305757420083579682852) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7969939285930133831716) (lf 1597573)) (node (lf 1515687) (lf 9298275985030361579536) (lf 1515687) (lf 1515687)) (node (lf 7315480645) (lf 105015306608690) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 765688905285599240) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020038157) (lf 13423370284) (lf 7969876246530466807864) (lf 3020038157)) (node (lf 102816619585683) (lf 1135009369000722476) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 122604942589964) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255266875) (lf 666609717644263436) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642887) (lf 123158725681248) (lf 14429642887) (lf 14429642887)) (node (lf 2039993) (lf 8265105215404137693238) (lf 2039993) (lf 2039993)) (node (lf 68725718605853) (lf 1062972118612672548) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 972854492306014220) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 6862972500923845558288) (lf 270351) (lf 270351)) (node (lf 12953559225) (lf 1135026966287581274) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 122608163815484) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 8707773011286746021908) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 89619861700624) (lf 8707709970787567370278) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 9297996768450533867548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 105015306240008) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 945837291111350280) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 927848737299611694) (lf 7748515319844572790844) (lf 9731956875)) (node (lf 417829) (lf 138551887888428) (lf 417829) (lf 417829)) (node (lf 8191327264458147414166) (lf 1004411578487455764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 6789149493632830849036) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 123158389325908) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 9150593969139103825978) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160135155868) (lf 828755796300333098) (lf 123160135155868) (lf 123160135155868)) (node (lf 3293443) (lf 738671709728833556) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 9150404794865009737744) (lf 1564823) (lf 1564823)) (node (lf 125907571875973) (lf 9298122896727891165262) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 122608700686404) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 6567806592340562624548) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 1008885487811190800) (lf 8707709972986590625834) (lf 2617319431)) (node (lf 25841409253391) (lf 8265069172313467502620) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948817) (lf 129749620613128) (lf 7583948817) (lf 7583948817)) (node (lf 8121147479) (lf 972875381952888840) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170764) (lf 1116992774085738550) (lf 909834883848290372) (lf 87970662170764)) (node (lf 65424633258023) (lf 1135026961187029036) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 860278799299035172) (lf 16711885015) (lf 16711885015)) (node (lf 974959) (lf 6936777489418304241676) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 1080987063388209219) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140541) (lf 981890277923520576) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095537184) (lf 1004411580500721714) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490079) (lf 6936777493816350752788) (lf 3490079) (lf 3490079))) (node (node (lf 1581217) (lf 109960827142160) (lf 1581217) (lf 1581217)) (node (lf 127008023109831) (lf 1080983764853276756) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 1004418179181199434) (lf 15906726091) (lf 15906726091)) (node (lf 3277145) (lf 7969795170742057713700) (lf 3277145) (lf 3277145)))) (node (node (node (lf 5033271307) (lf 963877533110681628) (lf 7453331380370105925682) (lf 5033271307)) (node (lf 1581231) (lf 9150666010240467468316) (lf 1581231) (lf 1581231)) (node (lf 1089988771729391762) (lf 882810539720867852) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121032793) (lf 1062960569982205960) (lf 8121032793) (lf 8121032793))) (node (node (lf 46731190509573) (lf 105564055699520) (lf 8707854105766852788298) (lf 46731190509573)) (node (lf 9076653869361651826838) (lf 9150548926545760272430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407790235) (lf 1004411579561197604) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 846753702739410956) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 8264843985735028801552) (lf 121506840682645) (lf 121506840682645)) (node (lf 138551150198940) (lf 1008919579651211342) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925351) (lf 1004413779926663224) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 8707691946493453205524) (lf 3408175) (lf 3408175))) (node (node (lf 15369281669) (lf 1116971880478834704) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 9150666042126304673878) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 1062964968028889170) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178857) (lf 846766896878944292) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 972867686445547556) (lf 1597575)) (node (lf 32438747504683) (lf 85767544471580) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315480589) (lf 111063492976714) (lf 7315480589) (lf 7315480589)) (node (lf 8855513644349823500462) (lf 972854491231649800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 119857706909740) (lf 7969885253729721565240) (lf 702640716170477700)) (node (lf 1089973376620322978) (lf 963875879145439276) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215151126) (lf 738671709124853780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 6567779557548658819084) (lf 16980599003) (lf 16980599003))) (node (node (lf 14564139159) (lf 113262784577614) (lf 14564139159) (lf 14564139159)) (node (lf 94905178124558541550665754) (lf 9298276005921082507318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 860290894061338662) (lf 8389402717) (lf 8389402717)) (node (lf 17249018081) (lf 1062926485121990668) (lf 17249018081) (lf 17249018081))) (node (node (lf 516111) (lf 783705505637187600) (lf 516111) (lf 516111)) (node (lf 17248559289) (lf 1117024662405972080) (lf 17248559289) (lf 17248559289)) (node (lf 6778560549) (lf 1004411581708681284) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 8707809040083765051412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 6936777505910978658346) (lf 4630683653)) (node (lf 33538124898317) (lf 8265006121918684200988) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717199) (lf 107758515421192) (lf 131405532717199) (lf 131405532717199)) (node (lf 1126035163082014898) (lf 801730896981164040) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 8707746011679214305340) (lf 11745222795)) (node (lf 499769) (lf 1117005965339246636) (lf 499769) (lf 499769)) (node (lf 1777753) (lf 945837291984273428) (lf 1777753) (lf 1777753)) (node (lf 141304224653533) (lf 6567806579146423091212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361555) (lf 138551552344148) (lf 10537361555) (lf 10537361555)) (node (lf 4362575931) (lf 9298276008120105762874) (lf 4362575931) (lf 4362575931)) (node (lf 138553499295900) (lf 909832139498405930) (lf 138553499295900) (lf 138553499295900)) (node (lf 3211529) (lf 6936723450620822208532) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627507527822) (lf 8264979093723850162192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026930679425286276) (lf 8855446074954330406990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720617126) (lf 909835989198389318) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211601) (lf 7305676355290286866468) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 1116982327450206224) (lf 8707809052178392956970) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 1008892084881096732) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7584096273) (lf 860277698176778252) (lf 7584096273) (lf 7584096273)) (node (lf 16712130791) (lf 972878680487821320) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 109964250529850) (lf 945863680867319876) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1117024657037197356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 860285396368900132) (lf 16711885001) (lf 16711885001)) (node (lf 2105595) (lf 7231952416195958210572) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 1117024662070427760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 1135012667535818816) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714764448) (lf 1004423675128807474) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309861) (lf 7969795161945964691476) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 1117002668415320080) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1117015860944044116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 1004423676739420234) (lf 16846250187) (lf 16846250187)) (node (lf 3490139) (lf 6936804524210208047140) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10403029131) (lf 1080953531236483100) (lf 8707709977384637136946) (lf 10403029131)) (node (lf 16174669969) (lf 109962840096812) (lf 16174669969) (lf 16174669969)) (node (lf 5973385299) (lf 1004411577950584844) (lf 5973385299) (lf 5973385299)) (node (lf 113643749955258445145505848) (lf 6051198665889813790732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312389) (lf 1008913531800387648) (lf 990907373722501202) (lf 10537312389)) (node (lf 8120639543) (lf 900825490804703286) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 945860936114782244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 8117450174931155845132) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 783705503087034384) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 119860189937748) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1062972119954849848) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 7969840197942238478356) (lf 3424565) (lf 3424565))) (node (node (lf 56628540203047) (lf 8855401004873196158992) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439435) (lf 9150593986731289870426) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957302051044) (lf 1062968272133914712) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342697) (lf 7969876235535350530084) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1062939679261524004) (lf 1335443)) (node (lf 58827026554891) (lf 1134992876326191132) (lf 58827026554891) (lf 58827026554891)) (node (lf 893021) (lf 105013292728328) (lf 893021) (lf 893021)) (node (lf 16175194349) (lf 738671705165299720) (lf 16175194349) (lf 16175194349))) (node (node (lf 85771370446980) (lf 136350381572140) (lf 7969939296925250109496) (lf 85771370446980)) (node (lf 4094107699) (lf 1116998268757737516) (lf 4094107699) (lf 4094107699)) (node (lf 119311441748119) (lf 1004400583371014164) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250203) (lf 7305649320498383061004) (lf 16846250203) (lf 16846250203))) (node (node (lf 14564139169) (lf 1008919579315667022) (lf 14564139169) (lf 14564139169)) (node (lf 138001394393267) (lf 8265006138411358617658) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820701) (lf 1004411579695415334) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 6789140490831622602772) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 9150368766067990708240) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 981897974504915022) (lf 614467) (lf 614467)) (node (lf 129757741613220) (lf 945863680263340100) (lf 129757741613220) (lf 129757741613220)) (node (lf 3260741) (lf 8707854076080038838292) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 109964250185744) (lf 7969822195638356869162) (lf 13221601413)) (node (lf 59927477723173) (lf 927851484870721564) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998050958) (lf 111057050353672) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389599317) (lf 909817289648668680) (lf 8389599317) (lf 8389599317))) (node (node (lf 13892968591) (lf 1135002774548742190) (lf 8707773033276978577468) (lf 13892968591)) (node (lf 4093943829) (lf 123151745450028) (lf 4093943829) (lf 4093943829)) (node (lf 66526963769429) (lf 1004421474092253204) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153060609606910172) (lf 7305676342096147333132) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627475) (lf 1080981571400237142) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 1080973874617516096) (lf 4094124077) (lf 4094124077)) (node (lf 778327) (lf 1062972119015325738) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 8707610881700160389140) (lf 3326229) (lf 3326229))) (node (node (lf 4362346513) (lf 7600923328666862616592) (lf 4362346513) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 9298239990318203011150) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098150) (lf 1004418178912763974) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3195219) (lf 8117333094534983532580) (lf 3195219) (lf 3195219)))) (node (node (node (lf 891803995751956615) (lf 783715955829489692) (lf 6936804531906789441586) (lf 891803995751956615)) (node (lf 16040452267) (lf 8265105201110486532124) (lf 16040452267) (lf 16040452267)) (node (lf 47834460741651) (lf 860280996711710732) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880247) (lf 909830483788398600) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 981886984287633466) (lf 8707836088069808390212) (lf 14161191059)) (node (lf 135802102669491) (lf 8855274920576303972398) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 860290893927120932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 8117396131735627300876) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 702640709660016656) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 8855446067257749012544) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 1062947375842844722) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 6936804515414115024916) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 8265069165716397735952) (lf 417827) (lf 417827)) (node (lf 118760746303684) (lf 1135043453861691476) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941613) (lf 1062960575552520266) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 8117396144929766834212) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624270987) (lf 95668450738220) (lf 7231970454783723536440) (lf 13624270987)) (node (lf 16174817425) (lf 1008906378532012076) (lf 16174817425) (lf 16174817425)) (node (lf 5704933445) (lf 1004418175020449804) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477880) (lf 6789068428839538032652) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5838921751) (lf 113263120769102) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 109963377279030) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 1004421475165995044) (lf 6510321755) (lf 6510321755)) (node (lf 8658067521) (lf 891789699013197836) (lf 8658067521) (lf 8658067521))) (node (node (lf 6936696433977169445004) (lf 109960826814480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 138551887888468) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 909830485197799484) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 7748515297854340235284) (lf 3522871) (lf 3522871))) (node (node (lf 12282355879) (lf 8855419019271705673744) (lf 12282355879) (lf 12282355879)) (node (lf 1053955576127045770) (lf 9298276025712291807322) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 122610311299164) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 7453376408669798318116) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p31191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46d62c483aca367104c8d8cf091e0a109477951af8842107420590cca35b041c25851ab882a104487151a98336069409141f183c207c23d0c7db0f41469e0cd81a5024d07c601e81f08e7f1e2c39f51a58ade15c435251a381e2055a8d0c4bf0a9d10fe2a180b5087d467e1bd871f03aa0e628cec71f0ab5466e3018379014a095a8ccc3a50a92151c1ec51958e3e46528cbc5e70bc62b528cac54303aa15728c9c0b5019d04a62c68ffc824b04940ce8128a32303a423942d786ee0b5a8c7c061231b1cac3ce515186e645428c5c3a500ae02fc1ec518980f60ff28c3c13d02720ff2085c5470216008c09b81b68edb206c3b65181834206cc06751778fbe1d0e40a8742a2eb041c09351738d2a1a4c2c040a18ba6185a04ec09d001202828b6c07b07fd45ae34b85290d89453e2a480bf229d458603d84008fc31e543f187e0a2a3070c1c65065807603640114f69820a073c17f81268ff31a4409a83168fe30df435086078c0e1bd23d2c54506fa1a8c37a43b580860ed20c4c63501d20a620c3c187033606223b1d1110e6f018c398c7530e57203c39b472981ba1c9601d817701f107b6852916103da084a254c05100c907b672b91611fba1fc42c181ed0b32429c25491110eaa1cac3fc87510e4a1d8c39490990b8a07643d2903f00e6088c1888f690d4e1aa435590a3210a1cc401f817d0a6e02841b681d30e3e45627b4c5c50c3617b23d2ce570fe207b42cc90a70e5242642b6856722a61cc620b8edc895315b42b3823522d6454481f41eda2c23f742b68569211e45b425482c505820abc7b4908520ca037414d82990636044481f81ed1dba00ec0bb9172895345b472b908f0fe21ca484c839f0b061d5c39887a1075a1044206849308fe1e9476e90a31ed2427c01d8179095245ce09381cd014145b62b5856522da1e9672b908f0fe21ca484c839f0b06425c2d3916f0e4a1e928b7c79b0fde0eb432285bc8f4b395c84b80510fe21ca484c839f0f4a10bc89e516d80ba0f9c1eb51619cae167484787f10e5242642cd840f214d1a1634c86f48d031a1436c86808fe300b40159181211d1ca68b7856b0ace1ca41cd83a1211e427c2cc90a70802138c20f90a28e671c3c35f4729a2de160c8b0908f0b3a16647ee90a708463b7401f87f10eb21ccc3e187288fe3444411f82c5013e42140bb8f688e53186c2b5856722de100426d85830ada1d4c39487f10b7615842d385a9212e40ac02e802301a2107c85184e3213e11942418f6902f2027a8b0d1610832428a8b0d16d22de395c8b9879d0e521cdc3cd87250f7a45d426d84e322c2427c7b4862708ca000c20e8edd007605e404c80c300c545d68b7856b0ace10028b6c493091a11fc7b490a3213e037c8b651738b0615ac2b383ad091a11fc8ba8400a2df395c2c1801900f63b740139189211e0e6c8b783ad22ee45b4851516f9cae01ec76e8027010a40fc8b785830f421cc43ab9173214e166c8888fdca2e71e6c39287e70ec64624847839b00f63b74042903f22de077403580190b8e461c8b99064a31301ec76e85990846429a8c3c56d0ad2088c188829aa2ef109c2069176a2db15ac2b4847f22d9461604b815f02d606da8c1c8070ff146062ce8fdca2ff186c2dd517d838a073c1b3517b839a049a8bcc7a10e621d5c8885177a13201ec76e5175a146138c84f51738bbe077c2c186290b3e158c2d4820b205545c6332811105d945be11d8233214e166c7ee516da13e138c238516b846a090481f80791db907b601981dd0466165c0f651698afa15a41dc51678c661a8c14d51658cca04442585163837a06642a7874910361f728b0c4db09c6427c1d0862701aa11928afc03f0769457634b84f4a2b701e404b51598a8615728aac3a722a9455e08c8113036d45562ed808507fd454e03c915184b608aa06cc0db01b206da8a1c4ab0ccd1d6e8a1875aa29f185421f46c98a92185422143b387460eca363c6c70dae1b228a6c549087d452e89781b68ec31ccc3b047ad8ebe1f6c3d647b1901a1ec28a4c3a30771451e39287a4a28b1e948a1c80d0fdd3ee62e385c51f7145064068762a27f006407c47c1820e06da396c72d0f8144f62d383c0a2771ca43f847a78e521e9a1dbc3a3076d1d76407875ca273037407c410f821e3aa289bc80d0eb544d60f081f0a26716a42de45fd81be03e2087c59d1df1042e085810f004517e62fe85670bf144c60868109004544be0818101004544b634b813d09e9065e0cb81950d160c64357912b8f02206c408438b86e60e2a58ec0dd05312a660f18267044d2a2654c834b066e2a2454584fd150d2a668948b1d067e2a6427e8a9a963b2c7c27e8b1ca2532a5419f8b1aa24f27bc4f584bd13cd44960ce81a50309448e0e28105024d448609c813d0801447e21490aca23b1b7c36e816302de06da88dc19f034e061288cc2c11fbd445e88b8ef1084e431a88bc429084a3bb2888c1d903d9443e0f1857105220822886d10f2222443288acecf055e3a6a887c2b7221d444e36f86d702760cba888c2a505763f1a886d10d221f0aac1608fc4a21b3f5c157905ea2172e4422989d4a21311442238b6ea20f015402c81b6a20b0c0c0828124a20700fc1dc5101807603e2017c02f2202009c0158e76a20300bc70f80311c1500be014802f006a383287fc1c30711) (ReplayFast.packedGroup 6 0x49563a38816a4a704d434883189d8b3b141209058a4631db43c0923104ad494609a84e0a49f03d4011428f851e0ba2926c19f035a048a925c10505dd49261e38580a48f16641d85245a45e0e2a921c6ff071549060e5852b0ab548fe09e84f6a47b16d41eb523b834e033a91cc1d30ab547ee3fe876d0f0247ec12b41978d161abc0cb88110eda095a91bc1470d4613da91ac1bb24671c241c552318d9a0c62917c73d0f2948b60e1870b07161e3c3b482450846091a915c70b071548a68bb8158a44f01ec04f48018f2e2002912c1d12447134c8ac522182fa156a90fc115036d47ee0ca8318a3db181412c51c38e5a1e7a8dac1ad024d46ae40287dea33b1d943a7518580fa45be042914ca2c700143a6515383321faa89ec60b088143fe305862290430f14259481f8dfa146c2a7481d81d218d414d481b8ed2091a40cc007002603e240ac59322dd204e01d9184901f14ec8b1418d8c9e06323b1c02b0ec5203629e91fa9013105c8d54807805a46d2303c6950c0d1ffe0f191ec8fc70de48e147db8a8646723ebc39d22790e360f2915286e70dcc1c6425786f2095a111c1dd044508860ee822087e70e7c1f943bd873a0ef21e1c39d07850b661bb82d883fb076c0fe41f983b607e20fdc1db03f509661bc825884a70de412942d586ee0b52169c37705a509561bc82548f330dcc87f438986e60e221c3c373070d0e161b9838488c70e8423143bf873a0efa1e0c39d078111861d0846088cf0e8423344e18a7a13823cbc7990f2d1e263cc87888eff1e643bf47758f321dd20ccc7e303311d163f187448f171f8c3eb473d8fc61cf23acc78b0eb11cee3c5873a800b1f6c00247d18fb61f423b8c7ff0ee11dae3ff876a8eef20243bb47c790121f1a402c81510251f5640a87d48f0720543c14769902a1da23f4c81b0fd11cbe40d872e8fa7206c3e9478190361e023bcc81b0ef11fee3fd88048f9f1fec3e747b9900e1ee23e6c80f0f991ede40787b68fcf20343f34723901a1c8a3dec80d0f791b5641086d48fdb207436a47eb903e1b523f4c8190da9158e3f485628fcf1f9c2b1474f8fda158a3a6c7eb0ac506663a781988e931d340cc472f8e920662002c72f00091c9e39380048e471c8c002521d8086452218bc375062d0c661ba831889bf14f426f44978a7e125a24cc53f093111961d084648a9f14ec2a7520f83ca483a1dcc3a3077148262a29208a407070c90151f786fa47da8aec54522b915762a1855ca39f0dec8e751038746440a8efc3a323bd46b62a391aca3a30df48e851db8752476a8a8c70b22a1461e1d39186a3130e9c8c451918c6a46428b0c3a722c1459e0f391668ff30dd43fc516d874e45b290dc03f22d10ed61d183b4a2bf0e8c8af512d8a5244b2136c38104d9110e2a48442844f0794113422b83ca08aa114c1e5045148661d3910289e3151427843b187460ec2201c3a708050ff61d383fc87f70e9c1fd4b1d83ce2c7221ec549087910ee2a4843a8883152422042eb86fe0baa177c37f05dd0bc61bf82f088d70ea4235433386fa0cca196c37d06590cae1be832a8413078c104422d83ca08b254cc07d15310a560f382948533079c14c4473875211ca236c3a908d90f5e1d283d6896b151c25a44b38a8e12ca258c54709610ba61bf82e885db0dfc176429d83ce0a7214bc1e7052d0a6e0f3829a845f079411743d9874a0f621eac3a507a90f461d283d087a70e941e943ff874e0ffa200c3a7080111c61d48470895b151c25644af8a8e12ba1ccc37b073115662a1855889f3151427c44f58a8a13d2279c54509e513de2a284f6a2430e9c89045578a86155a2aac5430aa9156e2a1855aa40f0e949035205860e48128ecc3a923b146ee0f291baa2cb151c8b2418983ce06228b8c37f22e11d2e3a58198a42f144c8f3521582c206da3e4c7e30f911dee404877aa42701540db5211827605fa907c25d00fa08aa906c5b30cfd0ee62cc83b8a41717bc2f88580a41305148ae520780ba16d41ec40b7817602dc01143ad87360eb2902c37f0cb6041417652038a761c2c2a75201a40211dc24584891efd4806900848308fe3e02900cf910926434a818c6970a521b0a237c3a908dd3cf69008f3d092640c2900c48308fe3ce28ffc3510a2a479a8fec1bb0676055e0978156a343120c86a47c58926120c86b418d8e0614fc8fd845d0fa61f5440d88150fba1f148d0818d092d1f9638184bf0a2a47bc0de87e502ae1d1e3cc8746a3cf070c8f351fb826a1a4422e84dea3f3073409051f78d320cb28fac5470a8613628f9c37f020a0ba28f8c137004547be29d81bd0a2a153a8f6c25b045147ae36c86e10d7d11be31a80e908dd47a6284851517ed479e29d870b0a9e1f841c551e58076456a197c37d065d478e0cd81a502411d963c58764a3c3068c0d88120a3bf01141dc51dd838a06940c151db81be11c28ecc5450a8e11aa8ebc5b30b5e1bd28eac1c50241474e1d480df08dd474634c832e8c0f1c3c30351cf8e260e628e6c3a908dd472e2d38051239316f48e3c065238b1fd439cc7db0e71470e0528258a383158c0fe87610fd90cc61be8330a37f0df434c8330a37b04ec0c251bb8bb6021411651b98c26183c2c051b783ba01b4111455d8e3615728d9ca07011629aa8d8d1b123663bdc2078f14a36746c48d9840d1df5)) (q (ReplayFast.packedGroup 6 0xdfc14e8381045e34dc6a68cd71ab234b46ae839d0b4e076401585c7046a44443a891470fce0f0c3138d529a6f1bc40d98db71a6e381422083ff0812376269bc39d0c52077c1be8381045e169c6ef91470fce371c3eb8d3d085a17141ff8d369bbf1fbc2dd82af0c36342a6e3c5a7073a377a6dbc6f10366371c22083ff081236da6efd1470fce1f5c2e485c7085a0ffc6ef4c2f984a0abc617535b8b8e1f9a9acc007076d4d5e0059148a6ab326c0d781a12292010c9a9c20f02414d4639687aa8e631cc4032534f8e6244426a9c495239a354a977d2ef16de11244e9534d86fe0e049a5c5b500ba08229a4c56f002208229a3c5cf22c14d160088098877b169c1de534389c645829a0c051267f0314031533d8d7a05f41b6533b86fa0dfc07486350539460e2e785f28bdb460c2f65339835e0684090527b86fa0e049994d1186fa0e0493d4ccf82ee0d9a64dcd111936333c0d781a10422048268bc59b03e134461bf837d25ae344468b933906fa0dec1b3533986fe0df496b8d111936333c02086e70dbe0dec89a859b1a2e05ec35f83689a2f0aac68b4c9b99360abc688533782f2440299ac37d06f60da2999c079044d4cc62d3805107854cbe311932d87020dec140532b8936474a64dc37d06fe4b5c1628c9aa6530dd434587e8a64f0d0c1a78b1893ab27549938b6f089e274a993c457089627324eac9d516e211345c8528f8c664a3a992c68b0d5d4c8e38d9238a643074c2ae531f834a13e298ec10702454c6e0a386a309e94c6605780b1004548be91783728fb707543ed53178396156298ac1d322b14c4e2cc85f4a623194c07f82d8a5030d7410b9280a61f1e0c3f652ff8eb21d3a8cbc5970759419603c81e520c942ae855919715a14bde5cb844b16e54b162258a46a45348a42a750aba32e17ac60141538cde19cc855415182a2054c74552ad822212d2866d1b11012433421490ee81c7039c07181b6a533145c28c851114b945be94c916f140d4a6622992f6a4e70df409d81b6a457149c2ad514b817a182c956510f82760cc2818c4d3076d34e65d2844d13dd2fee88792988ecf4904818876725d52ee60ff826c966703fc32992730f211d9e8189241038e1d9c4aa895718022b5c9878549016a09c413c8af3258a2d9404480950126070c95f92951666085c19c92ff24562fec3c78529027a1da4124841f1a72452a3b3c27108a249045698bb9016a40c496280890126179c13c8767252a4afe115860d257d2ee69209311088e2ee2988c451261f4904818930d980211145de49e393c63004505844d1779278e4f18457089e2ee24f1ca070896278a985c615017e1102968c0ff25a1494e19c821724a54c260629126a60f4b5c886530585024c0e0e483650612473a97dc31925f60e2a980c1c325ff085c19c8691026a48ac97ec31925f71e0c3c752f980f24bd23b3cb6118022b4c5788767165d4bd62e8822a8ecf180c19c821704921d9c3b5876d0f26095c0c79232a06309f4818529586c64a52928c1c3245540c697a92f9206245be22289e2a0634bd413d92f9139209cc387860b0c46182c2a481c3133e262c38785df0bde45bc11489b9042e0ce4916922b0f2a1e3c3c587690492108420592fb206228043489250a5f71af43598d390dea0b141578f4720720374317829aa5f3114c97a516f8d320d8c8b752f5a48209ec1398a0716c24bd497bc44917714bd69208af1014a06fc569870f0c16188c2ef85ef011e4bd49798b2f0d3245be09d91bf25ce45bc11552f3842e0ce497952f5866a0d8c597821725e709243b3876b0eda1e4c12b86cb07154bc65c989d7089a2dca977c44508a62732975d2eb140e114450552ed82764742975c45308aa30024d7c2f5135d4ba6098850923454b9e0d3920f06614b9607f865303321df416b52dba5b6050414a52e3809e07f296dc18925b60a5a970c5d904594b7e34486aea2cf0a6c8b3863509e94b76370865f0cca474c27a52db8c6613d296cc2850ff14b5e06e8294832f085c0cb52d587520e9c27952d3842e466a968c65305ad4b3e0a284f6a59b1b5c36d84f7034e453292ad25502b14b2e3c1876e89bf04c426f52c9834e13da963c5bd22761e72962c1c723254b0e0e5927ca58300fc1dc529186fa4a428d5d1ab0a9d4afe2ed914ca57b16c41eb52bb8e36489295cc3c908794ade2699194a56b1c4491252578456089c2ed9256a56709f42fc52b18b3644d2957c1c503054ab61e48440a55707148de52a98d8a4a9e3718622a54b1c4493752a386120e62950c38b02b24a7e3a28794a53b041c25a529b8c5e199a085c095021549fe097927e826f04dc09c8022a4ff0d2493f529985c60a6294bc309233d4a5609d91bea527197437a52918d3a0cbc947c62f0de94a363028256a517010489a52898d420cc2943c6970a4a1b12942c12f06760562921c35524854a0e374826ca50304bc93fc68b063149f638d855aa4f7174411447c18a8e1f0293cc6ff24ef0e2c35788050f1d493e07b924ea4eb085c18c52738f8e1262938c4c922e949063889240a4df07442ad526d807e0eca935c1ad024149a634883eb09c1499e89882eea4cb1a8c27c52638a6e13da930c65301fe126292fc10505d949760058298a4b715a414c525980760262149c69d027e0a4c1995257828e13da3a5c7430e95) (ReplayFast.packedGroup 6 0x46429cdc6bd273305ec29853978f461cec9cb5395a72a31da9cbc5470a923074254806518ee013c9cad20718b94e4e2cd928aa7174e449c5938d19114e462a28549271f173c1fd538d8a86151435e852ca71710342138c7aa7131c442959316a70f29742808a54a70b1a8c0a38330a4ef1bfc3449276a47b017491e52c5a58a28fa342c70f0d094dfe18182eea477066c91d4f8b80a607ea71fc2331c91389671282af0562387a712ce25058a38da718c5770459307e0218e3f183e108c7194cdb8dd2188a60fc0450086387c0058f8b183e010c00185fb0d7a10847184c1f8aee17342e785cb1c5a105460f845b09f2051c9bf4c1f9c621af46118c1f055e0aec7128e2705320b7c2fc8cdb0de94dfe14d82af1c493e2e02280431c3e0b047144e3f800601147c582c51c7d4676268855c9c7f4dfc8ce840b1c7d4e0e33784c0a33b173c161919d1c754dfe02282c526fd4e0634b84f0a6ff1084721537d8ba217ea9b7c5d10bed4d263308580a383162c888519d8d7a17ea7ffc5cf07fd3e2e16280451ffd336e35d871b0a59043e2ed8400800700fc0228043004a002c0048007075616641d7810f0906336c0018e330846382a2f0c11f022e06da001c5690ace160c2b285e10816108c0014e858a5a14dc710c13d09f1000e7988f8f0c4e388420083ff0ea21d5c26d842d228e1ef439c89031f160f5c24a8467018a000c0314e21a38235361578f5c8bc3159c2b28e911cee46743a887570e7217846a68e848bc31ef431383d7092a1024743840109b60fb6233800300c9043e2b38565004a002c0048007021e178471083ed1d2239dc313919d0ea2451c3de934908123a1a9a4c40107fe136c2168461120612541eb8e84a55b39e48dbc5a9009e07ea8cec5690b060b0415791111d0239f411a91b71cf50fb62b485670b0615941d084231e62189c0ec919d1f1601441f687350ea2018c047911087db169c8a387e712060fb421683ff1f1d467631383d7092a0abc7ae91c108161d447c787bd233a10028e0d111047a08cc7be8f4b236f0c6c14d519d89b61182710c3a11c66387c705862703b215a42c182af05820aec7128e291c4e0a6414d82db06220c6c7108e230b52171c8ce91b68bc3002c00480070bc20b147068fff884639122f0c5690b0647042f082c508461f0a481c5a700a20f023e1c2b11fa91d962d393488bc315942c182c50c4e03542b4856707420b0c15e829905361d943d787c30fee118c232849509b60f5c2008fff0b4e01441e085bb12060fac3a785e120193ffe80284171ffd1d9618882c90eca1d8499d92ad05b63f8c7eb91b706363ec2956c3111f5a46dc7d3831b1f4546de2e3823b236d470695683a10c4e470299ec6990d814cee2d492e2a3830b1416182bd05320a6c7558e9b1d320b2416d831b1d263a540ed85a9009e171c8e052ad85620b1474b52a18b4e16f2680c75d0e4d33de2f18b7a821f336c0878cdf858a407a087c423058a043a66dcfa108463a3a66bc107095d334e33292ac996b00c40158e14993b00ec9b780f8992b138c8ed4b1b86fa0dec99e480b853e08bc4054abd8e5e1e32146c1bb254107e614681f890170abc1628c9c8de7173c2fd44758f2e202a14fc22f19ae2af414f8c950552337a14fc22f19ca315c14f8abd19be336c66b837f06f6047467e84750de60a1419b8af88de7339408e8cfd08ea337c1be837b16360d2c5434475807611d424286f2964f04741f34ae98e0a0dca55ec22f19ae315c1be837b06ce05dc1588c948de733dc68081790bf90a7e66b8c570de632541be837b053e333c66f46f38546335a117ccb526fa315c99d837d06fe0e041bd829525ae0a5c00c8577045e334c9bf836919ee339464a84810dce0df437986df07020dec1b3817d225a340435f934719e213745938ae9042e2af29bfcc950586337a9bec37d06fe4dee14a829726f3002c662c569226932d69b58cb5058a33129bbc00b0032026a9bac01101354dce005801901314dc6005936f8032027a6aec5691ab94dae1bf837d25ad32d61be837f25ae32d2696c04f00c932d69b5933b058a32d423f8d2ca6db07cc1094d2d80720e6c6178c1f009e34b4403536b86fa0dfc96b9369858a329a6acc37d070217446ac5367848244426a9c02b22221d443ab8753228e1ce489d8d52a69301449a453658b4e45fa99fc7570e724cfa9b1c5a700a2186c9b0c06326bf47142dd535d98de08cc69953558cea16f29a6c3e5076d4d2621783c0a65f1bc436f932ea66b169c2dd4d5380a2169c6a9518f8aee08ba702c0c301313666036806f1a6634f46cc4c9b805a463c1d64c2f9936082c6174ddf8ade17ea685c2292692089a617cc2f1a16341e683858b0b123392683cdab0b2e341a685cc2f1a16326a2f9c56f0be5371e2b2856f0bed36de2e7916c9abb15dc2fd4d41805a472a685cd0b1aba36dc6ae934d1a8233ac66b8c25005a01441558cdf266a1af4680848d1a5a0eb2685cd5d1b6e342c6a0cd5d055e0aec1078d409b6f33941578d469abb0df41bf8381052e0a542b880130411356603c822e8e631cc48884d0b8836342a6a9c7d700c6113c2dd4d4d80a21cc269ec37d070234de2ed8085045d34b63d1873b00c930be64d934d06fa0dfc1c093550aca160c2b385690b3a166410480490022004c14e8c2f06fa))) (q (q (ReplayFast.packedGroup 6 0x31fc1d08671272e349c2de93a90fde31ec2e287e6998b4e2c9dd8c72997f07742c2935a962f1b9436e8cbf0d7e331465f806f162e084468e8c890d52324a68ec1b10dd6082c17786dd03464a2c2b48d1d008234c268ec3991a39349e6498c73183a31dc2c28d409a3b349c35486ad192634746c94d279912380c3558d8d1a3b05dc1b84b17998a32fc0378c8f0dba1bac108867f1a3a35cc338820b1ae606c437582ef1a4e2c5c1658d571a7f037492d928a9a3b1bac02082110362347494585690b3a082c1778d31192610946394d318dca06ac0bb837106de09e492c915b003234ae14c83329a3b1b7437582110cfe323c2a18d1d274634ac6988dc1180a13f45ef4d31991e19c423d8bde9a5735946b88d2b09ba35ba695cd77191e1bbc36e93af1a62188c11c861b15b13476108854517fe4e8c6e0847b17a533166618cbf199a1aa437286dd0d7e323c3758cc51a3a13f41088ca10cfe19c45ef4d1d8422323c36e86eb0a8a328433f867117fd33161088c8f0dba150c3758ca10cfe19c46024c39987229c265fc06f2726345c62a4c5184fa02721cfc27d0be901be0379391073d31062268ab8873f108c0378ccd073e343c2a2854907f627762b3928a873f01bc647839f08464ebc4ee803118a232fc99f91c08ec7013c3b14c3997fa140c6014c238502083c13649dd848208cc69f439fa72201ba0dac42f078101be61189dd036a01bc1cf8417188201bc67a8c8f1b7616148e08753227645fa1cfcc2313ba06d461c806f198a06d461189dd073d33162148d9c9883009c620839f881201be037802718a101be6288de3191e32fc037839f03621bac6e591371a3a343c0208211041635dc1778d2b03b64cec39182cb01a2358466282989a3b162c88887570e7234726e5c7351a3b019465fc5470a9201440278dcb240e34aa0dac9dd184632fc9d18df1011206d436e85430a8e068c3758d1d1872343c6e7811d0cfa37ec62880cf08ee4c226e7c2bb1aed347620e8db4997f308c9d18c8f0b0a090420b8dbb19ea08446b7928b0ce216749638cbe9873010c2ce913493bb308c4ee8d1d187135f608e8cdc9a9716a42dd4d1d883a4eec2a185451a3a33a411e939b1af934760f48d4a9873308c61c9393277634726e0c6711ae136a62e8822c9a974e4c6744c39883a30e49dd82af1a9536962d485a71b4333449038cee98734eec61c93931a3b33a42088cf498734eec6478c391a3a104415d8d6e9a3b0aec6b54c398b1600c488887570f421ce49d2820f197e104461c8d2d1a3932fe6e78d9d18820e8423f8806995f070c38583730fc2480a611ccb318462772621d35907a5308e0d181ab01124eac0bf938d082e33324eec089034606ac4ee8cc31966060461184271955308e64786dd0a861bac6118cbf0cfa19bc24393ad17ae140c52d4c23988632e426e8089036a068c2a28caf1846033c9de4caf811206d40d185450a920f6c6578c23019e4eca621c3a300de0e7c2a385452322327c8ec846d03be15c406880132332308c6578027085e014439387a71205277604481b50a86068c2a285491b5236849d18da51ba6379c6f683db019e37046df8c43085e03144ed89df09fa27726e0cda908f637026f6c6dd0dd637fc8fa4dc19b52369426e8dd31b82379e9d186dd0dd619f46f38543090e15345eb4de78a8a379c23d8e089ba736a46d08da52746374c6f653bd818a27426f6c089191e19bc6f3847b1bd9374e33493a3191e150c2a384d9023a0f6c2a285490ce235c46b6847b09ba10bc5cf4da5991e4ef46d286710cde35bc08e8dd2a77b1b743758dff0cf936969d18dcf08f602240da8543034615245eb80cf1a71018602880609b4336a46d284271b4136ee2a385490b52169c69092071b7536866478d9d1b4219c408e8d6aa773151c2a485a90b4e365e68e92071b2d36869d18da108f613746e0c6dd0dd637fc9d64da59b52323c36e86eb0cfa37046ce8da50cde121c9d684dd274636829d6c54517a137062138da89a4b151c2a48d25240e3702704c4dd17a136a66eb8e09277636a2704c4171c0537fe08e867e9b5310446d44ded89ba06d42a181a30a8a15245cf8bcd089a033c4f44ddf806244426eec0dd05350f0602985ab0781363e01f83b91b1d36be2a3854508da4764009857123311d263e387489b1f1b9436e85430a8a14b4297817d0d81323e64793ad081237726adc56926ad33262b28dde991f151c2a28c8f1bda0ea48c893a31ab60ac46644c8f9b5e323c70485430a8a4ee46ff852f271a05e46c782c319914ee69d68ddd09ba11ec2a185450a922f345cf844d089627a413e8bcea767031421789dc9b5f38249d98dff27724eec6d793ad082237729ddc59924394ee60448543034606ac2a2852f271a05fa9dbc38f06e14ed62b88298a7674eb420a8ddca75b15142a493ad2312323a9d8c17b0a5d4ebe2a28549010a176c20153ada75a4e4470453ad88524ea46d753ab8a86151429753a98a8a15241fe83fb0012159c8a447fb8ff6192a9d3c31b06d14e962a3854527394e8618d8366a51b02b494647cd8f9a1e7296cc691261e4b629a7d34f00d14e5e2a385450c4a189c63f80df08e54e2e9c58c6d272e0b0c62a5397a74631fc6478589274211fc9cb83aca747151c2a2939ea74300e49c98c5aa73f037c236539d8752) (ReplayFast.packedGroup 6 0x4d3e015934ea6b30d343f04f8b828e04fc238475582220bba2f6c5ed0ea916ae2d58f8aa5cb43c478b841121c94b7e1578f34a4ab0394972415d8262495496f415b82b6062c0ae47e5825e03c43f249a385ee268a7e5c2b11e353c9679282b11f954d367fe8eab082240325a4cb5f088a2d229a2c147066548ae915900d1ffa103480e533f8b5246dc3adc75b0b7527864f08445140919de5a4844d16bd11d61c484750ced4c265a987e117a94bde02d84a307ad4b9618e829aa4e3001c9a24a81a4e22a0417a8a9e9f4b0ac47d252c780ee059404f5285805238f2938c2f705f629ea934c17d01391f8690187e10f3149768e28062a4b72b143208ac2a48707fc6e5522ba4563fe42098ff2a457103c2129008a443113455a51f5a4ba0cba134c2690c2d2a3e8fa834f066e2a3a8faca8306862a828efcee9081e3b928ecd1d91fe6105c74e51d98852103c75051c988223bc28ccc079013546460bc8c9ca2ff19243228adaa25b038414c4e098662443c0a1809e9c0700b402791b7190a018a6ffc1c702fd20561cd88149bf714fc9724bfb80b22fea6f8c1cb2441063625e818c9b2712246c94ded80624d9a342c37d0d09379e2c293649ba704d4934406d847601b268fc10d1a3d373e01591c09b9704149bf4cb5807232d26e0c1cb245536fe0dd92429b77074493848078736201a3ccc70b0f3131fe0768c7e9b5f02d489e4da58a8a44b26d0c1e703ca365e1b4837102760cca110c03f244d01b603685c70441364e2c983ac9ae7138c2004d6d82f603e26b0c0d901f1353e32882d69a83149c9614d31827a13d2692c1a5033a0602690c057036d347e10282ee9a3b071c05881b683f716a40fd4d19855e0b147a94d15855e0b147ad4c5da51e0a6a61dc549016a06da619c1e3074a16d48b94c2b9856109420790ba985742cc20990ac983b14ec29f8bea982b2bc40528a069817176c0428529080124ce30685808feb156c0cd819f09ee1e86371914c8ec3020c27484008e9301e4116473f8db61b8c35f46eb83920e6236ec1bb250919ae2ce91de8b4b0b141588cd889534e442118e0287df4bdc5c9438da70e295a106cba317aa11344f641fd86360dba079c0290951034e1c6846301a6162410680450b064522069c0d31a3e0e34105846281a736bc61d838d08c62c5c2418daf18760e940fe838d08c62c5c0698c2b0052302c2a185470a720e841f786690cde19ac69284d907b60834079880687df0e940fe85490a8e481c36e86eb07de0c3c33f45618b3a011468e43ef809616f42a48ba50a8a2f444998c2b00961fbc3fa87e70f420fbc4038d2127520832231c5470a9236821c6c2c5055e0b046198462841b151c2a48d9681a70354069820d187618d4231420d8a8e151406880d508e630ea0fec5470a8a189c3148c3b2322118a025c5a90b4e30ac2d385a90096118c15885a10b52169c1068d1f2332004c025846300de2c5c5e0838d03fa0a9c60e420d8b52169c02584630ac21d8410682af03f9158615082a31a29012e02584b70362068c0938561058a08440fe4561962e07f42d485a7058230ca025c5a70b5234946988d190b4e16a46928c15277200b460585a50abe158429c849305620eb43cd87a30f7a1cfc39d8463274a30ec06a804a88c7151c2a48c5c81e71e6c3d187bd0e7e1cec025c46308ca03cc098806900ca06e4026804b0e921262698c5a70b5234c260ac5a70b523054698c76105760af468a4c159a32168469185a70b520b1460a81fc9a47151c2a483db07a130561068d1e9817151c2a48c15240e302a68cc11d1781345658b81fc9a27010c9a64cb382f214ba62ecd4f240e344a61dc5470a92348c9038dbe9857151c2a48c3b240e30aa619cbc101ba01bc1c682bb0ec230741078d1e983b151c2a492070e4a34623b0c5470a9235b49038d14871b151c2a4939480a701bc64785470a9230742d485a7272a323c60e85a900a62f0406e838d0e4a1b940d5833125ae0b6c3b0438d991e16a42e8838d00f208b418d8760983b083c60e438d85b62c742bb838c983b014c5e0806f191e047460e8c5d0ba24be403c824d045a0c6c3b08c330056013c03281fb190b44dc39a4c33858230ca62ec30301ba1b940d592d70e4a0cc260ec58b18ba321460e866f19651d861608d1880a72f0458b806f191e316c0fe80530ba24be4126838d19a207f42c3811d19fe30a4337874f809e16f43ad81fa83fb151c2a48da480a715149a38cf519aa17240ee8587274a33ec31383a101ba1d3c3b0872501ba1b940d5833125ae0a6c16482db0ae233440fe804900a646646774d2780f208aa666c5d1071933160bb93b6996700ac02791c899571cec3d74c558b32457a5e0c06f18aa2f046668cb3258232aa659c545268e10146594bc180de31542a2854908122f0263bc5450a9246225e0d18919652c5e1088c8f18fe31dc58b86dd0dd619fc65086710a8615142a491891966345c5e0817d0a5d2f0666686e50dba15142a48ca50d821aac5e083eb17fd31fe58b8c7702f24eaa63bcb1700de31dc62a4bc988ee2f2263bc211191e06c436e86eb18ce082c1778c5d0cfe33143388c77274631fc0208d27161a0b2c63280dd01f205ec15b8c6c9a4f11fc23b8c73190a167468ec3db076d33161dd8c67191e082c62e85a903b6331464985852746)) (q (ReplayFast.packedGroup 6 0xe0c37186d70c460a02a43c1d109aa50ae38b915896c750ac5b1545b8a2a13f45324bfb81c22fea0c6c4fd031909a62ea8268a8a7165ca2d54178e02505a9bfc69726fd364e0168d929bdb16446f653e18e2e4f824cdc69713351d563328754a5db0d8c9764fb59f6a514c5c984b9170952169ff929c9e133c2420d842308123bcaa41d4830836108c76b5483a12a1074771548184823ec2a3fc7030a9d51f6204908aa88351e4a2054539f6a12fca294fb596f22df425e8b749d7b3af4120823b1f693af675e82351d3951ee49f894708ba24c2a3cd47b28f143462e983faa0bb407c82e8f169e133c24205841d21a13c2677d84051e1151ee1218239047e3a52a3cd44d1d3608d475d544d84825132a3bc61b288547a68f48a6aa8eb3fbc777823320992d3e5a88a350a062d3a7ddc50d0a322f32761d46b1d863eec11b847f1d453b0e11e823108fe3b0a77ac4831de951ce74982371f4551aea358231047a3af2762c47f09263ca258fcec5163d51c6a38946ea4133c947ff8019239a4822400c1d323250dce400837284d316bc13454719f6208ec74c546f9fc63b8c1199040a89b08ec1218fb2a86b50d4a264ec59d8a3ef411d8ea4a86b08ec1208e34963f41647888233203128ae5158b1e90032004a1a546d952a32bc55f4f938916121c23b8f92a8d73ed411b8e9ca8d308f41188eac9c1f08c47074fbb9f6a11fc7dd5467a4123ffaa32c2371c69518e2cc93daa8c340442418f2ca8bf2b0455f844b1561517689791f89ecf3d8423f8f669cdf101420d8e6ea8b7163c2c4901ea8b3162c2c8859721c9399e2498483211938be7338e2b08fe38ba733c4930906399aa2bc44b16893fd67fa84831e4551565bd8b6b08962de2a29c4bb17054a7694e84d8a8a318348b09418a89f11145b8544d9c1e08d4706505d8466417271fce1d1c7e3912762c2351d89028621980a0a1eb44bc09350d98462431231ac63521be11dc86c4635891211fc87a40e98c6a03a2a25c0351c552c7e58f8a36945328a45188a91068a2c6258fcb1f068a2a6aa24c4cd22e928a6514835106762a12514ca15067228a2a23c4b707cd11d60dd8474a88b0484092810709b1510e77782411fdd5106778904f04663fc2a1fc0e308d950f6006801b013d44268848b90a8773e4c23f8f82a8632cf4a188b3e86e71c241b94b0f8c9e2c3aa1cc65105a950de0f181e1042550c62258b38945750c45158339143150d6384861ca8671c2430e8801246550c61a8833b15154f8e8fb93e323a150be0ce81ad019d50b6a168419080e42b2a16d0bb080a42ca1efc3a507460f7aa15d42b067a0d54515542b96620cec536530d88a24c328d8ce210a59353e4b189ca8f1306940d68087225d1dfe1ba865105ee0a1436a877f0f12353c866c193062d20268d890cd101210ac21390d093630d6c4e5496392c625941a489b086870d041a18a3ca853149c91f5427a0fe42242079080a84b14143ea5423a66234624b1c33d06aa258a909c449176d272628a9358935f11444e346ef8de21bbca099213041103a60748470934726bc4d189c8935f0bec4d744758ca20be423a54218c8219144f8541f869e0d344ba541d837650724d3c64f134d50761a6847480bf0f2402f53b38dc61ba49d951ab8a3646aa5b1ca37163e0d245b1541b8b5a0f623e1c7c31e61506605a843ca82f1c0c3828b5e88eb1c1423a54158162017aa09c05927ed41e6157907896d30d6c5b443d18b5a0f42a06c5652819417e7af82b120bd28be19b834d069e28ba580c2fb160150463828709172d2d265a48451088e2d1aa07c0dd220150362b38616961f1944587540b869a0d3c53953f78de21b8c37786db27ed50262e983fea80f01dc03a81b6a80b00fc04b5403800e0024060540181ca0c7414a53ff80ae0f529fec5d504554fee1f083e7099a0f629fcc081036d4fde8eb8208901f12f407f880ea7eb057c04f53f3800e004404f53f191ee111447642f181f60bc2407c5030262203a9f7c5d504514fb601e915aa7d70d3497453e9802a0f528bdc105060645ea9f3d3850a5d4eb628993aca6b30bec9ac53e58ae215dc30b47d58a82374c34887d494230d3419b8a10a7c7050c11551a3825e0d048d153e189a24c529efc5cb0be94f760f181e705d51fb62ea8d268fab1f543f653db8b9617da39bc02b0e6e373a499c6111265472685f91c9216d4f66007801d013d4f5e1ad8a12954b2a9455684bb15454f56100805ea7a70c3c36d86e909ae1a0a9e8c4bd152d4f3e1d483a509594f360f383a90c6a1602450c89f1142160244dc899113616029e5c167013d4f261588fcea78f07cc98853c5800e082236ec0910db94f0e06081b6a78306f44b253bf80fa08aa9ded1cd09f14ee65cd864516fd4ece27c81a5096946ae8d59324a75b0d3c3f0499b8a5248fa4cac995088a266a9cdc31b04514b6629e92d895cf114c2248ae6a72f023450a5395898e1572088c11105e14e3635e87daa5b30ddc96c4fd388ae3f4a180c3010cfd3f4e22589809a2b3f4c68a533180a24cc4655ccab00c53f4e15882c51fa54e2e1b0829aa70f0694178472b80c61c9e39587269e4b13dc27881412399345668a8f2e9a33346479251f180ee15b42b5809523e14dfe29284f6a6cf481c1f0536586ae28e292ec05124ba4cd29adc5171589) (q (ReplayFast.packedGroup 6 0x325c2418bd89b1710241108cf29aeb05f41104ca38b3a32442de8d5f08120abc16082c51aea08840bc817d194535d66a88d7f196205f4a074d5f8812107c6818dd505820b146c58cc102ee088260ec5410a7e14ec5d58c1d1a53182c38a86228b7b16742cc8d0d192215a42c185bd1bf237241628ccb058205dc6c845bd8cde130c3e787f3058a332c15782bb0b7a357c6ba85a9163a0b6c6944dc9a4da16742cc8d0d29da3722261c66f0a7e14ec2614dc98a7e0f6c6278dc900564cc29c1c53f0a764e0a648d4e90b3216746488423083e316464382c1058a31ac0bd8c529923343464884211c020b046c882c502f6332aa74c5990b3a53a4686842318b153a6a7494f100860b1462954f1858a314c15780f901ba318aa74c599084610842058e011bc253a416282af199644e46af54e98b32159c00480031ae637ba9ffc0c50001360621a93fe9a1303446848c8d0b32108c7034d0981a2167468485991c0e360420f8dfd02f20b146634d8181a200fc2cc8e07013e01ec2048dda81a336040688dac9c0b32a401d922681a33604a7494f11b66108c63885670812366c9a18d9f00f645b48b084e901a2532c3df87b70a8214ec30d859f08b200f470254f18b36339ca7882c11af553c62cd94e519cd538635e817d24d253842fc54e58d7a0b1465482bb02f65392a75d4cb08c2026424194eaa9df15443114c958a7e14ec33784c1091611dc6548c951b3d53a66c094e91b5953b6061809ca9d700ec65454e99b02369c2c1841f0842101c6d98c711b36166c67394e91b2a0ef43d791470e761fbc61b802b00a2018c22a9334a9d3166c67394e9057635a2a74c5690b36339c2b3916d086a53a2111c03b044553a66098539055e0b041628d491af632a406e829b063a455aa73c2c5195153969db8d68a9c7031461b54df80f600ec04d54d580f6026a6c0d4d51b02537c20d84191c01537e2c1859b0832340c01c94d729b6537c6f954db8a7e14ec244866f29b60eb2a6fc5830072470c6f4856926560b1466054d78072370c2d383bd228e20526c0c41d1b02160ca6b91c3005a106c613859b189d535e6c094d70ace537c2cd8cf92686101467954df89f6159c20d84052999536e3e684c0a9af31642cd841b19213606a6a81e90b3e10746c0521f807614e404c807b00ea01dc60b921e9b0310142c180392386159c6c085f929ae537c04e8179058a536aa6fc5830072470c2b4856718fa31e46b984e3003211c2a6bc6190b0600e48e185690a8214ec06184590f6a1edc8a3879d077a0eb4244849329ae537c0be94e184fe0dc2a6fc2c12322328a6c0c4050d7a5384a6f85830072470c2b3934305823602a70c2c11afd537e1608c6aa9bb1af42fc54db99624d0c65b54d982f24962a6bcc7d18a631d49958c82a9ab312ca6a84191bf953562c1802d238637ac2b494d123b6331ca69c493299d534627184051bb5533e2a0853d0a7e14ec5bb8b9f17862f341e284c707b9470e23f83ad23861182a66ce01192237849a18dee88c314f429f862708c1532e0bc817d19520b0c6bd40d18c4e304c2b6856b0a7a14fc233846101a2035423b8ca91b4600ec0bc80230132040c08d8c3aa99309f404d47cb8f7a1f2aa63c009229153162e78d72a98701d403d914c877b150429f83bca9831c6c2aa54bf8e3643fa111c177244d04ce01d8179244d01c68a08071044604cc39154bd8cea1702a5dc013040a0a528c2c60b230a4bd269bd3ef1a6e4532a5cc5250fb5043e042810ea9670174a5954b783a2155aa5ac6590cfd52be006801b0135441e88382089ea352bc16282af1ea14e5e04793969da33a9c1578ed0a96716d41ea54b18cc212ca970c32325c152be79182b11f9152b69478296a7734ee4324864116f92576a5689370c8a2572a56c6492957190449a512b8c6218b437a4319a2560c620acc1b906ba022c0ac54a98d320ccaa53d1610d42176c19854a5837e0d4c1c551ed837e0ce41c540ad815a47b2a51c4870916056aa50c7430f1e0e1232bc6570caa1602a4fc7152416195433f509fa13e11fc847549d860e492aa4dc65929330f144109497835a1102a4ac281225302fc30a9128a9270fdc2215491878a4c2a7e5cfcb1f5d37fe0e38dff291f1af40c0548d80361002034c70f0c0e1bd434b916080cf0604044880a800301a40008066a64f16c437a4d2fa64e34baa45d1a9030152262cc83b6a7d316741db45598e2e13542ac52fb81ee03d41c080b7036e04e4927524583c609b2894d14f237609b2891c05707a5435e1819122a19b06fc1c54d2f96860cdc5914a87820a0482500c901089e20fa4ffd0e108fa435a4e1c1bf248a03224dad12906960cdc54349a98aea4fa2447c88f15220d3c557488f86960d645a1488d911a223c01145f38aca17ca4c2c2391fdd05760dc835d011605723c1c04307651dfe2e685f48d2b1e443c6877b0f02433416b41958d2e0654500948913861b5c370830b0cfd065634b9489138609ec0ca86972912270c4ff83090d2e073c38089990c061a644da86950d0e1b848e7833506ca2614114896d042e04bc18c8d2f0f0a1dfc3b889a904aa07cc92541958d2e52244e186990d261b8417981cf05ee26a492f81051bba04820c7c339042e1c24301878304ae063c0ca92fa8f071dbc3b687830f1a0c640c59232a913) (ReplayFast.packedGroup 6 0x1a6012841b00d20fcc04c841f07d90fce29f853b1b46367c337847707e6130204cc069004a186c06885410a7610243d88de51ba2487465e848308c21efc3db84590586108c0618d87190605f401f807b01311ec606887b1091611dc90e8cb68f6319bc012861b0b0e1ed49c143ed9be637a423b87b080d3009430d8069081219bc20d8587083e108c1f68d9b1b4e31c49a18577192a1ed63e787f30b810fb60128423083e10241f68c8718f2138c33580e918b20abc63143ed81a2440a034c025083603446d184232206320a012c06907da009433592c12776130a012c0690cd601a41f693bb00491ece2e685cf09e11ec66f98de927060fce3e58460804b01a41f6802507e6108404480d12292491c004840b0f621ecc0628c21058a309a3d9c53f0a761ecc1e28bc51002279a3d9c5410a762e844ed8fff27c237443378ba48f63102c00487b1018a1ecc7ff8dd1091632c23d9c7af011214fc29d83c50f6627d48c981c714be024456347b38a7a14fc40089f30a7e14944fd853f0c7e521c4fc47b1988a122c61047af9982122c6f945c9890e124465e43f3804a03441f283b0804b03441f991490cd6491c96093bb004a0f6c26187af090612442e444c38986314a2e4c0d1229200249dd92c10cd617223d7c53f184232b406293308b931ecc20582c5198232dca628cb087e703441f991490012009401f8043008a491c1ed85c908c21ec41de87af0e761ecc1628c53268230823d9cc5919f2340c20594c519e51ec66e18c751b7a102ca628db88b931efc3d383bd195a0b1467643f381a2452401f8043008a0fcc21084c3858a31621f9c42118a50fb603480d1243a332c33582c51a1901a61f6841d07da01a42c383f3238600b462743f387e610146f043f388320fa46f78e01299a138c2bb91db29a6332a034c58701a214e420e8419080a17240348dd5182e130c2bb85cd0b960fcc3da8d7f12721ec43d98dcd0912124c35b8dd119621bd424e91d28f6b150429d86bd24d217e4061861908b10fce2c387b50f761edc8a387bd0f9e1e741de893b08c24e0c1d6803707e524ee244849308fe0fca3d9c5770b0e24e46e687b10912124c6e88cb102f2474c26485368f63161c49c8dcd0f621ecca6d83ad1ba21e6c8a3846f077a126c6dc4939a3861ece01c803719e64a2c65844c3982e14e42fb85fb0e1e1ac435e8d7f0986187c94787b185563542261c5f70c3e17ec2fb870f182e161c29c86f5098637348e1802d187d130e2fd854107521ec426184a7093a19841ee88ff0b01130e2a0853f0a762eac2618b6c8f630ea429e853f0a7610ec8a685b1094e069c2c0893b26fe24e2034c5870a720e9c2e7934722da17dc2fd860b0e1e119c0068025007a00ec8e1880b00d216f43d893432256340c2c085b129ad1ec629f853b1bd232dc29284931789172629c8c791812321c2e785f70bf61c3c35e86b118d61ec42e487b3154f187c37a47b38c5e0aac63147b18e1e302429c853f0a76182437a85b10cc21ec4220807f080235cc2928c7d08fe2f123d8c5410a7e14ec1fd8525175517261d3858103c2079c62c82a718c5119e03d94c887e715dc2e78dcd1b7237449958cb087db36cc1f683f318e2304c068853d0a7214fc3d887b5228e1ef41de8d95074a172467381e1081610846cd8da70b9e17dc2fd861f0c421ac437a85b108ce16023d8c0d129c6150429d84590c32102c2fb85cf1b35119e312928f225635246cf80d708cd17261608d7b29ca10846d343f39826034429c8aa70f6617dc2fd870f07e61724305827d295e1ec41d393471b4a44ac92483e08f63266c595843a8b93150429e853b22da266c5d843f38c32150429d809d018611643da87b104ee4be469a83f31b36489c01e803b29ce339a1f9c5410a7a01cc2e483f28f67304c2a0853d0a7214ec2e1856f0b9a172c2e785d11b3634d403983f30f661e9c3db83bd1b2a2c9404e93f30186116430c84070bf2369c06586b707ce453437a84a107b12c965958d9b13362c92595c5410a7a14fc29d8be1078a2ec2592c5410a7617e430c8459080e030c6d392691af6443c59583c515662eec1a38b24965714fc29d8b2b158e0d1c5f64aa781a2150429e853f0986170c2b785cd0b96173c2e88d9b1a6a01cc1f987b30f4e1edc1de8d95154e072c92094290bf2533c9ca919d17ce18fc5f24aa78a8214ec04e93f3018610fc22c83d90c32131c3e8c5f90eaf1c4498a44c38a8214f429f85f70bf61c6c920809d262a4c8c263852517524d1c305843e87db36cc1f684c31a2e31c22dec5f70bf6182c38786970dea19749a444c381a214f429d84c30b7a2e2420580910842366c5228da70b9e14a42fd45bd8b7a173c2058d9a8b7b130c2fd92410a7a02442108a430a4a369a261c53d0a762a9c554840b0842366c6d385cf0a4a17ea1f6cc131b66034429c8ce7186e0fb46e782af05760b041628d491ad235ec65481e701ba130c63882331a6a4dbc18d861f0c423172261c03b02ee4b1c9ec9157263202721f6cce70056161c3a887570ea6451c39c913b077a36542618da307da367c24d923d1a3616a402785bb08aa018a1f6c7570e721d443de853d0a7e189c1f644c38eae1f4426140d181a216742b3853b1a1232442de84091abe328c6799161268633e46ba8ce10d56362c0bc85270a52))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c3888bad17e62fbc22a85e313f2074c21f855709c6460c6f78bc91bf1118604c85bd00d10fce0348313013203442a0853f07e6118431f84690aaa4564292819f175e12b48a6446988c218fc1f980690626026406885410a7e1c6c3888baf08d210fc256c5c90b7111862a0853f173a01a41f98099004a034429f85bd0e361c445e38bcb08aa178c4f3843f2306381a1f9c66900d20c4c04c853f0db6155498a852508c2182c1f984698cd218fc274845517e101a604c80250f5e0efc29c80690a7e14ec3df84690a72026429f853b095911a629c83130132034429f853b075211a429c80690a7e14ec3df4469978a11a449687ba8f5f026429c80690f5e1f2a256c4ad17891f2e29f853b07ca1efe1e28bc48f5f034404c80250f7d17268a480430b921ebc27187cb0916120c6f247cb997a11dc65b45398a8214ec0688025013214e45d087bf9bea122c90e8cc68283050401145b98b72122424384771b4e138c6cf45b99b4611fc2468de509c637ca29cc09907ce01a21dfc3bf1be901a629d854116de0c4c04c80d10a7214ec03483a90b7211a44868b7912661eec25383cf0c7216041fa914d036602d437a89d30f7e11545c847bf8a7214ec3038715172a18fc5c947bb926610ec22083f5035a52c42c040698a7e14ec3dd802501a201a45e247a1834a06b43d084f88f770c4c04c84ad0f761ba43718433263e12c23ddc107013212b41e783a50626034429d84b10dc21974259914d07ea24342c044b3834e10d427c44ad895e12b40d686e908810fb60e8855c87134a7c1c443bda91a1602189c53d0a7e0ef418983ed09664ad45f344b3877a14fc29e83ed0626489438b8be50c7e2f0a1f6c099077a0c4c25983c50f76521c1f647bb81320ef43dcc7110b7912ce0e8942b22b21b6436d87110966525c1f647b1878e1844220469b811a0a32189c53d01320ef42de8717062516f60e8915886271c4418943ed8a8214f41f68b9e877f12246d643bd8a7614f45c4853b0a7a2f3429d853d0a822ec459580990a7e2f841de8bf508aa27f405a84410dd25144a1784b2877b150429e853b176214fc5f0860b293619145fb40998a7a14fc29d83bf01320ef45f04459887610f437481ad0969026604c80250d361ec422c85bd087610f437187b7834e13e222cc69b0132116421d80990d361164a0c83a9077e034429d860b0f6e11a4499894d08aa21323dbc53f0a761edc5f444598f62116401283db1b5a1234a688dfc8f6f14fc29d941908aa27d23dac69709f11ec604c802501a21cb61d8872c8f571b8436b867e8f5310ec21e86e325911e9e0a392648d37150429d83bf0a7e2eac2668b6e88b3034404c83bf0f4e11642a0853d0a762e844968bcd125e0f1434d93b308d224ca3d3c3bf0a7e14ec5e243bfa90e134c1df44618a8214fc230472d9bb610146d643f393ce11545e343bf899214fc1df83f30a4a2dd43d3863f0e591e9e29f8b848e5b14fc5c343bf899214f429f8b8101320efc96687f4877f132401280d10a8214fc1df43ed8a8214f41f6469b8876453424d83cf034e13e431cc69b0d3e1602261c60b2299026604c802501a237f420c84211b5a486464643bf877e2e72260c0b508810efe6fe848d092236b41da8cc68133009406884c30132138c1df4461973a2eb431f8bae877f37ac2de8dc50a8214fc1f08c4b098201442309351077d16f61ed8c4b1b5a37ac01685932385026626180990a7a14fc29d84d317c1130e04c853d0a7e130c5c045b98a7e14ec5c144c389c6026406883b1098513a64fd863f13f1130e012853f1bd636b423f8b7487e714f429f8b808133026429e853b09920ef62668b8886272ddc5c7863f17190266264802507e6138c04c84c301a200941de83f307560e9c29c853b125a106c20e83130b7a381a189c53b06fa302460c8d59045e30346078b2916360c4c60844c3804a0ef41f9916d083a32321f9c0d1004a138c1f98dad098348746f58483198d0fce1f984cd08b314ec5bc43f3804a034426383b11b590ef62e783bd004a381a1dec02501a20ef4881842319190fb65d9863f17690ef6012841b1b59026623f8dea80d337ac1d8847f1b59009629e85390a76009430d841b00d202641de83ed182610242118d9b18e201ec22c8d9f07e6130425084c30bae174c37a855109d20f141fa8b8889d3150429c853b25de2edc2658607174245bc31f8bba8987128c609853922da458421a84e9036e05cc04e44c19b3601ec22c8d9f0bbe13048b69161086614fc29d84c3178a2fa460e86230c7e1c3c5f644c38a7e154c2a88527243e188c6548483178d13062a0853f0a7615bc2e984c107ea0f645d5852724e1130629e853f0a762f84a778be288b3126c2718d730aee11aa1f9c41b0c36532c06185410a760fcc3df87b708b10fce23084831c090fb604c806901a20f6c1d843bd813201a401280d1077a0f6c20f842322be321a1dec0250836369c20f80248133009420d8099077a107c6d343bd804a0264068841f0846452401f8c868133009420d80d1077a36542118098877b009430d84090836161c06885410a760e742d383bd0f561ea48a387a70e5a1ee43f784590b72108c06183ed0132367c6cd8c7100f653aa1f6c5870132366c63884e3268603a4a6785c31a9218e40ef856281334874881866b0985) (ReplayFast.packedGroup 6 0x1c0c4a8486f83920d948e7445f84de117a432c86519a621ba629ce131c1e3832627cfd1054a3f7a615c3a707524e0260bc4530892247a49ac5fb0c45117e139883911e223b422788fa81fb03f422f849691e318541d283a7017e110a464d0f709023e72364d0f308fe436a0e5c1cb10d91b1622988448d1315ac2bc83a3074e305a0e5c1cb027623741d183a70d8a23c434488928d8b1b1449783a5074e1b2442288c9089a245c493c60b0875232636488450d8a24bc22b89308d931b14497827f08a224c2362c1cb0276237444986c50fb623c2362c3a3074e1a2619c942c8ab302fc36444b19192334c49341cb839607140c241cb896224dc0e583591125072e2588689125e072c2ac895c8d1312c449b92d512560e8c1d3850112ba1a2461590c68d2b09cc11546898dfa140434485df1a2e1abc7f6881705761e5c3cc819111e112c62b585790d8e12c434c86c30e1e17da258c57d09621b1c49a8021074a0ea446e829b038a060c0c28d17221a04740899389095e24bc49384bd0606232414290710ca70b047e744b1a5aa24ac2be80210d8a232414c92ed11ba1a4414283a90322071425888f10ab2249c17a8337125e194c34a87988d8b1c342be80210cb6481414d8699221e1b14955924325f1312e86a924721f1311e9368783030131167cf82b120f930fe0e29272986f47649a64c359efa0b147f84c2785820b0c1558f1c98431bd42758b82983b1adc35886f498331acc2f94c178bee2022609c5150959304619e932494ab13fc28c851114a9303e2e585cd0de93036a0393c2875b165c1d64c099e560abc7ab4bf3931248845684bf187fa3c225f3cff7201e120479543f981720fe2094d45928a604a21d6c03922f20eb25f2c67121f52f8e389933c97c311dc8464bcb890e3e0a5e4c5d9065d2f0e89d8d4a921b24345e18f16976b106c5da4bc3921a106c77c4bbd87b215bc2014bb58812433a5d9c449168d2ebe20d90a695cf02d405783fe932b2b9c4ca4bad883a3b821fcc3f922992eae305941a97530ecc00183b08ccb02d426144b1820e196426784b0822319940884ba5839e2a1a350c6a106652e7e2d49354971b16d4107917104112e269cb897e970f175c2738400970b02142ed822a970744ac2384b81a28e240a5bfc2af05820b147a74b7589ae04925b7c1d1020a0c0c0934b6d8cb652725a6c33b2469064638c81909697089c05c8d36945f2d341438b4b16d9119e2e784670bed0d0e5178343144d2db63358cfc969b2d3465d8b6d0112106c6fb8b6f058636125b7c37d034206a41bd8367291e0da25a6c41b1bee4e4c5a64b6d883637dc5a68d1719012d3667e8b4b96960abc6aa4b4b86fa0dfc96b82c519752d160d781a10422049a595c57708e12ca62a39292964b4a3c14e4b1b81220a3255cc0d901f2045490a4a79863a0a7253ac1a1035e048a52fc6ff0262143c1464a53867648d409792fc901f1c0c407424b812217ac1254a4b809e162464d49fb844e01f49fc49f389ca11aa49dce671ecd24e6210841f1df5243620e842321c922262e78400910b15ec2b685fa8feb1fd476b84051db51fd620e840b21151fce75582311d9516e620d85b88f9f090c74c47cba79e12c40db80df26311efe20590f08f77179c2f58bdc8f5f07949224729826e05fa2e4c4d302490a2675e90511ffa08cc77d42878b9233949b485c919ca1ca40188d990f5e0a1c61781db06fa0dfc96b8d47050a22141448dab186a013c680933a8da706bc0d08126850f17241438ca7058a3392143c7bb0b92339461781db06fa0dfc1c086d314ea22240fa87bf1b3200c496b8d47050e1c8c3a88d0722211efe2e48ce518de08bc6a3872d054e35e2396c37d06f6333a369c37d06f61b4c3968d79199e31ba3ddc37d06fe29e43d7c72d0e5308bc3948d468e5b1724672808904824d746888db08e5317241578ce48da71724672823f046236c46888d328b9317246a38211054a359a2e4c5c90422359a2e4d36b057a329a2dcc41d08323c52254c4a91a0a14fe63f821123c114e602293e88953323c29c84a9188e034c2c5853f08aa1d8a254cc8f0b1612a463b8dd70a72150c2a4853f085e15062288ab28a7f14e402585bb0fee1d646e78c4689533224254840b1bad14e629c8d3b046208cc6c68c89058a0abc66187291aad14e61628539198601bc6448079007605dc04f453985823632274c1cb0ab9137e28484de895b06f491444698e2214942aa4145899a46b20a0c14502811186083843f838a048a1f9c52524dd0c4e0a387a708de0c4a1b9d1491e110c4e351832e83230c34068c1cf073102663cb838a80d345241ee4025813201a42de8069013252dc04c831300d20344388871b232a009436985410322149c1b98b45174e2e8c52585e3087d0dce03480d10e221c6c38b854107e60dcc2f185e715710dce2a080690e2e1c4406883130e360fcc293837287e72efc31f8bbc86e7034403487110e2e0fcc04c9195004a1b4c2a0819108c22d341b982f31b7511863698541032218fc2f18b4b14a610fe1aa943281a302641f980d1077f1b6c36c949881a30344034871b06261c4421f9183004a02641f986db077e381c67b8b7e887f034401283f30db610ec1e2872c877f12b421d83c507620efa1f9c0690626026406885410a7e0fcc23086db0e2e)) (q (ReplayFast.packedGroup 6 0x6ec0dc89c48afb079c0f286a3066515e60dd81b9106d15ce28d86ae8ad713e427986970a6d0efe1df90fe87bb48ec0bf40178a2a468a007c6010ad6005c1ee800f09aa243c13e8907122515ae3008017107e521c487454f8e2a19fa26fd4351c7d12c637186c2895f1c6438a828088bf1d040aa44598dfa153a218c0a50e9605621f5c35f0dd50ea60e7871306c20e621d3c6db24490e8e23f8f02802f2164322801683971014877401d8dc21b0a00bc01d126252ac49b801711ba0e8c1b1814b039614ac228892e8747216400e89310e0252ac49b83a9074e005c46e87a710da0fac1d1852f27b21a221f5c3a9074e1e9c495836110720e9444943a3a95624dc388801d002e237434c856b0af217dc360401d912621641d18705295624dc1d483a7002e23743d3892b003a15e41d2886d0d2a4a521d2c1310a1a0d4458d43a3907209fc4228c710892245a00bc01712b90c662ef86228317062c18c42778dae156a0c6c0510e550086772840d1dd1005e0c68021002e30ac27d87b5025631ac1ee857d0ad615e42b9827d04f2316441c833b051a479c048889a831b005c3da83a91b4a31ac43a81a7074a0e9c222843d10d5026639380648043116400b8c6b0d8a24ba00bc18d0e2249bc42884fb031a2124348853d06ea21641d283a70752005c478845f0e0a008449184af07d6374c49f947b0f16193c87384310fd5008600b88f1096213ec0c69241109209dc010886b089220b2010c85908be1c140dd833b09be1e541c5401790a213ec00e83110042063492081491092026445d886118e222bc6e987d90e8e005c41c86dd1101005e92083a3074e005c8ca409990a213ec00e831100420634920814910920dd442c83a3074e026443c886518e221ac30287d508921c1441688392642005e9ec80171e110266258885109f600741888021031a49040a488490e222164459883903760cec34d84af01324aec48440998e0a203404c87d88d3720e419d8705026a0dd41d283a70d364c54a0c89230c0a1f543278913098e24fa34dc8390d362152459d2410ad615e41d183a7232a4f6478485f7002f1af48cf81d506f6150c2be8017003a15cc638827f0c3e030460e81b705c2129433344b190a213ec0c6924110921a4429e837510b224c443684b118e2245c6e987d90f161d1c45b88b30c0a1fac2248705175e211245bc45f0dba224a258c859074a0ea425848518c320634920856b0af20e8c1d393d91215137e34887450f1647f424184de909324ac22cc64510b1063622c818d12862144229884890a30e946d784451235063645b8459031a23b23e9d46928e5063627f83dd24061f743e98dd318e221641ee8917031a214245bc459118e2164382892f0a0a15f42b585790ae631c448f8dd3119a1f643028797116e226c8f68be6918f20e448c8b7490a3231c17c8cae8963193c32884b08c030e8c1d283e088b3180442c83a5074e0ea4474890110a224c44a88947031a116449f485188a2115442848e9888e2452300c8e91202316430088cd128611444a348cd888a0dd442c88cd284a24ba300c601122b11144a84901923e1144491485990b224544a983a5120236bc222892490b3216448a845312a5245648092bb122924064ab83a5074e2404a0c8447124924064ab845510b120fe41f844d08ae2404638891298fb3c6c1578f4098ef0d7c22e4c75855e40e260bc38f28812f8636b829905fe1baa5d7c27f107124666388c16919b0e941d4864f0ca223320abc34902ad231e1d283a9118e334c48c4865874a0ea4327865110c92dd613f885094034e2c8e74907874a0e9c2259419120123de2448be087bf0c3c5ba43dd87be12dc1d183a511ee0f7448748f791ee12e450043df896e0f7c47b89070976521c48a48f7896e23dc5d74be784ee21425d7c4b707be2422500c907096e0f7a47bc3a50752335a46bc08b051923160d586f4911b09047f544dd8cb60baa22ec13b065507ae5d7908e801f0f7c0108017003a0e8c00783a518ea11748658e691fee00ac26e888d03d60c0c8478c7d05f6472c86e44dd874615f4010829920f111761ef8c750afa00841d183a707522804803900f08ba231414c8fcf050a235c26e901511ee3fac63b8be7120d31de010800f1ad923de1558fce88bb31d41d28a012002117463b8c8118fa0bec47b901698fb0f7c22f883904f609e463e883e990331d41818fdc98f305dc04b4a0187be280413e883f18e211244804a0187be244c63c88f104e2280263cc3df18f231f48bd883e98fb030c7b4828098f315f40108299055e0e9c202907a88bb15f40108e4108ba0a641578e4e88bb390422e83031cad11761d48e7107be15f401083a50542393c14c829b19a60c4448488d708ba241a63bc02d0072390263ac56b001e44d2637c67f11f71b8436048f78b12472a476c27b107123a61d283a728311ed61d383a90f6920e641c88fb11d231d20cbc347032d20e647488f710720e941d3844b18dd20e622b883891d323b495d88e891db0e941d388fb088e23b4a0c8455107112be08384ae98eb0e941d3892727e131c61d283a7124d31bea0c88ec98d71494615445f84e2117a49ec3650321242e2fb8f08895f0e941d484c9095d235e1d383a911ae1e9c48548cd919a334c49e4c638bca4c9262ccc5912a61c1c4ab4c598e02) (ReplayFast.packedGroup 6 0x794166c08f1d75074e0f381e5068a40dc75d808b106e219414288328317003400d809703ce079403891f7061a3aec048887308a620aa0acc8f5106e11344754071829601c40ac821703a607940c5415982b20b34436851d11b5056643680710bd601c40ac81d303ce07840f2888528823fc483b90c702f20ab47be418b873e01c42f5886c82b30b340e9886d00e221d40a581e100360794006815910d2219c10b868b031e21dc0c5884528f1062e34586ff1822062c93c4159859a074c436807110ea052c22e88d3042e04bc94087870f0a1e043a28771102205643ea883711f210c418b445d80e2052c4368dbf0f1a1e0494082cd03a6079c0f0801b001a117404b885f222911760e9807103c215b42bd81e504fa17d4424443183a601c40f081e5001a19949138858873f22148274317a51a23aa166c1d310da01c40f381e103ca15f4195887902760b3418b88cb10c606ec2878a5f289a49da18bc31703ce079419686d7065604ec2be886d073e13ec91c85730a3610c21cfc1e703ca0cac09d839f01120c5c166886d0dfe04ac19686870afa074c146845d04fa155a22ec6ff24f21abc0e1881710e61e5ca43838705f221ea1cfc39f062f01c4166886d0dfe079c0f2832b03360cb436b8687027615f40e981e10036003404b831728f21e3c40286af09f6156c22e857390e21404439445d8d5e15cc218c50f12810b360f381e5065604ac09d88790afa074c436807110ea052c1bc801b03c6003447988c310d214f4287845d106e025c2bc808b08623ac41668ece88bb0e7c0f381e5065604eca1e439f83a601c40f0856d0af607941cf944083a721b4038887503ce07941a9835d03a61174434486d80e221d40f381e511fa21b419c835111ce117443e486d80e2052c0f381e103ca21b44738217206e0abc7d9486da86e0bcc43a88fd0296079c0f2832b027621f40dd83850f1a15f44a4853d10f22344196868710da216c1bc830f12b61c1432887e90c0609f44ac486d829601c443a81e511fa21b44738339042e07847d981e7055e40da436c87511fa06fc0a580a5018601c41bc81e70036078c0f2800d0afa0cac43c813b129204ac468809710fa14f41a8808b1d623b3c16582cd157a0e1219ec8c1060a2392168c78d0eda1e541bc80a5037e1f8c1688198862f1bfc8668dbf105501c643a888b11460cf418b885d10da36fc3c687810f2a1d140dd8071110e15f444b92e911210c5e43a88a3067a222c37f8881110e21b417983870f1a1e04038c68b104a01c4181888280e3052c0f381e103ae078c0f28285206e3f1c8139075062e393410e81f51b9e00ac03887509103079c0f2845c867b222c0f381e5067a0d54195813b10b90c160f381e3060a137219ec33d11150bc632682f090ff193c3f4487983ce078c0f2832d06561b849c34875861221b60f381e1221921ae10b889e90cb079c0f182fd05d60ba436c819d0731217e433808b10692166442944090ab073c8e748439086221c1ab886690870cfc1a0885c802f005c44842a39e620a8c7ea483f83c2078c3f542cf862a0b341679152907314444214373982249dc1b94831a76e209ea54836690031bfca5247af906e20d419d882a867b0cf444345578aae21dc4ac8a5f1289155e384855710fa2524098828c8aaf179442e8a5f112d0c36186885d0676221a186c33906a2219a0e9c88b11fa0d1c469414b829609cc13881d306190dce423857d10690c362bd856d0bee52bc00d83ff001a0dca10dc44708aa21020e9c0bf0c2a1eba0a5c00f100250f441388b502960c3410d82811be21b6c36b81d302fa155c06588b90afe007c2b6857b0aea111c45688ab229a131c1de91cd1a612006186821b0502209c45a88b9088e200445648278436114445c421b9156086c95d88b48437114c13e883083f31c3c87f414b90aa50f443f885510be20e442c814b1062022c41f830d05023bbc2c581e31d6216a40f38ecf03ca3aec30c88270af6075c44293e30b76229c3f7821b226e07e43f3486184fa17da42ac85510b309f441f856d0af617da42ac83110aa490422988b490ab221441f48518466391a424d43d2881211613e8096907f20fc41c81e510fe0784a579440907f20fc13e88b8907f20e443f81e503c251041868619050250f422888b5115649049f088bf116218fc45e483990fe0c341a588a8905b3fb41579072901b1a5c36147eb861e084a3dac4a107ad0c3618688bf0c8222f4185830d117e190445e87b5114e079c0f0856d0af6078c26e88a5050a21fc13d88b90bea179483582bb1fa90c36186930310bd052e0a581e100360034418809701163a6a3ecc1e703c23d341578f1e861b0c3445e814b0f6a229c0f381e10036078c0f2800d061247cc452887f05ee0a147e2903504663b3413c8096861b079c0f087d9058a0ac415e830d1f891f660a587b5114e079c00f81e103c6003407c830d16da22941428f1d05763d323eac6fb18c51ed60f381e50f6a0cac196819b0dae4a8a3dac361117e1924458457d828e15f2307c60f04d91d2e00781cd01ee493c98c8093019d1d1e10b860323f618723a0c00f2476025409b472b8c2a5022393c32f06561b762ec8d268d8b04ec63b83310c662f8234dc36303051a266258f0b082e43aa302c48908ee4352284c5090a4214545fc4601837a))) (q (q (ReplayFast.packedGroup 6 0x499a347c00f21e91a36007945c8d0f003c3c44665801e24ca302c00f26311606007924e8af3003c8324573801e46e22b1c00f2415157600791728aaf003c898453b801e44ba011c00f00451386007858089b7079c0f081e3058a3e92240c1e703c2078c96f8f1886d745741b5445d846a090475644319d2608ec7d143f9a04608cc75a43f383c20794a3843bd83522312128c1bd04a10e7e2438604862f01745c6431581764f52186cda100090bc631889f2859f134c5b742cd81ca29e2165c2ff174909fe30683f8816f003c126814b016d094637e91aa849f00e440a41f585f65072088c3771bf5035e28f8fba815716bc377405f817a017a054c1bb27d501c62bf801f239a48044824005829604440fa8217015202ac002807103ca490406b827d109a52bc16640d7849e052c08881f5042e079405580a9000a01c406b94af04f63aec41b84212602412c2948846849f052c08881f5042e079405580c3295e3aec0628e4683eb02a4002807104fa490444c8453105d035e13e80a981ae2274054824e81af02ac06b81e50296044410b904b0ada15ec2fb841f209d035e00280d7022202ac038814b0afe007c0f0856d0af60794006852b0a5217dc8a4847103ea094410b9441208e410c24081791e89094603880050a562274127c451113107d60a5892911de24b4980889081af09e406b411183ce079403891f7022220d4002924103a7114c4704111800a079c0f2807123ee09f492088e308a22382055c0ab066e21d4055833f111502ae0f381e500e247dc43a80ab11a5035e00280712606062a055c34b110d02a6002924100e1001605580a9000a07842b6857b03ca2174a1e80d6815702a4002882b03ce079403891f710ce052c00d800d10ba025c10b8316802f007c00680f8800b02ac0f381e500e247dc0a5801b001a005c002882f0f5e20d404b821701223aea002c017000a079c0f2807123ee074c445830d0376079c0f2807123ee221c097856d0af609f42fb889d02221c2491988970f2a1a44286878b09c2102c14641d380e250f400b81e703ca47dc0f0856d0af610c4469830d01af2184a204017870609e405581e703ca01c48fb814b003600344178835012e005a055c005252e003c05480c303ce079403891f70afe07842b6801b0af615d400681f509b6025c0558887011651041de8ee90772101477240ab81ae07d405580a9000a093c098853d029606e405281e703ca01c48fb837904a21cbc0cc81d30f1a1dcc3c38883219a0e143fc86cb05961f8a128c1e703c603ec128888305d20bcc1c287950e8a4fac448425181fe22540e884c90ab9093e061801b001a025c12741f58156030c002801b001a025c038871103ea093c1f98896849f06e40a580a503c20794045947925e507d6038871103ce07948fb83f311bd074e0a580a506f2079c0f1872f03321e343b990cd070a1b2c38282f304ae137443588e4831f101477441118e224a1a06bc14b0186035a055c0c303ce079403891f711a6052c00d800d012e222c00bc21703a50016054818f113214ec42e81bd03ce079403891f7110e04bc002814b06f207840f180171f4e3f1c128824f0156227438382cf1106219408840ab83ce079403891f7110e07847e383150296078c7d3824f04a202ac441839f0a76052c1bc81e703c61c2c92887950f1a066417887e88157052c12782510a760de422e4017831e226442e81bd03ce079403891f7110e04bc00280ab03ea005c13f856d0af6078c006943d0bee4524145ceb1205e10a4816401790ba222c92887950e8a06f40f381e500e247dc00b888683eb030c29d81e703ca01c48fb888702960de4128824f0516220c0fa827911161c2c1678e4d0e6e41d2145c14b049e09e4088c1e703c614ec0a58379111649443ca819901f60c0c17440ab831e226442e81bd03ce079403891f7110e04bc002801b001a20bc04b80ab051604440468ece8223052c128882f014a14ec1bc83150222220c22ec2cf0e160e7e13d888a822314ec0a5837903ce078c088889504f6222c3859251060a1e3443f889e8517003400d8097105e21740f1808d1d61063e00281e703ca01c48fb814b042e2384054818f08a620d20c7c27d03ca07842b6857b287a0a2a054c1e703ca01c48fb8842800b0014054827904f602ae417889908ae2272002c0a9113202ac05481e703ca01c48fb814b031e09f4445882510ba22741868a530c0600145a6418f83ce079403891f70296222c42e882f061a04bc052925124621e320c5c14b01af093414040ab8152079c0f2807123ee221a054c1e703ca01c48fb814b0afe007c0f081d703c6063c41488e1073e234c186818b24a2408481b8fb301861e343b6928d11b209f4471860304ae02ac05488d51c8e00ac0318735228e1c8c1e080d7208a411c1e291cc873f079c0f2807123ee09e441a845704f6238a0c7c18f08ba0e7a002c78d0d1e1a343b68257015602a4002445da87a10c60f2834504fa07842b6857b051717dca20418f873e079c0f2807123ee21cc42181e5029609f443b81e32042180c411827910d2391c928818f009e1e34347868d000a1db40548256800b07940f08fb303ce40dc0f1902103ae413472385a90b1600ac3a68563000a1d7414592e2873f079c0f2807123ee006c00680970316074c4158843062f) (ReplayFast.packedGroup 6 0x77c66e859f058a000c65084dd81ba35b20efc30d09521af46bb85670b3a35ac2a2854907f6077a154c6cd061a12a4154859b0b3a35dc6b584dd02fa18ae2148c6689bb151418684a90a8614ca154c6cd061a12a42a1854519ba0a9e16293991941077e2078d6e835706ac15482a703bd0fce58b8cdc83bf0c3425485430a8a2c5c5e0806f1966316a0d5c2b10ede2f043668c7f09ba01bc14181df0c860c34254803b02f61b940d5838f06ce0ccc03c809e83bf0c342548c8f18fe161c02593a303be33ec1d0862b0af619bc23b83f30d4e1af43258d0f100617143f3457b8d9a15ea3b7cca5061a12a42a1854500de32cc63646cd8d9a0af458b46cd861a12a42a185450d9a0aec15b93b119c51b460bd93aa8d9b0aec15e8c9887e72f0403786cc867b15142a3833d273a0fcc65c46cd998a316a314c6270c521b3467d45c58b8a171c67a93af19a91b369d28cd88d2325d44b6850112dd07de0fb8ba08c8f295c52c845712d5190e1578c648c7b144c27e8ace8b4b27a42898a028aff113c5d0457d84f60da22bdccff1afa326229ec27d25dd13761578cdc87e70b1467d433d8b4a32641578c9e862315dc2b485f6861b0c342038310861b4e441864311862210646ce4311862210849608c7a81a7013c02880d28633001c9ba4311883e101c6f1430d8a8a15248c493a9061a36d42158c72861b10942138c9285931f4c8108eb104663e9a142c621154d08763e182c51a99086e74882c51d5507de226844f17a9075e2a5930c83a705c48ad4195828e1a8c9c2832f170a06243d3418b89f649ba0acc2570d9a49d200bc817002e09ec00b81d703160564305857f0ada15ec2ba8195105e188c2fd924108a6226a0cac01703ae062c0ac860b000a15b42bd819506c624d20cac14b031600141b49241032a085c0e98834832b005c0eb8195295e079c0f081e51d6e0abc74a41d78e3a075a0cac01702b243fc0ca818b110a4904229808f113106560c58017000a0cd40a581e703ca20bc13d883703ae0654442836324821af441a884d042e48b441c8c7483af1b5c387830c832b20dc00b8159032a070ca5f884c832b20dc4178159002e182c0028335070a1e343c0819510b60da42be8319108d06560a5824d000a0d8c41a9253108e065429486be8317001400b827b06e20d9c2bd801b02b215f40f281e72952069c305821a826b3a641578ecc802f00140c58395071e005c1f58365026a079c0f081d7100a1f6415882c51f89075e2b6857b0bea04d429e82c90296079c0f081d703c60cf44418887104a228c142821d0c7a191c7e28ecd204a41ac0fb92ff1bd9005e002838f059204d40f0801b001a025c1888361002e221c42f86431d310c46002836f062215b42bd85f50036003404b8135102a0cf632183f2802f14f40a581e703c2085c4418285002e3f14182c2c51e990b4636882d085930b2409a869102960934002857f03ce15b42bd81e30aea07941408305071e228429e82eb05d2085c37081a506660cf209ac6910afe079c2b6857b03c615d40f282f30ede0b2426e82eb05d2255437081a506660cf445094af02691dbe348882b107e052c2bf81e703c215b42bd857503ca233c4508285042e0aec7d74135826a001419a814b042e20a48cd85df0ede0aec40d482b905620560a58005049a0a044438361102a228a415c2f30d22052c126800505020e5441583eb107e2392415c56d003615ec00680970bee20a60f381e103ca0aec1528e9710473ebc11d8fd48d231a4440bc2f3286d2016002801b001a31e2348c6451122052c002824d05020e3c29e8217072a07842b6801b0af6003432086430d22025c74c83f310be0d842fa4691800a0fac1b288e68c8714f400281e70036003411982af058a3b3463c87d88a7b079c0f081e5206a0abc7d84135800a0cd40a5837903ce078c0f288530c06201441f88570e02190c423853d102e20cc17582e90c9a1b840d28333106a1a4409a882f261e49d240bc643108e214c41f88570e02052c3018005066a093432892d9106a0a041b0864110b5190e41f8857100a052c0f381e103c607942be883523e620cc17b8285206a40947e28643042e1d8c7254805800a052c1268373871e0a0210dc4012299056640b837304362014411827b02b1208e95d844911fd2016490891111f2113495b894c86e7205c10d8373089224821b9c3730706205c402871b24822214953830c86e7205c00d800d012e07940f38383000a0dc41b394a90336006c2bd857d08061c3c1b988058892114c48e4373800a15b4006855b22921af47844319863213ec28092c310990c6641b86ff000a0cd41c5878f100a0c641b948179082086c4298445109a4aec41d48158c922242408c27b06e1019e0d481a100cd1fe629d81228fd3016c690415d8a1e05723f1c1470d464c6c237832e8fab04dc0c047af8dae4a9a34dc13b0d351eb60e291e302fd1e5e02891628f170ac47e34789817a008a3c3c093012a14ea3c2d16d0ace48623b8c07b007e026c3aec5990b9e2182232c0d508c91d3634b86c08e9701dc9fa45c18dd21b6c33f45bf81ea1d2a2afc5c10abe16fa397c02900c918e62d693268b571eb42d5400f801e18e20a0c00f02811ca600787288217003c0854137801e04da377c00f293d195e00786568d97003c97d46af801e)) (q (ReplayFast.packedGroup 6 0x6aa47fc4051e0923f6906867f0cb60822085c09302150c8e2ec832291f31a8c9a248f58c0e1a92314c16508c618a4003809a91e7000c1ec465d8c720f5c32e856291e34d2c8b8923c86470c8c11448ef88b64732476c11f023a0602475c227045200242b39134895712ac21a81a291d319c478743018e320c02473c4350c51239600183d691c7006406048e1838e060246fc1db07e522b635a88ac91bb17bc38785f10d66236e11281aa91b31b8418f82ec91ab3f141588f1e91a7133423048d1899a048a1e9c00307a522767f1889d1edd233ea118e24919b124c353469d8b9a1a7427048cb96521984270482b90562d82463c9ab05f22712401cc0910064f22462c3cb0b6d230e6428064918300f48cc48bf8c822e4a45ec9f10c8227ba2d2c5a509fa14044f8429385260ccc351846a9177073c1f848b9845a226e2b7889a916f276c22589ea916b054c5f248b388b622c607191cc915f3a0c23f8e88915b1aec0d548ab9dba19bc77048a997ae2f7c28d8a5a914f29cc2898a6a914b124c24890da8cc73dac24190a0844b198c32f84e0829709340a58381044a0c8429d81a289ef050427b48a38942481a44fc451113d22862eb81aa913f114c4f0489d855a41aa44dc5770ccd226633381aa912f1af41b841118262044244ac1ab06660c34333489386420d9a448c321010236a2445c3210345221e35986b90355221633c867b0355220e57b82f7168112ae02d84aa910301f4060487f838a05fa43ed415026d1a4e2fd869309c11bd637a908890f7195c33f48798122023c4b34877822a046c0d14875a0fe101484048738c0e15ec2fd44a387c2128c1f348718cce15ea436d1551e111c9e03c8727044d21ae03b809690d3135c34048678ce23bba432c1f3185e0c34172860709c1218e03b93ca8deb1bd4864486183e630bc0d1855707e5217e38686c090bb069c0cf8182908f21744238a3090bb0d4c1a88a4890b705cc0b381a2894b12942d982e709ae199a42cc33d0f4a14b242bc85706a60d4452e485796ae0d7451a4853838a1f023ebc2c51ebd1e766c9866f0fae1e72426c53b0b39212601f809a908f0d745a1484589460f4a421c04f0b524d82420cee9085e3b9a41dc46301351bbe0ed82088c131c5434c85f10cae06ac30486ee907319c47544837826e068a41ac0dd004520ce06680cb034520be4178eab0b0a3aa2417c58b0b223c5a415c2f715f520a64be897905f2262a412c5d127350c7616082c5055e3dcc18e8f5490370c3414c47fb8ff6206c780823320a5206e11a82411d7d13b627683bc902f08fc40ac23d1e21204e2a68d88900b050c0114803858a30223fdce9f200a08ec7db47f19f7e3a9c11d901c8fd3050c3ecc13f00451f5e89d855e895712ac95e47d3810610023e5c605019d1f0e0cf926a8f7b0dfc08281a28f6f071c154478b96fe1e2c790444387ea1a7c3db84428f3f02dc136479b84b62e123b7c05900aa068a391c1a7230e448430684408deb3df473190b900a203cc39a873b228e1fdc3eb82b91fe21bd433590b68deb162422393348dcb161c89946d1a3e61d542374541888e1502366c3f10d97057c0d146a7a87611ec2468f7e8d0b1a641b086c28d0702040d143018cb60c0232cc1c902760d7c0bf464b8c962aac2f18aae8c97179c2f58b988c870c3c09243fd87fe0ff42eb84f48997196426586828007000c3f44639800618e2142c003050918ae00194ac8c53000c60646078006303a2f0c003184117160018b828b3b000c61f457b800630722bcc0031571152600185e08a8f000c4fd454580061f2a2a1c003164914fe001943e8953000c62e446580061b2a231c003280d116e001912a87e7000c88343f1800635821c4c0031a390cf60018684861b000c94742a9800649ca153c0030af1038e00180e2843f000c94841fb8006204a0efc0030c0d076e00191d6836f000c3f841b18006455a06cc00301b106ae00186f48347000c0db40d383760cec1c491fc815306ec1a694a1015101ae00187e907a9014e3a9913b2669012e693856703e1011602283b88007000c108800300a604740698c2919320cf424186290096000c1078cd10346076c014805101aa0e842a285490e6a451c3de87230782119403583f107fa33d20d1c04b01a632640798c288097012c069c2c51781012e19e83a100a6151c2a4862919de118c64c848301aa323c614858701a600a4025879b100e33a469183db0aca310a025c1db0e4601ac02581db226e1f9c39181fb0b8a087c1268d0f25ea3352029c053061a12a40d881a30da2048a037c02b232e46340d5405380a601ba0d5c02b1a5901be0d58d450a7e338c1628ca501ba0c34254806f266e31b2029c1df0c4e14fc00181ab05820b0c66c82a719d2164c23f8c8f0af619bc61480531b26343c3cf86ab0ff50a9e16082c3061a12a46c7806f18b5077e29f81df19f60b046c141df88b64e8c19e40038d9a000c6b282c105860fca001c6cd0a8a152400181df19ba07c463384231aee4e3c6b7866b082235aa0efc1df0d9a151418684a90a860a9a0efc6cd0356350c18684a903be33741628ca100de037499b8c6683bf1b340ef8d6b061a12a435e8d77000607c431541df8d9a000c0ef82c50cd633720efd21d1941000e36685450a8e06ac6a1939d1ae20c3425482a90d7a) (q (ReplayFast.packedGroup 6 0x2ca414d4c859daa3f5c12090888ccb199421d4955a82e3002284c5090a2625525a1c41d216d205e40b8b4306b628c263ecc7d058a3f2a5cec48917952c0e5ce92d1160524e611e8f16911b510c86445f58aee17d240bc34f069a292240ac815111a205a2dcc5b91271320e22a921297672ecc2298445137d2ece5d989c4927324e487184231ded32067628ff4977f111c22a89da88ef11dc2458f28977715cc13649e5977e2794504844f17752796225845713c9035e06b8a5698ff403c2418f2a911b090c44647f3a8f21fca63dc46f0d4d31e6753854d1d49309e740840b1ee52a565d58622942f0b041558fc890af122423b90ae8f17309c3c5435590ae2b1454a8355142d31de856840b1dc931ce30a941a9593043c8a74a93889a2a4a0bac1a5159105a60ba8169034531c637686df0cf931b60b88165034531ae14d93e509512efe5068c03089a2efa55ac4451569319e0118b2981c22ca2462c8c50ab9233615790688d4f233424886a698cb1bb436f867e98c73c9c1588fcc89db22841fd40e389da038a4bcc0e501c225e414b4c5d91421002595c70d0cfd22862e988a08baf2cac20142f18ba6175c44240eb85e203aa625cc4b1305316662c8b8498b71c3443d48db86fe236a0a6cf0d029a3e625c3cb8703550a76192918f05393166985915498972afc22b8ac08c6f1ba437186370cc9310e44d81aa948b4b1452249018e1a240261fc9c1195e27aa2fac5690be929465288971089a29a261cc665088130ae3718440985330a46158ff9082a3a72615c40d08223a9a614cea11fe6109c8044be7957e260c2268ab0959306740bf45018a961402553c19f23691ca6002872888cb07142324a118a322b2246bc34b14210d264898348914b16c48a1481f89162292125c35d04951be63198be68d0b1c0437c460d837a207a221c60d08850a3e084828e89b71c4c342448189b6120218ac1030629203e3198aa683b707cc0ed46c586be1b121a8c35111ad0dde1bb880e98430714a454c1da11e101484c4c118a3a29b2607d2991592295a606cedd081642625d6cbad2125302620d840521392f2e604848b1795302686d84911f012c065808c0896d30b041558fd096330bb49ee855694bb00142c0887e91ff297447f4a3b96d228ea580c419083e425227cd1d309f11abe9ee86ae9107220c17a8b0093d327a458c84211dad103e207909a981342a420d9090965303940d14605800a18120a1c019028634aa58cc9e921212b2628f852317b11d363a6852e917f22fc5ca48cd919a468435340e381c6171247fcb19235e23fa53eca9105f62ab217ccaad15220be453e45638be21c3c2b1855d1651245638781f3185e078c48a48cb919606aa1a4cac927ae2a82128c34904a12f9e18f829697cb024c04a802297c3102473248f5827a23d23dbc3710f6e0da25e0c4e50a592ebe5518aa9097e2ab2566c69906a523d60d483bd027623d2564c34f069a287a563c493090642ba561c705070d2aee55d8ac315a612ec5634ac3959a12e45644abb95862aec55f4ba5807e218a5ccc41b08463b92413c82706e12e362b29148895b1f842568a12970704843c3942e96eb4c6c23788f883b730bc0ed4acd897e2aee25e8aba943b2a7c50e8ac301522b320dbc56f0aee199c0db4b6f82ca20ca5a6c63911c92c961f2805b02452c8e288935a9597141c5654b1b8b0e210a58cd1af1ded05060a084f2962f3a9c11b8fbe95f708f41188ec695ef42147ee823d1db92b3e0d280870aad1d06002874103052af6a6183d8957311bc90046618cc221da553c32701ca0a7253cc331027e206c1964a67a0963bb41198fec94cb00647ff4a5f8532365a479d23b2302464c4794a5d8842101c20c8ef294a74b044054a2387c218e49fd49fba30a4bd44f9c01107b119863a5923a8b6f19842db48c58cc223124f4c419083a3b7a4c2c087026e050c1b6497986fa068a4a0c941047e25e24adc58512b525e64a08235209925b6387862312bb1b8c360495b8b52242a49ac9351c89256601d83f092af1b7c378862292ab13f453348d180b60a9c46883d880b7016c08383d8925b24b47d6475b8b521d6c99d4931926208d411f902092a7162c4214935926a39224a8d03b1fae08d484443f987f23eb24a6c6d919b525262b783d8928f10247834945846a0904764493f8b1624fa4a1c9431c6a08e471d4943846a08fc7234941930a3f0249fc02b24b91fcea2087f3046e08f47e147d98a8e02043ec48179d4a205c77549379d7208e476a49358462398a499d0d920b124c67d182391f4d24be8208231211124b68118231205d24ae2ec82289253425476b823b207924962ec81aa902b431440a9018924708f47714921847e090476a4417882e477a48fcea904763f02422c003108a068a20bc417223d247648e8243046e410248ed089047640ea48dd0891daa10a483f4919a8de246411d948092333a6411a8eb8922f041c333434386860d441ae834516412456103891086730ce45a1834716310d4e38786c086730d4c19c8b2292270d2c1ab8359147924462f785f10aba236a487c6b30b9a17ea485d35f000124260219488920f0c6c14b85770e911c0e040822c8df31c0c37c8c02920b28ec17b8a228e9700ec3a545019872146c2808a649117222c2a349018cae19f232ec70f0cba) (ReplayFast.packedGroup 6 0x1f064bc82988e9b11ec869460988ae2f722bec58123a90d4e0b5883a82cf09f400b81670e2a0d4c3a685f10bde21ea1a9c3530afa1d3430482131a2e4e4c3d6460982ce1c54340874d09aa09f400b809d0426166c66d887a86a70df40b3871516da09f400b83530e9a182440883eb04264e4c2cd91d510f61eac08085770ba2297a3a6c1670e2a250a356c7c51f2a11fc7c2435386fa059c13e801706a61ab4304c5ef0c111ab61a9816706fa1c545b685c10f5629e42e88cdc86a7059c1a981670d0213545b6827d042609cc0ca852d0d5a07148de803d11821eac70446ad82ce1a0426a8b6d04e60654296827d013a16e2295c27d10f111ce0bd91ea82cf11cc457847302ce1d340e291e30a56523c3d6452b8dea11ce3a6816708e61c3c452817b0e7e188a239c1670e9a1c3c0e2812523c61f0c99c87c108e606042958a2d09b111ce3a691d502024ce40e291e30f861f04543816710de09f400b86ad042600f40f8853b0ad201ec4cd8473114a05f442248a592da059a356c27d002e1d348ea8101267207148f187c30f82059c109803d03e2230429d8569252a01ec35688a502fa103a452c74d02ce21bc4da8934908b1a9c17ac84505f60bd45864167914a22bc3a681c523c622940b386f5030122969dc88a502ce1d340e280f704fa255c1f38115107616e2452c1670e9a071454388a5134609ec44149a38e9a47540e291e30302040c99c87c30f8209f41f08bab042600f489a856515792296580816782ce2294457d393042522969dc874d038a2a1c8ea933902ce09ec95d83e10dea1eb41b48d5d0a5a22943518284908f2f5c3208bd88deb345c10943398dea22ba0b3c1670e9a0ce438d8dc10c4643fc8688f0886732534925833904f609f44d1484595f20bdc5aa46f589263bd219cd48302cf084c13d874d04fa005c0bc816702fa00f48ea853b00f601e442391d50206040499c81c50f861f04543812504fa1ebc261910f14564aec42282f906721bd420d8409215928ae97793fb0a5a15c49de484784fa005c3a6817923aa084c01e853b00f630223a6c74d04f628ac423827d002e32ec423874d18a216e4387827d0c4643fc78490d10a4a4bba65dc5f10bde33e4441474d84fa005c423874d0be217bc67c92bb04f628ac4d1c9a308a620aa3a6c27b108e1d346688cbb129a492a65dc3e7096e13ec3a68335108e1c3c87f92bb04f628ac13e882b23ce2eca3a6c8470e1e4aa495d88470e1e1d32515cc5104fa186465d8879257628aa65dcee11dae38447578589005a2eb602785a9197528ae4238cc10bde314413d82730c320f9c26683e119aa2eb44f487f50d7a1d848df8587145610747299029004e03144214a2b8b0e3b5c7088eaf1daa00b442184531455337667385fa908f09ec423862118a209f466e92bb24de21e429a82130b3617ec2e885cf06e24e14514818e99bb211c62882130b3633720c7c18f18ed21168f187c309862112423ccc11a0e4aec423827b14f9211e6288d07257609f443c827b108e0dc45cc8ef09a0f314459b4cc19982084a682c1a311de01fc1fe4bff8a2613f45ff4d03938a0bec5034d0193ae0bec4de4cff857a0a947a74cfd80fa21da5adc1d1150d2c4658882f516b533ee00181a300fa008a415c82b05ea0bec5894cf9844a492a67bc53b23a92a6628a8cae8d0701f4341421f843e2a6267ad373220133ce08a8cef88c64962676c0dd095133a647c8b850f4d339e2cd8212957b00f455e4b89894224da4f9d1bf14523b5213fc27f13e521e643c8b88998309f46604ce588de24ea2f0c49d0bc1338e1a18a8e997b45842074943929a19fa356d1cd12750d4e3d583528d571aac35690a8926b09f465e45ab928624d21e0c5ab078126c6a0f89b112c9249693d89250e91338603f840099bb17ec66dc5cf0a6e23fa66cd14d035a0ba2567c1ad159d2af604d8011157933562f7861f045227ec2d8833c99a701fc0d14cd18e66333e34c8366999705ec39f4cc79dca410c11d90b6998b445c77290b7085642ca661c49d23612cde29b85b888270aac1618f4c881f2cdc2098425081d2cde84a90a9081a4272516c62307c2000c5d54951868a2cda491c35d068e28b211cc92304722542660d483181200f4a6a4cbda84e535448d4cbba38e16ea209d0910826422a47bc8f7213d32e61628e268b8b452400585c4994f116c23544bba24e329c4fa84bb140d32de1528fc899670aec1528e36996342c423f90c0995b41841578fd89953001c1eb4ca7897e12e44fc45ed8bda4442604cc0928fa42520a4c013029125ae048808f12d532960bc809c99472ca414c4c8d80860fc2644cc8d191132860a58366993f010c3474c999da2313c63ac23318e9325e0bb80050f0d07ee0f2803b00f249ec29d81fa992b0e5419181aa956f2b4c55b898a81c7038c0d14c91811e380a642c615190924ce6488933047e08d48244c9199224062642c0bf04d92a6694484e0926f06ac31c8666829300440a4876e925f08941754239847208fc7d8491d923a24dc7714923925e3f8a3e7c7cf190a248c7f14921872a0e4c1918d0b27de2a640d582e711151f3e64289210f9d05762f286fb02b92ade2268ab69927097c9fe4c919f7a08e47f5450f8a1e27f2647c0e50661323615d82b71fd51f5e3eb8fd699133f741609084990f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201c40587a3110e1cec3268065009e013416c8499160d27ee310878b187630e4143841d101521662268ba6908f0c3c1f384d31ac208446ae8cc907c20f9c25b86210c3e09cc13d82f3164e0c0c266811f0cce27ec42c8d8f1b1a33246ae8667181e211c47a81831ae213fa6c7ccaf108e3636353818908d61e2c6b8cb7506d1216642c8b549ac30f9c26983e707c2133413d82731a12357466486210c3e08444fd8b270606199c5aa885916ea35c25aac36916a934264e0845316a1279e4f389c09037342440d4d5597b2142c5e64353813a00ec1a94d1b87fa13ca61cc2850c3e1a64315878a9667035c4b44a9395262a6a4f3c9eb134a279c5999150818301d40604bf9811629ca5c4c5cd1712181a5f1c45b126d2f4e15790608a2f25bc28b89749743076c104491187b610f21c6c9110719276e0df922f0191220644089eb08922e82440c44508a6276a133c26711012d8e754840b20150cee5b1845306752e766aa82b71ac12c864c28afb221a0df41864abd80fe30e228ec4fd0a262af227fc4ff0a2e2f4a282c5110a0a14745fc4a8f8fae293e6ee910c916b0dfc45a4985a60e1f5a4b1c4b71739244628c896291a3156468d429d81020a72073c46f01cd22ee5908a8e8c2302f495c43cf8c220f3a342c54b0d0917561b08be284d71754135483583ce20d245bc0111309225646883d489f30df444a400f801e13e245ac70f12211d060e3874090c3078c430486583ce2192366c03b0d991dfe1bd88ba89571bb4255429385e622d2073c0e7052514262fa877f0e4222621c6c38d0a12293a106c2bb20fd07de10681f7116d2fce9a583e4962f35ec8864afb8fae2c7488643c98792342a533c51b157d29465f98fd3130e113c559496995f62c5c533484594a2211422b8a5112d221126c5ce8d09063c2a0fbc45703ed3626a328e3a9b0f04dc0c24d85840609b2513c35711ae0cfc5134d83841e32141404d7f992606aa590c34b067e0d645904c8f8532323c14b4d7d9afa0d5c1a68a9a9afb28641a58a36953b4d9454e4d7b81ba2c745b48294959f2b3c1764d79847a51ac118840d1d8135de046898295932b246424d699ad226262298451131126be22989ae9aeb4eec5934d598bf235646b9c30910a935666ac8d7327762c9c6ac4d73a7260c448868d6f163935666ac81250422356488283110bf21e2c0728d5126dd356626983111ab20c24181811f050208441c0878b113e02fc6514d5989a61f5c3e1859b0bee4f6c2e78d589ae311ac35340e585320a5c07291be9adf084c669c1ff050120363888525101909ae13593be84cb099414047c58f8a334c4444d6d86062a1a6b5c78b0fae0c0c14c4d69930e11545684d679bba2c74082859c95f72bec5334d658ce21b926b0c2bb1fd91f5e3eb8d5f85760adc15e8f208faf1f5c16082c31e3d1f4e36c87d2962312e45884d59a29a227a086c205021a017a6abc1c12781355688c90869aa316641f3469d8d3a0cc26a7c209042533fe67f905e9a9b01041f84d4987c24d2c1094d3596520a52673cd3505820b0c79549638a46339a19dcd4f12c626ec19d89749a8f39c460f8e169a8b41bc1578fe89a873de41628fec9a770f1c308843a810f04e40434d37a21e4f9a69acf77058a3faa699d14d087a18441eb4d2b9c1a0b147054d23a292076c9e24d218df2500446f4d1da4aa060268dc43b087a01549fb4d0f83a2134c09148a99f32120c87945a58b4a22a2686c5950b26161c7fd40e3893e12740714d0b8f12110263bc2c51ee10e8e1d18c769a130df414a4c3b8b624a6a4dfc9bf138d0f4e61d83d29a0f1c4491c439187221c825d1cbbf13da11245d14ce78a1a2fe24dfc9bf1389337614a863306612ffe03e8bf780ae0302454c8a913d527f65ff8c050a0e2fda454ca090a0e27f2453c8a9114e14542908c04882342cc20890ba99b7442c5bbc45508a2274a462c8c51195147e28f8b770a1a290228fc5050a3e290a471c81907e2238c07c4b878aa22e1a66ac02d006e387a668d10908a2513a531c1c50b021fe252ad23d22ca4d2a06bca5514c6035a4efc49b240d227e44f89de99830d5467180e90d4d320e0d3819f02fd2d1e03f8ffe864f0b7416f8327077a068a51dd40b147526fe2258457137d27862278b4693bf320c4ef844713c1140622b85008dfb10cc1f046858d0a1bf43838c06961b2c340d5478981721e2265dc0550881302622080b9111112c636d84b08a872ca42a1401d8db200724b4c44b12d116dea33938e879f0f3c2db4a6588d647345328f248747107420283a297fb044c0d1416f82de058c0d14b0d83b6185a364c6c916192eae7f282af20d92da6319910e864f068c1938c8696ab0a5c3c548c58dc6231257cc0c51d351d3622d91d2873f1d341cf4415882a109c856474d890e12343a640d794aa035a364c487091a42c2074d38501d22be21cfc39f0d912c36861848921652be6196832b0c623e2a531c5050a3e298a55ec45717f929e609e84f2949f29b42838a62945b115c5a84a2b963a0a64080812292f325e407449a3830e46f46ee4979a70a2072416cb691059250e9c292da85570aac71b493585863cba460c29727ca18aa457c66f1d5122960c4878a8ca722941558652914b41c41578fea908b29444b7844f149d1f4e37086e90dda232a3e2c5cf0fa5) (ReplayFast.packedGroup 6 0x225c959827d237e0c4452743d39a0e4aca072c6b909a6018426a81cd285e033c05880af23f2464c91d82790f060394020928b106a159c4138ba707fe105a072c1cd285e36ec1e980c301ca29f4a41469d800a1a7235cc061285e47e40e680cf016602c48c987d3277e15bc2b38427243a4fea1dbc6b9076d1f4e0308427099a073406780b1015e50bc8fc9193247609e43e9866b251615949fd47d384264d9c0218835104e4432213c1cd084d1ab6413832a8c9b166c9b7456b8a5e1b1a284c11503ca036443b88050a8d13be1218e3a896b07cc6178a8723c60fca1dbc1f3185e181c1db444b8b3617da072c919123e19c407243fd89de10021dbc6b90d66221c1318b0c86ef1d545b684d886d72a8c2f38b7a83eb2a1c8f187c1104d06ee79e893b1c5e1ab400081118e761fdc6b240e5923e137c3fd858717564a82054c081064a38c46434061822e04740e6830306120c3c1088271019e48ec8c080610152343c26480e5277e09ac5c285470ade159c2bb85d90cce0cbc0d582990aa21c440058349206250b2072c0e50aa207348c99181247609f43c588c1237e4ee2072cd07277102a60e680cf0162464c05480e5277e15bc9fd842681cb073406780b1023a02a48c9918104fa04443c5818903ea03942b8862f27f65212088c11d015207348c9827d0f1606244a186a71666517a054c1cd019e02bc0519193230248ec08b811d05e612dc13e80a909f60ddc97a93bf0a8e159c2bb85d9032a0cbc141829900160edc26681110c9a06ec6be8357069628cc2258a9c837730d4a3b836a8223517c08881bb195e0d5c51a4377823a1e2c0fa91bf01ca356c14a41f58e4214c40ca88c08153073406791812476045c05493bf0a8e159c2bb85d923ea4522054c1cd019e028c8c99181247609f41f782f301521c844609289262607d2054c943050646fc36382950016522426683fd151202a41bb43fd92d2233a1f7c11d0f1507d63f9854080c3073406780af23260c241b8806103ea341c29286bd17e107d6030830906ce0dc434c81cd019e02c48c99181061e07d427d86bb144609f41f741f580c20c240e680cf015e09c418181f525ea16e20fac1cd019e02bc8c9923b104e06241fe88fe80c30c241b38371039a033c8c99181247609c4187830304fa07d40308599248e133428440a9815212d428a84fd0896293225ac64523d102a6a2d80a886ef2d3c088870b070e1e443bd837708962c0a1bbcbc725a22c2a1b5c0a90fc22bf45b28b5916ba0ddc51c40a994d22d7c0548bf483774c2408887e128ad04465a88a57179a2f1458481bb0221086e3e984b483eb1a6408b811d04fa341c68784c90aa20ec42b28567281a4efc27c4061861e09c48c081cd23260c241b8923b019e0474108802f0606018435d81f50a5e02bc0c4856b28122b9c40d856726ad018613e8271039a464c18480cf015e48ec08e8211005e0c0c06184270a820f6c030818927420dac26f891f0ff6035c2c387f124ba086c30d905a80c30d9c1b88699104e018468c8d1524ae1cec06b87f71bce2992467d45f0c9b191450e43ef896e2914a1883ef26b219145bc41f586e212dc13e80c3104e4efc135856f0aee22b43268667092a13342508a4528620fbc46781f48fb3045c3ec85488c972ca432547b782fa31b43db86df0dce1afa5f0c2ab1c75164e728907f0b26326a155c2c105552e665cc8a15069a2a425d5d1c500012e9e51491d1102d2e661a583571461256e30d895a95070d9c1be82710d3e328c4138d270ade0fcc109414383c200f489a868d0ad2050a325cca327ca206a213c27d084d01be325806e94272a0c1a08a129687089c1148011129110ae00a83d687a348f41368c8507a1105e20b91c887a748ec8c083d2884f464c6684425884e3be478b84251e25109e21590e5084e43f2215c42b08524382037cff1216e398c037902e83af0bec0eb436ba6360daa34fc5711a9d086e1198235043513c698d91bb045a1a7c2784b079da231d43f84ab599ba28aa4a2c2431d51247e82e8945123d29ee2cc936e928b251482e4509867a14222a0c541156a2b420a1c0790285018671280611a3129ce37386c0853b068c594829c8be7328c9df8c8e8a134f7c2f9850894cb40747cf82ad20f9269e32889a6942f20b420c862a91cf0c640b888e718d927ee12e814a92a316c41ec49239246254453944ad895a2a6c1468a1893cf29ec6578a7e91db2e6447649e1883638724dfcbe11cd523b65a18ef0914b3cfc2148e78908f2b54620898c900f02740b9883a80cb0f9c26980648f4729942db406587ce1e8c032820f265a0c246ac828107c21ae435986bd0c72133408f8117023a462c0d18891190a07dc353831111611e8e1f380650be60c243d1836906e20df409d828107c213348c585488f4701946ac4677a46e476a315ca1717550cf66e3831127b6199c44342d9914a1a9a033c9bf0cee115c4f0406587ce1334181830f04f6019442383e10c42187c1088b2705b21acc35e80670d4d0b663c58c3b0312206c19e93770c560ce4143c41d050d019e5f1837d00cd0196181830f00c9019e033836680cb0f9c25b884704f6134c17983e10776279c68481bf0c42187c593821113f60cd435e83850f221f1c3bd80651876206ca00833d26ee23b41b340659a2a3d44712802d018a)) (q (ReplayFast.packedGroup 6 0x1a8c030822b04d6310a06fc01f039a033c641923b005e50bc8c9827d0186151c1b48dff0a82137c48f87fb0b0e497430d821c81a7007c0e680cf190602c491d88e1285e464c46993fb008e288c2ba87cb0df203aa030c6a3015e007c47c846f1c422b9ca04856f09f1007e00f81b3039a033c0308c9d14e902ce55d946c80d7032c366401f803e01840e68127285e2a9c4ac8124803f007c035806122f60734069924d235207d405940d380d607340658958816701848bd81cd024646a40808ab504221e2a00fc06b003e49b4035830f061201848bd801f0166224c06981131065034e483807903ca01841b88757039a4c743fc8fb5007a200a059c3090166440406e80db104d02ce030830906e21d5c1b38335061e45ec0e6827d01864c748d48fb52952083c5158189157215a41b580b3067a050c86f406b861e01848bd801f039a464c13880cf285e48ec108924d027e06ec17f80d3008624241da80f90fe6159406f806b19ae2a9432940d3827e073403080cf247645ec13881bb285e0bfc195924d01da08448c98309003e0bcc13e80d30fa2194c315848928a9034e3f98653154628545558a91150a18ac384848501a504fe030830906e21d5c213801f80c20f941f381cd22f60c24335801f007e032c1f88123027e040414a83670f1504fe01f830900c245ec0e68123249a46a40818271027e1ab48b48a2a85ff4efc5e4854685b3405c30d9018803f01840e680cf249a0f9c02180f9003e02bc0588835247650bc13891930cd60c241f2827d277648742b2856711e64efc2a288270fe61b648ac854084eb3fa42048ff083af18e41eb41bba49a28ac06e8577277e2ad20a1ce73206618d452541078d760e4206ccb4903ae20aa041c08307fa0ef2037c1430a2a144c50f406180c2032c037927b0cc2018403780d9020e47e493d80cb039a09c4181821111160a743c540d984f206ec030806f01b207348f18a87019607d61388d270e4e15dc3e041bb80c201bc03c81e501b21a3401e81cd0242040c8f18a870196073454140d980c201bc03c8c9324f6032c2a480d903760bfc13a81f51136349a0ddc061019601bc93d8549112606ec138821105b2349c00585771ad50b6608b81e5039a09c49a994150fb106ee030806f019607340dd41f580f2324c13a83970dba0ef20ddd3f304e204fe93d80791a4e4afc2b7889481b349ec33c867b110a0ca449240b396762bfc520847516f901be0378c9d00c101be059806104f201bc13e8d1726e20c442fc8d07112e35aa037c1cd1ada09e405984d509a60184065806f23c649b406c803d03e2027c2b4807b03ea1f045d3888310e903660e681210206478c6b6827104f2032c541869f0f821e2a037c061022e084404480b309a6073406584c904f235b4107926d101620cc9f9827104fa0364a0087c11a6a15c42bb938507ae4584a0c864b0aa21c4416c834900dd03667a8841b043902ce06c80611a2e02ca072d087054a41ca06cc0d900c202cc96080cb039a084c0f98c2f01ca25641bb40e581b2084c0f98c2f04e2018406580e5099e19840e68a870a3d039603080cb01b2084c0f98c2f039a1984a2240d986060184059811d019603640e6827d0f160c443e040d986120c0c03080b32582022408e880b022e20cc1b39401028e4d1c7a88405063a318a059c2790165035e09f85928167018406c80e50166133426b8c9d01ad04fe841847f20fd035e01e81e101960734061868d00f6082c335812102064ce48f18a8703e215942b493fb116207d43e081bb0f421ab417a89b501ae14bc84340d980c202cc072813f07020f8406581cd06ee00ec08a846301b2084c0f1805d00450e061c0837f1a910dde0e68a8704e235220a1cad50a42286209fc06101ca032c138821303e630bc330803f039a2e3425a412ba70a175429840e584220c2418180e5023a018406580890256202c2a4813f0112202c0e6878b1a6a203c69b413f8d8e33043c58d431286035a095c21101ca0474030921b26e235aa072c11d039a35b41c7811d01660184065821106ce0df42a49401028e039406b83d304422442072c1cd071e0d9c1be80b3099a01840658549028e500409f812b022e118c1b88699041e084419a811d05e6022425b814307c2039406b8a23177a1bdc35d84ad245631f411a8c448287045c0e68463023a030c1ed803f174a505401180d71a2a3894622895b090102ce059837700c2032c0e6814306fe0ffa0a1c061019609e41388143099e07342b5803d03e21eac63285670ad2217c2f983f1069233fa2b5c27100c2032c0e6821303e630bc28f81150d99147e109923d039a09f40909413098233420a1c1cd06e20d9c386837d0d32050c1ffc1050d9a35b20a1c37d039a0ffc109803d07e2050a1ffc6ef11be20648f1437784f202cc03080cb039a511401d83ff04160ddc1f8913903521b7c37388270d820d244418d6287ff02cc0e6944500c2032c10981f3185e1982059c30f00c2045c108811d011202cc40588330606032c0e683ff0f162ca414a81470ad64ee21ffc061022e084408e8089101620cc184830328020d9c0a3851f07a73d44297841b14c903969f98060816749b4030c1cd00c250bc067919323f202bc05986b909a603949df92f50ace0ed443640e58d720184072942f23f248ec13c939307a6) (ReplayFast.packedGroup 6 0xbc40bf852d0d46007c26b84cf09c61e9c3e0912d086e22148ea417f82760d8c294929502fe529c13542f18306133c26a84d702760df40e282f10a5a1c3434c8b4c85e31b4c267813b038a0df426b88e50ae248f45b6801f09aa138c35184b30f81060e00f81c509ae135426786d309c604ec1be81810306311c284931b06be0d8c37782f1247a23945b693b485e3007c0e284cf09ae4c2c37c91610ade0bc42e98a870cc2164237cc3191a6610ec49382648ddf4c6c37786f9021e09aa37ccd970d421b8c8b0843a8ddf4c6c1be923d11ca2b242b2856f199207c46938d970f5e17ca271c13b06fa11bc97684e30a1211b48e686a311f248fc2b888e518b1138e237837d178214b42718333229e09ac47280030ade4efc699426b887609ac21e46dd84b6084a369c4d5003e135c97746cd842614e40b346c1803e260a35ccbd917ba115c4f846ad834a06a4445469f855e392a349c8af1d490c9e18683268cdb19b4120823f1d6119b6817823d1d6917b62e785ec843308643f3461d8c363f820f3c1e71a7a021463341fd83fa1f5a1a3c0250bca1c0430183470d1618743368746832f180c2f281968c3b1c0499487fd0ce2187216fc6d905be206a346c9cf08922daa33cc9cf08a62de2330d23d26160ca2325cc09271d18d62e686928c570c5c91e4605803e17ce140838f042517b62cc85f68b7f046c2df40538b16014c6e745eb8b16354a2ecc65b165516fe00f8cf28b5b007c04e4593809e230c8db459182ce15f600f828081af009c2c280c501ad0cf6108833c8aeb0844105856b8cd6059a2a8c6c702de447453945458e1e188a29dc1c50a7d148621d914d07b6493228fc6d911f503ae16080ea86ff013c1bf450b8b2217b2284c0170016004c9bb87d489f313e49bb829a89f334740c344ad87620ecc2b28ca8893f0a04242c261042507860f0828104162eea240c061034511fe970826b035511d649e8280888f3e9c157902688573b7c15d8ea682bb296c5ef815d17a1109e8e6839e881b16741b44327864e1f020a1c18702860f721ffc18926364b6a1fed081210e103483f43dd87ba28641fe8a1b257628521fec01f08aa257a1eec45108a6286c13e895e87a72e446578b3e879f08ac4134297852a0a5c00c8e30879b4b846bf43bd9cf63a4411a8e76871304940e88c9e870310ec22081ad0f890dfe0158730845b079429d822c86ef03dc07a81e5004604dc67e436b822a03dc07a81c503ca08b4008807d08ca1422116c22d045602dc2ce433d8416059a194d34b1976082218ecaab12fe0bfe22b8aa885bb054452441f5879e158a0e6cc531b1208f442840cf8bd6033a0ddd02f192242da0c6c5d904550546291850b1485053e89291bd0a8d053674082c51d35050e0a181510299050e7bb8eeb029e430a075cc771fc9037e0e383dc814316b405040d99582111c55840d78c36210a067c5e716cd02d60ba854702ea0aa2054c2dd0152068a058c0b1016a252457340af91ae289c50940958c822aba030c49f116101261ce818c803f033c002806106fa0dfc00f80af25ae03d461781f3035e1b9c36f837b012a4cdc5f286c30092084c06b8783142d035e02f8b270f0a20b445d84071a89012603081af185e07cc00f80af01ea033c002809517ca505402486e70dbe4cdc361837f0dda0dec061866b251615a406c82110da619fc99580d681b302bc00f8095251615a42b3866b04fa033c03086e70dbe03d499b86c30bf206bc61781f3000a2f94a0a837f0dda0dec912805f079a45b48e980df0cfe036458040df86fa0dec08e839f136a50b206bc883111e035a067c061015e007c0bb9180815f007c03081a9019e21fc04481af0dce0df436f837f06f647e405782111016486c3608b54819f025403081af03660dec00f87b7015f022468b8a52812b4604030407182c22ff2035c82b05ea12fc588406180c2007c0e68071012a01ac07b80f501d602ba035c01f23aa0494035857525ed02560388061003e073404a80f701ea044c06f80afa32626a43e54095815e0734030801f0376025403880930286045c6b680cb0422167469a878a815f0734030801f03760254038809303ea050a038c01f039a02bc04a8071019e03d407540cfa86e01aa038c01f015e024c04a807101ea325c3a58725023a0e240028a6280e30184057801f24da024c04a81cd019e1fe498e807083eb045c5b740cf822e007c0578095039a033c002883326a621f2067c0af16de007a057c01f039a033ca1780af016206eca1b857c8377018400f830f084e49049dc41438ff24c742ba842a827f1b6c4ae4061803e073403084d70c8603dc07a80eb003e135c32180f501ee073441f87ca820f0c6c69a40eb992e037e36687250c09034e1888dc710e1018600f81cd00c250dc03580f701ea16fc3e581030e960e22035c01f039a2e0a030c1cd06120c0c138820f042201840898b2700d6007c07a80f7039a1f2c2b6921c80c3007c0e68061012a024c06991490ada1e1c3fc883307b650548f840d380c2032c00f827d07ce134c08b854916de216c3a0805f230e15045a4834b2859018600f88d3039a09f4067942f24762384641924d1a1e041c06983db003e07340678c83247623848c9827d01be230418d836300c214b206fc1cd019e02bc00f923b11c2464c06f92ed0a5a))) (q (q (ReplayFast.packedGroup 6 0x1b4e02788848c7b013c4294639809e1dba303c04f10e5176602788328007013c0014591809e18e2142c04f050915ee02786068af3013c2bd454f809e15e22a4c04f0a91151e02785468a7f013c29f44a9809e12a2231c04f08c5116e027845a87e7013c1f943f1809e0fc2186c04f0619077e02781de8357013c0d541a3809e068a29ec25d2805143e3f98a508903013c4594411809e12021bdc30f16550c1e004913e86030c040c8837a86030c1c2ec830107370dc40bf836886fb007c669437b8cb62db4183801f0a9e334a14fc53d19a10a1e02781c5106d09ae0e28728849f013c36c86e10dd20cc46764219a6162e1413541af835e3df410c84231d01086610c8f73036a3dc4117c01f045700fca6a4219835e10247be41b5835e106c7be41af9c5206bc74092c1035e3a047bd8f71073616240da8211041e3c8479b81d90b521b9c20c84050da63de47b991b70b9e09349a192f91eea3d141278627043106d67af81af1d02345c6af41af835e06d43358f20836b06bc7bd858b011203140da8f450466218c61387630ea617b479b913b0c32083c2af86711ebd06d60d780270112309c53d8b850c32096c40741b3884e4d2a0d7c41d1ee106a600f88788343013c1154021985225a43d58411004104864b58d7707b9018e356901e809f018c02783b3045d018e031822f009e1bc436f92470c45018e117803f23024cb2027c287009e4b04117404f985e0df437881a103521bb41bd88512302013c0318d1118be4cb430c8c8b0242315c2c58d4b0fee1d646e7823118d2143c1b4829f0d7a4dac0c0412180c608440904063a3024cba027d181265a4604997812110a203140138c2f009e018c39a9147045e460499785990c3216440d786ed042206cc51781b5229200247ff882118e212ea0dac0c5004e30bc0da89530c7906d62058cf0836721441178c2f0de206cc1ed8441107e202c421858b19d606d46784121845e06bc0d093bb024121468c0932f045e214460d918107b628bc6248d11185a4cb430c885f0fee1d644318b451849218e2c582331bbd217e6178d4b0abe162c33a8c25042230c2428cc1b03661bc4220840b187a20fc2118c4c907f08bc2cc94c71ffd202e645863d881637622c8c6df0342488a14fcc61055e315a143c01f265d08be31e8287045e0a7c4058591055e318231ec33d0c79204e33892a08e5f013c397866f238a1b92380c57708011056248870088231054208480790c620cc403480f9d023dec3518f36900b08fc79740b5990602d23fed3ef038d13be70684ef1c89155e049815f0aae20ca3fcc4230a8315043358ea88a8315043eac2c51d1d150620f8f1300861f52195c54104fa0caa3f0c79b123d1f5615782c11da6137477746ad88121ab420f90ed23221f547c6417382e6018442d47d9803e49a23eac409176a0b14335900a8d5b108c4a344438366110a2dfc1a70d5914462c885be879300b469643538b220d4a00ac015079113fe28884fe83f7007c0fd42a78b220a9a3e9c18d24ad0b7e37482de8fa302e4a49426780aa099a365c01f233117462e8920e82d700ec04b816b0b221b2a0e1c1c3003e355a3e5c6e119851ede00488b68f5707a46bc46cfa7ba2b3a2f0c5e111dd07960f28cfa843f001410f41c786f63252085c1c702150b4636782d08793001c1e447a18b2233ba3c3c30f10d11e1622a844916e108ae341822a8ebf00140e28d868e970c3c34045fd808617f21fdc401157a0fea0e5c41b0832072a3a3cd8b08f612447444741a8c211ec2488f288e733bbc7588e131d361b4c8db4737a562084a398d38d233d1cb638884c711311cae00f8d58832f1bec0cb42379d523f0411b94748e4f172c30b406f87ba01bc5338ac48e4b07143ea46f38b321bca289c71b1529141e8ca828083ef07dc4f285130a0e16945d8844f17e91c0624588a88df32e7c8e28d2c8ddf00fc8cc46e78b1600ac027873723821d4c22a8bc28da7013c2c5802b0ebe44dc39c87ef00c611546a546b9803e01920fac27d002e07d2355c1db06511a8e0628b1a8cfb069c0cf81808a1f0d9c1b7837b110d109e8b888650ea90f4691e8c8522460f421fec51b0a1d0bae90382ea86d71c5447e41838422060c9f6928b0ace05ac03c859100760dac17841838b22060c08a8352812b02545564183842200ec04d807b26ee345c67a817902ee1b1c0b5928b0ad219ac34090d722ea060c21383fd24b609ec8cf86b906b250b21fec9b505ea0ff2330c1790d8d16462c8863d803e4cb22c8c591185e07cc4ab92c102cd164613e932f04fa1b9c36f86ed194a047433e872d0d864b0451781a10dbe156c13e837d06f601946978813117d14a6960806489c71aac84386a9211112ce31e8acb15a912be1be819b034e04ec6a6447f840e33e2222d1a910fd110e03e847e86570cac4c3844513010cae2248453156505fe187817f0d010bc600f80170d1d060e09d8d7b065505fe26a801f09ae005c0bf80f502760df443b80f70f124bba0bfc4cf09aa135c09d837d038a007c36984e3030605fc976852d0d461e9c67483f70e564c2c44284ab0a9e336a0bfc01f0da60bc498584af09aa060c0e286d305e205fc296801f09ae133c27187a7088604ec1be852909660c1c5434529803e005c2b4830d10f610dc2a444b386fa13540c181c50da6) (ReplayFast.packedGroup 6 0xb840d181690aa614da1b5c27306d50c3613e80170de601941f0816700ba09ec16686f30b9e0f9c1f085fb0b3633249fd8435061a1bb48908370861b011c3928370859b09f437983e100ca059c30f8d5d04f618841f3809d268e36dc0b88165086a068c25287a506d1075e30f85f104fa005c2e7880b0cae1acc3d5887b0d7a09ec13982cd170a0c3443e934b03ae23e4698836683af173c13e8401001200448a481d700ca059a186c80b0d7a173c186862d0b6e11040d3915d19c10c3613e80170b9e17c435986bd10f6202c166827304f61eac1fd87a30fa211040d3819f22ba1d344298509079d0b3632b87ab061a30ec23782cd09ea0fea35ac01f130d18f611d9076867b4b0419e82730e2a09f4107831911f90cf619e87ea864f0c9c3c54637846a373a2c8c01f29b111f600f8182875f09f49a38d4101390b8617382e102cd0dee11487fd0a8e15bc2bb8105122d0a76154885080b30164102829c8207396c2118e10800719ac083801f0c7a000c08187830762491c2b4837b0d764bbc87f8cda86f707146419211038a21443c54103800618f43358107003e040c07a80f7277605ec09f80170a8a227c6b48789229a302c3f941038206135c31e86450ecd040e31e80030cd6007c46991a9087e21fc08281030d7a1ad435d837b0ad20f9454a83df10be31cca0985f286f718f48d4887f000645240048363038a493421f810511161aec35a86bd06ca040c469853f024a007c00b83e5152a164459286370a42302c46f840080070dec31e866b020e0714001878307660ec49238c470012159c2b4873f034e04ec200870308e2453423e400386f618f43358107038a007c0018043075e06040c38c2111a6069c1ed853b0e4610f400b87410e8e227c19582330e1e1a242f786b31122187c4578c7c8d131ebc399400380060dee0e2801f01ea1422001c63d229216648f5873f0a8a0dec36385690aca19ac08381c5003e005c23881450d120f6c610816100060f643c48071229a084c08787671ad22c7c3f0867512311a26083801f002e342c44f463d820e12ce29681c509664eec0c0818723c604ec1c78368896719ac0e284b30c7a03d407b921d0aca159c116813900fa06c43de82130dba0fca31ec4b3021e1a24083852d038a007c0c081871842069c2df891104e6227a259c689020e14b40e2882d0966060461083db0e4512ce41681070a5a19ac0e2921d0aca159c2b48ce12242359c31e86ed0f7a068c089868104260fcc13788c109662aec54090a291832c7c3f089190cea27f464c482d820e14b433581c5003e005c416817f0276060407a80f7243a1a1c2b481a30f12230408e832b1232247c338916e9183041c296832b21ae2c742828b06905b041c29681c5003e005c4168181030a03d407b83690d0e068c3c4801f04f6227a416c1070a5a19ac0e288c1243a05842b487f3134612cc41648c1834e1a24083852d0cd63084469853b122211f623e832a8d13041c296866b0756071400f878307660ec45d49247188e142400485670ad204ec23884010e0611f4259868891734c2c140442f885e2302396c4b502cd1726184857c8a0f007c18c4107820e134c92084d52771041ea5b810701ee03d42e4816f016e007c46b92bb0a0d172608388d70dde17240bd94b68ddf19ac1f345c9820e044c08280f70b9245242b48afa8b930f9c46b4175816e0a02083c10711ae05d41c785c882eb4a5c083c5bd11ae0f9c46b92bb003e049492686db1846343c08386ef02e9041e46b92bb003e049492686db18460844167830f11a60a0492085f9038a0da4083814b007e308429388d5021e45345d1917f1006122c10e872d08ed0f3645c83cc91bf15dc2b948dd861e4ee246bd241290e4ee246ad39f249a14fa467c4d507d9232e0e29174918b2314570801f132e4aec2298aea918b15f457092b715da2bac00f8457132d230e0f482449183240c0288caa917f19b474948b79a722f5a459ca9312f915ce00b82810ae6308a458c26305011afe3638ccf0d7d10567c98414915f236c40d48a9877a08ec1208f1a8e5b09041578e7c860b235415783048c27184c6c2447d8e821d1c119824108f9105620a88a908f63e4223ecf4b20b611f482b404f809e1cb22abc04f0aad201e027880682e7013c0b941b1809e06c20fac04f03e91a0e02786828c53013c314453b809e14ea456c04f12410f3602783cc829f013c0a740b5809e02d22e2c04f0b890e0602783809143013c69041d7809e075a054c04f01510c9e027832686ef013c1bb40d3809e034a038c04f00e122660278c8c820f013c0834061809e018244ac04f1a99222e0278d34910f013c4734885809e2e2243ec04f17c50a76027829c90f7013c46e47c5809e1f12071c04f01c51d36027874c90ef013c5c3416f809e05ba43ac04f11c5150e02785428bc3013c2f04873809e2312438c04f19d921b60278ca690c7013c682485b809e216a41dc04f1075079602781e490bf013c49b4853809e23ba428c04f190d05260278148907f013c62e4837809e2ca20b4c04f02d1042e027810a9067013c6354821809e31b2407c04f114113b602784ec8ac7013c2b1480b809e221a3d5c04f11951dbe027888a8ec7013c5a64759809e2dba394c04f11591bc602788e48ddb013c43b465d809e197236fc04f11bd)) (q (ReplayFast.packedGroup 6 0x814103800503c6159c2e684270d86083c103820507b20b0c1c98d6d05d74eec1f041e38e4e078c359885483c7078c38981ab11b60b942cc82eb07c20b0e39889d4853b35d446e424f871e365a046c08d011e0f72002c6bd000a030c110829d0d7a215400f86b726de17dc1408cd30af6183c8f981a7049e1f0a14ec6bd10aa007c2f8859b1add088630f88b481bf088414e868101be0b0c00f8879013a22ac4eb8455172d037e14e86810216088435e83191ab20f9c96093bb01bd0c6692088cb1f690a7611084fb096e0a74920886f05860f4c00f8b76853b0a74161c2210d7a1caa14ed247053a088416182dd803e336a161c2c30b5a1fd2161c6bd233e20342e791610ec2043c4f9429d84421af414e801f2482088435e8d5919b50a7600f8d5910f1089655d808f097508862f785f10d7a00143588285044a1adc11042758e4a0f82110c61f0aea2c820f6c1c30c0228da0f5c2f30576313a085ce57214a042c85384231dba07ac20490988217088481581ed04ea0f9c1f28c0d03c6042a13ac1ed1dba031401382212056082c7ee8275207e1e6c36e801f213225fc2178af7212e209447842759dba031420e8233211e30343ae897e83db088481581ed041609d462a908f183a10642e78467268e428c2fd85f7000e139c387861f122a1c8a13ad2c107cd0886110827507d207b48818c1c84eb0a749b6422183e6084c84c81ed044209d414ecedd083a19ac8474275807a119a110d099214e035c76e81eb845e07aa0fdc69f1c71077648c8177047104c65e7813106a100de01c8cd4806b00dc01a928482f31c1437f8c0682e722a41de8f3104663d2a0afcb39089226f20a5c187071a25a206cc5ed28c610ea06ac67b0721024e14a8b690531014e335805280e706ac18f84a880a700fc88185670ada16b4029817700e6024c08e910c812705dc0af8d7b023a093c2ab816b249501ce90781fa80a7440c02985ad00e615a442e91dd0f16071414e40738b5a024c881856722c215a42c192c100a649b401f83b102ca05c416e81ad0822244406a8073203a0b147cf407382961b2c039817306564b0c06c414b85ba06b40b887410576198c0a5838f02e60cac961855b003e1b6c6114173858a11fa06ad161083e03520a5c1ad02e21d240a58d2681ab101c7c782c52019033623d84911f2d014e049926d00a6134c29740cb864e1f5a029c17d02f2024c881856722c24b0433583b1019606bc06686ad0c3610247938e2d00a63e22066c2c11e61014e11f80528197458416182c504e9024e00f8093007e032c0d68806819708ac04985ad243605cc29392c124da244471087af113d024e93680d5007e0ec488192c10ad215b4049822b06324ddc3d48141247e47343d784c7113d024e09e80cb019a024c2088d311856346a06ac03f287a027404f93f30442032c066807709ee0504318841080e7390c79680292022406c8048fbf1f72400c1d080d50c4e169c03981dd0f2d0b763ac8171107505460a8850d05b905460a88b8e87af0b0c79843b187b61e0c1eb83b10a722ea49239013058a3e5a1ebc3db093612b21d9c08509e2043a1d8c3db0a7249b41d883b317521e0c2b2800707ae126c2ec84231d45176621182c51d1115561f685d929ba155438885f88bb335643ab92b28b6f17e435e8d5888ff3d1c79682351f3d117622e83f8826f1dd42db40b1826e39fc23f8f61258211fc0588f60826f389c7b680c508fe3d84a1b84231ede176478f82130f3a24fc7b1810b08163d92085c5b50b32173c0858137044a4d2a3cec47f1ec2108c7b78619081617b47b245d988fe3d8421180451edd11fe23f841d1cfe176420d8f6e8bb310647b594e10fad11fe20e8e7f007a106c2028f6f1eca166c23340c3803e005c2b2856f08fd02c67b7866b1c4e3db430d8f1f084639fc01f80c31ec6084c05884091ec9030e029893f046a030c8cc8f4283a718840eb410986361d2403c89070aee1c0c14d925510a2002c08485d903a516c604e887906e2205c7098eef1dd618643ce8ee50a723a6c1628783035d00ce019802d00723832138c2bb197104de2cc85ed0c6a0a12085c2730bd902c601f807b00ba16d40f182210136042c09b80cd016209c443042eba2e20f642d882ea8ffb161c8e54159825e085c0ac47eb917e3eb41218fa68fa317bc2f88c5a8f7b1b5c1ca832e8e5b0b1415e872f0e5a3a641078e928e5b19aca23456b84e61cb2060c56b0425015602a80c08d233874706823f1c25124e2498f2a8a2f00aca2543fd87fa1a42281d26f09b10ff61fe8a030a062822231c5170a32148c50442e785ce068a100c20108c905ae08a811b08c6005c288816b00aa160202cc05500b11e8e31684a900321c0c41b4733926224b20a1c8150285011e37680468e4b128442f4723842609cc5d0406793c60bec033470384ba089a36ac01f2609042e065810a8d774b049dd81868cc3007c44f4657898222e2316c25f27dd00960129328833300940cc45b7804a1b52116c1c50d0608b2284c835163106060e291e3030111ae236937908d511ce239851e87f703dc14343cf820a0a1a1b5c1770cc10c367ef82af20cd0b864b18bcb103e12347cc416984fa1bcc03285cf199235741f083e702ce0174310836b061a1d840b4828509ce4894296416982ce12844518667086a) (q (ReplayFast.packedGroup 6 0x1a9443184f280d703dc0e2854f003a0d7c0b0817b2606007c00b8213072a0fcc31c80ab0dbe16043a691a500fe050202cc01d04f603d407b8107038a007c00b81910e96135c2a7878913a9007600e8059003e0074035817f06020da44c28575050101ae59582e108e501663a580f501ee045426b84cf04020c541e8821313ba08b202bd1a707e5007600e805700b2049c00f8107003a021c25b805700b2030c17d806b0c8a2164a1040598c82015e04384b7003a041c02b8b7d16822e4c5cd834f242d015e02b82eb00b1019e07b81c5221a1d7c8de94ba80b3021c02c80f501ee041c0e2801f002e153c3c4916e80b3019c1058057010e045418a806702d6007488680590fe608da02cc1c500b20dda043c057038a45d41f28086824f19145ab40c38c8a2f62035c0570216007407a80f7020e007c00b87890dda04f489e806b0c1222f2035ccaf0a3a1692033c057003a07141098067010e15d407a80f7003e0a0433580b7062a0f8c0d286ec80af00740e2805700cf51249dc405781ea03dc0e2801f002e021c02b806700ba481c0358789020a030c0c18177054e2c5a061c06b022a042c0838105003e089445584eb25d5019e02b8087003a03dc10987370aea019c08a86ee80cf03d407b8107038a007c093828702ea153c0b784e313c9015e04381dd022a019c061806b050e47cc92583d90cbe015c6b3406b81ea03dc00f801700ba01ac903406783ba045403382012695019e083801f010e07741ed8115050e059c03341dd803a03dc0e2801f002e435c34782f503ba08143358212840b041c903934b229e01ec1fb84b283bb0f9c043c10709b23ed486b808680d71e241fd401d803e005c00e810503ba081403583fa83bb03dc39b8473249501ae00f801701ea03dc3c480b7003a030c1338281252a1c3c11080f508e6497c2548ccb027d007607a80f7038a007c03581dd022a007410987370aea13ba00ec10709b20454100934b0436069c0b18161003a11b494e421ba69604540e2801f002e1bb431c83f30b0215942b7857100fe086c4cd91da83bb01ac08381c522ea3ed4043c883021501ae24d84b70dde126c25b8107038a5124035821309d612dc0e29449020e007c55d82810dba077455381c501ee0bc41498465010d126e0e28107003e126c08a84f1042605ac1008281269614342f8921d07c11436140870f099643fc2a384f902f61a2227cc7f30655080600f8017040113c624d8115038a03d407b801f0aea082c39b84ef850202dc2a7855089371bbc10984eb0216126c54044eb84e62fca24dc1c5024e03dc00f82810dba126c0bb82931265126e00f8017163e1a1c232c5ed07cd0a1e07a80f7003e005c3c4805f050d0c5600f8017062a1192236c1c5003e005c07b81390d1e04f40b080f5020e11b4267849b0632175c22084b127710a4e00f81771ab1054e0a98293021503ce07991c52669139e3388efe869b0d341a583dc82d7007c0b544e58b0e204a268c25b1159104e15b84128107203c041401980120062265c363159905e6384817880fb01f438140398072145a030c19b0b7d00560d680608027004c00a40c38606030a260c165110d013e268804e895b05c431440d381a617e2252c4c70f95006e00d87b6892f15dc4424491804e1a8a240c2bb17a5038e071848080e304640384061833a018222dc6210c3e116c238849110a501ce40d82e500e5123e15282bd1e3911e62478f9d1f0a11e47ca448f93fe123c464449189ca11fe24e828488f718747f14475982e246219ec38f026b04d415d833c811b02344c5809112e50556248847b02aa064c24b44699bba13e2233c3e50631082613782088867166448782850c42187c13d8273086621ec69144338b661664487937d2292001c10482e51b2d109e8c58bb8880301e4a0242b38d2213bc120823d1cc5006600c80790f3d06d615c82b303690fa615e82bb1e610f4e8f9865f1bb90ef61c5923312a90ebe5088c11181d0e8678a823320b50e4635088f908010cf61528e96864f1b8446c887105d90c36a018874806700cc65a8e3d004e3a72170c0170fa211d2166c6bf06e105663b6878102b107ae0f5830c844753841118771064e09f431081d7059a0ebc19e82e10cf10cf6193862103ae332413e809d059a0cf46c092f710410cf6193827d013a18840eb9377075e0b3430f833d268e53841c8828509d64a721c8c6e10bc234c2193c771064e0f842e785f7064e354418885f9044636dca7084350866202c00f809d02e21a6c4108365094a5252193c5f90ee2088c9a394e1064e0b842348b7908a22dea193c5f90d660c446e38db7268e53841938391086e0e840d2819d082213d21d0cdb7086e20842d643918cae13041b2809c864f36dc6c092f70866208440593f30f69074e2e785fb03a617da18ec4191cb10c6666d892725dd0b0e2c791370fde179c6a54237a2fe496a118d475046e08c411e8ec884f331643f941e3911a078c49c901e83c708fc4a241db835e20147d0414980820492034c01f0639001613c826f000a16bc393400584de083c105800500d216646a482c280d301a410782c280d309bc002934b041e21bc38981e306c21af4359880b0726076c5d0800702920c642fb83110f66199c24e80688633202c35986bd0996195490441e3841e2152002c20f0e26) (ReplayFast.packedGroup 6 0xc119cd75030d000e1dc80d304fa000c04e82110b32187c31080170016074c132887b0d7a206c119826b080e3b42135ce87058a3a82132c0d3000620420c3c03301a5000e06980330b32083c069861f0c42084413e80170c32061c92085ef10e614a414980090016214c6d2888904ca0f6c49380031101099690e8017120200bc920876704d60994349822502e909ae6a382250cde386a132c2f104d6099424882c51d150996132840b1d650bc692082250cde1f52135cb63058a3a3c2058f8c84cb3ea41628f3a830f061c0698cc90b3209f400b86350c42187c3038d5d0de609941f284a50da60c0c3334265830e034c664859904fa005c31a86210c3e181c37983db09d20a4c742800b094e214a0c3c0d304fa14a40698d7504f6061c692867d081905d67d58e410d46405a06cc01d04d5034e0ba82650d72007c2cc801701a60c446e39463113e4dbc31a80d91b060e5c18582fd10bd05d6132801f01a605d444f42eb803a17f20bac3c502e90ba633786e485c3007464e4265803e336c069c2e10bf20ba400f83090e22166c2b4830f03a20c0c93785bd0992034c1f782650f810ba62fc86bd25490b8600f85f924824dbc6e3831105d2084410782eb0d720c241408573049a069c170869d14510bae92384d30aa90ba62fc831126de1c4435e8d070fb6156c0cf857285c3027443c87388467102c210905504664022164c0af0d320d22153c01d0f5907d63868c6e827b1d041208746824f049c1f24113803a234a033c31f06d100ce03380330226188430f813d054e083c083830f09b207d446e42a7838a493410284610986110437884ab0ec615946648579121e477209ec033020e0a7a089c033020e07140d281a7027a1f14261829e80672374923801f013a1c3c13d8619173221e4108820f0066075c44b88fe80cf0a9c2f883b52726047408c801f003a044c3d0827b1032083c5cc801f10f21c3c1f68619002e187c01986bd06ce1acc0eb92370cba0e0403340338066384c74d8eef1dca3ac42cb8bac854f047400f801d04f616c214ec81b0f1506de2a381b703410a4e1dc86b8850f1c7487f427f803a190a127c107013908d63aa924b0db2196c2814231867a4452116c01d23c908860978c128437159c2bb85cf0cc9081600e843e8403215c65841f79dda102c85d414982924ac20f2c4cd08dd07762a08f16839b037400e80f8831b278470a4157a2ee055a0c2cac1030a2b44a438ad7031a18fc56c418d830a2b4438892251555061600f898883070d846b9418187260a020b7c16f060905fe04e88fe82eb03641f0416f8576123a0b5c41319fd058e94c83ae82c31eec56087bb0bc62b120a7d19509a613540a794b92771053e0a787c3003e041c04e919509a614e4264827b03aa14fc43c83390281053e8ca84d30a7213542648107003e075494593930082144408a91390efe09bc10585650ad20ba418686670fb63c2405c843710ed050600f89cf08aa2dea09cc01d255d026e00f809a81ef041c07b8b610c8a2d42093c05307c103de0838b3d003a0f7a07ac01d0301024e00f8bb2810f161c5d64071803a3082035c56f04fd019685a902d0dce397202cc2bb026a0a9441140218fe20e8411a82411d8d007607a80f7020e007c00e830f023a0c0c089830900b2008499b816f016e01c4049806b07724e4c0328d0d0066021c0e68231041e0a0416486191759021e5d7865280e303d407b801d022600840b780b7038a1a0c0c6807080d7007418480f501ee044c010816f016e007c14080170f124cdc02c81070f5e01c403f832a8043016400e830902260c3c07a80f7038a007c1a991bd2236061409c802104020844139808700d622ec11b87f3045a46ec2b3921d082d021e6d485f9096209b2010c1c500b2007c00e811306a6061409e813922360474187814f010e1aec4449393024e008411b4127820e1b542618066810f01640e2801f003a044c1a9814f061e01fc363823680ff08443f9407180b200740898303023a03d407b81c5045a151c2bb813b14560cba035c6c700b3041c00e811d061205ec00f801701ea03dc038878902c2071402c80670226079405b8303277645242b48a2b00d60a043d78d9680d71a2436a406787ce0a7a02cc01d02f603d407b8071016e019c14e805900fe007c00b878906120c0c2e48b850f5e297c127857707fe100a033c01f002e0074038805901ea03dc3c480b702f61b545a3868880b3007408e8107003e119a00ec01d04de01ac03381c500b2435c1098057269615946894059803a01ac033930300b2435c109934b07c64ee2035c067003a4c0c02c866b07ce4ee2033c01d2606016411b801d022a07140358399010e019c1098d3f2226151c00f818301ee1cdc48e82b7054a40dc31e8ece80cf01ac043820b15f601ac105808702d607142b883f302c6019a043c1c5003a0e6436c930304f603d407b8107003e005c9258d1f24be05ac1058377079e1b143c48ddd0bea143a035c115003a0d7c035808701870f4c177408780d6007c00b80f501ee07142a78789003a04541af854702c205dc0bd930304f6041c31c858100fe082c1ca88330d9e4b740fb81ea80d700741af801f002e03d407b81c50a9e1e2408a816102f64c0c02c827b020e2754a24806b251615942b38569281a473433383950356))))) (q (q (q (ReplayFast.packedGroup 6 0x5c27b923f24e105a616191b682a301742fc40e9972e1914069408381d201ac04180e681d309f4680406b80d652fc13e808302bd039e2298b3c8107020c16e806b003e020c17d92f10c1615145cd864916f9020e00f808301ce275a041c883010603a40a3c01f13b218fc4e740e9820e0bcc04e80e9020e074408284fb02a249bc93e94b7046a1b6436d8785099248f4176844108de092a04ec4550892291c04e8a3e81d3041c40b81bf0e0a041c00f82f307161e543a2887902b603b45ad40e788aa11245cb8b73013b01aca5f408381064904388801f24de275c4b385250e0a27441d2897e81074904388808324de149422a9411148e2e2c1d2818481071c4403590ff08920bec5b9405d80d601741f2800d07c101ae03586210b7a000c035827b0e36017413e926f020e521c0d4809d0106249c30f80e90a4a357440b80e706da0fb476a886716e503a6035871b24de041c29a86bd0d62000c06f85ef0be2003402e827d0106249c346809d002e06a426481d1290e09ec30f886d11b60ce417c811504e615d41d181b71d85020e0748083271d03a6035871b24de017462c827d020e027400681a904f61864292881706e203a477340e78e3648dc0a387a50f4e154c24e841108b6174407340e9a70a28a47778e131dca00b42c4829c81070174305864b124d01ae035805d053e182c22081ad000600ca035c27d002e017414f821b00d617ec2cd8003013a21e429b8163085501ae02e829f0c1609f418c864b00061c3c060805d261609f400b821b0c1617c434b88db0d55019e2b88207163901760748083000601ac0338cc907b6059c02e93fa8107019c03580032966020a090c4cd240d019e035800300ce020e0b385610425019e105806b024248f425080e9000609cc310827b03660a149a5859900ce1f5c2da92f70c1609f41938353010600741a48879031d020e2da923d0942182c6c080830dd90486310800300d60f6c0b3827b01d2082c09092bb06e2058c29b8b9c8243000c09084c3035a00ca090c60b01d2357409086e111ea000c03583db02ce082c0b484350dda1f5a090c00300d60f6c0b382732696182c8c2820b04f603a46ae81ab05ca048426181a70666365c547412181d2000c0b4910c81d301ac00183b101d2182c0b3891507dd03a603583b10006059c03585f1114630cc142406b800603a4090806b0c3e17c41fc827d002e0d52035c3f902fe07dc07483f304fa35441f385fb0de601ac26188492776320a0fbc0e9000604841fc839f199209f404e861f0aaa0fcc00b86211aa20f9c13d937d0c6a1bcc26181a7043e498c6718533071a07da1cfc3f904fa187c00b85f102fe0d568a583c7116a157438780030aea1c8a0bfc0e90006048690380c081d30fe413e8017079603a430f856281d30fe41e280030aaa0fcc13e83fb013a14dc0b1817f0fae357413e93bb04f604841aa8ce308060e7c8aa80e882431b240908eec88070d546718677073d05fe1fc85550a6e166c2fd85cf0cd609f40bf43fb8006232a1fcc3f900061b321fcc27307e652cc52a862b230a25e21f9c3f907f614e413983f900060fcc10943fb84e60fe4001816707e748f41f98a5487f30f9c00180c104fa005c21943f3894e000ca59860b101609ec465837080cf52cc305827b04e606ac033862a87df09cc9a541b38b6a000c30f862104e606ca1f6cce306da2102027c5ed0bf2013c2cc8003113e4f6c18891490cd6453400583d1033e280424f404f8b32000c38892470aaa4f6c18885f71b8e19ac2e6804f07a221941094317862e481a002c281000a17ca1efc003024902b656e80ad16090f4e001821287a3000c9dd816e879f122426243b9861e21a434083b90f061f0c2e083b108810ee626a829e833304bc0cc43b588ee31fa1d7cac7035d0bf617e84931fed0e861a4813b11750e06238841486ef1ab4972437387f21174218433d898e144a18fc079052b007c92c416d895e0cba03ec38f01ba4e8418d816d00fa02a414a431580861372185c04303990c1600f837285fb12242458f2285471f3c33a81e285270a8c7f1404585720a847ae400d8006014c9dd82930772011400682fd0616102c60f8e6c85fb383415d8e10852719ac02983b127760bf41828293005e3aa474f88390ff90a4e02982fd060a4eec20582930617166400181d30fad0c160018e990842102c7ef8fdb01be1bca17ed3bb00060bc615d82c501610a7699a925d0fde11245c0400d8b324524005800d053a0bc46ae8cc9239a18d423f42f1853a16648a4800d00161c3c2f7861f0b8a214c34b87aa853b491c2cc914900160c4426691cc85270af479342778bb6183a135c01d104d099649993331029092e0d3819f04ee13d201ac0351e4508ce028809883af208442d86c6826339bc4df40d383ae521c09880d316a504c6098823314b2148c098801f13da0614400878f0ed21e543a2823314b20d74045815b058a092a098cbdd03ae06145ed80d316a61c14952823314b2007c4f684fb0a4a04c2119c10703ad061e00e844481a7007c4f680d3030d075e00f89ed030f114c5ea40d3a56e2dea019c01d23a9000e06980030d7200ca001c0d30772002c9dd86210c3e000c10883030539000e0c380d30c3e1884119800304ca075c95d85210655000e069827300064bd400483b88007) (ReplayFast.packedGroup 6 0x15600f8054802f005c42644d9803e22c2267c01f116d132600f853c898f007c5ff44c5802e33da260c0170fd112b600f84ac893f007c24f44bb803e35da234c01f08d1078600f81e08713005c1c444b3803e360a258c01f09810d4e00f83528957007c4d34463803e118a254c017125d129e00f8d68894b007c44044a1803e312a133c01f04cd127600f89ae8937007c4d84493803e20a2248c01f2365123e00f89948917007c8b74487803e25aa23fc01f177d11de00f864688e7007c422400f802e003a238c01f187d11be00f93ec88db007c4354467803e1802232c01f26ed118600f949488bb007ca10445b803e305204bc01f012d112600f898e888b007c4274441803e212a011c017004510fe00f898c886f007c4be4433803e262a218c01f137110be00f89b68857007c4bd4419803e26ea20bc01709c1104e00f89988823007c4b0440d803e25da203c01f1341101600f89908807007c50343fb803e273a1fcc01f12fd0fce00f899287df007c4e943ed803e27d21eac01f13f10f2e00f89f0878b007c4d243bf803e27ba1d8c01f13810e0e00f89b286eb007c25d4355803e27da19bc01f14090cce00f89c6864f007c4d542f9803e275a151c01f13d50a7e00f899e8527007c5074281803e259213ec01f12e109e600f897284b3007c4b74253803e282a124c01f135908e600f8a0c8453007c4ce41d9803e27120d4c01f1411066600f89ca802f007c00b418b86ea0662022c89d008a0a4a0afc50509fe3552099c327009e00c477640e78082073205ec08301d102260738e63017a02243358e3a81cf007c17c8e5d00ba022471d84050896173c72f40bd88363972044c0891cba02f420d8e62817b000c728841d083210147098e611cbe04cc073408981120a1473140898846384c15d8e510006398c20f84091cc2397c03d82c50b2206ba018c423050a162c73180c5269e0a1473180c5006202240f480bd07b642e42178279217d02f604481e9050a057c39d87f70e6a44dc3f9801f1cc603141f283550316084c15186dd017a0a047b4934a831702240f48031041e19b40ec91b7049a17220afc28527fe398a073c1e91abd02f630c855f0665028e157906a813b314404e817d00ba25b204ec05d0d11020e2ba801184e60044041810704fa06a4387864102bd020e13e83b113ae041c2298b928023004413e83b101ce0e0c041833500ba0dc438790ff03521a34051809d12cd028e43c82590f2a1d14078818b02b50046073801106960a7a008c0110762039c1c1808300ba186402780bd014608e4170820f0b5606bc3998029175a03262c580c883b3017430c884312a603262c28ff0814709f41d880e70706020c12c878f0ed21e343b680bd009e00440448215170a349c2e18249048a16140648993251a27340ec80a309850766073827d07620e0c04182590f1a1db44c9878f0ed209144eb883d03b2013c12485850c32094c2d48d4b0fde18ec3f340c9842a09f41d880e70706020c12c878d0eda1e5439e804f011218640df8337014a03241148252866f1fb41d88ae300ba15143208ae484b32b0c1c281bf13ad02f600880890762039c1c1808304fa25fc5568a77037e1c1457480a50f1a276c3b6805d009e186405e8ff101ae106c7f240bd8b16373c373875304b244ec2d185ba80230ec407383830106017430c80110fe62ab405e829f1daa3f5c844903b0062171c320850a853f0e0c02e888f066e2e6205ec05d00221fcc0738383017a0a7c4478337866e132c542429f81ce09f402e80110fe625fc0df83b10706020c5568ae90f1a1db453b80a50c32013c1df858b053e377c3a9913b0b76352c2d18258877f0174113cff101ae3a6c2148fe4817b039c1c1827d173202f443c8e9a817b039c1c18b99077d00460738383170a00445cc80bd044e0efe295829f809e162c30c820f1c263ac4114c02b175902f6073838317320ec4041827d10f23b52008c0bd0021089e02e80d7186d02f6083813b170a0a7c26180bd01722972008c05d04fa2e143168229044e2d2c311856f00220f5438d831882bf27642298b9481cf09ec13e89bd01ce09ec13e805d297e057a1d8c715119e06a21d2c05d129903a6074948705b90e7e08393b686c70d8c363423d847e08f477d437b894225421b6c585004e1be21aaceeb08464312193cfed01ae10647f240d786aa0dec0278585064e3fac71d8af90c36035c7eb8bab2979035e027837b1d3638ec06b836c86f70dec1cf43a3803e4baa1cfc3271fd63fb42a6804f0c36177c36384870d52034ca608bd886f7464402783271fd638ec0d787d70e5e0db61078fa6864f0c9c0298e9a86ab0a147f8432787620a140448e3b15f2013c7f380271fe216149b1422d803e25d210dd2370fa624ac967404f845a007c199821b2192013c85a83271fde08d4a6f8405217908d616281ae845b086c11690c8843708d410d822f0d590cce02e90c90436007c02e90c904571fe411586ac864f19ac10d90c90b36017485a84050bee173c85e42f980ba013a161c05d0e550a1602e801f009d092e864823588463bba116ceef00ba007c027841d2169087e00f822c8437106c85a420780ba15120fbc05d077d06de55b8be70c7e211a0d9c1cf06f506b618d917d06361e8a0d5c05d0f5d06a602e90ff053d063e02e90fe82ff)) (q (ReplayFast.packedGroup 6 0x40c089920680ab015495d803900ba07742ba84230656102c3f090f080ab0174486821b02ce00e402e83e70a0e040c4ef8273240e0cf402a84a3094a0d4c42d8478843701742d6890c83df01742ba891e82830ddc35687bf03b9043626693668207186409380bc81bf037c72982851cb61024081822f1ca9037e0868e5b063a037c0a8410d8756106c72940e98cde364c3e683ce80d701ac08e87b901d20e7c03540e98f0601ac184806b05c2047408380e90f72205a074c00311d901aea4380e9020e3144074805d0f0601aca4140e9a90e050407484550c8a0be2035c27b00d5021693083c12621008e0868615017e07fc5dc914f0f62118413b8085051e008c10d81ef0db9086e20b8291095107f600e8019024907d61408a37089a115c5188a33007228e209ec1f5027a4aec22a818483eb04f491287110e2e10fc31f8432827b129c01c832a819b04f40668f9f090643e20bfc30f02fe07d20fdc3b907cd067e0cf830c83af074c0eb407f800601fa071c4cd01c507e60e9836a83ef074c1b141ed80ba132a0f2c05d297d037e00180de83c3074c1b2871322d5074e920800482ab528c0aa41cb83fa05ba0acc34502b1070e65981fa837f12b42d641b5803a13120c6c57114bd02a605482db04d905fea43800482930074092403788ce00da05dc7050e16300201bc1c3006e07b202bc50107f900366b68a808017003405d800300160174886857d042606041ca800300ba469c7b486df1832015a05dc003001a1b741378003001644340b78047a34e09aa005c00b001b000c0a4400b80ba002c00682990bea00141e9800b001a0a642b880030e22206c0e8826300ad003606e83de8017000c02e82131ed20df2002c1b5031a135c02e81b509ba1cac0c6800d02a2011c0df8311000a166c22581d3017615f426d92b1000e002c14d820b0db2000c1f0849719b20dea05dc26f00ba19342cd8311031a078405d80bf06f60f82002c1b500ba06340068151008e06fc37086d90622000c10981cb02a206d402e872b0afa07940bf8047037e000c1098335000a1b8436c86ab05ca08c20f2c003042601740da84dd0e5606340068151008e06fc37086d90622079400286ab05ca10840f541e584261b8436c81cb83fe09d20dfc05d10161caa023c1b500ba518c37480030b960544395844b04260edc37e84dd09b2136c3ff839304c605fc188818d07c2352421c885105da1b3c0d2804682ff06d40bf8223058505fe0da805d02a2000c2d6886f0afa06fc1308ccd031a014c2838127229e05fc39541bf80061bd20dac05d05b90646455867311d1063602e82dd050a0f9a0b1c4550545052e1ba810a8287050c0d486410805050e0a1827b0735050e0d483590286100c38a830103220c9c0ec86ff070e1e443bd830f296a0ee41f693c702cd050e32081a8821f035c7f240fb970a086a04fc8bb06d206ba038c671016100e60388039099a07da038c05d03f100e695d809f00ba182c4a687af050e01c409287c323c644f43d883db02ce15ac0e2853704e615d4194837124be079427a838d007101c6038805d050e4aec04f8619060609cc2ba820f01f604a40a1814b021e22ec1d081950a5a04e20a5c619013e0174143812902860f8408b83690b3a10d400c8f08821f00d40874143806a0dc41a4810f809e02240d78bad058a3e9a07dc20f0aea0174139809f1a52182c290822f170a00bc11b808780ba186426f891f010e0dca038c2f300ba182c31186f7050e1ebc08792bb013e34a492683e707ca130c108822f07760c0c1398b85163e050c1028071030e03ec27d83351b2e279c0a582830ca20b5c3be87790f921e349308387152d050e02e83710a6e050a0a5c43308a62b4a087c4b7013e4934261812504f64aec02e8d291576511c108822f044a077408783f507ee1a5426f872d02e5043e296810f00e20dc40a5409f831e1c3c38d805d0c1600740da809f0c16004c0c7871b0e1e072c0df805d0e3a06340da801d0dae058c3358133067613040e6832e837f01740c7871b0e1e06d400e860b039606fc04fd4c3013d072e00e8536837f01742dc41b5803a00ec0218b36831b063c38e870f003a0dc20b8c171031a108c7354171883a0632071c1cf061245d206ac45d052500e601c80d51fbe0ad47f640d5857e0ae484340399f063cb40da80b0806f06fc12c4035806e00e401a40198022083c2d6800302fa00641b1838f08c2490433040198b5a041c00c801101aa0044182838f0b5a05f40b880e30cc105fe410861309460f62071c615096602fc8a780e3076500660bf83e700220c14107838f0b5a05f401f84f10d96006425986db262e19820bfc011049e0b72008c0030f5e16b40be817124fa0074008805309e208bc03a84c3007e08bc0bf8465220612942b483808023004409385ad02fa09cc00183e7083e08ac0e5441f842216b40be800309623ff420f8ff8896316b40be801d000612c420f82c51f0d12c61628f828457045c25840118422004200fc01f045506de00f81b6800b007c002417f803e05fa279c01f108d0cee00f833a89e3007c42444ef803e2fda127c01f049d13ae00f8d028303007c0c044e3803e231a18cc01f06310c3600f830c811b007c0464401803e10020f6c01f03d9089600f822489c3007c45944dd803e16da1fec01f07f9) (q (ReplayFast.packedGroup 6 0x1de18481e7052a0c7c03b80d083cf0c240f3846f007a11b4068c0d10661079e18487d681a31b5c06841e594da115c04e41e18c1a12e406941d78012266a0c5c1b9031506fe13181be83a716b466240d9a90e1c4491280d9033b02f422a82f881b31914069871108aa48941fd40a9817a11541fc4087812e022c09e402388fe034a009c2c51f0900260e9802306ca1c4c0f0851f027e13b441f8013001201ec06c4023810e008c92081ee810f302c0fb91ba8047008c0db861504a60f1ca488229084e052404380f509ae30ec39482a6810f06dc642820b0452021a011c1b70c2a004c011822f036e02fc0e981d70b3e0674105803d03ca32140f392ec804706dc05f81d7033a185411781f103f20f9c13b80a9004509de0ce81a5017e222c2a486dd252907e60f881f904ee1f643c5427783f2074c363801902dd09d62528645091500ae03d802a84e7179c069426b849a06da02bc2ff07f1004600880568177004405d40238022008a069c01101a505860088160830300440c0426980220c120c2c0110309099e00883bc82f300440bc42578022172212ac0110da9094e0088656849f004426c4069802201a2124c01106f908fe00886048473004424f422b80221eea114c0110965089600884a684470044250421b80221272050c0110141081e00882dc840b004434240cf8022033a0f9c01108ed07be008866083db004423941e5802211820efc01104d1077600890aa83b700441d141bf8022185a0dbc0110af906ae0088720834300445db419980222fa20cac01114d1063e0088354831b004419b418780220cca0b8c01104f9059e0088a38828b00445b2414380222d7a0a0c01115e504f60088252826700441244131802208e2093c011045104860088ade821b00445f7410380222cb2080c011144103ce0088a24819300444a740c78022252a060c011180102b60088a60813b00445384097802229ba041c01116cd02060088c0280ff004459a405d80222bd202dc011180d01561a683dd153e0d041ad8a8d0baa2b6a028cadb17f20a4a01cc1991542022c51e403185560222015c1b5012d007e11e8e9c802309ec008401784ce18e41738ba08023020c95d8575010601441f3801100aa0e9400b8113028a0dc401c8401069215d400f805d0c32032406b802b00622eb4758820f05d6049201cc57500aa020c00b811306e216b401c857500ba13e200bc575010601441f283e7002200e402a81ab074a007c02e92070182372c00b808100fe08140c3805b0202063203fc34906e2032406b807f00620dfc7584081810600e402883e507ce16b4102805b0aca440a00bc083007201441f2920707ce09cc5a184c70102100403c803f002d02061d28dcb00a215d404183e700aa09cc0408187032a0e341a48531026502062ba8083007209cc02883e5098e0304187801100aa007c30c806106e206c4102802f00b6161c2d0890b175a122c0628693058a39e2028c081010600e4060810d00a615d4008801f0c3201442c5802b053a02b4028809d010201741398ed91e02031c5c284091df9031e02e8f01003e186475f86370ea644ec273855e815b007c028858b0aea027402e82730c320314211893f015a2e143fd934e815b017420590e880a315d404e805d04e601440568423200902b61398575013a01440628027003e18642c3925c80a3007c02e8619105e3aac74f839d266a169c02880f30fde39dc8a3876507863a8424a8b851d2a32fc31291d30c4e3a8a04ec0810182020c01c81208103020c26b857500220bcc25b808300720154139801f0c324aec266809d060602042c38283036e0d2c0568799070a031c0a140ad8f221e343bb876d015a040c5d6802900560b1a081c7910ef64b44169943905aa064c57782d107a902b63ad80ad0c82133c9d68b12813b15d4041803900aa06ac139809d023a047c08b878b1b2e1dbc34181a1099213bc2b3914907c102762ba8055010e0dc48864087803a05ba040c0830072024a008c0110102020c01c805500ba021c04482b309e60d3c27040878022021c04080830072015402e83690656137c18d801d1c490046008803f0d960204041803900ba02742d5832a813b06ac02a8083007209cc6cb8369037e00645fd80c0810f0204041803900aa06ac02e82730b5a0cac26f82b3170a0184931838d0a66386473a82411c85020695d808280c70dc41a480888023020c95d8083007201740318081010e030419580110b55021e04183e700720432040c05d04e62e14098406380ba05c202ac619017a1c3c0c78103040e4f4c10385ff0e1e063c1d281df00ba09cc00f86192576123c049848b0e0a015410a920f27de1a540f68081006e04fc2c38335035a0e2c3c6876d04aa095c0f985a9014a030448581b11c49015604e801f00ba19c43378919163e083c08e802f010d007e041801f00aa018c283803900ba0cac19e812680c7018c1f3808280c7015400f85ad010600e402984e90655015600f857500ba16b402a801d0032020c0ed803919be013c2ba805d128208fc8aa806282074aec195401f810600e402e801f03de45540a0401f80ba050400f808300720cac08192c2803f020c01c805d003e3c5c20590f122aa07bc1ee813d0975007e00f890c82071c6c0f28527074a13b202ac619017a00e406080550b5a) (ReplayFast.packedGroup 6 0x6c23a82bd003a05ca00dc13b0cd60e3c00a801b02f601cc0428929016210741588ecc810b04ec15e82a51cfa3d0411d8f5c810704eca414073803605ec1af82cb26f5006e00a838f01e90056137801504ae006a00ac2110029002612a808d0012453c06c81ee80a3003c8944049806e01340db800f009201cc0698051010a020c6428215048a04740558234810b034c25b82f30a32115c2384073809206dc25b800f00e647fc08e80f1035e02ac642809280e70124046807309ae19145b04073836e023401b807305e6093425b83850f221f1c3bd864509ae133418180c117d62c4c227808480e7135c3228402809300dc026808d096e023c04880730132076426b84cd0e120e2c20183ed0f221e5432787c70e8a05540ec838b0f2a1d14201828d02b604b4077804881331154039c04d006e0244047808d096e03240c68143018e135c2668267017603040cc87910f2a1e3c32787c70e8a1da403981a1014e270c0aa80fd06a2056c0c9812d01de08cc24c4091811e023425b91ff0a2a026426b8145012251fa04cc4b723fe1c1c8f780918fbe1da40398092811f034c02880730949020e2bf82a280e706dc0078c85042a230c36e40518ed61e4c9198a2d0761013604880508093193c0c681d9088a110491987910f8e03f402484eb01bd012604c8049009a1262028c08d00a2023c269825880a3023c228817080730974020811b1941009e015824d0276003c027808900a2009c01c8593205d00e6027802b0112014401c817f00e6186c04340738ce2013a028c24d0276003c7788eb10b0a186c99f40398056093409d800f0cd6018c1b88913009e00e47788eb102d23b9201cc07306e2244c02780630cd6023412680830bca00e417d878700a1020e09d800f037501ce1b88913009e018c015808d010601cc0c380b70116059a05bc24d0276003c05b4073809e00ac046824d001e0bec039408381060bec3c3805a816f3bc475885e9267d01ce2af87ef226e46dc7588787010d00f604683a700e614dc01e407381b218540f7403d8cd6097c37186db0dd20844015813b0cfe1cfc01e8371016e0cc403940b78276084400781a505de478c69f82f5065a338c072848d198d00f609d873f04be08440158371123900ae015914f01d200f4029808d08ca1b2c28380b70c264fea0a3c2b7057a06ba015c211007a00aa074c21108fa0492070c13b1eba3c741208e7c811b023404d80e107de03640a340e18a96081a068c13b001e0acc01785930cda1faa05eccad090232da05cc38f0035007e09d823d003e090c7fe40ab836e09744498548814704ec0878ee5048242da050c0770cb1026e10394870339023622a80bc80f704ec007891f00960dca03ac2bb014501860b787c31115016602c8918809706dc12685a90e9d006e0078212802f034c0ae83be801f003c06c8151041e003c00d825b011a06dc8cf80610c56005a00dc20f0416003c06c854b00ea012c3f984df00f606dc130891f0036026c58f80e907120a2204dc00f09a6026a03dc09b001e134c03d409b801e521c06c93b880c3003c12d81b70e3e07548cf832300c20b3c36f408d801e096c046919f036d023600780d9063613449d3407ba32a003a010c38d0041007e00f8ee4801f023404d80a104b6083c0db934b09a20c6c00786e924bd003e046809b0142096c0db84d106360c5c9a5820f22e20d841af806104160cd42da80750096071c8a6865f241e159c11881cb03860314007846300f50286046800500ea012c0f7914f04164d2c48f815f0602028204dc00500ea026c12d81b7039e096c0db8075041600140f1820f0f9e0e6438c80a18ce2076a046c08d043207ba046c08d000a01d404dc20b0fe5023602581ef06321564468843d087634ec308820f030202e437484b507c2010c284401784b608641918061036e06040ef8395002e071a03dc53303d501d6107820b00ea0b843eb4075841e082c025807b036e093c11c820304b616b40bb817d104205bc07080750dae0494029813b02de17742cf93cd0d4e09cc1f4840e80f7083c17087c30416083c170816f07260e5403b826f00f6068c17180ab0a8501ee10782e123c5012e105804a80e7074c21286711245012e107807300f6026c01d87d700960924046404b80e601ec04d803b0b5a012c092408d80f6026c01d84650fb2006406840738f3604ec039815f05e606dc2428249049e247c33881610fe6016415d80dd163a50040b2862f014200743768371011a03643948c7910550286386839a80e704ec3cd891f02c2057c17987f3072a09bc26f805901ba01cc03385d3037e028421687fb12064514272416582be0bcc3f9807300b1058609d879b02e60af40afc20f123104ee00280d902a103460b7829907fe1c0203ac07302dd012e00a804b02fa21bc02982e100ee05bc40e86a700ea05440b083e880eb014c025817d05c201dc00a816f02ca21bc0e4846502a211a48b385771979005603b82e100a60724025817d007a44d42b480751a2e21bc0da814f006601ec00a8a790d4e057c0b08c4480eb35b49bd404b83920b8403b86eb0db21b5c3eb803d226a082c137856902d6012c4288c8f00ea1aba03ccc8105820eba03bc07706be16b203bc30900ee04ec1f586d7066201e4068803d0369034603b813b07d61b5c198821f0fad)))) (q (q (ReplayFast.packedGroup 6 0x301456a8025811600240c840178612005c0ed85e5001200140a9401780d60f7456980e306122aec02f8a7f05ee01cc0788abe80034adc00b800108ae1924360400181c60c24002800f001217940128457021640cc7398001022243ea012c45706e9004602e92b700c2004400bc45701a9004602e92b700c2004400b84570855005e0088309000a00242f2845702a610c2008c309000a017400b80090bca065c10b814909f6153400880fb20b1005e00b80e316462aec01281c1005218fc36040258e0e180c22c87dd004a115c2558432802f0c240e781051ada3da401980ed096e005c1ee806f0c1a06f40ab406180c23da400b8abf15aa18fc569406181c60c24002807100c22a2c59780090bca054a030c07100f2018453f8b13161e029a030c06115a618fc55f40618012085c053814900c21944535407980e2100c35a8009068e052a038c1a917da2c545988ad5014a03fc96980090ee605240c58a6c80c3466c965927e80bb01740db92b700c2026a02ec05d036d01ae00e80a080bb01ac02e8af100c31914462405d80ba0182035c6690f0e026a030c14108ae01c202ec07100c201ac22b805c80e7042c01e80b080d701c4039825500d501ce038830910aa0ea419a88c50fca115c0904071853e018420388c5097e01c420282fb00e6104465783f309fa075c2094073897e2722038c40d030612fc2a5800508920cfc3f2841110de0d9400a821104c901860308451024d01ae22b810080c3115c320814080bf0b2c01e8f6880a300f43eb404d8f16062403c40498b2a4442020c4d500d100f601c806b040d00e6004803789a60892015c2c1126900a656981c10865008671982c51c89006e06c839e8013005c0db8009003600840738041023600dc01580290072153c0d388268057002401080e70036005c19a802b144d00de00d804c80570b240b64029842206dc01580271da9008600b81b70012006c01e800f04221f0c136821509a600dc01581e909ae19ac0108049009a023c01483390da22414916882a80930d2c0fa40298276003c06f8ee11d5e00a42c68ee28037005c00481b70056006a014c1b7049a012c2c9802900e1002626984d7002e06dc126813b001e017c00481ab009200740e283691176027c027878b186a022401485930f4624c2024c009002e06dc02f805109a60d0c02481ec8013005c0db805f00a2134c004802103d9017e007821309a6135c00b81b7022e047c02f82a9017e09d202fc01709a600840f6811d036e003c64280bf01561524192878a80430d5c02440178276018403b81cf002e008402f87f30f9e0e5c12b811d04ba097c065405f804235cc010801700c201dc04084cd002a19ac2a5813b253214dc3f1846b13d20474039822b090e3c52010c01700c201dc040854b002a0e3c1b0802100be072c335853713d1017e09d89190cd6020a010c061072a0e3c00b8077027600840d680e7123100860308361072a0e3c26b80810a96133400a800f23e601fc376809311f214c404840178102152c00a806105e60ea429b806105e60ea402f839509ae01dc040854b099a005401082cb002e0af41528f5b1eb201c4453401785e606b41ff80850cd631ec069809d002d0086030805f072a0bcc1d480770102152c2668015027602640d680e716ea008204cc06105e6017c1ca84d7099a005400791f300fe1bb404880938886226c907409180fe0c1c03b813b012219ac1c8880880ff12bc190809080bf018417981cf0102152c007839900fe024c08a8099221a1ef402084c100be07ba04cc093002a02042a58061075213343f1838d001e073c1cc86d9249634fc5ce40938fae018403b813b0cd616e203fc06105e60ea4040854b099a005403f4085827605cc15e891880ff09bc04c407382760844066406180fe135c0e78713099a0c2442a806100fe135c184807300a221540d981cf002a19ac04282e10126225204ec45705ee0f12049c13b07c210d478440858cd60b2c9bd808480e701fc26b81cf0e26133442a807300c3024c1658060812700540078307022a030c96b83cd012101ce0e7801500e609bc049407380e60b2c9bd866b002a02162d680850105024e0cf8894812304ec0b782e100b101fe0408015096e135c10280930122027409880d300fe022c1a282208123020426b80930122115c149841907960d143f240918a96005404840938a96005425b8093016a07cc22b863f04f102d62f2845704a20e0c31f84308127034c229863f027902460f2822c8103134c3c380b5010204bc1a2826f002a024c578845b012212445eb815901e2117a049c64502c6034a040c08102061154217408186120ea404981a908aa020204cc13b0a62026409540b5802a096422a8194814f180c1bc86fb0d1604dc969409389a6024a04ccb850625024e04987870c820302049c09308aa18fc15140938f0e115420140918372135c201401b842203d40468787020e00540db800f003632140f7401b842213ec0488215003a006a048c015001212dc06781dd23ce0cd4153401b8012005427d801b042207a40e282a701ee2a1c19a8179048e1dac3c98387219a138c201401b802a084425b82a7066a479c10d401584de005400d813b01221fcc0e4801d0169024600d801504220a9a00dc35f003602e4039c26f11d5006e19a80150276) (ReplayFast.packedGroup 6 0x2ba009c00500460024028866b099a004c01e801c803f00e400f80130046036404a4023802601a200fc013008100760a3822319ca05aa00dcaa703a20fc200cd0b706da3b9200bc02700b900060008fd680233bac85884292189003600082268013001c00b801104160064004803d0cd6006c0db88690f86003454081c523e6492c9d09282803700f425b80730012036426687c3044603c41ee81d70a76399a00cc6ef0023001c0db8213001e07fc0c280110032135c54040198002001c23d4011800e084c00781b703fe1a0454086dd024a011c008803b0399005e3c38017001208da00bc6ef000e084c1cd8001036e003c0ff8185000e2a0423d401180023f8c2118e98800f023418480070022041c0048224800f083c0088019003a08441798107038a044c8d481fd027206dc27d827f049a001c00d800105fa005c13980b28037048c082921b14561e2a00cc3e700020844008801d020e083c1dc802f03b6006433787f9203d00461848010802f00041eb40118036002425b84d309ae0c0c0c283dd002e115c008401b8612006c17083e70036010c0e68211003e006c00080d702320ee40118899034e474405740238002035c24d8a3b0d2603145f0401f8036007c18583e6803f0f9c00d8043023203e41f880db106209740db401b87ce006c12b401980020064752401b800208443219105041e09342d6801b01ae1e2c673834d00560d240c480d101b2147c8d6805527a22a6a00dc0010b5a00bc126801f2742006a00fc0012352209c6428189076a008a00dcd151c4a164c7d28f18800f00040878089005a001a00cc00105b205d2003c001009e02242c98fa680071b7402e4001800600a40f480030426006413780250002002c09282e10069000601e8271003e003c00380010bd618ac00d4025801e0614018812505c20092018c1e9000e0f4401e8030806b001c0f4813500ea10a405e40318c360112014c0070576233200cc0030032001c0f4910c803307a40018007003200f40db86dd008d00960f4800707a204d42118074803f0a8415680b08037001c7a982b920c5006600182f0802700240464003841e000c00381e90582004c1c780310f16111c170823100320b04003824100dd00662ca837e8027004c170800700322dfa009c0030026006c01e80348037001c16281e9043a3d4415784291cf9004e107801300a6165400382c503d20b847128d1510060abc337804b1e69004e16080030b2a083c00381e90026006c01e824b0062111c02c86528037083c00981b7007a010c0038119003a0dc41b389fb005252a2009c007058a07a47128d15055e3cd407086e6800f004c0f482e1000e1f5c184801a800f004c00d82e1000e014c1c78124803700dc003801300a600fc00d81cd0249006e181800700261f6400d810904520b840298189082a1292009c00703d2004c0128013000e000c18581e9003d004e009826f03d20e4c1ca823f00be2282009c013006f001c185804c803f0b040a684231869004e00f8003000e083c0db80130086037418a807d0f3e1b6c00e82cc8027007c10781b7049a016c18181e9005e000c2ca805700c201243a8914100260b147478fa100da3d22009c1e9005e000c2ca806100921d4c89d8751226e450400181e9058a00dc009806d255a34aa02dc01f0606007c02b8229011a0024269832a80af0c6c14b4037858a3cfc1748f9a80273ccc3738012804b0c2c3eb401f800e0c2c1784013858a388a003c025049a001c1378013041e00dc04680090006007c170804d858208d200fc1e9003e078c159866d1922016a01bc0370312001c02b81e9009a00f4160820080af00dc0098003041e0094137800700ae4b5c58e801d0aee18cc97381b1064a09b409f83ad0692019201bc3030027001c0f48213001e004c01e8c89006e12241d64057875a01aa012c2570049007e00f80a2804b001c0db919f03d2084c0078024806f0b041064025830a009402b401383d21f5a003c01301ba00dc16f820f00e22c7496b81890ae20c6c0338c85039a001c01e91ad07b20f8c0464071860600da033c269006f004c01e83e7002607a41098067007a073400380371ed2082201bc013007a07a4109800f006e01c40c4888311ee2a8a038c1e90492084a01bc013007a1a02009c013006b0f9c0464013802600640f48213001e008601b80a8802702341f3808d05e2004c004820f000600840f4812906fe0b14452402183d200842148d2a80270bc41c7807103d200d4009820f00f206dc126859280f30b1479c4071858a38aa037c2af20ed01ae0f480ea80c3137c58f891f0cde01ea02dc00f056622fc40a882f03c60166337804a806709bc00040298336069c44c91a8804b00040db401795a6191455f4011886e1ad42498a990d8100060008309075209543c38d73256e00140d9822500be0c240e78009024a2a9c17092d7112a0162000c787061200040c280091ed2052407192b70022065404b80ad005203ca008c30900020614004812505c2005c012805b002204c2012c309030a002409280ed0292038c1ae851b004a021c086815b0e861f7c0f04025830a0c24004812505c23da40718025031e04cc014c4bd05ee042a00bc30900020614004812505c24adc0c680c10023022c0c8400186124adc0088077000201ac00b8a6d0352)) (q (ReplayFast.packedGroup 2 0x16000810701b20d241b8801f0016001c092800d0076006a000c005000e004c135808d0012469c0a481250002082c335847d0f0e000c28f8dcb1a7e4744057891b002e2a02001c47d0cd60d24031804f12360a2c008801902220f22000c0070292469c004826b0426000c007824903f62a040008349237e) (q (ReplayFast.packedGroup 1 0xc00a80d9233e0dbc03b803d000900260198000800b053c0e5808480070004112802123290006000810701b20dc400f800b000e0494002820b0005) (ReplayFast.packedGroup 0 0x13b000e00240008003232a081a001c2070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31191 : (runProg 6 (evenMask 217) (s31191,get4 s31191 0) p31191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h58 h68 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,Z7260,(R u1 Z3 1)⟩,⟨(R u84 Z949 84),Z4896,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1922 u102 102),Z5869,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6695,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4256 u86 86),Z7635,(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5350 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨(R (R Z3121 u116 116) u122 122),Z6890,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4560 u36 36),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1427,(R Z5615 u36 36),Z1427,Z1427⟩,⟨Z2351,Z6218,Z2351,Z2351⟩,⟨(R u63 Z3269 63),Z7007,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R Z4791 u86 86),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5774 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z6511,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3589,Z7132,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,Z7296,(R u65 Z32 65)⟩,⟨Z1046,Z5099,Z1046,Z1046⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5959 u68 68),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u88 Z2900 88),(R Z6732 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4308 u86 86),Z7674,(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1290 26),(R Z5372 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2223,Z6124,Z2223,Z2223⟩,⟨(R u127 Z3165 127),Z6909,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4638,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1481,Z5662,Z1481,Z1481⟩,⟨Z2367,Z6264,Z2367,Z2367⟩,⟨Z3316,Z7042,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z745 79),Z4812,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5819 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6548,Z2594,Z2594⟩,⟨Z3639,(R Z7170 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4018,Z7432,(R u65 Z69 65)⟩,⟨Z1095,(R (R Z5150 u36 36) u106 106),Z1095,Z1095⟩,⟨(R Z2028 u104 104),(R Z6000 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u58 (R u26 Z2978 26) 58),(R Z6759 u68 68),(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨Z349,Z4422,Z7718,Z349⟩,⟨(R u58 (R u26 Z1306 26) 58),(R (R Z5400 u86 86) u106 106),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R Z2263 u36 36),Z6155,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3225 u122 122),Z6938,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4694,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1506 26),(R Z5715 u36 36),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6402,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,Z7069,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z767 15),(R Z4852 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z5837,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6584,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3703,(R Z7199 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4132,Z7568,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1161 88),Z5180,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2104,Z6050,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z6835 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4498,(R Z7763 u116 116),(R u65 Z446 65)⟩,⟨Z1377,(R (R Z5466 u36 36) u106 106),Z1377,Z1377⟩,⟨Z2319,Z6191,Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z6979 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z703,Z4753,Z703,Z703⟩,⟨Z1530,Z5748,Z1530,Z1530⟩,⟨(R u49 Z2515 49),Z6444,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3506,Z7108,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4880,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5853,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u38 Z2756 38),Z6623,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3762,(R Z7235 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7268,(R u65 Z20 65)⟩,⟨Z969,Z4900,Z969,Z969⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5879,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2837 127),(R Z6704 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,(R Z4267 u86 86),Z7641,Z247⟩,⟨(R u26 Z1241 26),(R Z5358 u86 86),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u58 Z2150 58),Z6088,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u63 Z3127 63),Z6895,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4568 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5634 u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2355,(R Z6223 u116 116),Z2355,Z2355⟩,⟨(R u63 Z3273 63),Z7014,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z723,(R Z4796 u86 86),Z723,Z723⟩,⟨Z1629,(R Z5779 u36 36),Z1629,Z1629⟩,⟨(R u49 Z2544 49),Z6518,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3596,Z7137,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3927,Z7333,(R u1 Z37 1)⟩,⟨(R Z1071 u86 86),(R Z5128 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1943 38),(R Z5964 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6737 u68 68),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u15 Z314 15),Z4326,Z7683,(R u15 Z314 15)⟩,⟨(R u26 Z1294 26),(R (R Z5378 u36 36) u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2230,Z6131,Z2230,Z2230⟩,⟨(R u58 Z3194 58),(R Z6914 u116 116),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R Z4654 u106 106),(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1493,(R Z5689 u106 106),Z1493,Z1493⟩,⟨Z2384,Z6287,Z2384,Z2384⟩,⟨Z3320,Z7047,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),Z4833,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5823,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6556,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3645,Z7180,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z4032,Z7439,Z88⟩,⟨(R Z1100 u24 24),(R Z5156 u36 36),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R (R Z6018 u68 68) u116 116),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u58 (R u26 Z2984 26) 58),(R Z6791 u68 68),(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4444 u106 106),(R Z7730 u116 116),(R Z374 u24 24)⟩,⟨Z1341,(R Z5406 u86 86),Z1341,Z1341⟩,⟨(R u76 Z2275 76),(R Z6160 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3229 u122 122),(R Z6943 u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z669,Z4706,Z669,Z669⟩,⟨Z1510,Z5729,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6411,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3460,(R Z7079 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),Z4857,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1798,(R Z5841 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z6595,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3722,Z7217,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4146,(R Z7575 u116 116),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1168,Z5187,Z1168,Z1168⟩,⟨Z2121,Z6058,Z2121,Z2121⟩,⟨Z3071,(R Z6843 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R Z4516 u36 36),Z7774,(R u65 Z452 65)⟩,⟨Z1388,(R Z5489 u106 106),Z1388,Z1388⟩,⟨Z2330,Z6196,Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z6984,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,Z4760,Z707,Z707⟩,⟨(R (R Z1548 u86 86) u90 90),Z5752,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z6455,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3528,Z7113,Z3528,Z3528⟩⟩,⟨⟨Z864,(R Z4884 u106 106),Z864,Z864⟩,⟨Z1871,Z5857,Z1871,Z1871⟩,⟨Z2771,Z6659,Z2771,Z2771⟩,⟨Z3767,Z7240,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,Z7279,(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u38 Z1931 38),Z5911,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),(R Z6719 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4286 u86 86) u106 106),Z7648,(R u38 Z267 38)⟩,⟨Z1274,(R (R Z5363 u36 36) u86 86),Z1274,Z1274⟩,⟨(R u58 Z2155 58),Z6095,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u63 Z3140 63),Z6899,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4578 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5641,Z1447,Z1447⟩,⟨(R u38 Z2359 38),Z6242,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3293 127),Z7029,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4802,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1645,(R Z5783 u36 36),Z1645,Z1645⟩,⟨(R u49 Z2548 49),Z6527,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3616,Z7158,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,Z7356,(R u1 Z41 1)⟩,⟨Z1081,(R Z5138 u36 36),Z1081,Z1081⟩,⟨(R u40 Z1983 40),(R Z5982 u68 68),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2955 113),(R Z6744 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4342 u106 106),Z7692,(R u79 Z331 79)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R (R Z5390 u86 86) u106 106),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2238,Z6139,Z2238,Z2238⟩,⟨Z3211,Z6921,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z622 15),(R Z4664 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,Z5704,Z1497,Z1497⟩,⟨(R Z2397 u106 106),Z6304,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3326,Z7051,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z753 79),Z4838,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5828,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z6562,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3661,Z7190,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,Z7451,(R u1 Z92 1)⟩,⟨Z1142,Z5169,Z1142,Z1142⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z6024 u68 68),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z3025 63),(R Z6818 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4466,Z7746,Z406⟩,⟨Z1361,(R Z5412 u86 86),Z1361,Z1361⟩,⟨Z2285,Z6172,Z2285,Z2285⟩,⟨(R u63 Z3242 63),Z6967,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z690,Z4712,Z690,Z690⟩,⟨Z1514,(R Z5734 u106 106),Z1514,Z1514⟩,⟨Z2492,Z6419,Z2492,Z2492⟩,⟨Z3488,Z7097,Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4863 u36 36),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1812,(R Z5845 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2733 113),Z6611,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3730,Z7223,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4170,Z7583,(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5191,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2134 u106 106),Z6063,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 Z3086 58),(R Z6869 u68 68),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4528 u106 106),(R Z7815 u116 116),(R u26 Z478 26)⟩,⟨Z1393,Z5504,Z1393,Z1393⟩,⟨Z2342,Z6202,Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z6990,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z711,Z4765,Z711,Z711⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5765 u36 36),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),Z6472,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3540,Z7118,Z3540,Z3540⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4888 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1886,Z5861,Z1886,Z1886⟩,⟨Z2790,Z6668,Z2790,Z2790⟩,⟨Z3794,Z7246,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,Z7285,(R u65 Z28 65)⟩,⟨Z1027,(R Z5084 u86 86),Z1027,Z1027⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5947,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2859,(R Z6727 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R Z295 u102 102),(R Z4298 u86 86),Z7662,(R Z295 u102 102)⟩,⟨(R Z1285 u90 90),(R Z5368 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2214,Z6104,Z2214,Z2214⟩,⟨(R u127 Z3154 127),Z6905,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4628,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1471,(R Z5653 u36 36),Z1471,Z1471⟩,⟨(R u38 Z2363 38),Z6252,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3297 127),Z7037,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4808,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,(R Z5787 u36 36),Z1655,Z1655⟩,⟨(R u113 Z2573 113),Z6538,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3620,Z7163,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,Z7419,(R u1 Z45 1)⟩,⟨Z1085,Z5145,Z1085,Z1085⟩,⟨Z2022,(R Z5992 u68 68),Z2022,Z2022⟩,⟨(R u58 Z2968 58),(R Z6752 u68 68),(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R u79 Z341 79),Z4358,Z7703,(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),(R Z5396 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2243,Z6148,Z2243,Z2243⟩,⟨Z3218,Z6934,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z646 79),Z4674,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,(R Z5709 u36 36),Z1502,Z1502⟩,⟨Z2401,Z6334,Z2401,Z2401⟩,⟨Z3357,Z7058,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z760 15),Z4847,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5833,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2668 u36 36),Z6571,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3691,Z7194,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,Z7481,(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5175 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6035,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u127 Z3050 127),(R Z6825 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4482,Z7757,(R u65 Z434 65)⟩,⟨Z1366,(R Z5416 u86 86),Z1366,Z1366⟩,⟨(R Z2289 u106 106),Z6184,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3249 127),Z6973,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,Z4726,Z695,Z695⟩,⟨(R u26 Z1518 26),Z5740,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2503,(R Z6438 u116 116),Z2503,Z2503⟩,⟨Z3496,Z7103,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4867 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R Z5849 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6618 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3741,Z7228,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4180,Z7592,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5340 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2141,Z6071,Z2141,Z2141⟩,⟨Z3107,Z6885,Z3107,Z3107⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4542,Z7838,(R (R Z510 u90 90) u106 106)⟩,⟨Z1401,(R Z5601 u106 106),Z1401,Z1401⟩,⟨Z2347,Z6211,Z2347,Z2347⟩,⟨(R u63 Z3265 63),(R Z6998 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,(R Z4786 u86 86),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5770 u36 36) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6494,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,Z7124,Z3572,Z3572⟩⟩,⟨⟨(R Z939 u20 20),Z4892,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1913,Z5865,Z1913,Z1913⟩,⟨(R (R Z2803 u86 86) u102 102),Z6683,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3813,Z7253,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3842,Z7261,(R u1 Z9 1)⟩,⟨(R u84 Z950 84),Z4897,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1923,Z5870,Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6696,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4262 u86 86),Z7637,(R u65 Z238 65)⟩,⟨Z1235,(R Z5352 u86 86),Z1235,Z1235⟩,⟨(R u58 Z2146 58),Z6083,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R Z3122 u116 116),Z6891,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4561 u36 36) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5625 u106 106),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2352,Z6219,Z2352,Z2352⟩,⟨(R u63 Z3270 63),Z7010,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,(R (R Z4792 u86 86) u106 106),Z720,Z720⟩,⟨Z1606,(R Z5775 u36 36),Z1606,Z1606⟩,⟨Z2541,Z6512,Z2541,Z2541⟩,⟨Z3591,Z7133,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3903,Z7305,(R u65 Z34 65)⟩,⟨Z1048,Z5116,Z1048,Z1048⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5960 u68 68),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6733 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z300,(R Z4310 u86 86),Z7678,Z300⟩,⟨(R u26 Z1291 26),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2224,Z6127,Z2224,Z2224⟩,⟨(R u127 Z3166 127),Z6911,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4640,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1482,(R Z5671 u36 36),Z1482,Z1482⟩,⟨(R u38 Z2368 38),Z6272,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3317,Z7043,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),Z4827,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5820 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),Z6551,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3641,Z7173,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4022 u106 106),Z7434,(R u65 Z70 65)⟩,⟨Z1096,(R Z5152 u36 36),Z1096,Z1096⟩,⟨Z2029,(R Z6008 u68 68),Z2029,Z2029⟩,⟨(R u58 (R u26 Z2980 26) 58),(R Z6760 u68 68),(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨Z353,Z4426,Z7723,Z353⟩,⟨(R u58 (R u26 Z1307 26) 58),(R (R Z5401 u86 86) u106 106),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6156,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3226 u122 122),Z6940,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4696,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1507 26),(R Z5716 u36 36),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6404,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3452,Z7070,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),Z4854,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),(R Z5838 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z6587,Z2700,Z2700⟩,⟨Z3706,Z7200,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4138,Z7569,(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1162 88),Z5183,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,Z6051,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z6837 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4502,Z7764,(R u65 Z447 65)⟩,⟨Z1381,(R Z5471 u36 36),Z1381,Z1381⟩,⟨Z2326,Z6192,Z2326,Z2326⟩,⟨(R u127 Z3254 127),Z6980,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,Z4756,Z704,Z704⟩,⟨Z1536,Z5749,Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6450,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,Z7109,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4881,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5854,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u38 Z2767 38),Z6624,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3763,Z7236,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R Z7269 u116 116),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4901,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5890,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2840 127),(R Z6713 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,(R Z4270 u86 86),Z7644,Z261⟩,⟨Z1247,(R Z5359 u86 86),Z1247,Z1247⟩,⟨(R u58 Z2152 58),(R Z6090 u116 116),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u63 Z3128 63),Z6896,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4572 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1438 84),(R Z5635 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u38 Z2356 38),Z6226,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3274 63),Z7023,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4797 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),(R Z5780 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),Z6519,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3613,Z7143,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3978,Z7338,(R u1 Z38 1)⟩,⟨(R Z1072 u86 86),Z5134,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z1944 38),(R Z5968 u68 68),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2932 49),(R Z6738 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4330 u36 36),(R Z7685 u116 116),(R u15 Z317 15)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R (R Z5379 u36 36) u86 86),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2235,Z6132,Z2235,Z2235⟩,⟨(R u58 Z3195 58),Z6915,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z618,(R Z4656 u106 106),Z618,Z618⟩,⟨Z1494,Z5694,Z1494,Z1494⟩,⟨Z2390,Z6288,Z2390,Z2390⟩,⟨Z3322,Z7048,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z750 79),Z4834,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R Z6558 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3647,Z7183,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4033,Z7440,(R u1 Z89 1)⟩,⟨(R Z1102 u24 24),(R Z5165 u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 Z2038 40),(R (R Z6019 u68 68) u116 116),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u58 Z2986 58),(R Z6806 u68 68),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u88 Z382 88),Z4450,Z7736,(R u88 Z382 88)⟩,⟨Z1343,(R Z5408 u86 86),Z1343,Z1343⟩,⟨Z2276,Z6163,Z2276,Z2276⟩,⟨(R u63 Z3234 63),Z6944,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,Z4709,Z671,Z671⟩,⟨(R u26 Z1511 26),Z5730,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2454,Z6412,Z2454,Z2454⟩,⟨Z3462,Z7080,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z788 79),Z4858,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1799,(R Z5842 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2727 113),Z6596,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3725,Z7218,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z194,Z4160,Z7576,Z194⟩,⟨Z1171,Z5188,Z1171,Z1171⟩,⟨(R Z2130 u106 106),Z6059,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u58 Z3073 58),(R Z6846 u68 68),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨Z455,Z4522,Z7804,Z455⟩,⟨Z1389,(R Z5490 u106 106),Z1389,Z1389⟩,⟨Z2338,Z6198,Z2338,Z2338⟩,⟨(R u127 Z3258 127),Z6987,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,(R Z4761 u106 106),Z708,Z708⟩,⟨(R Z1549 u90 90),(R (R Z5761 u36 36) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2528 113),Z6456,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3531,Z7114,Z3531,Z3531⟩⟩,⟨⟨(R u26 Z882 26),(R Z4885 u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1873 38),Z5858,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2773 38),(R Z6663 u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3773,Z7243,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,Z7281,(R u65 Z25 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5077 u86 86),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u38 Z1932 38),Z5915,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),(R Z6720 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,(R (R Z4288 u86 86) u106 106),(R Z7649 u116 116),Z275⟩,⟨Z1280,(R Z5365 u86 86),Z1280,Z1280⟩,⟨(R u58 Z2156 58),Z6096,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3151 127),Z6901,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4580 u36 36),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1452,Z5648,Z1452,Z1452⟩,⟨Z2360,Z6244,Z2360,Z2360⟩,⟨(R u127 Z3294 127),(R Z7031 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4803 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1646 88),(R Z5784 u36 36),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6528,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3617,Z7159,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,Z7390,(R u1 Z42 1)⟩,⟨Z1082,Z5140,Z1082,Z1082⟩,⟨Z2015,(R Z5988 u68 68),Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z6746 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4344 u106 106),Z7693,(R u79 Z334 79)⟩,⟨(R u26 Z1299 26),(R Z5393 u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2240,Z6140,Z2240,Z2240⟩,⟨Z3212,Z6927,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z630 15),(R Z4665 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,Z5705,Z1499,Z1499⟩,⟨(R Z2398 u102 102),Z6310,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3328,Z7053,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z754 79),(R Z4842 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5830,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),Z6563,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3663,Z7191,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4038,Z7459,(R u1 Z104 1)⟩,⟨(R Z1150 u24 24),Z5170,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6031,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u63 Z3037 63),(R Z6819 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4470,Z7754,(R u1 Z414 1)⟩,⟨Z1362,(R Z5413 u86 86),Z1362,Z1362⟩,⟨(R u76 Z2286 76),Z6174,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3244 63),(R Z6968 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,Z4716,Z691,Z691⟩,⟨Z1515,(R Z5735 u106 106),Z1515,Z1515⟩,⟨Z2493,Z6426,Z2493,Z2493⟩,⟨Z3489,Z7098,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z793 79),(R Z4864 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1813,(R Z5846 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2738 113),Z6612,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3733,(R Z7224 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4174,Z7584,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5192,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,Z6064,Z2135,Z2135⟩,⟨(R u58 Z3087 58),(R Z6876 u68 68),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R Z481 u12 12),Z4534,Z7833,(R Z481 u12 12)⟩,⟨Z1394,Z5506,Z1394,Z1394⟩,⟨Z2343,Z6203,Z2343,Z2343⟩,⟨(R u127 Z3262 127),Z6993,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z712,Z4766,Z712,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5766 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z6480,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,Z7120,Z3542,Z3542⟩⟩,⟨⟨Z917,Z4889,Z917,Z917⟩,⟨Z1897,Z5862,Z1897,Z1897⟩,⟨(R Z2800 u102 102),Z6675,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3797,Z7249,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7287 u116 116),(R u65 Z29 65)⟩,⟨Z1032,(R Z5085 u86 86),Z1032,Z1032⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5954 u68 68),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u40 Z2871 40),(R (R Z6728 u68 68) u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4300 u86 86),Z7663,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R Z5369 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨(R u127 Z3162 127),Z6906,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4632,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1478,(R Z5656 u106 106),Z1478,Z1478⟩,⟨Z2364,Z6255,Z2364,Z2364⟩,⟨(R u127 Z3298 127),Z7038,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4809,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5788 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2574 113),Z6539,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3632,Z7165,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u36 36),Z7423,(R u65 Z66 65)⟩,⟨Z1086,Z5146,Z1086,Z1086⟩,⟨(R Z2024 u104 104),(R Z5996 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u58 (R u26 Z2969 26) 58),(R Z6753 u68 68),(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨(R u79 Z343 79),Z4360,Z7708,(R u79 Z343 79)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R (R Z5397 u86 86) u106 106),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2245,Z6150,Z2245,Z2245⟩,⟨Z3219,Z6935,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z647 79),Z4678,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R (R Z5710 u36 36) u106 106),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6336,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,Z7060,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z761 15),Z4848,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨(R (R Z2670 u20 20) u36 36),Z6572,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3692,Z7196,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,Z7484,(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R Z5176 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z6827 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4486 u106 106),Z7759,(R u65 Z437 65)⟩,⟨Z1369,(R Z5417 u86 86),Z1369,Z1369⟩,⟨Z2295,Z6186,Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z6974,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,Z4730,Z696,Z696⟩,⟨(R u26 Z1519 26),Z5741,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2504 u104 104),(R Z6440 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3498,(R Z7104 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4876 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1846,(R Z5850 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2745 113),(R Z6619 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3756,Z7230,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4182,Z7607,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5341 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u58 Z2142 58),Z6072,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3116,Z6886,Z3116,Z3116⟩⟩,⟨⟨Z512,Z4544,(R Z7846 u116 116),Z512⟩,⟨(R u26 Z1407 26),Z5604,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2348,Z6212,Z2348,Z2348⟩,⟨(R u63 Z3266 63),Z6999,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z716,(R Z4787 u86 86),Z716,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5771 u36 36) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),Z6495,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,(R Z7125 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z940 u20 20),Z4893,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1918 u102 102),Z5866,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6684,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3823,(R Z7254 u116 116),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3847,Z7263,(R u1 Z18 1)⟩,⟨(R u84 Z951 84),Z4898,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5871,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u63 Z2826 63),(R Z6702 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4263 u86 86),Z7638,(R u65 Z239 65)⟩,⟨(R u26 Z1236 26),(R (R Z5353 u36 36) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2147,Z6084,Z2147,Z2147⟩,⟨(R (R Z3123 u116 116) u122 122),Z6892,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4562 u36 36) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u84 Z1429 84),Z5631,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u38 Z2353 38),Z6220,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3271 63),Z7012,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z721,(R Z4794 u86 86),Z721,Z721⟩,⟨(R Z1627 u24 24),(R Z5777 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2542 49),Z6514,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3594,(R Z7134 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,(R Z3911 u86 86),Z7320,Z35⟩,⟨Z1063,Z5124,Z1063,Z1063⟩,⟨(R u38 Z1941 38),(R Z5962 u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2912,(R Z6735 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z4318,(R Z7679 u116 116),(R u15 Z308 15)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R (R Z5376 u36 36) u86 86),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2225,Z6128,Z2225,Z2225⟩,⟨Z3175,Z6912,Z3175,Z3175⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4644,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1490,Z5683,Z1490,Z1490⟩,⟨Z2377,Z6276,Z2377,Z2377⟩,⟨Z3318,Z7044,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),(R Z4831 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5821 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),Z6552,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3642,Z7175,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4024 u106 106),Z7435,(R u65 Z71 65)⟩,⟨(R Z1097 u24 24),(R Z5153 u36 36),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z6011 u68 68),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u58 (R u26 Z2981 26) 58),(R Z6762 u68 68),(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4432 u36 36),Z7725,(R u40 Z366 40)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R (R Z5402 u86 86) u106 106),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6158 u116 116),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3227,Z6941,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),Z4698,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,(R Z5725 u106 106),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6408,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3456,Z7071,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4855,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1796,(R Z5839 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2706 49),(R Z6591 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3718,Z7215,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4140,Z7573,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u88 Z1165 88),Z5184,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2108,Z6052,Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z6840 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4506,(R Z7766 u116 116),(R u65 Z449 65)⟩,⟨Z1382,(R Z5472 u36 36),Z1382,Z1382⟩,⟨Z2327,Z6194,Z2327,Z2327⟩,⟨(R u127 Z3255 127),Z6982,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,Z4757,Z705,Z705⟩,⟨Z1542,Z5750,Z1542,Z1542⟩,⟨(R u113 Z2525 113),Z6452,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,Z7110,Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4882,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5855,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2768,Z6655,Z2768,Z2768⟩,⟨Z3764,Z7238,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7270,(R u65 Z22 65)⟩,⟨(R u84 Z998 84),Z4902,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u38 Z1929 38),Z5895,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),(R Z6714 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4274 u36 36) u86 86),Z7646,(R u38 Z262 38)⟩,⟨Z1248,(R Z5361 u86 86),Z1248,Z1248⟩,⟨(R u58 Z2153 58),(R Z6091 u116 116),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u63 Z3137 63),Z6897,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4574 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1439 76),(R Z5636 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u38 Z2357 38),Z6227,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3291 127),Z7027,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4798 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),(R Z5781 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6520,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3614,(R Z7149 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,Z7343,(R u1 Z39 1)⟩,⟨(R Z1074 u86 86),Z5136,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1977,(R Z5970 u68 68),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z6740 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4338,Z7689,(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),(R (R Z5380 u36 36) u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2236,Z6135,Z2236,Z2236⟩,⟨(R u58 Z3196 58),Z6917,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4658 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1495,Z5702,Z1495,Z1495⟩,⟨(R (R Z2395 u102 102) u106 106),Z6298,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3324,Z7049,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),Z4835,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z5826,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6559 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,Z7186,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4034,(R Z7441 u116 116),(R u1 Z90 1)⟩,⟨Z1129,Z5167,Z1129,Z1129⟩,⟨(R u40 Z2039 40),(R Z6022 u68 68),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3018,(R Z6807 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),Z4456,Z7744,(R u88 Z393 88)⟩,⟨Z1355,(R Z5410 u86 86),Z1355,Z1355⟩,⟨(R u76 Z2277 76),Z6164,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3238 63),Z6959,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,Z4710,Z688,Z688⟩,⟨(R u26 Z1512 26),Z5731,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u40 Z2465 40),Z6414,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3463,Z7095,Z3463,Z3463⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4860 u36 36),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1800,(R Z5843 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2731 113),Z6607,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3726,Z7219,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4164 u106 106),Z7578,(R u1 Z200 1)⟩,⟨Z1181,Z5189,Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6060,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3080,(R Z6857 u68 68),Z3080,Z3080⟩⟩,⟨⟨Z459,Z4524,(R Z7812 u116 116),Z459⟩,⟨Z1390,(R Z5491 u106 106),Z1390,Z1390⟩,⟨Z2340,Z6199,Z2340,Z2340⟩,⟨(R u127 Z3259 127),Z6988,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z709,Z4763,Z709,Z709⟩,⟨(R Z1550 u86 86),(R Z5762 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2529 113),Z6460,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R Z7115 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R Z887 u20 20),(R Z4886 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1874 38),Z5859,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2775,(R Z6664 u116 116),Z2775,Z2775⟩,⟨Z3774,Z7244,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,Z7283,(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5078 u36 36) u86 86),Z1023,Z1023⟩,⟨(R u38 Z1933 38),Z5918,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),(R Z6721 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,(R Z4290 u86 86),Z7650,Z284⟩,⟨(R Z1282 u90 90),(R (R Z5366 u86 86) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u127 Z3152 127),Z6902,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4584 u36 36),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1465,Z5649,Z1465,Z1465⟩,⟨Z2361,Z6248,Z2361,Z2361⟩,⟨(R u127 Z3295 127),Z7032,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4805,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1647 88),(R Z5785 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6535,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3618,(R Z7160 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,Z7411,(R u1 Z43 1)⟩,⟨Z1083,(R Z5141 u106 106),Z1083,Z1083⟩,⟨Z2016,(R Z5990 u68 68),Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R Z6749 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4354,(R Z7694 u116 116),(R u79 Z335 79)⟩,⟨(R u26 Z1300 26),(R Z5394 u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2241,Z6146,Z2241,Z2241⟩,⟨Z3213,Z6930,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),(R Z4668 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z5706,Z1500,Z1500⟩,⟨(R (R Z2399 u102 102) u106 106),Z6311,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z755 79),Z4844,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1761 u102 102),Z5831,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),Z6564,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3689,Z7192,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,Z7464,(R u65 Z126 65)⟩,⟨(R Z1151 u24 24),(R Z5173 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6032,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 Z3045 127),(R Z6821 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4474 u36 36),Z7755,(R u1 Z415 1)⟩,⟨Z1363,(R Z5414 u86 86),Z1363,Z1363⟩,⟨(R u76 Z2287 76),Z6176,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3247 63),Z6971,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,Z4722,Z692,Z692⟩,⟨Z1516,(R Z5736 u106 106),Z1516,Z1516⟩,⟨(R Z2501 u104 104),Z6430,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3491,Z7099,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z794 79),(R Z4865 u36 36),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1814,(R Z5847 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2739 113),Z6615,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3735,Z7225,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4176,(R Z7585 u116 116),(R u65 Z221 65)⟩,⟨(R u88 Z1216 88),(R Z5315 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2138,Z6067,Z2138,Z2138⟩,⟨Z3091,(R Z6879 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z486 76),Z4538,Z7835,(R u76 Z486 76)⟩,⟨(R u26 Z1395 26),Z5507,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2344,Z6204,Z2344,Z2344⟩,⟨(R u127 Z3263 127),Z6995,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z713,Z4767,Z713,Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5768 u36 36) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6487,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3543,Z7122,Z3543,Z3543⟩⟩,⟨⟨Z934,Z4890,Z934,Z934⟩,⟨Z1911,Z5863,Z1911,Z1911⟩,⟨(R Z2801 u86 86),(R Z6679 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3799,Z7251,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,Z7288,(R u65 Z30 65)⟩,⟨Z1038,(R Z5086 u86 86),Z1038,Z1038⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5956 u68 68),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R Z2881 u24 24),(R Z6729 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4302 u86 86),Z7665,(R (R Z297 u86 86) u102 102)⟩,⟨Z1287,(R Z5370 u86 86),Z1287,Z1287⟩,⟨Z2218,Z6118,Z2218,Z2218⟩,⟨(R u127 Z3163 127),Z6907,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4634,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1479,Z5658,Z1479,Z1479⟩,⟨(R u38 Z2365 38),Z6256,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3299 127),Z7040,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4810,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5817 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2577 113),Z6540,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3633,(R Z7167 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4011 u36 36),Z7424,(R u65 Z67 65)⟩,⟨Z1093,Z5147,Z1093,Z1093⟩,⟨(R Z2025 u104 104),(R Z5998 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u58 (R u26 Z2972 26) 58),(R Z6754 u68 68),(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R u79 Z344 79),Z4362,(R Z7709 u116 116),(R u79 Z344 79)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R (R Z5398 u86 86) u106 106),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2248,Z6151,Z2248,Z2248⟩,⟨Z3223,Z6936,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z648 79),Z4680,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R Z5713 u36 36),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6342,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z7062,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R Z4849 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),Z5835,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6579,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3697,Z7197,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4126 u86 86),(R Z7486 u116 116),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R Z5177 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z6040,Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z6829 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4488 u106 106),(R Z7760 u116 116),(R u65 Z440 65)⟩,⟨Z1370,Z5442,Z1370,Z1370⟩,⟨Z2300,Z6188,Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z6977,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,Z4732,Z697,Z697⟩,⟨Z1520,Z5744,Z1520,Z1520⟩,⟨(R Z2505 u104 104),Z6442,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3500,Z7105,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4878,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5851 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2750,(R Z6620 u116 116),Z2750,Z2750⟩,⟨Z3758,Z7233,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4186,Z7628,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5342 u36 36) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2143,Z6079,Z2143,Z2143⟩,⟨(R (R Z3118 u116 116) u122 122),Z6888,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z525 15),Z4550,(R Z7849 u116 116),(R u15 Z525 15)⟩,⟨(R u84 Z1425 84),Z5605,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2349,Z6214,Z2349,Z2349⟩,⟨(R u63 Z3267 63),Z7001,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z717,(R Z4788 u86 86),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5772 u36 36) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),Z6496,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,Z7126,Z3578,Z3578⟩⟩,⟨⟨(R Z941 u20 20),Z4894,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1919 u102 102),Z5867,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6691 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3826,Z7255,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,Z7267,(R u65 Z19 65)⟩,⟨(R u84 Z952 84),Z4899,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5872,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2834 127),(R Z6703 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,(R Z4266 u86 86),Z7639,Z244⟩,⟨(R u26 Z1238 26),(R (R Z5356 u86 86) u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u58 Z2148 58),Z6087,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨Z3124,Z6893,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4564 u36 36) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1430 76),(R Z5632 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2354,(R Z6222 u116 116),Z2354,Z2354⟩,⟨(R u63 Z3272 63),(R Z7013 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z722,(R Z4795 u86 86),Z722,Z722⟩,⟨(R Z1628 u24 24),(R Z5778 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6515,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3595,Z7135,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,Z7321,(R u1 Z36 1)⟩,⟨(R Z1070 u86 86),Z5127,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1942 38),(R Z5963 u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6736 u68 68),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u15 Z309 15),Z4322,Z7680,(R u15 Z309 15)⟩,⟨(R u26 Z1293 26),(R (R Z5377 u36 36) u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨Z3177,Z6913,Z3177,Z3177⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4652 u106 106),(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1492,(R Z5688 u106 106),Z1492,Z1492⟩,⟨Z2378,Z6280,Z2378,Z2378⟩,⟨Z3319,Z7045,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),Z4832,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5822 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3644,Z7177,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4030,Z7438,(R Z87 u68 68)⟩,⟨(R Z1098 u24 24),(R Z5154 u36 36),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6016 u68 68),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u58 (R u26 Z2983 26) 58),(R Z6782 u68 68),(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨(R u40 Z371 40),Z4440,Z7728,(R u40 Z371 40)⟩,⟨(R u26 Z1309 26),(R Z5404 u86 86),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2273,(R Z6159 u116 116),Z2273,Z2273⟩,⟨(R Z3228 u122 122),Z6942,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4700,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,Z5728,Z1509,Z1509⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6410,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3458,Z7078,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z786 79),Z4856,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1797,(R Z5840 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2707 49),Z6594,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3719,Z7216,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4142,Z7574,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨Z2109,Z6056,Z2109,Z2109⟩,⟨Z3068,(R Z6842 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4510,Z7770,(R u65 Z450 65)⟩,⟨Z1387,Z5484,Z1387,Z1387⟩,⟨Z2329,Z6195,Z2329,Z2329⟩,⟨(R u127 Z3256 127),Z6983,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,(R Z4758 u36 36),Z706,Z706⟩,⟨(R (R Z1547 u86 86) u90 90),Z5751,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),Z6454,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3527,Z7112,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4883 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5856,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u38 Z2769 38),Z6656,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3765,Z7239,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7278,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4903,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u38 Z1930 38),Z5903,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),(R Z6716 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4276 u36 36) u86 86),Z7647,(R u38 Z263 38)⟩,⟨Z1273,(R Z5362 u86 86),Z1273,Z1273⟩,⟨Z2154,(R Z6092 u116 116),Z2154,Z2154⟩,⟨(R u63 Z3139 63),(R Z6898 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4576 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5639,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2358,Z6228,Z2358,Z2358⟩,⟨(R u127 Z3292 127),(R Z7028 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4801,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1643 88),(R Z5782 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2547 49),(R Z6524 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3615,Z7150,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3986 u86 86),Z7351,(R u1 Z40 1)⟩,⟨Z1075,Z5137,Z1075,Z1075⟩,⟨(R u40 Z1978 40),(R Z5978 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),(R Z6742 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4340,Z7691,(R u79 Z328 79)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R (R Z5381 u36 36) u86 86),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2237,Z6136,Z2237,Z2237⟩,⟨Z3201,Z6920,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4660 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z5703,Z1496,Z1496⟩,⟨(R (R Z2396 u102 102) u106 106),Z6303,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3325,(R Z7050 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z752 79),Z4836,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1754,Z5827,Z1754,Z1754⟩,⟨(R u113 Z2633 113),(R Z6560 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3651,Z7189,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4035,Z7442,(R u1 Z91 1)⟩,⟨Z1141,Z5168,Z1141,Z1141⟩,⟨(R u40 Z2040 40),(R Z6023 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3024 63),(R Z6813 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4462,(R Z7745 u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨Z1356,(R Z5411 u86 86),Z1356,Z1356⟩,⟨(R u76 Z2278 76),Z6170,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3241 63),Z6960,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,Z4711,Z689,Z689⟩,⟨(R u26 Z1513 26),(R Z5733 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2477,Z6416,Z2477,Z2477⟩,⟨Z3465,Z7096,Z3465,Z3465⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4861 u36 36) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1808,(R Z5844 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2732 113),Z6608,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3729,Z7222,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4168,Z7580,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5190,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2133 u106 106),Z6062,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z3085 58),(R Z6861 u68 68),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z477,(R Z4526 u106 106),Z7813,Z477⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨Z2341,Z6200,Z2341,Z2341⟩,⟨(R u127 Z3260 127),(R Z6989 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,Z4764,Z710,Z710⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5764 u36 36),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),Z6464,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3538,Z7116,Z3538,Z3538⟩⟩,⟨⟨(R u84 Z906 84),(R Z4887 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,Z5860,Z1885,Z1885⟩,⟨Z2781,Z6667,Z2781,Z2781⟩,⟨Z3793,(R Z7245 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7284 u116 116),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z5081 u86 86) u106 106),Z1025,Z1025⟩,⟨(R u38 Z1934 38),Z5923,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2855,(R Z6726 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),(R Z4294 u86 86),Z7655,(R Z294 u86 86)⟩,⟨(R Z1283 u90 90),(R Z5367 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2212,Z6103,Z2212,Z2212⟩,⟨(R u127 Z3153 127),Z6904,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4624 u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1470,Z5652,Z1470,Z1470⟩,⟨(R u38 Z2362 38),Z6250,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3296 127),(R Z7034 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4806 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u88 Z1650 88),(R Z5786 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2551 49),Z6536,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3619,Z7161,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,Z7412,(R u1 Z44 1)⟩,⟨Z1084,Z5144,Z1084,Z1084⟩,⟨Z2019,(R Z5991 u68 68),Z2019,Z2019⟩,⟨(R Z2961 u122 122),(R Z6751 u68 68),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z340 79),Z4356,Z7695,(R u79 Z340 79)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z5395 u86 86),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2242,Z6147,Z2242,Z2242⟩,⟨Z3217,Z6933,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z645 79),(R Z4672 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1501 26),Z5707,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6318,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z757 79),Z4845,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1762 u106 106),Z5832,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2645 u116 116),Z6570,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3690,Z7193,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,Z7477,(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z5174 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2050 40),Z6034,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3049 127),(R Z6824 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4476 u36 36),(R Z7756 u116 116),(R u1 Z426 1)⟩,⟨Z1364,(R Z5415 u86 86),Z1364,Z1364⟩,⟨(R u76 Z2288 76),Z6182,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3248 127),Z6972,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,Z4724,Z694,Z694⟩,⟨(R u26 Z1517 26),(R Z5737 u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2502 u104 104),Z6436,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3495,Z7102,Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z4866 u36 36),Z811,Z811⟩,⟨Z1815,(R Z5848 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2743 113),Z6616,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3739,Z7227,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4178,Z7586,(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),(R (R Z5317 u36 36) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u58 Z2139 58),Z6068,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨Z3096,Z6884,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z496 76),Z4540,(R Z7837 u116 116),(R u76 Z496 76)⟩,⟨(R u26 Z1398 26),(R Z5598 u36 36),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2345,Z6210,Z2345,Z2345⟩,⟨Z3264,Z6997,Z3264,Z3264⟩⟩,⟨⟨Z714,(R Z4784 u86 86),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5769 u36 36) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6488,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3566,Z7123,Z3566,Z3566⟩⟩,⟨⟨Z935,Z4891,Z935,Z935⟩,⟨Z1912,Z5864,Z1912,Z1912⟩,⟨(R (R Z2802 u86 86) u102 102),Z6682,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3800,Z7252,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7290 u116 116),(R u65 Z31 65)⟩,⟨Z1039,(R Z5087 u86 86),Z1039,Z1039⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5958 u68 68),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u88 Z2889 88),(R Z6731 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4306 u86 86),Z7673,(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1289 26),(R Z5371 u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2219,Z6120,Z2219,Z2219⟩,⟨(R u127 Z3164 127),Z6908,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4636,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1480,Z5659,Z1480,Z1480⟩,⟨(R u38 Z2366 38),Z6260,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3300 127),Z7041,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4811,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5818 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6547,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3637,Z7168,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4012 u36 36),Z7429,(R u65 Z68 65)⟩,⟨Z1094,(R Z5149 u36 36),Z1094,Z1094⟩,⟨(R Z2027 u104 104),(R Z5999 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u58 Z2977 58),(R Z6756 u68 68),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u79 Z346 79),Z4366,Z7710,(R u79 Z346 79)⟩,⟨(R u26 Z1305 26),(R (R Z5399 u86 86) u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2254,Z6152,Z2254,Z2254⟩,⟨(R Z3224 u122 122),Z6937,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4684,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1505 26),(R Z5714 u36 36),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6344,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,Z7066,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z766 15),Z4851,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),Z5836,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6580,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3699,Z7198,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4130,Z7567,(R Z139 u68 68)⟩,⟨(R u88 Z1159 88),Z5179,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2087,Z6042,Z2087,Z2087⟩,⟨(R u127 Z3057 127),(R Z6831 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4494,Z7761,(R u65 Z441 65)⟩,⟨Z1371,Z5451,Z1371,Z1371⟩,⟨Z2318,Z6190,Z2318,Z2318⟩,⟨(R u127 Z3252 127),Z6978,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,(R Z4752 u86 86),Z702,Z702⟩,⟨Z1529,Z5747,Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6443,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3505,Z7107,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4879,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5852 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2753,Z6622,Z2753,Z2753⟩,⟨Z3759,Z7234,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4254 u86 86),Z7633,(R u65 Z233 65)⟩,⟨(R u88 Z1228 88),(R Z5348 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u58 Z2144 58),Z6080,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6889,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4558 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1426 76),(R (R Z5610 u36 36) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u38 Z2350 38),Z6216,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3268 63),(R Z7006 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z718,(R (R Z4789 u36 36) u86 86),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5773 u36 36) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z6503,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3579,Z7131,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z948 84),Z4895,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1920 u102 102),Z5868,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,(R Z6692 u116 116),Z2806,Z2806⟩,⟨Z3830,Z7257,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31191 ok31191)

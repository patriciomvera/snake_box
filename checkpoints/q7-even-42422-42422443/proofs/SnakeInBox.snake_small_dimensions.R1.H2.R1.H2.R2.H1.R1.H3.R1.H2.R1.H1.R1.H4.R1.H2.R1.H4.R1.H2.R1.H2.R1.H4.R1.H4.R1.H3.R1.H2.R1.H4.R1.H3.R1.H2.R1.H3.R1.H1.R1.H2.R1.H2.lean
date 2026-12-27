import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s32537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 1044956070835617828) (lf 57349)) (node (lf 1333096278779019272) (lf 8043564121643404345360) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 59929625468941) (lf 8855419045659984740416) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952553) (lf 9002758780282980319240) (lf 17248952553) (lf 17248952553))) (node (node (lf 1122437) (lf 3178869) (lf 8707746006181656166450) (lf 1122437)) (node (lf 8929061901273753084066) (lf 864791188308672552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951430) (lf 945830694914506760) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305946681) (lf 7231862344203410636812) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 123151745310760) (lf 134155988795452) (lf 5570453523)) (node (lf 106115288719541) (lf 7896071250339426730030) (lf 106115288719541) (lf 106115288719541)) (node (lf 942181) (lf 127556167958564) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 8707809035685718540300) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 963877535526600768) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 9298239976024551850036) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1098987168514957382) (lf 7315742795) (lf 7315742795)) (node (lf 3195157) (lf 1098986069003108372) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3490125) (lf 882796790993616934) (lf 1204363)) (node (lf 8633913991695749628042) (lf 8043600150440423374864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532684431) (lf 1008923970718318668) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 828737104132898824) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 3391869) (lf 1062977067354521650) (lf 1155085)) (node (lf 33538930286613) (lf 963875879145439272) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 882810539720867852) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315186360) (lf 765688906493804556) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1499287) (lf 963877534318641198) (lf 1098986069003272260) (lf 1499287)) (node (lf 67623924949035) (lf 8265123225404600696878) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 860288695843356722) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 90165859352596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319057) (lf 123156241842252) (lf 1319057) (lf 1319057)) (node (lf 12027736546106338197510) (lf 9150512902146787754038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930661) (lf 1098993770618060882) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178789) (lf 1062970465587003412) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3293529) (lf 801734196187250730) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 1134986279256686608) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 9150593980134220103758) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664576181) (lf 1044943974328483848) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745239183) (lf 89619861667856) (lf 8707854095871248138296) (lf 11745239183)) (node (lf 134152768102578) (lf 1135020364117164072) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725987057755) (lf 105014366601236) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 7748461250260765179916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 483355) (lf 1080971125033140276) (lf 127556905533514) (lf 483355)) (node (lf 4094124085) (lf 7896044232040197341236) (lf 4094124085) (lf 4094124085)) (node (lf 15638241477) (lf 107764957872188) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 1098971775351734292) (lf 17249018097) (lf 17249018097))) (node (node (lf 55528894308389) (lf 1135024766928781398) (lf 55528894308389) (lf 55528894308389)) (node (lf 1908873) (lf 9298023806540972556346) (lf 1908873) (lf 1908873)) (node (lf 1957999) (lf 134155988795487) (lf 1957999) (lf 1957999)) (node (lf 3440943) (lf 1044932981091090468) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 1044956071238271018) (lf 11208417415)) (node (lf 1466419) (lf 981880382318559272) (lf 1466419) (lf 1466419)) (node (lf 14765670596) (lf 9298276037806919712880) (lf 14765670596) (lf 14765670596)) (node (lf 7986896983) (lf 738667307118788620) (lf 7986896983) (lf 7986896983))) (node (node (lf 1224996691971768328) (lf 1008895936393117712) (lf 990902974870536252) (lf 1224996691971768328)) (node (lf 7010591510958326464662) (lf 810743595539005486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 129749620350996) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 7748515293456293724172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6241624077) (lf 1080963977066709046) (lf 1099008059235991640) (lf 6241624077)) (node (lf 1581121) (lf 1008905279020564532) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 127556502716479) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 1098979471933243412) (lf 3178761) (lf 3178761))) (node (node (lf 56628003266567) (lf 837748699420753936) (lf 56628003266567) (lf 56628003266567)) (node (lf 129206509461643) (lf 981890277923455040) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 765686706262409224) (lf 16040714415) (lf 16040714415)) (node (lf 3440955) (lf 1044942876695887908) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 9003074047650059616292) (lf 548869)) (node (lf 10994520702000933650442) (lf 9297942718657935556624) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124504285601103884) (lf 9150593972437638709312) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986913395) (lf 8707628889501600137224) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033271307) (lf 3342709) (lf 8117459203021131530290) (lf 5033271307)) (node (lf 1482805) (lf 1116992771199516712) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 127556167729160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259286072) (lf 738667310608580620) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013756563) (lf 136350381572136) (lf 8707755023276515573828) (lf 12013756563)) (node (lf 136902151184567) (lf 9298023799943902789678) (lf 136902151184567) (lf 136902151184567)) (node (lf 942183) (lf 1098968476817285156) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 1098955282677694476) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 1080969471201902627) (lf 1237135) (lf 1237135)) (node (lf 1459208065340948484) (lf 8264979114614571089974) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040960235) (lf 127556905590858) (lf 16040960235) (lf 16040960235)) (node (lf 3326229) (lf 111056580591636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 127554489384998) (lf 7158066364012550996100)) (node (lf 11476967565) (lf 8043618164838932889616) (lf 11476967565) (lf 11476967565)) (node (lf 1695889) (lf 1117012562409111628) (lf 1695889) (lf 1695889)) (node (lf 2007157) (lf 891787497708158984) (lf 2007157) (lf 2007157))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 101160975827000) (lf 9887797105876965343236)) (node (lf 64325255864341) (lf 1116998268757737512) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 945832893937762316) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 6789203536828359393292) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 1080959579020197934) (lf 1099005865581510724) (lf 12282159239)) (node (lf 102816351084699) (lf 9298167915131978907694) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 91263491948564) (lf 8658067553) (lf 8658067553))) (node (node (lf 15101075617) (lf 136350381572172) (lf 15101075617) (lf 15101075617)) (node (lf 13893165191) (lf 9150593966940080570422) (lf 13893165191) (lf 13893165191)) (node (lf 13429734148749317144652) (lf 15571083352) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3309861) (lf 747687702123823140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 882798990016872490) (lf 13221798021)) (node (lf 16040452267) (lf 8043744265628499492880) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 9298276019115222040654) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028021) (lf 8707773004689676255240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 909834881834975292) (lf 11745222791)) (node (lf 31339772796967) (lf 1008926169741606952) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 12818284564) (lf 8389369947) (lf 8389369947)) (node (lf 70926889492573) (lf 8707691942095406694412) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698111123) (lf 1135014320561684532) (lf 8707854105766852788298) (lf 14698111123)) (node (lf 68723839311925) (lf 9297996781644673400884) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676901) (lf 15569772604) (lf 15906676901) (lf 15906676901)) (node (lf 17248821441) (lf 891810587452260372) (lf 17248821441) (lf 17248821441))) (node (node (lf 88255274414891845003001860) (lf 1135026965952036954) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829174317131) (lf 1080966172667117626) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584210991) (lf 6051162634893771505672) (lf 7584210991) (lf 7584210991)) (node (lf 3162419) (lf 9002839860469435924516) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3178861) (lf 828760191998033970) (lf 1122313)) (node (lf 92484965266054652776169490) (lf 1135002771930857512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 74773166194696) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 76969840640012) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 1135014318145765392) (lf 115454627168316) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 8855247898978539700270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 860278799299035172) (lf 1827035) (lf 1827035)) (node (lf 141304224653533) (lf 8707745985290935238668) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164998020239933452) (lf 878307492936286266) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 11806492703664705601568) (lf 8265069185507607035956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 1062957271447494724) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 5906071572) (lf 3326217) (lf 3326217))) (node (node (lf 127005875364007) (lf 963849490866176016) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 1135012667535753280) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723052) (lf 945830694041583624) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3277117) (lf 8707755005684329529380) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1044928583178731558) (lf 1106053)) (node (lf 12550791339) (lf 7600869285471334072336) (lf 12550791339) (lf 12550791339)) (node (lf 12322920488879339945998) (lf 9298276011418640646208) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 7453286321284087955464) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476770955) (lf 3424633) (lf 945853784188928050) (lf 11476770955)) (node (lf 64325255864371) (lf 963872580610506792) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248956297302) (lf 1098953083654496264) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956283625) (lf 6789149493632830849036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3556941843) (lf 819750800632234030) (lf 1044946177378304068) (lf 3556941843)) (node (lf 16711622837) (lf 1008901980485681198) (lf 16711622837) (lf 16711622837)) (node (lf 1892581) (lf 882810541465698342) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 1099005861823414284) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 1116998271643877440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1876165) (lf 8265006136212335362102) (lf 1876165) (lf 1876165)) (node (lf 16040943819) (lf 1098989367538212938) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 115454627168276) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 8707745999584586399782) (lf 2483101701)) (node (lf 15906152589) (lf 7896071233846752313360) (lf 15906152589) (lf 15906152589)) (node (lf 1974497) (lf 1135030259721961548) (lf 1974497) (lf 1974497)) (node (lf 13724936103172250681396) (lf 127552476119048) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1171471) (lf 3408255) (lf 1098979471933276216) (lf 1171471)) (node (lf 64324987297813) (lf 119852807847976) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733373595) (lf 127552744579084) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 7748434228663000907788) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416458889) (lf 1135014320159031342) (lf 127556637098054) (lf 12416458889)) (node (lf 855786745484361882) (lf 6863008549512073887796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852630117) (lf 990896933328093234) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 1062940778772611092) (lf 8658034753) (lf 8658034753))) (node (node (lf 352291) (lf 1008919579315667022) (lf 352291) (lf 352291)) (node (lf 1630405) (lf 9298276005921082507318) (lf 1630405) (lf 1630405)) (node (lf 139104396091627) (lf 134148203995224) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424553) (lf 7453250307880231714852) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 127554757820458) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 9150566924451595370512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 990866690986934280) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 864780748316999696) (lf 127556502716476) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1080987063388209192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 108858027065364) (lf 8389369933) (lf 8389369933)) (node (lf 68726792364093) (lf 945832893065166860) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 981886983751221386) (lf 864791188510081078) (lf 127557442404434) (lf 981886983751221386)) (node (lf 532543) (lf 8043645206227906461748) (lf 532543) (lf 532543)) (node (lf 9003074085041038983332) (lf 129749620351036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195139) (lf 1062947375842476052) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682161262724) (lf 1117015865977405536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829174300683) (lf 9298086856935755857978) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449731119) (lf 7231754255613330292744) (lf 7449731119) (lf 7449731119)) (node (lf 3326259) (lf 90165859549220) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 909824986230259762) (lf 1188959098322862084)) (node (lf 102816619602099) (lf 98961147199528) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106488855) (lf 828737104602660872) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 945832893064839180) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319057) (lf 105557411561507) (lf 1098993765584617532) (lf 1319057)) (node (lf 66524279136309) (lf 8264961095818015064110) (lf 66524279136309) (lf 66524279136309)) (node (lf 106390194929471084095537184) (lf 105014366797860) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606975708) (lf 8707754992490189996044) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 188431) (lf 1008908582051905594) (lf 188431) (lf 188431)) (node (lf 1153027620231119008) (lf 8265105214304626065460) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803303) (lf 945864779774967878) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375377) (lf 134148203708436) (lf 3375377) (lf 3375377))) (node (node (lf 1035923583015338118) (lf 1116971880478474256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 8855365002464456196160) (lf 59928551710789) (lf 59928551710789)) (node (lf 202318730371180) (lf 1098953083653881864) (lf 202318730371180) (lf 202318730371180)) (node (lf 3440961) (lf 8707773020082839044132) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 7231952430489609371686) (lf 1597573)) (node (lf 15772115115) (lf 8855247882485865283600) (lf 15772115115) (lf 15772115115)) (node (lf 13893197967) (lf 1080977167783411788) (lf 13893197967) (lf 13893197967)) (node (lf 16443662547) (lf 1044932979212042248) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 3539321) (lf 1062947375842787378) (lf 11476885643)) (node (lf 29140480991253) (lf 1116994970222805032) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 738667311078342668) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 1044926382410612748) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838921751) (lf 95668450983982) (lf 1044950575424880708) (lf 5838921751)) (node (lf 33539064487979) (lf 8265069182209072152622) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 882810541734133802) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 90163980304404) (lf 2023663) (lf 2023663))) (node (node (lf 794657) (lf 117658683621452) (lf 794657) (lf 794657)) (node (lf 47834057990151) (lf 1008906378532192310) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 127557443248210) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408159) (lf 15569977364) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 127554489614374) (lf 4630618117)) (node (lf 61026049810471) (lf 9150449830861283524624) (lf 61026049810471) (lf 61026049810471)) (node (lf 131956429406352) (lf 8265105228598277226574) (lf 131956429406352) (lf 131956429406352)) (node (lf 139104933028083) (lf 882780299661443080) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 3539327) (lf 8707746009480191049784) (lf 5301739535)) (node (lf 134702322573477) (lf 138546787221544) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956933029609626) (lf 1062954524816015372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 9002812825677532119052) (lf 16846315707) (lf 16846315707))) (node (node (lf 12349259912) (lf 107214463926324) (lf 1099005865715728454) (lf 12349259912)) (node (lf 9224227823600260169882) (lf 9150404814656219037748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 882810542673657912) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 882798990016725012) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 1008923975214694486) (lf 1400995) (lf 1400995)) (node (lf 1630345) (lf 8043645209526441345082) (lf 1630345) (lf 1630345)) (node (lf 16175177957) (lf 1062970465587028060) (lf 16175177957) (lf 16175177957)) (node (lf 3260715) (lf 801730897652367396) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 8707746001783609655338) (lf 9597689991)) (node (lf 1581201) (lf 837765192095219752) (lf 1581201) (lf 1581201)) (node (lf 16443482323) (lf 9298276025712291807322) (lf 16443482323) (lf 16443482323)) (node (lf 9298276040563618513076) (lf 8707854069482969071624) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035172900632860393480) (lf 927848735286345744) (lf 127556636950588) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 1135039055815114792) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 120952655151124) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 1062926485121630220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4093911053) (lf 927848737836482614) (lf 1099005866521034834) (lf 4093911053)) (node (lf 1581247) (lf 9298023803242437673012) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 909834883244310596) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 945857082320945172) (lf 3285391) (lf 3285391))) (node (node (lf 30239321546759) (lf 1135043458626453624) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291233316286277107722) (lf 9298239979323086733370) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 1044912088490803208) (lf 16040943823) (lf 16040943823)) (node (lf 3473719) (lf 1098968476816998436) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1188972292932182020) (lf 3457393) (lf 1062947375842558002) (lf 1188972292932182020)) (node (lf 102816619585683) (lf 1080962874132037672) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038389123694614) (lf 882810539452432392) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150697582724241866934) (lf 1062926485121302540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 113262784528424) (lf 134148203937852) (lf 3422724115)) (node (lf 35737953542185) (lf 7084387489496965791790) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304993) (lf 909832139095752740) (lf 15101304993) (lf 15101304993)) (node (lf 1056891) (lf 1044946173620207628) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 105564055633984) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 8855446060660679245876) (lf 614467) (lf 614467)) (node (lf 16712081641) (lf 127556636950591) (lf 16712081641) (lf 16712081641)) (node (lf 3490065) (lf 107758045659156) (lf 3490065) (lf 3490065))) (node (node (lf 22542605918217) (lf 7084333429808762830864) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 8265105220901695832128) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177961) (lf 8707601867903835865096) (lf 16175177961) (lf 16175177961)) (node (lf 3547567) (lf 990882084149723172) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 8707854084876131860516) (lf 90117)) (node (lf 1400875) (lf 8264925050528321617936) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153092) (lf 9150566950839874437184) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1974505) (lf 765686707470549000) (lf 1974505) (lf 1974505))) (node (node (lf 1187977) (lf 3228021) (lf 9002893911361545863218) (lf 1187977)) (node (lf 8929043885775664726162) (lf 100060658843688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 74773166751752) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710259515480) (lf 7305649320498383061004) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 82814444134824463330082835) (lf 123158389325864) (lf 1099008059235991612) (lf 82814444134824463330082835)) (node (lf 12416639157) (lf 8265006131814288850990) (lf 12416639157) (lf 12416639157)) (node (lf 827459) (lf 1062954526426628132) (lf 827459) (lf 827459)) (node (lf 1007711) (lf 990868890010189836) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 981891934036115520) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 9298276004821570879540) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 111063492919370) (lf 7315742763) (lf 7315742763)) (node (lf 3227925) (lf 108857557303316) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3359055) (lf 891803990382575654) (lf 1335435)) (node (lf 1400997) (lf 9150404794865009737744) (lf 1400997) (lf 1400997)) (node (lf 8781650092016033906830) (lf 1080981565829988428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1044936277746974728) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957195) (lf 3416479) (lf 1099005864373551154) (lf 1140957195)) (node (lf 64325524332597) (lf 981890277923356712) (lf 64325524332597) (lf 64325524332597)) (node (lf 104575551798932480008470554) (lf 882782499154460684) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410180968632) (lf 7231889365801174908940) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1761431) (lf 981880387217866798) (lf 1044956072983101508) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 8855419035764380090414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 97860763222066) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 990882084149297172) (lf 2105473) (lf 2105473))) (node (node (lf 1581217) (lf 123151745384515) (lf 1581217) (lf 1581217)) (node (lf 12027736550504384708614) (lf 9298086854736732602422) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722662989) (lf 120959097602136) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195173) (lf 129757942218772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 1044932981493743658) (lf 11074084997)) (node (lf 11142328850567594819598) (lf 7896134284241535614992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 9298167932724164952142) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662517) (lf 8707754990291166740488) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892722831) (lf 107212047712272) (lf 1062977067757174840) (lf 13892722831)) (node (lf 134152566751396) (lf 1008923970718318632) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510321755) (lf 105014500835348) (lf 6510321755) (lf 6510321755)) (node (lf 2072701) (lf 828739303156154380) (lf 2072701) (lf 2072701))) (node (node (lf 745499) (lf 1116991674574110772) (lf 1062960569982320714) (lf 745499)) (node (lf 68723570860085) (lf 8264979113515059462196) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241445) (lf 107758515421244) (lf 15638241445) (lf 15638241445)) (node (lf 17249018081) (lf 828760191729549332) (lf 17249018081) (lf 17249018081))) (node (node (lf 10773132748219717271556) (lf 1008926174237950042) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127556637982856) (lf 927843783054819386) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584211051) (lf 134155989672052) (lf 7584211051) (lf 7584211051)) (node (lf 3457327) (lf 9002812838871671652388) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 1062977066817650730) (lf 13355901063)) (node (lf 32439284441139) (lf 1008901980485435432) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376365266) (lf 860264503768612872) (lf 16376365266) (lf 16376365266)) (node (lf 7986798647) (lf 765688905285664780) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956873) (lf 1008913528579162128) (lf 127556905418812) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 7600869301964008489006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 129755190755348) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 882782498684698636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10478020867438598586380) (lf 1080971125167358006) (lf 1062977070173093980) (lf 10478020867438598586380)) (node (lf 11806208975238779568160) (lf 1080962874132234292) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 127556502937668) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 107756703416340) (lf 3211529) (lf 3211529))) (node (node (lf 56628540137479) (lf 864770297587630096) (lf 56628540137479) (lf 56628540137479)) (node (lf 129207314768011) (lf 1008911876090331200) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 828737101985120264) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473723) (lf 8707745998485074772004) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 6567806593440074252326) (lf 155655)) (node (lf 10994736881380318601250) (lf 6715425569931664982032) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1695823) (lf 9298167925027583557696) (lf 1695823) (lf 1695823)) (node (lf 8255348851) (lf 801715504489578504) (lf 8255348851) (lf 8255348851))) (node (node (lf 5033517067) (lf 3252619) (lf 1044943977147056178) (lf 5033517067)) (node (lf 33538930286643) (lf 1135007169977434152) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 127552476405768) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554793) (lf 8117306059743079727116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161240211) (lf 136352529055784) (lf 7748542345840383574084) (lf 14161240211)) (node (lf 16711622839) (lf 927837185985052718) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 860285396503117862) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 1044956069225005068) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 1080969474624847936) (lf 1564823) (lf 1564823)) (node (lf 11953940561512599404548) (lf 864791189114060854) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846266603) (lf 127558315753546) (lf 16846266603) (lf 16846266603)) (node (lf 3277079) (lf 127556905418772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3539279) (lf 1062940778772791334) (lf 1089541)) (node (lf 1351821) (lf 9297996761853464100880) (lf 1351821) (lf 1351821)) (node (lf 16175079631) (lf 1135026961187029068) (lf 16175079631) (lf 16175079631)) (node (lf 68727597867109) (lf 945830694041911304) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940491) (lf 3539325) (lf 990893079265771576) (lf 9731940491)) (node (lf 33538661720085) (lf 1135012667535654952) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139091) (lf 105012756414476) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 801717703512834060) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 1116988376039227438) (lf 9003074065242245660740) (lf 14429642887)) (node (lf 138001260109995) (lf 9150666020136072118318) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 882803389875388466) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 882796790993436692) (lf 8658067521) (lf 8658067521))) (node (node (lf 1335331) (lf 136352529055820) (lf 1335331) (lf 1335331)) (node (lf 15503909063) (lf 9298167919530025418806) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408012) (lf 129755190755416) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3326245) (lf 1044926384021225508) (lf 3326245) (lf 3326245)))) (node (node (node (lf 882795696314450053) (lf 3178845) (lf 909820588183748650) (lf 882795696314450053)) (node (lf 11745419407) (lf 8265105194513416765456) (lf 11745419407) (lf 11745419407)) (node (lf 16309215443) (lf 8265123247394833252438) (lf 16309215443) (lf 16309215443)) (node (lf 16712114405) (lf 1044950571398348808) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706439) (lf 878301992559493136) (lf 945863679390810172) (lf 13892706439)) (node (lf 31339772796951) (lf 1080983764853276712) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057741) (lf 6375833620) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366109) (lf 882782497342455820) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 1062977068965134410) (lf 12550627467)) (node (lf 8389140541) (lf 864790089602433076) (lf 8389140541) (lf 8389140541)) (node (lf 16443547845) (lf 15570821180) (lf 16443547845) (lf 16443547845)) (node (lf 9482761497348356702400) (lf 945853783786012692) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10773348927598900822020) (lf 1080987066810892384) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 50032947060747) (lf 1116994970222952506) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449960527) (lf 6272523563778688778248) (lf 7449960527) (lf 7449960527)) (node (lf 3227955) (lf 882795691481989156) (lf 3227955) (lf 3227955)))) (node (node (node (lf 22541129293831) (lf 3244397) (lf 9002839868166017318962) (lf 22541129293831)) (node (lf 92487031319406406334308386) (lf 819754091852234792) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106587207) (lf 860277697908342792) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 882782497342128140) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 95668450738216) (lf 990907372917112892) (lf 1187981)) (node (lf 1515577) (lf 9150395804158429397038) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 860280998322323492) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 9002893890470824935436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270351) (lf 102265520750650) (lf 270351) (lf 270351)) (node (lf 11806492703664705568800) (lf 8855364995867386429492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1098986074036666436) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 120952453562388) (lf 3178765) (lf 3178765))) (node (node (lf 127005338427527) (lf 981863889644093456) (lf 127005338427527) (lf 127005338427527)) (node (lf 1053962173196812426) (lf 7896134310629814681664) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202317723713644) (lf 990866690986377224) (lf 202317723713644) (lf 202317723713644)) (node (lf 3350935) (lf 909817290588504100) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 801731997163995174) (lf 1138821)) (node (lf 11745452171) (lf 7896017190651223769104) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879339913230) (lf 963883575726948428) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 7748434226463977652232) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 3449251) (lf 1044950574216921138) (lf 13624254603)) (node (lf 33538661834789) (lf 981886979388424232) (lf 33538661834789) (lf 33538661834789)) (node (lf 189124053770326) (lf 105012755857420) (lf 189124053770326) (lf 189124053770326)) (node (lf 141303956283577) (lf 747674507984289804) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1243022085866012676) (lf 837765199141748782) (lf 8707773037675025088580) (lf 1243022085866012676)) (node (lf 16711688377) (lf 1080959575597350958) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 945860936248999974) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 9003074034455920082956) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 1116999922857476160) (lf 1318945) (lf 1318945)) (node (lf 1613957) (lf 8855301946572114755638) (lf 1613957) (lf 1613957)) (node (lf 16846250187) (lf 115461539430482) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 127557442355220) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 9002893904764476096550) (lf 4630585349)) (node (lf 129753781928076) (lf 8043645186436697161744) (lf 129753781928076) (lf 129753781928076)) (node (lf 1843345) (lf 1117024657037197388) (lf 1843345) (lf 1843345)) (node (lf 13724918087124272316468) (lf 1062924286098374664) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140973579) (lf 3441023) (lf 882806687940509752) (lf 1140973579)) (node (lf 93091568025198314593337380) (lf 123151745384488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675210) (lf 127556167761932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 8117369110137863028748) (lf 16980599003) (lf 16980599003))) (node (node (lf 101165808402568) (lf 819754099167117364) (lf 1062958370959065158) (lf 101165808402568)) (node (lf 1126004372998078634) (lf 7084369478396991160372) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693637) (lf 127558315556914) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 1098969576328445972) (lf 8657969249) (lf 8657969249))) (node (node (lf 417827) (lf 1117005970372755534) (lf 417827) (lf 417827)) (node (lf 15637995717) (lf 864793388137316410) (lf 15637995717) (lf 15637995717)) (node (lf 16175177963) (lf 127558113525823) (lf 16175177963) (lf 16175177963)) (node (lf 3162411) (lf 765702102512386084) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1098971775351881770) (lf 2617319431)) (node (lf 1581231) (lf 9298167898639304491024) (lf 1581231) (lf 1581231)) (node (lf 133605361344659) (lf 9298167939321234718810) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664461493) (lf 127552476348424) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9346855575561) (lf 878307490117713936) (lf 1062957271447273532) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 1117015860944044072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861196) (lf 111057050353684) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672658419804) (lf 76971720015884) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1812111373) (lf 878307492667850806) (lf 1062964968028831826) (lf 1812111373)) (node (lf 516155) (lf 8265006135112823734324) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 129749620613180) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 1098976173398310932) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918146) (lf 8855446063959214129210) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 7453115184498247565320) (lf 16175194347) (lf 16175194347)) (node (lf 3424565) (lf 990882084149493796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 97862440943666) (lf 9740061023700435124228)) (node (lf 133602945179827) (lf 963869282075574312) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426915254295) (lf 74771019038728) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 76971719688204) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 105564055535656) (lf 120952453791804) (lf 1204243)) (node (lf 35737953558569) (lf 8855256906177794457646) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450695200) (lf 882810541331480612) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606910172) (lf 7748542315054057996300) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778255) (lf 1008913531397734458) (lf 778255) (lf 778255)) (node (lf 1597507) (lf 8265123228703135580212) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 108864469663814) (lf 16712016103) (lf 16712016103)) (node (lf 3408145) (lf 891820483057057812) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981061849222) (lf 1134986279256391696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 9150512907644345892928) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 738665109706276872) (lf 16175194349) (lf 16175194349)) (node (lf 3473729) (lf 945846087607533604) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1044936279760240678) (lf 1138823)) (node (lf 15771984011) (lf 9150395787665754980368) (lf 15771984011) (lf 15771984011)) (node (lf 16040714439) (lf 1117005965339246668) (lf 16040714439) (lf 16040714439)) (node (lf 16443662515) (lf 8707664918298619166728) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 3187075) (lf 1098976173398622258) (lf 13624369291)) (node (lf 64324987412517) (lf 1135009369000722472) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626206978123) (lf 860278797688422412) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360888) (lf 8707610877302113878028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10256777044238822162438) (lf 107214061273134) (lf 8707809066472044118084) (lf 10256777044238822162438)) (node (lf 67624059232307) (lf 9298086850338686091310) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 882798991828877354) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 882795691481792532) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 117660831105100) (lf 4362346513) (lf 4362346513)) (node (lf 56630687883271) (lf 1080963973643862070) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 127557442461778) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 129749620555796) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 1044956070969835558) (lf 2483200005)) (node (lf 61026049810447) (lf 9298023783451228373008) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 8265123242996786741326) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 1044942874816839688) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154239495) (lf 10939367491) (lf 127555697573944) (lf 3154239495)) (node (lf 134702591025317) (lf 963883575726948392) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956382669815962) (lf 1062926485121916940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 828739301277106188) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808402568) (lf 963877534721294388) (lf 9003074066341757288518) (lf 101165808402568)) (node (lf 35738222026805) (lf 9297978767246163886132) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 882806688410271800) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 945849385739436052) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 15637995657) (lf 8265006138411358617658) (lf 15637995657) (lf 15637995657)) (node (lf 16980517101) (lf 129757942218847) (lf 16980517101) (lf 16980517101)) (node (lf 3309867) (lf 7231925407792333471780) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 1044943976610185258) (lf 11208302727)) (node (lf 1974465) (lf 864786790262095912) (lf 1974465) (lf 1974465)) (node (lf 16443400389) (lf 9150666047623862812768) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 1062977064535949320) (lf 2023543) (lf 2023543))) (node (node (lf 1224988445433233416) (lf 963877532305375248) (lf 1098987168514752572) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 1135043453861691432) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 15570821140) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 1098955282677465100) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4093812749) (lf 963877534855512118) (lf 127558113525848) (lf 4093812749)) (node (lf 1564859) (lf 927840484519936052) (lf 1564859) (lf 1564859)) (node (lf 13208400242012120989734) (lf 945863686705791044) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293443) (lf 101160975794196) (lf 3293443) (lf 3293443))) (node (node (lf 56628540153895) (lf 783705503087001616) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 9298276008120105762874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 8707493781512778776584) (lf 16040943791) (lf 16040943791)) (node (lf 3506487) (lf 7453367401470543560740) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9731907719) (lf 3482023) (lf 1098976173398392882) (lf 9731907719)) (node (lf 133602945163411) (lf 1116991671687872552) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 882780300131205128) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1098955282677137420) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 119857706909736) (lf 127558113525820) (lf 5570207763)) (node (lf 66524816023605) (lf 837765193303277614) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564941984) (lf 945860936114782244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056879) (lf 8707773006888699510796) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 105558217089088) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 9150593965840568942644) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 127556637155398) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522833) (lf 990899676335603732) (lf 3522833) (lf 3522833))) (node (node (lf 31338833174537) (lf 783705505100316688) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625468997) (lf 8855401031261475225664) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175177961) (lf 9002749773083725561864) (lf 16175177961) (lf 16175177961)) (node (lf 3178821) (lf 127554355396644) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 1062977066414997540) (lf 155653)) (node (lf 32438747488267) (lf 8855220860888101011472) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249052438445024641036) (lf 9298140903429819285568) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2105585) (lf 7231889363602151653384) (lf 2105585) (lf 2105585))) (node (node (lf 1138699) (lf 3277173) (lf 7453376416366379712562) (lf 1138699)) (node (lf 8929061900174174208146) (lf 1008906378532012072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951382) (lf 990866691188293640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 7453223273088327909388) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013723795) (lf 131952334995496) (lf 7453376426261984362564) (lf 12013723795)) (node (lf 136901614297269) (lf 8855301942174068244526) (lf 136901614297269) (lf 136901614297269)) (node (lf 827427) (lf 1062939679261450276) (lf 827427) (lf 827427)) (node (lf 974959) (lf 127552744783884) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 1008911880586788928) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 7084387493895012302902) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 111057050468426) (lf 8255266891) (lf 8255266891)) (node (lf 3277077) (lf 127556636950548) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3408207) (lf 91265371176998) (lf 1597579)) (node (lf 1400973) (lf 7084387473004291375120) (lf 1400973) (lf 1400973)) (node (lf 1843407) (lf 1135024762163740748) (lf 1843407) (lf 1843407)) (node (lf 16309182643) (lf 9002839845076273135624) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957189) (lf 3441021) (lf 882806686598266936) (lf 1140957189)) (node (lf 31339638464533) (lf 1008911876090232872) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 891789696731439116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 1044928581433901068) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 8707854102468317904964) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 8855446057362144362542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 105015306321970) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 127554354970644) (lf 8658067577) (lf 8658067577))) (node (node (lf 1843361) (lf 123158389325900) (lf 1843361) (lf 1843361)) (node (lf 14430101703) (lf 8855401025763917086774) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930637) (lf 120952655151192) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227941) (lf 134155988795412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 828755793951522858) (lf 11074117765)) (node (lf 11745452199) (lf 8043708236831480463376) (lf 11745452199) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 9150666037728258162766) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028069) (lf 909801897425715208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 1099005864776204344) (lf 11745222795)) (node (lf 134152768102564) (lf 1080981565829988392) (lf 134152768102564) (lf 134152768102564)) (node (lf 68725718605901) (lf 105015306240020) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732084845) (lf 8117396131735627300876) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 1116999922052169780) (lf 1098989367538155594) (lf 6107389979)) (node (lf 8389107771) (lf 8855274923874838855732) (lf 8389107771) (lf 8389107771)) (node (lf 16443613413) (lf 111057050353724) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 97860561813524) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773348927599102173218) (lf 1008926176385433690) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1663051) (lf 963872580610654266) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1099008059235991647) (lf 7584211047) (lf 7584211047)) (node (lf 3506479) (lf 828752495416639524) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 1099005863836680234) (lf 13356032135)) (node (lf 32439284424723) (lf 1080959575597105192) (lf 32439284424723) (lf 32439284424723)) (node (lf 16376283332) (lf 630578720997998600) (lf 16376283332) (lf 16376283332)) (node (lf 7986667575) (lf 801717702841499660) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 1080953530431176720) (lf 1062960569982206012) (lf 1187983)) (node (lf 9076653869361651925142) (lf 7896017207143898185774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 129749620613140) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 8117450174931155845132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164982626674442252) (lf 1116999922186387510) (lf 1099005867192123484) (lf 10478164982626674442252)) (node (lf 11806492703664705601592) (lf 1116991671688069172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 127558315704388) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 108856349261844) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 79169937801232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 1080969471202000960) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 74770817384456) (lf 1974385) (lf 1974385)) (node (lf 3506491) (lf 9002893903664964468772) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 765703200144965670) (lf 155659)) (node (lf 10994736874783047434250) (lf 7084360451406527102992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 61028197556295) (lf 9150666030031676768320) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 7231925392399170682888) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 3375481) (lf 9002902918560800620594) (lf 9597722763)) (node (lf 31339638579237) (lf 864793387331960872) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549304248956297302) (lf 1062924286098661384) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775554745) (lf 1044925282898968588) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 138549404860456) (lf 909834882774548548) (lf 14161436819)) (node (lf 12953526453) (lf 963865983540887598) (lf 12953526453) (lf 12953526453)) (node (lf 942115) (lf 860288695038050342) (lf 942115) (lf 942115)) (node (lf 2105591) (lf 8707854071681992327180) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 1080969471201927232) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 7600923349557583544374) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 1062960569982378058) (lf 15906726091) (lf 15906726091)) (node (lf 3375389) (lf 1062960569982205972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3162451) (lf 1098969576328626214) (lf 872488965)) (node (lf 1941669) (lf 864770298393133072) (lf 1941669) (lf 1941669)) (node (lf 15101190289) (lf 1080987063388209228) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867061) (lf 74772696760328) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940485) (lf 3359103) (lf 127555697344568) (lf 9731940485)) (node (lf 64325524299813) (lf 113254932774952) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439131) (lf 76972190007308) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 7231925394598193938444) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 1116999921649516590) (lf 1044946177512521798) (lf 14429905047)) (node (lf 138001260109979) (lf 9298239972726016966702) (lf 138001260109979) (lf 138001260109979)) (node (lf 1597603) (lf 945860937054306354) (lf 1597603) (lf 1597603)) (node (lf 8658034801) (lf 91265370996756) (lf 8658034801) (lf 8658034801))) (node (node (lf 303139) (lf 138551552344140) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 9150666024534118629430) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590604) (lf 129749620613208) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162407) (lf 9002758795676143108132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3277149) (lf 93464394432554) (lf 1105927)) (node (lf 16040452263) (lf 8265123208911926280208) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205941) (lf 8707809033486695284744) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892968591) (lf 837759150552727568) (lf 107758045659196) (lf 13892968591)) (node (lf 65424633258007) (lf 1117012562409111592) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321741) (lf 107764957872148) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366077) (lf 891789696731414540) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 864791188308672547) (lf 1099005865984163914) (lf 14698111115)) (node (lf 8389107765) (lf 7600923348458071916596) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 15570034748) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 97862440861716) (lf 3162371) (lf 3162371))) (node (node (lf 12148056197) (lf 1080987068958376032) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 1135009369000869946) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927759) (lf 6567671468958578475016) (lf 7449927759) (lf 7449927759)) (node (lf 3277107) (lf 909817289648865316) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293829) (lf 3309933) (lf 882803388063383602) (lf 22541129293829)) (node (lf 92487031301390908245950482) (lf 837768490630152232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254355) (lf 738665112055087112) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130743) (lf 891789696731086860) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 98966985670696) (lf 127557442355260) (lf 10805715081)) (node (lf 35737953558581) (lf 9297969756748374245422) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 860285396368900132) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 7453376395475658784780) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221207) (lf 107214866579514) (lf 221207) (lf 221207)) (node (lf 12953526433) (lf 9150512901047276126260) (lf 12953526433) (lf 12953526433)) (node (lf 15503777959) (lf 1098986069003329604) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 15569747988) (lf 3244301) (lf 3244301))) (node (node (lf 819750800901554310) (lf 1008885487810969616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 8043708263219759530048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 127552475791368) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3375425) (lf 8117477209723059650596) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 7231925408891845099558) (lf 1204357)) (node (lf 15772016811) (lf 8043591143241168617488) (lf 15772016811) (lf 15772016811)) (node (lf 13893198023) (lf 981897974504865868) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 801715506368626696) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 3473785) (lf 990889780731117618) (lf 11476787339)) (node (lf 33538661834773) (lf 1008908577555300392) (lf 33538661834773) (lf 33538661834773)) (node (lf 189124053827673) (lf 76972189450252) (lf 189124053827673) (lf 189124053827673)) (node (lf 136905641238713) (lf 7231871351402665394188) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237015) (lf 864786796906020910) (lf 9002920942854914785348) (lf 1237015)) (node (lf 1116998273120780468) (lf 1116988373153185838) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990885) (lf 127556167974950) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 801730896981164052) (lf 2056431) (lf 2056431))) (node (node (lf 270353) (lf 1135014321366990912) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 9150449851752004452406) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 115455096979538) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 1062964968028782612) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 1044946175365038118) (lf 1409392645)) (node (lf 1433647) (lf 8265006115321614434320) (lf 1433647) (lf 1433647)) (node (lf 1974417) (lf 1135039055815114828) (lf 1974417) (lf 1974417)) (node (lf 13724936101522781798452) (lf 1098953083654209544) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973575) (lf 3473791) (lf 8117450199120411656248) (lf 1140973575)) (node (lf 101716973740197) (lf 131948912148520) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191345281055680184474) (lf 127552744841228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 1044932979480477708) (lf 16980598971) (lf 16980598971))) (node (node (lf 10738647176) (lf 837768497676632116) (lf 1044956073117319238) (lf 10738647176)) (node (lf 1126004372998078618) (lf 819754093328646196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 1098983324385181746) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 801734195516096532) (lf 8657969217) (lf 8657969217))) (node (node (lf 1351843) (lf 1135020368882270286) (lf 1351843) (lf 1351843)) (node (lf 13356277897) (lf 7600923351756606799930) (lf 13356277897) (lf 13356277897)) (node (lf 16980484331) (lf 127558113550428) (lf 16980484331) (lf 16980484331)) (node (lf 3195179) (lf 1044928583044513828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 882798991359115306) (lf 4764803079)) (node (lf 1433745) (lf 810743593928343592) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 9150666044325327929434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 1062924286098604040) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143082815497) (lf 89619861962768) (lf 1098986069003108412) (lf 18143082815497)) (node (lf 101717107957927) (lf 1135030259721961512) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 12818513940) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419772) (lf 990868890009960460) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4093861901) (lf 100066497495094) (lf 1044956073922625618) (lf 4093861901)) (node (lf 516151) (lf 8855301945472603127860) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 134148203995196) (lf 7986798663) (lf 7986798663)) (node (lf 3227907) (lf 101159096746004) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 1117024659922944112) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 9150593969139103825978) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 630578720528236552) (lf 16175194343) (lf 16175194343)) (node (lf 3359031) (lf 127554355167268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188972292462395396) (lf 3408241) (lf 990889780730888242) (lf 1188972292462395396)) (node (lf 102816485367955) (lf 981883680853491752) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 105012487749640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 990868890009632780) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 105557613084712) (lf 15569977404) (lf 1543675923)) (node (lf 66524816023607) (lf 9150404811357684154414) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450662432) (lf 882795693293994020) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1139548161054703836) (lf 909804096448970764) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 8855419039062914973748) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 108858027212870) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440913) (lf 909834881834975252) (lf 3440913) (lf 3440913))) (node (node (lf 8486322024707295297670) (lf 6641611572038928285712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625469003) (lf 9298086860234290741312) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194345) (lf 7231862342004387381256) (lf 16175194345) (lf 16175194345)) (node (lf 3506497) (lf 1044950573277397028) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 8707691956389057855526) (lf 1204359)) (node (lf 102816082649227) (lf 9297969740255699828752) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893165199) (lf 1135020364117164108) (lf 13893165199) (lf 13893165199)) (node (lf 16577880275) (lf 9002812823478508863496) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 3219847) (lf 1044956071775141938) (lf 13624500363)) (node (lf 64324987412501) (lf 105558217064488) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 860288693293219852) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284664) (lf 6567806579146423091212) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237139) (lf 927848737299611694) (lf 127556502880324) (lf 1237139)) (node (lf 67624059232299) (lf 8855401021365870575662) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 105014769680426) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 891802890870751252) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 119859854393420) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504854511682) (lf 1116992771199696950) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930667) (lf 127558315819090) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 134148203937812) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 1062977066549215270) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 963849490866470928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 9150566958536455831630) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641320629) (lf 8707745983091911983112) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301985295) (lf 113262784528419) (lf 1062950674377670712) (lf 5301985295)) (node (lf 101167217918116) (lf 981897974504865832) (lf 101167217918116) (lf 101167217918116)) (node (lf 1810525) (lf 1098983321835044876) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 7231952416195958210572) (lf 16846250171) (lf 16846250171))) (node (node (lf 12349341832) (lf 1008905283517022260) (lf 1044950575827533898) (lf 12349341832)) (node (lf 4362575931) (lf 7084387492795500675124) (lf 4362575931) (lf 4362575931)) (node (lf 15906709733) (lf 127556168122424) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 127554757672980) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351717) (lf 1080981571400237142) (lf 1351717) (lf 1351717)) (node (lf 1908933) (lf 8855301948771138011194) (lf 1908933) (lf 1908933)) (node (lf 16980484325) (lf 129757943160940) (lf 16980484325) (lf 16980484325)) (node (lf 3326251) (lf 801730899531415588) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 1044950573680050218) (lf 11208351879)) (node (lf 1974417) (lf 95662612267048) (lf 1974417) (lf 1974417)) (node (lf 16443482309) (lf 9298240000213807661152) (lf 16443482309) (lf 16443482309)) (node (lf 8121147479) (lf 1099005861554978824) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784716) (lf 981874338628845584) (lf 945866977925742652) (lf 1224996691971784716)) (node (lf 135802102669479) (lf 6862999539014284247086) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553499295962) (lf 15570034708) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792886373586534460) (lf 7305793435686459179020) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6241296397) (lf 1008906383028650038) (lf 129757942218840) (lf 6241296397)) (node (lf 1564855) (lf 963869282075770932) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 945863680263340100) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 990893079265738772) (lf 3318163) (lf 3318163))) (node (node (lf 30239724199943) (lf 810727101253877776) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 927847081589702720) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 9002641686692668473352) (lf 16040911055) (lf 16040911055)) (node (lf 3359035) (lf 882795692824231972) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3506545) (lf 882803389405626418) (lf 1122439)) (node (lf 133603213598867) (lf 1135006070465789992) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 909801897895477256) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393817) (lf 6789140486433576091660) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3422740499) (lf 123151745089571) (lf 1062970465587003452) (lf 3422740499)) (node (lf 66524279119913) (lf 8264979110216524578862) (lf 66524279119913) (lf 66524279119913)) (node (lf 843877) (lf 105014367027236) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 9002920912068589207564) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 107215269232704) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 9298167918430513791028) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 127558315720774) (lf 1925227) (lf 1925227)) (node (lf 3391763) (lf 127556502716436) (lf 3391763) (lf 3391763))) (node (node (lf 31338833158153) (lf 7600842263873569800208) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458639373) (lf 9298122889031309770816) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952557) (lf 747672308961034248) (lf 17248952557) (lf 17248952557)) (node (lf 3195205) (lf 1062939679261392932) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 1099005863434027044) (lf 286725)) (node (lf 58827831894059) (lf 9150368766067990708240) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124504285601153036) (lf 8855446067257749012544) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1990771) (lf 1044928581165465608) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 3309941) (lf 7748524321546269409330) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 1080963973643681832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 127552476143624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950812216) (lf 7748371178268217606156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 131954482479144) (lf 1044943978355015748) (lf 14161207443)) (node (lf 12953526455) (lf 9150449847353957941294) (lf 12953526455) (lf 12953526455)) (node (lf 876647) (lf 1098983323445657636) (lf 876647) (lf 876647)) (node (lf 909407) (lf 1062926485121859596) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 1008913531800387648) (lf 1826971) (lf 1826971)) (node (lf 1459221259950268482) (lf 837769591349788726) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7181262891) (lf 990902975072010314) (lf 7181262891) (lf 7181262891)) (node (lf 3293461) (lf 1062958370958917652) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3457359) (lf 990883183661121574) (lf 1597587)) (node (lf 1941675) (lf 837748700628860944) (lf 1941675) (lf 1941675)) (node (lf 1974479) (lf 1008926169741606988) (lf 1974479) (lf 1974479)) (node (lf 9224480056519836713138) (lf 882780298319200264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5167521805) (lf 3473789) (lf 909828284765143096) (lf 5167521805)) (node (lf 64325255864357) (lf 1080969471201902632) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 945860934504169484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 8707628891700623392780) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 1062977068562481220) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 9150593962542034059310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925283) (lf 97862910705714) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 1098968476816801812) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813457) (lf 131954482479180) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 8855446061760190873654) (lf 15503843527) (lf 15503843527)) (node (lf 13429788193594314408036) (lf 15570034776) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260709) (lf 1099008059235991572) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 7453313361573549899818) (lf 13221601413)) (node (lf 11745452175) (lf 8265069165716397735952) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 9298239990318203011150) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 1044946173351772168) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706443) (lf 810737552788455440) (lf 891820483057057852) (lf 13892706443)) (node (lf 1499191) (lf 1135024762163740712) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 4228349972) (lf 6241869901) (lf 6241869901)) (node (lf 70926889558125) (lf 1044936278015410188) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627475) (lf 1135006070465912884) (lf 1044956073385754698) (lf 12550627475)) (node (lf 4362575925) (lf 9150422829054728552500) (lf 4362575925) (lf 4362575925)) (node (lf 15906676933) (lf 12818513980) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 882803388063301652) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773348921001831055364) (lf 1117012567442522202) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50033081294923) (lf 1008908577555447866) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 630578715964833800) (lf 7584211023) (lf 7584211023)) (node (lf 3522863) (lf 1044936279626022948) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3539303) (lf 9003074050948594499626) (lf 7305658333200028598407)) (node (lf 63225878470707) (lf 1116988373152940072) (lf 63225878470707) (lf 63225878470707)) (node (lf 16376365252) (lf 105012487421960) (lf 16376365252) (lf 16376365252)) (node (lf 16712130803) (lf 828739301008375820) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 1116999919636250640) (lf 1098989367538040892) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 8264952088618760306734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 134153237331988) (lf 1843423) (lf 1843423)) (node (lf 141304224719069) (lf 1044942875085275148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164998020239933460) (lf 864793393975787578) (lf 1099008067020685420) (lf 10478164998020239933460)) (node (lf 96718788228421268288241696) (lf 1135006070465986612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 1062957277017636932) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 115454224334868) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360903) (lf 927820693310341136) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 1116998268757835840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723052) (lf 882780298318872584) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178813) (lf 1044943976207532068) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 7231889380094826070054) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 810727102864588816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322920488879339946054) (lf 9298239982621621616704) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679219) (lf 7305712368694143107080) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 3408249) (lf 1044946176170344498) (lf 10403029131)) (node (lf 31339638579221) (lf 102259682132008) (lf 31339638579221) (lf 31339638579221)) (node (lf 189122443157590) (lf 1098983321566609416) (lf 189122443157590) (lf 189122443157590)) (node (lf 136905775456441) (lf 8707601870102859120652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 945853788618670227) (lf 810743601377476654) (lf 8117477227315245695044) (lf 945853788618670227)) (node (lf 136902151184565) (lf 981880382318805038) (lf 136902151184565) (lf 136902151184565)) (node (lf 106994141370981130044981282) (lf 105014501015590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 1062977064804384780) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 1080971125838446656) (lf 1564815) (lf 1564815)) (node (lf 11953940561512599404548) (lf 7896071254737473241142) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 1098989372571549770) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 1098989367538040852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 1044942876830105638) (lf 1409359877)) (node (lf 1941645) (lf 7600923328666862616592) (lf 1941645) (lf 1941645)) (node (lf 16174932113) (lf 1117015860944044108) (lf 16174932113) (lf 16174932113)) (node (lf 13724936103172250681444) (lf 990866690986704904) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 79174300680324) (lf 3383707) (lf 1062950674377441336) (lf 79174300680324)) (node (lf 64325524299797) (lf 117653516156968) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139083) (lf 990868890211549196) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 7305712370893166362636) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416376969) (lf 1135002774548742190) (lf 8707773038774536716358) (lf 12416376969)) (node (lf 138001260044443) (lf 9298276001523035996206) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 105015306551346) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 127554489204756) (lf 8658034785) (lf 8658034785))) (node (node (lf 319523) (lf 963883583041880142) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 9298239977124063477814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358860) (lf 134153237332056) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3211559) (lf 765702100633337892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 990885382684377130) (lf 1006706695)) (node (lf 96218744414351) (lf 8855419019271705673744) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309248211) (lf 9298239994716249522262) (lf 16309248211) (lf 16309248211)) (node (lf 16712114357) (lf 9002956938666584981512) (lf 16712114357) (lf 16712114357))) (node (node (lf 7600842263877932630150) (lf 878304191582781456) (lf 990899676335603772) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 1135026961187029032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402717) (lf 107758515421204) (lf 8389402717) (lf 8389402717)) (node (lf 68727329235005) (lf 909804095509331980) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 864791194952532022) (lf 9003074068540780544074) (lf 14698373275)) (node (lf 11658900736126696767540) (lf 7896071253637961613364) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15369543845) (lf 15571083324) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 127555294609428) (lf 3187075) (lf 3187075))) (node (node (lf 15369412773) (lf 1117015863829921888) (lf 15369412773) (lf 15369412773)) (node (lf 50033081278475) (lf 8265069188806141919290) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 630578718649188360) (lf 7449927727) (lf 7449927727)) (node (lf 3309875) (lf 945846087204700196) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061023700435124228) (lf 3342701) (lf 891810587452342322) (lf 9740061023700435124228)) (node (lf 92487031319405306755432466) (lf 864790088797028392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587159) (lf 860288693024784392) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880279) (lf 909804095509004300) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187977) (lf 102265520603176) (lf 1062964968028782652) (lf 1187977)) (node (lf 31339772813353) (lf 819750794793762862) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 860288694903832612) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 1044943974596919308) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 221199) (lf 963877535123947578) (lf 221199) (lf 221199)) (node (lf 17248559289) (lf 9298086853637220974644) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266164902) (lf 909835982755938374) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 129749620326420) (lf 3326221) (lf 3326221))) (node (node (lf 1035927981531652258) (lf 1080943082922639376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688581) (lf 8265069192104676802624) (lf 51132458688581) (lf 51132458688581)) (node (lf 202318730371182) (lf 1062924286098046984) (lf 202318730371182) (lf 202318730371182)) (node (lf 3408193) (lf 1044946175230820388) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 828753594928267302) (lf 1335429)) (node (lf 12550758539) (lf 8264952072126085890064) (lf 12550758539) (lf 12550758539)) (node (lf 16040714443) (lf 1008919572671742028) (lf 16040714443) (lf 16040714443)) (node (lf 16846332147) (lf 8117369107938839773192) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 3506553) (lf 127555294920754) (lf 13624270987)) (node (lf 64325524299827) (lf 1080966172666970152) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 860277698176778252) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 7453232280287582666764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838659603) (lf 878307492130979886) (lf 945863679793578052) (lf 5838659603)) (node (lf 1531963) (lf 1135002771931103278) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 1098983323579875366) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 828752495148040212) (lf 2056383) (lf 2056383))) (node (node (lf 532513) (lf 113262784528460) (lf 532513) (lf 532513)) (node (lf 56630687948871) (lf 9298023804341949300790) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 990907373118521426) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 120952453791764) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 990883183661350950) (lf 2483134469)) (node (lf 25841409253391) (lf 8855301925681393827856) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079569) (lf 1135043453861691468) (lf 16175079569) (lf 16175079569)) (node (lf 13724936103172250566708) (lf 7453367386077380771848) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3154255887) (lf 3506559) (lf 1044942878038065208) (lf 3154255887)) (node (lf 134702591025331) (lf 136347495530536) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 127558315245580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 8707664920497642422284) (lf 16846315739) (lf 16846315739))) (node (node (lf 12349341846) (lf 864790095440904244) (lf 1062977068696698950) (lf 12349341846)) (node (lf 1126004372998013082) (lf 8264961099116549947444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564549) (lf 105015708975160) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 93462515236884) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368227) (lf 981902379597906006) (lf 1368227) (lf 1368227)) (node (lf 1908935) (lf 7896071256936496496698) (lf 1908935) (lf 1908935)) (node (lf 139104396091621) (lf 127558315901020) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244331) (lf 6789203550022498926628) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 1044942877098541098) (lf 4765048839)) (node (lf 1974447) (lf 819750793317302312) (lf 1974447) (lf 1974447)) (node (lf 14832787653) (lf 9298239996915272777818) (lf 14832787653) (lf 14832787653)) (node (lf 16443547829) (lf 1044956068956569608) (lf 16443547829) (lf 16443547829))) (node (node (lf 10035172900632860393480) (lf 107212048007184) (lf 909835981346619452) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 1117024657037197352) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 6376062996) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 127552744554508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214764557) (lf 107214598144054) (lf 1062977069502005330) (lf 2214764557)) (node (lf 516143) (lf 9150449850652492824628) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 891820484734795844) (lf 7986798631) (lf 7986798631)) (node (lf 3260675) (lf 891813885987192852) (lf 3260675) (lf 3260675))) (node (node (lf 56628003282983) (lf 1117024662070427760) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 9298167921729048674362) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 8117197971152999383048) (lf 16175194287) (lf 16175194287)) (node (lf 3424567) (lf 1062939679261163556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972292932182022) (lf 3441009) (lf 127555294691378) (lf 1188972292932182022)) (node (lf 133603213615283) (lf 1008905279020367912) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 74773166522376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 127552744226828) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 10939367464) (lf 129749620555836) (lf 1812111379)) (node (lf 66524279136297) (lf 9297978763947629002798) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248821469) (lf 891817740586237988) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609204256988) (lf 8117477196528920117260) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1319067) (lf 105558217064483) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 9150566944242804670516) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 990900776048754758) (lf 16712016101) (lf 16712016101)) (node (lf 3457297) (lf 945863679390810132) (lf 3457297) (lf 3457297))) (node (node (lf 31338833174565) (lf 6715398548333900709904) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688525) (lf 8043744292016778559552) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974511) (lf 1044925282630533128) (lf 1974511) (lf 1974511)) (node (lf 3522881) (lf 8707809048879858073636) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 9002839861568947552294) (lf 1597575)) (node (lf 129204361715851) (lf 7084369458605781860368) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714383) (lf 981902372551442508) (lf 16040714383) (lf 16040714383)) (node (lf 16577880243) (lf 828737102253850632) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 8707854092572713254962) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 927847081589604392) (lf 33538930286629) (lf 33538930286629)) (node (lf 67626072694859) (lf 105012756185100) (lf 67626072694859) (lf 67626072694859)) (node (lf 1121531563521933496) (lf 6789167508031340363788) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237127) (lf 963865988708352046) (lf 1062957271447437380) (lf 1237127)) (node (lf 32439015923739) (lf 9150548926545760272430) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 1098971775352168490) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 945846087204503572) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 123151745384483) (lf 6510092321) (lf 6510092321)) (node (lf 12027664488512300269574) (lf 1135007169977614390) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792478797) (lf 1062964968028889170) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522847) (lf 127558113525780) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 1099005863568244774) (lf 4630814725)) (node (lf 11142328850567594852390) (lf 1008885487811264528) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618214931) (lf 8855446074954330406990) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549875) (lf 9002893888271801679880) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 123156241842243) (lf 1044956072177795128) (lf 9731956875)) (node (lf 1098979476296319140) (lf 1008919572671741992) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555817037) (lf 1098955282677751820) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846119099) (lf 7305739392490930634764) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1080962877555081268) (lf 8707809069770579001418) (lf 1269787)) (node (lf 68723839311931) (lf 837768491838160948) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 1098983324787834936) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 1062942977795899412) (lf 17249050817) (lf 17249050817))) (node (node (lf 29139809902597) (lf 1117010368419266646) (lf 29139809902597) (lf 29139809902597)) (node (lf 1613961) (lf 9150449853951027707962) (lf 1613961) (lf 1613961)) (node (lf 1135039063399416036) (lf 134155989409908) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359023) (lf 8117369123332002562084) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 127554758049834) (lf 13355835527)) (node (lf 131954281660560) (lf 927837185984806952) (lf 131954281660560) (lf 131954281660560)) (node (lf 134155184259268) (lf 9298276029010826690656) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147447) (lf 9003074032256896827400) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784712) (lf 981891930814890000) (lf 111056580591676) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 7084360467899201519662) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 15571083284) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 7453367388276404027404) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6241624085) (lf 1008913531129298998) (lf 134155988795480) (lf 6241624085)) (node (lf 1564847) (lf 981883680853688372) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 107758515585092) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 127555697311764) (lf 3326211) (lf 3326211))) (node (node (lf 56628540203047) (lf 819734300642836496) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439435) (lf 963875879145537600) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 738665108095533064) (lf 16040911023) (lf 16040911023)) (node (lf 3391803) (lf 8117450188125295378468) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907717) (lf 3539313) (lf 1044942877635412018) (lf 9731907717)) (node (lf 6863008549520194945170) (lf 837769590141796392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 945860934235734024) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926621122649) (lf 738667308729532428) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 3422773267) (lf 123156241842216) (lf 129757942218812) (lf 3422773267)) (node (lf 66524816023593) (lf 864786791067549742) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 990896932388569124) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 1044950571666784268) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 927848738507571264) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 9150666023434607001652) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1062958370959122502) (lf 7449976939) (lf 7449976939)) (node (lf 3178773) (lf 1062957271447273492) (lf 3178773) (lf 3178773))) (node (node (lf 1333096278779019300) (lf 7895990169053459496976) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 59928551661581) (lf 8265123235300205346880) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974509) (lf 1044926382142177288) (lf 1974509) (lf 1974509)) (node (lf 3227973) (lf 1098968476817227812) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p32537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc27852ab89b613ea8b9c14b22e54a76091929ca553065c19e814102cd02fe0a680bf03211e563fc87948bab1ad419944f589be13d22e9c5d50ba614ba953c35d02420b82951c8551123224c4484deb9c6237640ad8dec9baf4a8c6eb815f02c2371a6ebcdeb02b6375a952c5630af54a8e6f28dcf02ba38ba77ec3f107fe3bf2929c375007a044c929838ca5430e0c1be8464a53f1cec2dd86eea53b13ac33983ab090d4a6e2758b95251219cc2435299834a04da94bc73b23ca4a1c2975295878610541d752938702165c29752918a3e007c0f9528f89ce069439e84fa866b0d6c19a528d834a13ea3dec7eb0f794a2e9439288843b0a1c014821d02960cda944c05b03e54a1e2b585670e414a16108833284db06cc13652838d6a0cd2940cbe7067a2f2a8f2c73b23c90dc639f83708ecf213c3b3527f836e158c0f7527d86b2068c1b8527b816e0d542e4873323f6466e2f787bfa3361efa93cc0b704850cde1ad8336a4ef0d6c35a8336a4eb1c9431686d68ed71dac77d52738b06161c88952718bbe176c2974efb8362021c1074ef78786106c1d74edf9dbe3bdc77283f11e193bde76f8ef707de3ba277bc3f51dbf3bec77b83fb1dbd1dae8ca876aa4df1c4c38586a0a4db1c9c36b526b82461212934c3f707e64492933c039071d49960bb81810269498e1ad86170c360cca930c1b10116083a92fc61908c10e3e299838e8e9f0ffc299858306ea06c404380390e9d200e4278802a4bb05dc0c0813aa4b7153c02481d0a4b3153432c525781f600ec15891af24ab469c0894787909e1e1a929c8050f131fac3c446c18a3614743604b958ada2e52928c3590e9206a41b8524f8e7e1bca926c73324971724924c857248f21ec43c85eea48b17241ab80b70481490e2f688a1114621d2920c72b06cd48fe26f873309e548f62988031238948ee1158ecaa39f14c48e752398a6a160c0d880872392083491bd1950f4148d630780f9022609b4919c7c90efd48c690787390e4148be34786970e4148b61288097019a0fa2915c08b04191f2644d87c8827b04f429c8535225504f67f185311fc904e609c8179027948a6086845485a30d54168438b80660e2c03892278ec61ff28f7c35123dd4896019838a83e306dc032824d03e1488e16a8b9484f700a48bd827b05c9488604983e6a43f1fb490ec8af0f7d486e26f84f302ca4866429921791461e3a90ac123027547b632f91eca4271ccc26f85c7082648462f7919b1045483e35886af0a5d48360db81f0a417024c1f44b95836e2e52904c59307d20f9401186b70a5d481e1ac8370a40b14fc323857aa40714fc34a857aa40305bc06e51ff8286129a8fec5c90bdd47ee2e481d5048547e604983eaa3ef1adc22784b6a3eb137c0cf91ef09e647ce3fa885990b621628f8c35505e647be0cf836aa3db0d540ea85c9048605c416951eb8242068c183813aa3d31ab40a28322a3cf0d6c35e91e58ba61c828f1c5730d31478632386f0a3bf18940868282a39b143c8e685aca3bb156402b83a2a3b71e8c3b1c89d0ec5476602091d781d202ba351c6b50e411a7e351870d0d3d475643587a4a3a71b2c20085aca3a3201c3fd438786ea0e1a8e7c6cd0b594736434889b10bd472e3658634838b06b40e251c9835a00dc0e551c78b0216a28e2c1ad23870ab40e551c186ea0e3a8dfc5830b5146f61c585ad23771ffc435c88b10d546e615691b58d9a18d23d9d1b50f651d663ac88850c691d3e10787b30e9e1fec1c751b78cee04b41724811902246d644d87faa36703ec08951b18a6e00f41c751af8a720ac40e551ad8cee04b424251ab833205d42788797115e21428d4c37b0c1a03ec22351a78f4e1e1643887848d2305d442288a30f311a2e34586910e41469635984b6a3430e048d045af8ac60b6c03081f28b5716bc27f85aaa34716041fa85aca343165c04e83e8a30708ac8c1519f8d7a0cca23fc47f0cf11bde27685e108451bd637a870b0ded4636004800323192036427880ca33b1c242f788ad233722bc439519991362042403c74f100d207e43d881ea32f08bc7fe4fb18b0616047d8519591361eca8c9c6d10b59001e00380030b0608328c5c123032120c63ac8830901320248c983bd2315464e4048033006200bc78d48098456464c40447cd8eb21f328c9c02d005e0ef473b5191877a463e1d88eee901300b4019802f1cd51d4e3a98808a31b16041eb4e638446398a8c5c031005e3c928c4c75d0f75461e018802d005e39828c2c5ad1022226c4345183845a3ba240bc7270bdd1ed62a1854f0a92449a3aec75d102d1ebe3d7889d0f691eb644d87aca3031f2c3dbc88b0f6d45fe070917d90ae1dde43d87768257049c0958028a2f704a40928028a2f3047c08e8028a2ef02dc06f4b9580ca07ca1b4c35106d12a265ca82fb05da0be45444b95a2ee2e541778aa8a2ef0bc417e8a80a2e30ffc864516da2da3b641fe90fca2db0ffc1fd8ed4838f06b40e3516ba2da45c48b551759d5639fc14d8edaa2e345c47ec828d20f545ce388870b042e0cda8b6d16d05460a2c14f8fc2a2e30a441538fb8a2df12644ce516ba2d645b68b68297055a3eda8b6cfc9052641aa8b5cfc520d20a6c858438986ea0e226e4cdc922d600b40188e60a2d737246ef80371b8d37260178035007637228b4c19f06cd) (ReplayFast.packedGroup 6 0x5ec0c48134a6570484173532980b64832993d2df09e548069008168a64b158c90653238e560da2990c5c708214c7e0a184c9263b1aa4253531b8fd622a2982c19926094c6690e8240a62f053c35f84b88be31c6424345eb8be21bec2f55315833213ca989c19726231cd41b4530f8db24c3638085eca6171de43fa53098e6e0da2983c04303a14c16968921902d14c0e3bf8112a59b1cdc966530182420c5297fc0b908214bf60b4921909e54b5621292d501b94bee3fb887ea5f3010c95e41a7834e22e297bc5c70bdd4bd642c887ca5e706a427d52f190461dc2977d1fd15d54bb612b8aeaa5d7174412152e98ac64a22973c0df251617ba972c7770f214b8e4188800a5c31aa425252df8db24b764388852a5b74b4496cd17d01bd4b5e43886d8a5ab02e45b652c1a5820d9a966c36925831fd442c84f2a57b150c0e852ab8eb61e5a94dc53d0af545fe8bf92d0a52f05d4430529581ba17b4945c77b10fd4a161298aeaa4f314dc95e52698a7a4a92933c3a5090d495e354889aa48302e406f5235825a19dc8d6844b05d20434142522d90f217b2915c10d0c4a0a12912c6d70a621b6290dc1b7252d08760dd821ca4130e0494a427b86ba09ea8d5c4df235546f61ba91bca3ff06dc96651f5836e4a6a8f8c1b7251547b60d99234a3cb066490d438b86ea0e2a8f1c3812459478617b91eca3a700bc08951cb8a62472a8dcc5392371471629891d2a35f0d448fa516986b64b0245cc4e7255502fe27480be916f0fe493448b587fe499a459c6b123c922c61ab9278915f0d7c94248ad86a24902451c1ad24ad0e3e1ba838e91430dd4912489d8b0e48aa44dc4e123fd224e01d91ae911714e48e248858e6e47c243dc3812411216e33491e2909f1ce48f04269836609a20e1c1ad03850dae1a8836a84830d5c120420b8362082a107c1b1041d08360d8820c87b70de41ed44f389be13ca1cec37707390e8e1bb83a285a70d5416941e5835e0792121c357048508f61ab823c87af0de41eb42cf86aa0b3a11fc357047d07260d681c8841306c410441cb835a072a137c1b304dd09ae0d9826a90930d448b4436786a20d9a1b2c35106c90d8e1a883628ff300f41c4444586f611121cfc377073d0e861bb83a088830dec220444386f6110a251c4e10945129e27084a688231394208477d8ff21df23fbc7f90fed1f1e3fc87c68ef71fe43bd417590b605d23c9c85b0f25208642d88209053216c41447eb90b621223bcc85b0ef1003e3f5800e8f571fac3d5476f8fd61dba3b4c7eb0ed11f463f587d08eb7213c3ad4841909e2102419c84f106521e643d8878904f21ec41347c390f61f0a3e9c8930fa520e644988388207228c081487191462282422c8a310892076451881c8fbf228c3ef479f915e1e7a3afc8af0ebd210e4578842904722bc41147dd915e1f723eac8af0fa9046e438811a90cf21c4442484d90e2213241fc871107d1fa643887e89027222c409476d91161db241ec89d10791e7644d879c8e9b226c3a6482d913620b2384c8b50e11219645c870890c722c43844861916e1c2242fc8b30e111e7e45687088ab7219c2ad450f90c2143a3cec85f0a1d1e6e432850e8f2f218c28741758f3a05d23c5c79b02e91df63cf81748ebf1e5c0ba411b8f16046a081c77d0205003e3af800e8eb71d6c00747578eae003a3aac755001d1d463a8800e8e9b1d34007478f8332137c279885311461e3c0a0816711421aac36b8851115e1f7414e8322a38706b429891c2864f0d4c193432386a60c8a192c3530649129627084a488eb138c23a447989c611e223bc4e308ed103e272840e8827139420943d586f20f521ecc37907b10f4e1bc83d2888f0dec22352b589d24ad2278c19f09e117561ad85d4a34b13a48d2437186b20dc2946c4e725194a260db9288a4d713ac935529383724a4a941c35b25054b4e186927ca44715b491152d1833a48fa958c73723dd49862c39260a4430e0491052298c4a48a28fcc38123f146c61ba91b0a39314d48e451e986a647a2905c381241547761bb91dca3ef13a48fb519f86b6467a128c35f04a107460da81d0884713b421144b389d212ca1f6c38107d90f9e1c083e687cb0e041f242e386ba0b8a173c35d05cd0ba61ae82e886730d6c19c433386b60cca198c35b066107ce0db81f283df06dc0f741f5836e07d213fc1bb04fd0a0e0dd828288ab0e0c22a41ed836e07b2244c4eb0911121e2758486890b13ac24242e186ba0b82172c35d05c90a1e0dd8286850306ec140428583760a12110c1b904410ebe1bf83ae87d30e041f443eb87020faa240c4eb0901120e275848289f7139c27d44bb89d212ea25bc4e9096d12d627484b4897313a425c52ad86fe4ac2948c30b255914b62969290a4b706d492d51ad89d646b28efc1bb23bd46de1ae91b68b5f06dc2d752cf80ba4832966cb9503e6158c1e152cb824204d20f8c56d03e11e663cc8174a59300f41c652c781f6494a962c53f0af64b0e28e86588f63224c3d8529b82464a6c09a47d791261f5a960c21106614afe0ad8ddaa57b18cc95dc38d2573200c44352b781f2494a2dbc787110d04ee0d2813a8b6316c42db852ea56b05348d252b380b601941e152b180ca15b41d740c981920314014438d86ea0e32957c51f003e4832956c35d0cda048417244f189be)) (q (ReplayFast.packedGroup 6 0x4fc46618299053a33a468b93f580864fce2a681d0a7db0d6c1ae93eca7e3062c0be8134a7df345434a8d16a7db0a0413f85150c36005466181d11a2e0ac467453eb86ba0d7c9f4c05b03d94f9e2e485eca7cb0d2445653e386a61aac3cf53df8e6a4cf60cd933ca7bb00fc1c39355038d187e311861e859f197c13182f1059d1b6635586d8a7b700ec0e14bb9814e06540b44af98c7e194493846878c5212f49ef8bbf0d0e2eec26d84d517822ecc5dc87250d522be45128437177a169436988a90fd6226c1e3842d17692be626d8bc109aa2ee43548bb3097a4f6c5de93dd11362be442353dd878e10ac5da4af98eee029c0ca8af8a7b7136c5e084d517721aa43928bb3097a1694369937b114d1a1e3438bb294f702f453d4687a7ba28949ef8bbf0e5e066422c84bd0c5213cc42a88910e5e4f6c0d08083027204d417581230d0e122c5db53e1824604d29eed3df177e029c9ee53df8c8e193c5e0834d16794f760cc8459097a18a439784f310aa215c448877727ba0bac09c806901c14f769ed872f0d0e122c5db812309060e949e68bb4a7b7196c32e926b176d2be606e80b715f14e5e0b780de95f3095c57c536d89821aa4394819926da0d349cb53d9829e1afc25b407f8e72191c34e407b80fe01ec01453d7a6160daa9eac14127a71aac19153d18cea0ba29e7c729098213ca9e6c19d25094f2e0ce84f4a793199408c82d28fc31f5c3f0533389a24cca3efc7df10c54f1e3d5879aa78b14ec1c652dda5ba1b72999c34526654f0e2e385eca783197c16953bf88b212ea9dec15f02c239ca9ddc12d0911452632e8686a21f3b7c45b910f07fe4522083c10b020e06428a1c45109b93c1e8a18f0707e6447a9dcc44909014ede95c862ea72b04649ca53b5864a1f7c3f753b3a43e0902984c19f26114e3e356932ea6d313442d2872703324db49c7932696af065439380a716ad1e469b48790a40306543bc879324014ebe05393aea76302e49d7c19526da4eb68be80dca757084419b47db823219940ba87db05a11e2e3c580dca753112424253a78a8a19629d2c19926d94e8e35486d8a743133c2688c2ea73f098c8f4539d84c60c8a9cdc12d090d4e660918486a72f4b7436b53278e524c9a9cac66505a11df63be882aa7270a141725391829206423cac79502d14cce0a086ab266605a299ad33502cd4e3e42b870124591e3e267878ea71b048c933538b889246b2100c7b104014e26054876f10094e1e3ad87baa70b1af410c8336a70738bc81381f91fa54e06314843b08c94dfe3f581430d5205d423784a4834f1cf40d3537d907221529bdc8790bd54dc6279917d26dd4d964228852a5e74c2c95852ef860e4942976c36902d24b563c987f4a50b02e406e4b7fa6aa0e325abc5a526e51dce3b9825d0ee610cc5ab4b7b842249da5b2c14125092d5e5bd877316ca067c12c8b5696cb2d945bf8b7b0e661dcc26684f310ae21e412a92eea50b0d149b2478b8eee1e2a5c1c84510492dde3a484fa96db1c3438986f2968f1cf435a86f2967319bc3904aeb878e29ee2e884108c3f187c3904a1b8ba209024a2c7f510b213d24a1c449096e1c4c242477394362d9494287730c0a17fc2158b6d25da065405380b901ba1ddc3f987711046174420883c716ee096c5ab932317061acc26b86f28ee74a1450d8b65014e06545bf8773097a13442638b8316ee1cf435986f30de2166c2a2863f14f62bac1af859b0e7a139c4a28943044e16d42978b47250e177c058825094f74dcc39a92f316ad1dce5bf928514362d94053877304a62d5c39a819514f64b543bb87f306d60bac1798b39034a4b5e0908136a5ab065496a4b4781ba1de443e85ea8ee74a1496b8b830e7a2dfc50d8b65014e065457580b701ba1dcc90b937b16ae1cd49b89373168e166c35a84db0de54dee96b8b83250a4de60d49374a6ef1d343d081caa6eb1cf445c52d796fe286c5b280a7032a1c9c2d2937315d6094c5ab834b25ae4c8a9b9c0b70b924a529b8c141067a05a2991c34b26454a1650d8b65014e06545bd84cd250a2dfc12d8b570e6e13cc42b825726e14a1626680a7032a1ccc968917f10a6215c03492170eee480406e80b715d64a145ab9331235e0cf45c182eb168e084492e9276a50b065405384cd25a2215c3bb80dd016e4a129b8caeb0eee4dba434c34510d14dbe05b80dca6db133c9b5c72909e54da643c91fca6630d2c9985367840649129b2c6ab0649462e275918aa6c71cac9b0c36926bf1b649aec8710fdd4d6e0cf92cca6b3112493552df8e664b7c96853398e6a4ce29abc16f26794d563d58804a6a745f427a5351a43a1dc29a7c6ad078e129a9a6c2150b314d2e22891a4a69302f42095331832e4cc29a3c6bf097516e642b816f0eee0372056c5b90a5d02ae05680ab00514d1622484baa6871994912c11908ed21a6355814106a6133c394819909be214442987dd242e21c4192832302ce05a436c86d7244a021c2c1860f01f2029c2d48869232a1f243ce820d04da198c2e7879ea683048417252ff8b8e4bfa99fc0b7267b0da498580dca677172499c52d7a6721fbc38092d6a6734c4c99bd2fb0bd94c6e2d2872709a2050c35483c70db24c6c2535335a42e1e62999c6d90f2b1e5445552e582d24b9406e5331899e4b32997c145094d4c069808134a65b) (ReplayFast.packedGroup 6 0x72c18c87a10f9209a264bc19725d9322614d829919cd319e0808613088d077e1f885810b59077664d81af06b60d7c0ef81dd0f361d342be808504412b76006826e91331fdc44c468780de33b46798c970d0e3304678829519e6326c1ad835d06be319c675831915ba32745984c6799e20a541ba94310b1e50f46338cf91a0615f468383f10a66183c6444c9d83aa29b2644cc9b035e1c5c388835d06be18a436686ef15da47340ef8b3a8d0f3304676868705851f4613787d10f3531fe44c87f706d52e1e398836a8d0f2e1c28585010c2633ec63f8cf1286e1a1a5c3ccf1051203e46338ceb063200f413787d1170e33ec0af943498cf50c42c7943d19f2340c2be83f10a661a1a5c3c805106a1114223849718fe0e3c1f88cf92442105467e846b19ed140e1fd838e87772e2c19e8b8680df01bc1dd850319e6325c63382891912330464e92531981324e3c2880107191a1e01e835b06b247043ff886b0b5a057c1a583450d0e33fa644c06f0a06325c63f806f2832140c67d83bb192e319c1448cf3198232248da8cf0991300f495d4c6ba70e2272633c35b06ba0a0430d8d07198233c46358c6718ff08bc6814c6b8e2e1c4411786ee8a07140c9fb4c6786b60d6415786cd16920cf45ac45038a0631ac1dd941918ce31fc1158c9298ff0a2463f822b01f600f464f8d0f236931fe1158ca68a07140c63cc35b06ba186c15c828098d708b41158cb88f5b1eb40f243bb80de0eec29b8cf318cf08ac65043bb80de50641ad835d18ce31ac30d828705020ae40798cfb07763302635cd070a0708ac65e43bb807a14cc2808503193606bc1ad835d0c360a0414482b91a02325c681858f19d6044c3bf882d088e125c8d18cf901161d34029805718d60eec67b4c6784c233cca1f82b91ad501be1308c9b00de14ec29c943f1ad60a2415b8d39199a07dc01d8c9d24aa4f6a037cc7900de00fca0c8c9b035e319ca098d991ab650646cc80fb007e326c6df8c891a7a31fc0fb91a698ff0d6c1ae8289054a0a0430d8d3e98df47048dd85a898cf504c66d406f80de03ac649406f9936319c0fb80d118f200fc15281c90f521e1c3b3806f18fe31ba64ec0f31b4131fea0c80e7236631fa637cc9b007e07dc15281c90f521e1ca0c945c98cf31e401f941918ce03ac6538c93193a31bc6448cbc98df0ac4a3481c898cf326c0fc8c6f1926039c6334c6f993600fca0c81af18de329c64e8c89197a356e1589469112532261ad835d191131be64d81f918de0ac46ad4c6f81ce31ba644c61b056e0a02637c35d06b231bc6478c890d2a0adc18a4d5b993607e401f94190396039ca348c7e98f350641308c9b1942356c666803b28ce5194a3481c903f231e2a34c0fb24a931e60738c7880df014c037546785120ac4a1f5465845e359c6a0803b2832356c1ad835d03961e9c43391b51ad6186c1439463802a008405754618b0616b41a29260a36b18348da543d86b60d7ca1e52958b4a4a52a2fd1b31b2551768d98ca6a8b70054010945981d602ba2c7c35b06be163ca1e545786be0d6412f545581120f5a001c3190005318e6318033005a3282631cc790072318aa29d1db27b5330e3658cc29b4303ec1ad835d28320a1c30d8da0a8a3489c1c6480d901a1e5aa27c8070ff60e32a16c033285951363d991c0a897146c2df5449807e3432a23c5230cb1511601f9444a8870d6c1ae835f288607b2a22cb7f0391510e00e82870a3a07baa20c05500e907d6140827f0a3a00740fa543f86b60d746b5940f1a5150f60488220a877021c0545439807e2dfc0e3542da85a4702a1bc3fb286b116467f54338062507aa18c35b06be50be2cb809d044150b6402876900e950ae2c383d69937326c9f593f0a85316dc8e9542781f6183422254258746142422254239062202aa10c4e5017a05d2a0fc0750f471d8c3d181c68eb71d6c3d4541d86ba0d7c93f51d58af21a628d1c58d23f1330e29a81cb23aa468a64dcc9b1985506e00d80ae9a2b4704a0288049a2310548d04d0d96fe072a685c4a923f133a6045858707b1326e6858d111a1a0a2464d8ce91a2700ec92a4d11993633a401d8d0d0512072c29d8d11077a3452685c0fb01f2344c685941986b60d74a0bc10d0c4a0a1aa0ac58d0b7d500643585a6a3035004054400380060014107918104dd504e1af8359280550463e38864993708ac64d4d0f8b6e044a319c1130b6e18ca64dccc31936056c687540f8c360a02a06c33d169150262c18efaa8031db43d253fd80aa0e8a9fdc03b234f044c8d381c8a7db00fc9e24d178c2604042224d0d86b60d749f68ce91a1a342c14091df0c36344c66188a31a2d34369f68ce927fa3434687835d06b22ccc1ad833d16614fb69fd93f71a16496c6888d0d1a2e330ca04803d27da183c13693f98f9e1e1c08953f786b60d74140827f0a2a00540e853eda7da0a7468553efa7fe0c52686cd0d27f233a4a0093f70a724fba9fbccc328124fe4674803b27ee044c3c287a70395502e3078632a8130d6c1ae80f301f209fc68554078a72183c3198889911250163d581caa807180c12f5401831605f409b53f9a7f63434388871b0d32062c0be854327f134369fb835d06b21dcc18a8d0d05ea0bdc53753ff8e221c6c34c53fd8532330a9fdc18b02fa15349fcc1d1008604d29fbd3ed1a16))) (q (q (ReplayFast.packedGroup 6 0x7caa5dc3f9082152d60cf94b49beb00bc6fa54b99e2239dc14e8eb4a96f48b444a44f189e247cc42454b58e6e251442454b3820e1152100c20109e952c6a588fdf07ea3f6aa58c3f107f63fb2a57c03300e6489c45054ada54613d265bccb70d1152ae1f9914aa9533b3c1f88ecaa94f529c7ed83f91d01529e1ff83f11d0952961f98ed8a29f44ac8a783f31e25528e0828282a943105c905549f8c1e03e4137549d81f251caa4dc5150a220b5467c801d050d332601b8cc88b1f0a542c747db89c61f6a13dc52904f546f629991bca36b0abc8da4d3987e234e29f5c30325ad4cee39a933aa67f066c99f478f86861e3a8f8d3eb23e147b614e91eca3c70d7c8f14dbd8a6636f2a45c55d291551fe0ce947e8d470d6c35141df8a66077aa10c35728412bae05e8aeaa69f05149a7536f83364dba966c19d259947ee1ab91faa93314eca4c53d5868a4f52991c197264522d61ba88b4913b06c444e4893835a224a424c73710914b4e39f92d2a93300fc8e04d158a763452a4bc0870b060832a4ac5370719524e25483eaa73719dc9cd54918aba157c3904d258ac6349296fc4cf25bd523e32f82d0a91b08446b352dd8e66169496e93a487db16441f6548b8b1214f4297405f80be0642a44d4891e9a0a4c790548985560a547de5487860a07baa42d48521460ac47a7548585360a647d24d3d993607dc69e54838c3e0a12a3ac48b28e94386a4183fb07e24382a41d0cf07ea4322a40c5d90a5d51fe05b93ad25a146be39b91aea8fb02e42e3841296ef06a45bb547b813612c41f54d15807e34529c8c7390d3102fe0d080bf00f613a62749390a8f3193c34f54778b8e49529e7c19d279d51d63979148a8e7183c1365471905a1112a37c46b1a2d51b615b8282a8d70c1c09b54678c321152a32c61b0cb151762a682bb03a150fe000838ca87b06b44499237113950de16a8314a86b010404891d6a83f1e1c8d953bb85764fd29d9c2d50506007467c53538576496a914c01d03e546363b18780a2ff00ec0894dc38a9a0ae49834db78aa64a226d4c053283d36760ce917e9b170a240e84d7d833e1cdc1b591f309e135962618c2e8efb1df42084d4f817206749a980de9a67016c16a824503d9337e97a85ec996f224442f4813900e20b422284430a120f1c1ce475580ae15641d044ed8eaa204c6794201a5461a220bfc17f1b6e337c0af8d4e82ff06340bf8cdf09da36746d48201026913b66be8d65007a13b4402878909d613a41c1922908b234cca1e8dc284034ecc10044ed996e35f46b2853309da362c6dec3f1070d35f66be8d9d040206340bf94349afb32dca1b8dc30a620df42768d8b0b020de4100818d09d605fc27492291a66337c0d9860f01f20a7422b8db7026a0fd48e583b51102221c6be91990f3a1e1c1cb918d022532de9dd8dbd196d1d663ac880096bf2d842618b5ea87b03e414e8112a86f08040c6817f08b63674a1acda9026a11ac1da8d7ca86320041c453bb99be056c6a744eda776367427584e909da0f9c1f280210a461152675cceb1009504e30d8284a77708040c6817f1b5204d49d9c46b077235f29b0c6fb09e536f61178dbca3df19543784da1822616dc31a4a1b817a286a100c18d02fe080409b4c4b8332290e92484f2947b123c3fec83d0ff908069b0825d04011fe639b91ef017a17449d94201831a139c275817f09d213b41008c39189630841e38d8b14864eea100d38709d213ac9b08da1183e28f40ce8069077e0ee46d48cdf155e35946be87f90ff62004403883f23ba124c397820110aa4fde26184f284030bac1004da1a70e0efc6b28a431b160fc42ff8dbc948713a427692211b4232dc1ff8dbc947b13b40c684eb02fe13a451e8a4314920f1c6c592211b4232dc6de83ff277735941df8134a6c3139c276936108714e1e0c6817f02694d860c6817f010604d29aec06902694d5e39a85c703364bb68f4836aa4ab1ccc92492d0a48f02a43b687548fbf1ab43ef939ea4671cd41b251e9a48e1fca8d3c19f0e6e1aa4260834927ca468e9ae86d68f471e8c03c4c898c1e03e41c687fb191220028c2c383245136fe2a493069b4313a42768d998b1a0f926b5c4d1014e0654393834b26ae4bb26b3c6bf029e0cda6adc4fd071934fe39586a926c134e62c08c6f8a6631ba69ac33b053a47a2698c7410d411a8e39d86a29a5b03e4307829d022648cc1374d298ac633e2692c2452419346641987ce9a1f1acc2594d0d8a3a07ca681c58d07d133fe2cb83ea99f702241fc80a899e702242c08cf299f30b540f94cf78d6a1bba679c3f907ad33b616a828299d71e240894cc9a4aa4722662c3ff23813306389870d193f194c37747cd8cee4eea3dcc0890b020fe48c283d68d0f085c0a583308b1f00ec18c80f9041e1ee48ca87cd0f4209bc28081ca84d31a1c03782690b1e327c65c82930532332265cc03f0a763432653c0f90225327e29d803f198a349415581cb0f521e1c0af8d3108b246cc696458f8a7600fc2c78d0c993b1cdc2794c898f92219c13783450c691f2e29d803f0395163e6448cc5056234d2134c68700de32846948c9b199a09a407c82990076350464e81cb09fe140429a8d670b1e346418c93db04de07543e587b7041532766948ccd01f20a64689426981f20a6401d822f1ace089429a8d411a32) (ReplayFast.packedGroup 6 0x35946144bc997ca0cf45e455e7951e0cf454e551faa3e46b2af2c3191a59578e09781908abb15742f155e1a43a47eaaefc3a52735536607794d8abbb016cada55db830212daaeccee702b63df2ae3d5c11cfd4aee29b803d257618daa6cc25d29b137aead38deb2b7e056c79281f91e5d2a4e0a1814115252ea6ae382f305fe2ea2aebc1972b85575619e8bc6aba7395c80081f9207554562b381ee97130cf45c44bcf867a2f3aa6cc7150e1e5454116865529b1570eae19594a9b353641624cdf8e66337c27954d98e2a1c3ca8a8255044e10a407280f1269e195438a82c306064994a6c55a5ab4a2a9a93cc03924f1411e2c08583208d574655b8a9d05ea2a0aae7c5432901573654e91af1565572e81e900503f2396aae4c5650836178aae3cc0905ee2e42ae2caa5150a0bd456955c3a5f617a2a15c08b285557067e583f31f9956fe74681f91d31407e0fe81f9203d3eb60fd8facab7b015c95551dba3b6070a5bfc53b007e2dfaaddc53724a54d5629b9006a0374d54a4c4fab858a0b541614e23806201c48ed81ca9bff3eac6fb8e2303ee37fa7d5d01b03f607f47d5501b9f8e07e480d55b98a664012adbc5350a76449aadac567241956ce2b3824d241956c60199278ab5f18343078e12ab5b002c92955ab8ff646641ec55a98c1a18d2ad3ce311faa07e481455a5867a2a5aacbc33d2b2d568ea618ad6ab432a9419e8a9494871ccc52154d9866e5362808cfb503f24042acfc03d24f1567601d8de6ab3714cc09e55998ca615428f4c73523d24c4aacbc141192d565639a836aa7bb14ec9ee52f5a5ea17aa4a2c9452561564e0cf873709ea47cc98445e98e6a17a2ac8c6490d35563e324869ca6231cd42f492fb262156362668c1eab170dfc1be83c297af0d2c19e8bd6ab13043423255878d52050c26484a4a9b353641435585903a214aaa0c1492a812f6e1a5833d17b542f62a294648897112c85e5583899613caac0c72f091652b4a3a557f944a28eaabec2830a5245e2abdc1810312027c8bc52fd8b22105c1f2416da91e05b4191514589b21bb2887c19d25f93c262688a3e9dbf3c241fc9144916f3b7c88788b708020ff488952fd814e133497e557994760d345064b859d9e3b2c1f88ed8929b25344348b84944b0d2c1a28a24aaef13545bb55758b4a1b62ab9c17909f555c685290af07e2429aaacc7312ab155be05c80b7163155b602080aeaa3b54745f4556b8c5a1c940cd82fb27ca452644c9148aad316242df55679eaa41a414c8fc4aacb067c27a556386662d12ab0c5bd0a5d54be43886d2a5831cdc96040d981b213ca64fc7152a5e16ec64f85d284031cbc32e848b0401548613895210669557e1a583471439557600b8023015d506e008941aaab700e42c191bcaab31c94605555787de0ff477c555586822efa3f1c8790fc5536638f871d020a5362aa9cf9f20020a6484e5551842e027aaa7d41324561192aa6cbbb068a302aaa5c4c317c15526278833d17992f4619e8bd0aa8f3b4c86f83f3219955162b283aeaa870fcc7bf554188a212eaa9fc61b050554aea958b5506822ef2a9ec72f0e62301a739c02d005e39ca5d2c65d0cbe2e92a9dc5a517cd54e632f8b8eaa6f137422b84baaa271444a89506b852a41aaa9acc0f068a2ef2a99d0b11eaa0a74834553189863012a97c641253d541630d9504aa5b1c5438784d90de53bde77b85650785544e28985e2a5ab13442648c2682c7065c1a3951325aa058aa95c347067a2d12a94c59107d1549e047808d032154961319394a357122c08c91aaaa4709c4941952183020b9222fc38306fa117aa82d50508c9547e096950505d146ae2618143235554762648be0aa370a648505519899a4792a8bc4d902a1545632a86eeaa27065c1a38366aa070c0ca81534f8a3a148c2f1486389ca4d3c3568862aa1f13648fb521b8e3e1c5438e87190ba6486c0dc81bb2a1d544617282e302524832a87d50d05d152de396862d0b4a52dc342550d83020ce2a85c1b703760b8aa84d3e30d560d1444f86d690c7211443154818aba15ea2eec5dd2901541e3148464a94b09dc19a50bdaa0e14ba859d0e5294a434a761d0bd21660ffc761550787060dfc240550583760e0c312852eaa0709cc9a05501853a3ef2a7fc3af00c60ba2a7ec6ad028a1292225c44b24d553ee22584808237046c3ab52c1833e0d1c96054f9a69e53de5c18aea8fbf13843ef54f58e5e13d2a79c12d05d153c608c8474a9df1c3c38c86988fbf0d543ef54ed8c5a4352a71c72f15ad5216a4294e3200e0a741588fc0a9d705dc25b44f1899e0d2c27854e989b6119a3a8c7630ea14b0626692c0a9cf1cdc960488f90e2223aa72c73309e9538ea428f24a9c3135c25c54df8fae0b4aa6ec39129b7195c2a847a380621e8aa6cc10903213bee8ca8efaa9af396c72383f91bb153561f8838ea9a703ec8ab54d1807e07223d6c7ad0f415006a0087a481b345f406c54cfa2963c3c1f99126a99b065c1a588aca99721143f754c982861e549d14c9f8e2a1c3c64f54c7856234523c7c7290f1d531617b8b92a9872a9c17a8a869fe301840f94fe3a4560ba2747cfe31d1e0fcc7f84c239866122c61154c189162feaa58d4b11fe23f8c1f79002a97f019490654bd80c252f2a57c053295d1ebe44c868883cb1ebc0f254bd85b6)) (q (ReplayFast.packedGroup 6 0x22d4b4c81e11a5d09b666a85830a660e141ba8c9b195601bc697860f01f20a74b4c91b107e20fec3e88d9304da22048da8d4684db06bc3e4882d0f3a09b41378c671a2e15642ab8321265e20dc9125699853a03e46b9c03d19d51f4614e80f90c1e160c299837519360fc41fd8d831b46024c25483e7082a35cc2ac87d10632351ab4bc22b19f907862c18533070a0dd464d81af283201bc66a8d930072021c45a80fb0c1a1fec3a691950f3a0784a4b4b3989d62ce2b4ac61f050d5a4e3939294ad2314542df463388ce524c232416b8c1a03ec31940e18496483206dc0db02d60382315c72d0fe21fcc44888792bfa1a222d0c62b0b421b4a64bc72b0286132464b568f897e0f1cb46c4f326ca129a9dac33d262605049da51ab8e5e46aaa52c6b929495a2e35a924eaaeb1c9caba52f5a5ea4b420b6c34302d95a2617f92b0ad0f075405b85c911624d4406f426b8c1e0c64135471d8e2a1c74387949124055a162e492498e664924b03568392fa25e401456818e325774173567f837206d4119567d8a6614dc8b3567b8a7a59dc2df56798a6e457ab3bc51b0a2615eab3ac51f0a2e15eaa33c5210a3215ea6a0c5250a2e16fa666c1b928cd32866668ca104d2056c6a04b3185162cc2650cd41199a08ac0ad8ca0ace70d145d954fb8c9253eab38c5830b5906c60d880870e9956f60d795bcacdf0a2492d5389a7122282b36c603240522363758ed48f5b151ca0a42f1808e02ba0f2c08705e213fc27e81e504190bc60e382f10f42141c8ca820c85e31eb40e3416d85e2098c32f86ab0e4a18b40b6888d0d0905b63ea87dd02d94c3698686d4a3e7581c8f99594acd70c4c9035669816e1e2a41bc845106d599e325863b0a5d59961af85df0e41186630c926aacc7135c8d25655829a5952b1ec0412c795986403839c8f2b1e5436b565f844a359ab2ec5450b7d596e0a786bf06695966189927c86d322ac3fb8368a4cf19ac933564b91321a1230ac3810a8a592a242c6170c3218540c58484acaf0c4c12f5655829200a2b29c311027153ee39c83110d390f8e22494fb2772120c3898673030204ac29783e309754d7e9af8366aca3060c25d5347829e4d1ab27c6b70d7614bab26c449184d4b8e29b92e2ac97163429756498892305264cc22d045e3262b23c03907aa20448e05645855a3452b21c4e509c2022c2c383da90970f4c42584d287ab139427083d4a5c70e3497196418c1a1384271844089a7138426f84d2ac7f20d43d58892ac7b024c01444d38d96134ab1dc8312c6958e627184df091e58d4416883a87a71394270858107a50f5604483d4ac6f00f41c492e32c6b138427180fb0885212e8cc884aac6708bc65f56318cd649aab17c055073d58b61448cb8ac5708ac65f426d8c2609b2b14c58107b101ce0168072a6fb53949be8476ac4f1d0c94656258d9a14c42d34a51817a2942a73c19f29cd588e1ae866d0e4102b62d980ac99ff027467f56219bee391c6ec8e070a7200dc44e92370395587e3398486ac3b187c140561b8c42187439044898cde1c843108488ac33158c0f9488f911e49d230bc6170c2a1c828a4c19b0e6245241b54d198c1e0404a398d1908894bae05e92eaac2f17440ea88b0928b1cdc0cf8944ac2b19a4333852eaac316d4ab0469b8e8216c433386390d3558260cd9608ac2704840d2830b026d58460cd80b90e6a4b9e2e392e6ac1f0c2c995560d8cd61a62b05c4bd235d58269eb80deac0715ccb0156078e664f2a63fc72f05f631fca3a560587be108ab01c577241d1bb639c86ec8f7f1cb405b91fd0f7e47eab00c123026d57fe39693cb10aa215c44888790d0657f638285eeabf718e49c844538cd6121a03cc453097501de03c800100ed57de2b48720aafb1d0c27d5467836e0942a08c46728ce118299bc5c91fc71cb42f74a518ba229ecafb8242949f13941ab85d12822090a514d3d701b928862e393369403186c143485f83760474090957c8f5f1ebc1b545758b260f920b9c6b302e629442ba86470fb31c2c389869c8aeb1acc2ba8a3302e60c4c52841738d6615d4519825b0d6615d45198173149d0b3e096939b235a52fc7f141738e5a1acc50085c90d6a28a41a986a525a62854524830713d628840ea865f059e1f643eb87c310be05cc8fd4a4983460dc246ec6550de915d62ba836104bd15d63598a010aea294435988df11ba15c43898a458c8e4e422bac5750d660bfc4f545758e621acc35a8a2906a61a942188427149a291426f92b10ba21fd43f688290f3e4d2432e865f072a29249cd8a208ae315d42b8920eabf3286c53d95f790521f1299bc735266e0d92afac53b01f64fea3adc53d0a36162c917857a838706b40fc80530eb6070a625c7331895179e1e385c70e4e169426286a90bce21f43f58829094e57ce0b78410abd30dfcaf44bb5976a0d145fa554d95560d145464bd797ae5532af8c7330e52303aaf7c4c915a946d629891b4ab7314ecadc559b8b36566aaacc72f2ab154f6396953ca9c31acca7054fb8cde53ea45cc1a511714d262e89348ab1700cca4a55038ce2540aa5fc56d297d52862c894a0a6ff13849bf477d89ca1df23e8c1b30fa13bdeac58ef6abdb195416255d1aba257bcaf68be6abdf0bcc17f8b9cabdb0bdc5c555eb807a34e2af4c5650a5d35968dd83869853) (q (ReplayFast.packedGroup 6 0x261c0cc872912fa134422f891707020e0c4bf84f310a2214c411921710e22bac53d8983268e25a42fc83f90db14d86a7b898703321ca44be84d10d8600941be801907020e0c46980af116e13cc26e8853268e485c9b08968aaeb53dc4c3819912fa134422f89170b92583aa7bc97d08be245c1c083832aea0d144b4934729ee25fc215898f16ae10b446954f7930625f4268845f122e0f1ca7b9256aaeb25f4aba8431131d55d622f891716ae234caba842d12fd55d622f89170b4a172439384d107020e0c98d8983268e25a4921957488bf095422f56a386fa0e0445b897c98cf319c5a456a18e5a4b9ab4fc77710ae13ca96cd2d909e54b9e05c92e6ad3b0b740f9569b833a337ab4cc37f0706138c27284b3135d5a5e2cd85ecacb305dc9035645ac8a274439989d6ac8b1cb439789cc8da3572cae986d12b4d117e129845eab670c3c92853cf87020e0c6874869a74a1e3c4344b83a6422e0c44d5361814e17e29a8c4d91329207e40d881f1046215c9b0841088bf095c22f48b986fe0e0c259c1230905117e4c7845f132a1c9c2598a1b12fe171c1be837f07020e0c45c83c312fa59d42d285e70bde589c4c18875097a4d1c43889690db30d1436c48b9943610e222fc4b3131e234c50d897f06fa0dfc2738987078659d4a3b84bd08bd139e39e88b88967263c4698a1b12fe02e403484e7132a12cc4c1897d032a0f1c06f92f12641260643e85ee88bf191c22f44b387020e0c35984b3097a135c4be898712a7029c6ce44e7931e286c4bf85c709ca0dfc1c083830e4e254c4c1934712d20d4c355935109ce1c244c9865b0cba4e644c053518e4e4d424a9ca1b12a625fa9a8c87912fa16942f64953931e009c00f80250032179cb4144e78e4e01a450d897f0b8e13941c193512c62139c4c0830b12a60d5433287089437178450d44e78e4e0e0cb18898109c601a41c085c7279e261c27383c112fa4fdc93786a10b4a588c32d93c312a621cc43c835527c61c244b486a9268e260a9e7c0b9033a037c3bb885727494d461c083830e161c3c3a187391436261c4ca897f033a02e406f877710ae4b449e784bd0966260a50dc37f0702033421146f7a79a4d4450d418d819a1bda094c3090cda0d7417282e3031a04a4ad98720a5af0c2c96b560f8b4a337a747d4a71d1d50361a3940cab733dbc7eb82b1220556deadb82ad169156deadb8f27052e3c52adbc295055e3f0aaadc3f321c5554637486e30e415506326869e9a0710546815535860e4a9aa8fc14b2aa153d62c4858b0e4150e629d9438a9e719dca8f54c99f3a3c8414d8f4ca8e71b94374846680ff19b403f54698e721a82a2fd53517b30cf41a58bd8a88f144ca2354458fc204348d653f78e321c3c350539fab6e56e47f0536586be031404d819097830d345e04cf78e7e33da997c5690cd60eba989c4a909b94c2e26e84a908c9497eaa084dca44b3c9414a8fc0a3132f8c2458bdea11b278c17a89dea11703d48bf4add86322b741074e19a856462444e4daf8a7651126d5c6eb2cb9368e366955a9b27084412841dd828607726c5c19927ed360e2668cde96670bdc5994d47833a53d2697c1211fe11f8633b94f286870d0c131939f0fc24e5268ec22304a133f61b6825e895f164c25783ea901f0ffc4078f4702b641b2655c09708320f9a63cc4af0ae9203e1de8f4f0802203c22b83bd2139203e68e8c7919fa1004697880e8a1b03ec1bd80350a19203e07d837b006a0ec46a3850d80aa11ac655850d0a120e8c4078769001e028c0384d47a11211748464d2f99fa18341d883bd211632ae07d803500aa11ac2228cab106934761de909299fb0efc1de8e1899ab0ac46644cab8ed2029c0384c79877a425a633c29b055a0ac47a24b4996920a64155907a96933dc41498f52928f06240bd80810269222e336960e91134c2c06d4837832a029c9b94717869a18b436e4711867a4c4a2fcc141068a05a2118c4c92991078e3a2965883bb0664261923f26ca12920bed25f0cb101be6a3806f194233540be815f08ba368a0beccd502fa0d6c1ae835f1b5e0abc0f18cfd007614e411881cb0f421e9c3d588670bf236ac36691b51692251c59d8aed1b26506469780f90c1e0c640ee45f9845e319a118c1e319fa33546d782af00de328438b87110d861bc441b84571b25078e1158c6683bb077468e417d99aa05f46d1815f1a8d05f66a385f91b5e078c69794191b260a240c5817d046236ac3668cd5111220de3068836846317e463381e31a5e50646c98daf051233541188cfd007651a44454c679956056c66a488999fa0ad409b48378a7200ec444863483c720dc67e822b19aa078c6a3483784c206f441b8da31a8e057c66a4837858617e6037845d19410786068825e80df01bc6d5822d03c109b629e85f90b7d07861c28cd504d2056c6a3406f870a0d6c1ae81e11b5e09b46978c7900de186c67e83ff05020a2468a426d84da5a5c13680a1070a06f413447d181265162136ccab04da34746a383190e9d09b66a3838519aa078c050822904d1078e0ad8caa83c314cc1ba835b06be078468e942f1b060fc41368cab007222d404487fb100a1e2466a81e3055e351a0f1c5811936078c697941928bd078e3e481af0c1e03e43ce874d03c651ca2abc5431b1509b61148d472c8a33f20f0ccd504da) (ReplayFast.packedGroup 6 0x43c44d586471359111e235844701f63d92217c37d06fe0e0c21747db86fa0dfc1c08383138a4d1c26c8973134a274c1a288cf120e0fcc217d0cb08d6431a1b8c8b911f20dc44e889bb1362078c00f87db120e10bc48e89cc885f10bc47180a71349247648388cf1436249c99d83f913491f6e1be8383069621144e943719172125c0a188f906e212f43ed935b06fa0e0c4228902920f0dfc1c18ecd08d63b423edc737033212f44d984291436239c49689ab014e4dc21b8c19908be007c48e81e3125a26cc21481a306ae241c05b87db06e213723edc2eb060e1f6c4b2491d923a007a4a0c0a728fd24760f189be920f078c473490386960d1c4ec89490c9e0c4416248f9892e22e425e84dd081e274432392a0919f0dfc1c0838321ae11ac86e440f86fa0e0c20788451355103e0cc8143081e007c41281e30efa26fa207c3c70332050c39b84f310a2210c4678823081d233e1be8383137e21163238464904b117c00f81e31259103e25384a30e0211ac207477d878e0d5c57585d1017a20943be884508de128a465c3c724ad2316183836108be4abc95348c387020e0c95487b912de4d1c4db47b9832e050c0b3475d897a141445587f729991416354872b0dad0f5e1bf83831e9611ac7a4437383fa36ba0c3c1870e4109b629d94d082771ee41c0813b21be04ec1c088c302b63e2209dc26d045a230c04483f3007209b409d837306fe0e0c1eb84ff0a0a14dc29991612266454c8ae92f905721d7484c43d7918a1604461808907e600e409d8069238246f43fd88050ffe46643b7886b07ae02a48e38727032a4b9a462c13b07824572461c26d04563c141e0813a901b06b401b808926ed1e5e0d685350b024f1c0e5426d86fa0e0c232826d101a04ec012837d00320e0c23091d70a2e14941be83810a5a1bac2df87971186096c00f48c387020e0c2bf9347086213723cbc37d0702551a2bfc34b281914b6783857f221a0fe4771426d84da2034296837d219a526440287ab0ffe21ac1be90cd0f9614a40138517118643e446286591ed20a6415290730f2e42a2462c38321d20e0486f837d219a1b0c0ef90f70dd643cc9e7916e9187224c7b447cd86fa0e0c230479786160a0a296c26d06fa0e043cb852d221a526440287ab0f960aac7c4479786fa0e0c88b9499100a1eac3e582ab1f2114b6136880d127206b4294802706e60df41bf838107060a7c1558f7929123d6c7c1853b29320a1414187fb10064d1c3e682d5100e26744cd8f2d087a15643aa83cd0f2d09b67e8826d1d12056c790426d84da08947d9426d8a5a0e047f5880d0a52009c13687bb24c20c5c1428fbd06323f423aec10107121fec8cc882d0e9a0f5c1cc8d1684db0e047f5858701160e0c7f9837d1fba1494401875d07b212647fc83870a6e09b47ff480d827620344618e8901d24eb2461c80d07063fcc1c08feb0f720a2401c83f31e4203ec45ecceb071109b62998ffd1ff61bac136480dac5a1ee22bfc3f10afd1ee61be813b078244720f2c03703c915fe1ff8ef48a3f145c00c81d088ef0a9c6d7431b8b92171c0edc91b1436265a0d4c7392b1d04ee1bf837d0786180c3dc813b003e06a43a4966b2ce904ee4be87b9084a5a6445c851f0e6a0d441b0843306fe0df41e18603118659d412f813b03b6236446d88cb0b8e19942f7919d10ee21fc35287d70fee4e549198261063622bc46741db8e6a0dcc0cd93572b2a265c45e89af12b21fc43f981190cca20e43eb887908ee11d416982d10bde17ac3aa81db0c2615fc2d1880c918723e49ab88c28a5b0df41c08fdd1fd60fcc1f891971d11147e1bf837d0786180c4838025003251641bf837d0786180c3dc89a71206231400f96750276258cb13851f0a4a136c136413b82420c2c09d451f86fa0e0478396750a2e147c00c82c705e614b47618311240607444a08edf294e0ab40fc902492070df41c08e391c8a0fc41f98e55045e37523dcc37f06fa0f0c301891d06fe0df41e186030f72273439b956510ba1fdc95882eb261259d4483888505f2258c4a0866d268253ec1388bd88f730dfc1be83c30c061ee44b4842904b209544d8801f2cea4abc4818927017a1cd48fe8873243a47ec445895e92d30dfc1be83c30c0625a439a964503c6007a4b4c7b911c625a41b088e306fe0df41e1860304be286c4d8935712fb0bac09c496988be007c49385c9016e240c2f78873243a47ec8f5895e8f730dfc1be83c30c061ccc3dc9565123b007c462c1e32ce91ee6399837f06fa0f0c30188570eee21e42f785eb0b8217242e387b90852095448e47b986fa0dfc1c084391436108c48d88c50162168c2d2819d01ba1ee41ff910c922f022c2c395aa91a71c4c37744bf897e53e200fc8d3004e007c012801908525a0c4be8995122e260c26c93ce922f25a44bf898708be245c25f83c715d62094411884510a2226c37c8d8a92d3234c4be81a71329234e22f825f003e006401380252d06234c213897e91a7234caba8987033a53dc25e897d132a1cec22f89170b764d444c18aeb29f2208c4b488510d6a13cc377872f0c8e264a9a8c97d26a155d6a7b897d09b62652a7bd3ad0bfe5a8a9d6c025003202ba9b0c19d01b9263e0ce8473a75a13ca236c86108da11cc34884a492fb1b0c4be85ff1a8125f6a7b936112fa55d4217898e92fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc19c462f8bfe08ca06cc199099a029c06c45858e6a4bb2294c53d0b7d14963a091d48a3f0cdc14345178e725642237c6b5253d11b638986f088bf448c77383f72221111e8a78efd222a0fe4775442d86a61cb4216443fa1c2439486983ef21f910de3a88074886b17248ce442d8b8e218a1cbc397087e4aaa207c19f18fd0e0e88780a7054247921c0d1a326450df613882bc857320a43f583c72be64c7209dd4711101030e198833302ee1c2c9034027aa5e214a00cc13b00321f32012d5e10ee1007e1a58c968033007c012801928b1007e01380c309de22e41be848b003e270428f86552541007e361842d068a0d341a5896f1276007c0d1830d240e4a8409b82230e160ae4a86437d8186009c1be838112164a8415c82bb0272020c4738383081d10be0c08136881f0674034801f104a096c46289d72d0e25921c1c0c307020df4950865513b212f41bf438188de0df21bfc34b26b50df628f802686e312543fe83888187030c45c89bb004e269411684368187009c26d84d5018622e41be89c1133626dc00f834b081e236c2188d6b1379030e26a84db004e12f4061842f119e241c4d6899d0072050c1be801f0e56147c23783710f0a50c21bec1a50a2e00643a49207061a0742061c1a5018626b41a6834b1272007c3a4831b861a481a061c5170a4a10dc21885be804f009c06184370a2e149418d85bf0dd64a8218dc0c3004e17fc21b41db8e6a17ba013c1db0186138c013826106fa0e0c4d2848b13564a444ab8665108a269425e837d06fe26b4394831b134e15e41e18427086a01a44cb88d70172067496c431b934a26b4394831b09ba12f41be838107064d1c4b695072a11076e061843109b6350421b845f09b6030c2188d41086e26b421988d7134e0c6c39384d5133a1aa40ed84e3097a06540a1937f08d9076e05c80b703b510de1be837f0706111c21b858507f218bc770444786fe0e0c294844707e63c042358ef08c5f11ac76e458586fa0dfc1c083830b0910de1ff83f1086d14a61be837f0706446c235910888bf0d441ab845f123510de1bf838107063bb42358ef2818722e4061442d9376270439284bd07020e0c0cc842d268e25bc4cd81410d56443c46d8435264e16944de442d937612f43ae440f9336270421b89bd263610b44d740c3818626fc29489c109b6103c39789ba8a5318bc00f80c3004e09844cd87b90d8626fc294851706fa0e0449d8659069a18b48ba90d50fb70fcc87347b9861a0af2317c62f13351d7649689b68c5f030c4df8731081e27041a58027097a18bc4db84d526b626ea317c73104c218bca6682eb05f60af449d462f8d52050c1a5819706fa0e043fa87ef0f2621c4461816927461b5c07c8cd52b81103e26d89bb1242266a061c027097a0dfc1c0867b03c6007c31789c109b613644dd89b71336103c39b89af123a4d6c46d8347018624eca6c84228c5f0984237893b0c5e4a444ad462f8e560d2c1c0838304c60bb44b794cd268e1fd43f789b70f2621c435487b9053a1b5a237c64f2541111e1bf8381070644fc235912e87af0c34928402787ae009c3ae8907085e00e44678389100a1e24237867b097a136c26a89ad133a1c940a1837087af11bc3ae862f088e056c1eb80a709b613541be8381086235047478cb90866109446c88df078e3dd21ebc4db127226b41a592a107ae007c15b92508c5f0d1c1a6845f0866109426d89ad097a136c26a893111d226d44e4819502861df2237c0270eba122c27184bd06fe0e0c3ed814311f2233c4a48447068e18bc22f801f08d611bc4938259194a238c0ca96689293050c0ac80a711c610a412a89b10efa249a467c8cf120e0fcc21748f9891626921b8c6a90a52145c95083710c52196436b82891152044c3f580fb09491d7601388b90eba26ec39788f9133524b6397837d070611944e086a90c521b5c45488591b1523e64dd84bd07020e0c49089c109ba4d1c4b7834527aa1aac47c4921833212f426c89b70286247446d8429135e5a3c21a8701189626f248ec4d9136e050c25e837d0702443c05391e525421954375893b05563a3a3aec75d09b627023aec99b0eba10cc46d4903a9563c3a3aec431137a2d5c6b5845f1241009e45c8381004e1d744df84db09aa266c4e089b7120624744d783c726363b3c4de80a7086e236a48eca1b085a10ac49088db16ae26f2481c34d069624ecad9801e8ebb1d7401384db1206117c00f891d03c626ac496825b04b2275c5ab88e6923b078c4ec475d804e233c483842f07e6136c26a89ab135a267495086290c9e24e40f181a5003e4b5c4ab82ed0eb90dc61bf83831eca11ac7b34027917212f41c0838306e2009c4dd89b7268e13644b789c10d564f54394834511f31f7444f92a10c521b5a013c37106fe0e0c3ed8027120e111c317846b1d060aac736462f9d0e0aac738444786fa0e0c223846b1d0e32e4770444786fa0dfc76e8cb91d05009e01384468b0b442c2359104804f056c294802706fa0dfc1c083830c5e11ac1eb8f1d1ee614eca248289068e0a7c1418285003e16147ab462f82b614a4013837d07020e0c1eb8f771e3e32e41448347053e0a0c142801f1eb216169a38309138d111e0cc84bd06fe0e0c4678089085e00e41f983890ff620048cc882d10ce0f64b1484ff0a16161422393270c5e) (ReplayFast.packedGroup 6 0x4c420b4c9a1037606dc3f089b909c6065c0dc85270baa25c40a0831b06ae565c25e84c713861acc42789cf0cba219419090131d5608dc1178168847314644928985134206ec0dc85270baa25c41a4831b036a06dc06880a72aba3a4c11982390b76272c2f4871082d3149c18d8357037606dc3c9817502d204542f64519924a14640dd81b90a4e1754468814112d523460a081bb0372149c2ea88e912cd1466492831b036a008c0dc80170a3202dc48e88d104ba24b4290491d8a324c243f6873709be23a40db8349063608dc0dd9013047606e429385d506ae25ac190879f0cb6239a47dc8e912d5231e26689788a332494293831b046a06d40dc88c70a32247412f48e782420ba228cc4df124a06ec0db87e10a4e0c6c1ab825d0a32166c290819f26121fc43fa889102ea045417082e905d61c34389866d26b612f43788629099a2664a3a89a88a430c6c4c589790332249a28cc25d036a14640db8521037208cc07395a7111615ea463c92b11e517b617484bd16d90afe29381bb036a0afa1a4c8e704b6239c293831b069223fc48282590b921ccc46092450f8a487442c887325a2362c2f684bd11f6166c359924e8693239c0dd81b90a4e175446389710692248e1a092d312790d260db81b906924032463c8e7037606e429385d5063609644638975119a17243999245243a21ccb4b8922918f149c18d81bb036e06e40f192d3124a519c463893103aa098c805493183724144497c3411265248e473836784b20d9a473c31b036a008c0dc801711ce26140cc8929131625e42e484cd125a337a473c8e7067a248a496c59b123d248e473831b036a06dc0dc900d1f5e248c47f8141032e07dc1b187ed0fe61f7443c8929064a272c37c91fc924706e40da8faf037641040db900d063608d428c85211252097c495892303ee380c822905101ce15ec9018ea10cf6414c01b829b280d24ae47488f6924f17246c148e7837606e429385d512e2249c18d823511cd24762dd891c924f06ec0dc85270baa0c6c12e897512d61724476c4cd18950afe32a82be8bd31fcc43c87f50ef20c6c0da81b90bd223b49b741c38062070a473c92904bd149e0da80230372005c49388e7063608d40da85190a4e06e412f85bf01d608ca494c1b5004606e400b89278bfe247ea2c8232921f180cad3490d8466008c00b945891cf0964473490982f2481a476c59b014208ca473c25b0a5614640f1890f124a519c32c891f121a2424476862d069a239a48fc5190a5619640dd81b5290a231e463831b127e247c3b94925837606dca9a4923836a06dc0dc900d03f23eba490c8292691247e3df8932923b5574119434991fe0c6c0dd81b703aa54d44ae431b863609541a4491b8c0615ea487c1bb036a1ee2187c1bb036a0c3c4874919860606ec0db92a6922b048c2294913862226421c0c6470d3d0d261c0831b069210e412b831a92230504887490f8c9e0afa485c0b92c11241e19e897091f3234419e88cc91d7066caca48dfac423972456d32d04a122569bd88948fdf0bfc2c243818636095c3f78380915756fc6ec47ef8a32149c27385be870309541b3d55d2cfd0d2606685e119990cfe1e38b8286370c6c492843106910ce62dd823304ba557218dc349063624540da81b90e6e0ce449788db0e7616ec48982330142565c25e84c30de61acc49143398636245439b8197037606e41a584cf067e244c19c833312461a9464b93630142166cb3f433f863624540cb833f0142565a19fc34906362454b3f859b0b7624bc19f86ab26c50d261c081bb036a0b0c1a4831b122a065c4948735121e0d1c46f83670fea21642738925247e0d242738925099a24621a4c381063624544978197069622ac48783490fea1fb43c987dd0fde248c19c891327aa23ac14e88e68fdf0c6c48a819706921fbc43887f50fd61e4c3f887d711be0d2c0db814309921aa4456927502ce1294495829d0876222cb188911272a247a475c31b122a23e495448df863623ac48a48ab870206ec0da82c287030c6c48a88df125e0d2c46f892f0c520c6c48a8381124622ac45643818636245449488df125e18a439a833912261aac47c8380915722ac3fb932291f3134448c48ad899214121a4c31b122a0d240dd81b7115a0bac17692a7122123ae17c88ea91d313349ad48df91be0c6c12f48df91be06d40db852111d603bc90295a691bf0c6c48a81bb03721754489833b0caa243a18dc1bb036e0c6ca9a89108637078c18d88eb1256237c17b825b28ce42b218dc30d121e0c6c12d892886370c6c489826311be06ec2f2946720ed237e18d8913037606d446f88e9121e096c0f1830728ce24441318fc105563d3a474c30d11bf06ec0da88df057a243a46fc31b0682244a18dc1bb0372237c198817706661c2c18d48df837606e42958519121e17541988333125e05dc385834d240e237c47383130cb1239e0dd81b516923f62471d02d1fb207e471a48df921e18b4189892a8673053c19c48db837606e42ea48d98bb6094236ec7312c111b6e36e86f90db5235e389870d2cb20cd2467c5e12a51231600c86470e26580c9c848c3833e22e62e3858486cb1cac8d1836490c702bc02093e0908b1374a084825899e46ba3fed5af1c3a184c72747cd8ab256f23aec34516b11d460cc8197032a28d219cc1bb0372)) (q (ReplayFast.packedGroup 6 0x26160bf961b29651a762f6869c8153003400280a8925f133449749838a3a18744bfd32905d105fe0bf83c1270d25e60ea8a5092eb472401b91808ab315643ce49738c2609ba4b8c245046525be28a857a92db180c952496b85fe2f6a4aac53712a925a6992896784ae4a924b2d18508c9258e01881f91b51258601893c5244e25724afc3ff27b92576018805303f201d24adc0390719256695981f292af1534021864f03a1255614e92b6929f03e449c494ba31a45fa45ec03d11792526235893f2846345a4a0c25104bd24fe23591dc90df5014437493d8c6a142c8e7493b8042115249ccd73236109b680d826c926f1974396919c926b095c588493389862ac2498cbe109822fa2497c4c3099e30aa493c055124d24b617382e906060a12253c143078e101440d88231086104438084a6925734f468046918286138405c8691057d242633294f091af0c0446b952105ca1c2c4844929813204c4af1464d8106594a31ec64d0c7a0d9a493c46b01f6123c41d8807105a5092492c60f0a621b342c18635110246543e48adc82d70aa40b549238a6e0fec3658759071d245e1f889172931247e6b382868cdf19bc0938482923b14fc34a94649233477c9a349138e56565a486c7270b4a4f9a483c7330bdd2416034813891ff02dc45d48c18992230247dc7330b92484247cc4cd128123de22484828177179405d48f3834a04d2477c4850269017e031805e91cb15dc2b9836691c31ccc98a48d5814e4802468d0e307ea43ea466c73f23dd232e16e867891933f6414e8fb8918f032c01448c38032086466083669183050c97094cb299922fe0a181992d1922ee0ce92da8cdf12049cd866f05050006000800b0225219629a88050ffe1eac43587cb2ce20a2436194468f8f135427d817927511f0e265960e8e3f00bc03a45658aca57da00cc0192ac11c7600c96668e230064b1e46d38032593a1f1c01907c51a6e00c96548cc70064b014571803215c2310c0190d3517b600c9614815b006405645e9803255ea2eec019193d174e00c85dc8b9f006490d40bf803202fa2d8c0192915156e00c8af880f7006403d452f803249c2055c019015514ae00c85b08a4f00642e9421d80320872290c0192461146600c920e89d700648bd4485803245e2095c019025500a600c802886cf006429742b9898a171c2d287270d520ae445486d2869318842558454867307e471d43218a660e2a187d0111c0d061e0c28186840b145410242cd83360daa165c2ff11850afe26288ca83b717240ed41298e8a04a2135c29704d509ee38f871c84cf0fccb23426589d6121211dc6b32289067e0cf91f2835714ac0d542398a764d520a4c09305e101e60a48078846f199cafd42078e6e57c2064c019046a0c6c06442058a3a54120f0c4cb25b906ae338827a834f4dbc0cd87710eee48743f988b10df60daa011c3c72bf1005e18d8235002e24a4011825e802f149c0d3801682d3131ca7c40bb846a097a011c52726f2005e0dd81b90a4e175405d80170046248c4b840238046005c49480bb037606e429385d512ea0d040d5402380460d9c00b40238e660c6c2e48199002e0d8405d859b19be008c102816126e5008e0cc831b0b92166c6c14017802e2614494898b036a06e40cc890d063617242cd88c719bd005e0dd81b90a4e175405d8907002e0cf40dd81b90a4e17544b588ef099a0bcc8d74017817606ec0dc85270baa05a4011801704b6253c4b38341123224da011c169017606ec0dc85270baa25c44ae8985068224f418082be802f05a405d81bb0372149c2ea81b50046005c10381e111f224b413241e1863608d40f04207817606ec0dc85270baa24944a592d3125d05a60dc8527017606ec2ea833d068e252c48c8934817705a410380bb046e253c4748954846f06ec0dc85270baa252c0a0825904b623244b08733221e255205dc207037606e429385d5063602ec11b896704b2096c466897524f623ba11bc1bb0372149c2ea88fa8177081c0cc84df0692149c18d8357037606d40db81b90472404c18f82630176172411d823726121fd40ba82cb202e0ce40db893f0622519c81442378a4e24a44c581aba5a624fa05dc1bb036e08e4809826306920c8418f831b040e066426f8357017606ac12187c504ce05d439782370596096c80b8913126d099e3e287c302ea0b3438441ab840e0664293831b016e06ac2cd85bb040a09946c188e484cb0964290420592f2096446a41ab836a06e448640bb837606dc11c901304ca0d2418d8205040e06d401181b9002e099c05b80bb123e06dc0da8fa9035608bc749803711d222ec9234267a612487c1214239840e099c11c831b03aa24aa133c31b03aa096412d890511820504399910f11ed08e618d81d511e508de39b872f0e66262c4ea830f127d081e0b4895d06920c6c0dd81b90a4e17544b88205046e08e410388bf0d8606d40db822f11fe07548098fa92056099c13282630a3237f4073955c8a3314d418d81d5035600c40e587a10f4a1d343ce886b017601542e786630b4e47ec3e3855a84730c6c0db8e9303aa23fa11bc527063606d40dc80a10466166c2dd89a11396029c2e488e104b24ce44c24169869206ec0dc85270baa0c6c0da89250a3226144b881970472238412e89cb0b921cd438887f50fee05a405082330b36) (ReplayFast.packedGroup 6 0x81629182048d731ae48a249cd8e5a3c7a2ecc5d91399406e30d946c923b0adc48e46b78c46406a03cc6b700f147c600b83669327074c4c951ef80664e22406c37910190e0e2668382a3571cb497b45a18e5a16823adc35523551c5e3928716859f19dc16745898b121d6a890caff153a07545c5511f85560ab47b0427d828e09f283ec5830b51000e30780032bc9415686690552242447c492907ca3cf359c8c24527802e149a8ebd41708c946368c48be6925302544945181a3020d2c8c651d59602080458351cf899e2fa27b3cf67036e0b828e3c4032b0a13ca8d1d1a3238e0bec86b8ab6a38f2a7417e8be6a34729c486b8b4aa32f0f941f3851b003648328c6c34d16a54606605834716f945ee26e84ad08c945e63978c1095bb12ec22b8adca2e32b7c59e8b5116a612fc5a6516fa376169a8b0cab3296a2a7213ec01704fa0cda8a9c9d30321453e0848190a21344245eb514584ee0cca89fcbe70c5a2fa23e6c60f0f994426aa49108a26744cc5a98341177544ce19e834716852a6eaa6834b067a2a6a897c2750661445e0cb872b26bd44565598ad5154a0d2c21f510d8da6189a885c26918813d5eaaa877284fb086413e83348ebb1d7459e4bc186822f02724cb4b16b20afc5a845278a4e3d5a528c3f914a115c62b88f72979730dc3c78bca9ba739246e983f11bb539261ff83f31c9144265d9834517d143c6230810728213de67bc8466a1bb12ac23240278e52009c2794b3996721c82697c6b521b9030669781a11382030490650e98e761bca4c8c1b70e2619c44c850e78bda3bcc36f8720a1cb026c1f350e1a616119a86ec6551ee5435e17c82ff0ee514ae11b8647148a1c4c334852b1ee5432e35987209ae71c5437945178a2e35ca81cce53207207e47fd50a99f960c847eb4f299be634547134d65a15a3f540fe8e3098eb379479481f91e31188664d8c7503f233c22d4c5331aca16a228bc6210cd2145a84cc1d303de264e64d89928f2f0de43cb502d80c604d2812c95520ed408e34d84b489d7060404f84eaa0370cb40848286a02f0cdc0a38b4906650ba61ae84eb0052064408482e893a71a6c4e94a4f817a293a809c1d525d53b3e1388ecea0232a945698a950e62565a806c4c715911226244961f06cd3d2e01e8e60824f049c7a54e838ce63a0a805c5d72bb92a261ad819082ff2a240bf406380c6048c1d75009820e11927ffc33302a105ae017816a9ffb14ec0fc94ae9fe7121409b4feb80aa014c8114fdd821611927dec35d06ce19c430f95109afb2d846be8b4a8f9b0ddc3e647f9953a2acc55687f914b93e467c894a89f672b54ac98aaa85cf2accac98a9c825b19dc09682e7056a1f827c4cf8922053ea67c48f911d563b2c4aa8e6c9f230fe48b84f89a1a63dbc4aa9078966742bc75d83ff214905fe0bf877305fe2cca7c1ca8b15560bd456d4f79869211927bbc55f0cf13dce39d86ee9883185c30f82c297ab31446208bd529f22c9a7b3c67105c93d6e33893409eb306240bd81369eaf16641b34f4b889a120a7a4c44f09b93cb635e86b911c93c864ca92028d131cb43444f1f8e5e1c9462e4f1d8a6e14ecacd90089e0f024c2114efd8c2e26642324e898ac2587a4c3c35b0e42261c7444ef18e263bc277ac4830cf13bce2f686989de316643384eed8ade0d9a771c617274d3b8630b92589dbf27040f64edd8ce21c82768d25f00513b3e18193409d9b264c0f94ec385ba1c82337d1df0cdd129e26384a69d27043c0144e898d720d9a59ccb390ce60d9a06cc16f01b1286ea648a1b2a023ffa743c3f31fdd3a0e1d5856e9ce3109c9564e6faa863e32736ce6b1cf20fc473746718cea19c41b34e4f8d3612e22efc2350636177c2ed871d29dd39162c987209c73117434f4dd58d1a1a4c3904da9812a033a6c1d0ad22021a0487a4d739a2e1c4c28b4d418ad65a7269ec1d31936187c16f89ab06cd0c16182869e9a2f1924689c7390ddd3406554848b154133ae85882b11ea909f613e836699ab17b42904ccd884610e2660c131025e266a652c131025e064264fc2a91fb1325e698869f0a8a17b23cac1430d521e523b5c76b287531fe0c18189021d310e68993da985708642cc4bd98a6a14e47d34bab8e3a1a725c1c32904652d2630f828295f3096c18a4aeb96522eac4bc8c4295bb1b4c25c432f865e0882535c6b302a12946044897494375324158829921352766083802893af052c4eac1470051274e04d83ea93a314f4a0a49cf86ba04840c840c1834203040c848c998ce232478c49cd87ba1aecb28842291af09c446b49cb8e7a135c27d49c9a9860bfca6249c7834a58024e2c52f1387032412849c180c201740c849bf84aa07b24dec10d0c4a33b2092d3d1024a11524ddc537259126e614e949c936f02640c849b5856232e24d9c14b032126c61dc848682ff2a24535877305ea29ba02fc17f00bd15960bf8564925305fc49449af82fe58724d6c17f26c926ae0bf94f4935305fcaa849a782fe5a524d2c17f2cc912260bf8488933b05fca41499b82fe549a4ccc17f2c35185e0bf86168eb705fc3ad499782fe588a4cac17f29211a8e0bf86a28c3f05fc30f410782fe041a459c17f1165264e0bf9286932305fc8f8498b82fe48ba290c17f0a411a2e0bf868a930f05fc8f3472182fe1c820c8c17f0321))) (q (q (ReplayFast.packedGroup 6 0x814a0c8287136601ea20cc419061a097c098812f002e020403e83b922a539fe7918e6b1cfd3c8e68a937b26bd3a0624388f70e263ffa730cd1526f6434220cc017045a08bc09781311e46563c12f835903c610e41e09315010201f420c846123be39843b985891d023efe65c93e69cc3423c73f8e61052a057c7df558f86be094c18a86932b093c8e098812f002e08b411784652af6477c21c808100fa0ee41e0915304be0d640f184190ee61624742d3e719723a12745ca7914ee277447c8a548b132b8459a8a0f14e21efc5b145298b1214a2735ce6b1a2a3a2c730ce6102c23c8aac2c68d25d955ee23291df11911c6e38987190e362ce2544ca890505478ea488b950319454e1af8439135b063420cc58d0832454a467c58d23c626b44674e8b82b6057c7454b4597020d145a25579a9de2d24464557587e60ffc8a5556584e23b3c3898332aac357545f1510989ba359c88445938b26482a535c1ef13261ad40e98c9b03de07b476f899300360074535555f83fa4002aaeca6d067a29ba25dc6d30975555e26c8cfeaaab029c4f15551a6462a7aaa6cef907e23b9aaa4c6811e21412e2c18581209552b635688be8d071cbca56872f0d050a46aa482a905223d12aa4cf71051e41ea9a1c5190ddd019e24280669a6f4d0c5504cef897a35f24dbccef1a6d025604a89b69a4310640c84cef99de0a4c690531990a2080c98c54a98cd252a2783c08d1e0d54fe1ff953eaa8f557cabc554393c60d2c4f9553f807231baa9ac58318dd54be04b83eaaa4f195494f951129e954862998039237e46ec8e050c187be00a2275c18909d53af675e952107fa0ffc86055219d920fec7624f739ee608ec2ba516da2da3b2c8698401219d3d0e14b82af1e855446389856eaa1b13246284c978bf616cc64b550984ae52faa83c63f0ca20d9aa82c9e329ce27b2a80d361279a02dc52f54fb916207ec06f54f795662a7455884c3235d42d64cd80ae9d7b42e485a84011d7953d600b8519253d5346a6880aea9e329c45478ab90f1e2acaa68c09304361662a64c045257945be299916f071953165698aa505f629daa00c22b0589261ea0081c68a4f005c1ad89870e26149c30f8332a7472f6c9d15489803a5222a61c105050552ce26d86f48c33048c59c84890e321864af454af9dee522c1e154ab82464e6cb0f81f29ffb0fcc7fe402394c62acc55f8023159152a638986670a4d423684689f0a94f29cc3b9848b14ed087e10f82508197032c992549d932a0d9aa48c5e1019a0942738ce710785522e39085650cf1522600d815113810b8e33882e2a907544493f5471806601c2a36c5332185512e07c88bca89326a42334453a736114aa18c18304a1509608282868c6f505c23146318c6e140431852ada55a0f0a7f8d01f1f91114e5ca8ff108a5508e8d68b950902120c2b58ff0a81b042419b4ceb99d63f12a03c105050947e66b391f8a80b477c23153e7abb243429e7c20117bd4f1e23284a908cd4f16aca836b2a7a316a9d6cf2d06654e8e5df83451821424607c80fb212118562ff91f30c2a097a9c8c29920d94e2667f9364a70f46841195095a12a3e5c14c8ff8a6ff2f3419e8be8960b2e4c55381d516094dee68a95d89ddb14bc12882150ce23bb29bcc9ab0a514dde38a8250a6e7203c840537197e62c1c60194f9177d4d9628d928911b12f461a58bd09ef73dec5a5834b16cd23065b98b5311822df29b1c84309454aa62da92a8919356dc4644f7b868e0d345f44ee5a11e3f52735cf7b1dca057c7354f7b82c2056c7bd50c9997243547b19049287a432273fce7f1e3205747e9535f9ec6433c0ae8ecaa6ab00dc0e553518dca1b7c76e532984a21784aa25327acba1d2c4d544a38286128a256c467095a1192961c2ab0f953bc638c8ef0a29f14449614105820a453a741ce830a313dd633686989cdb39b4737ce6f07f20ffc7ba52ed93564bb298ed53f0c362a26084810515120a02256c4ad08a94c566d586eb288d4c4623384db240a480a2c8c5910b26262cb3b52f780864af4983854d0d3d47468e89498a1971cfc86552ed8c8e5972722c5911c8921eea94887aa5cf511cb2e52e1932e3b32873c2370a5e439a96ecf4908c947ce288944a8be31a4c8f944898be2122201bc03f006d4b6e3809362a5b31ce43784edd86ba3b72957ced109b94aae11b80189da31a6c25c809f1da121ee43d8720a55316f487352a1aa520fa41f386bb1ba94a1e3a184389e073c0c0ad8f96a4e316d4338925fa9b226a292cc72d106d486e10a921aa4af19d49944f4b80723d2a01bc037007639aa923c7130e161a628e8d1d10ea925be28e896e91073de44c5476d8eda220a30ac0170c2a49160c68438a1cf1ce4873523183720434a0b8217005148be3608992a44f0654b50521b83d20d9a907cc3506962f92902c5232d21480e233846509aa1152847d08f05560a4c7a7508fa0ee0a647b64fed9f763c6c14a8fca9fbf204c3bf4e859d0a0fcc7464fdb99724472742d1111fde32e47f7908f05323e2a22fce8108be32e4aab95529d033a147ed8fdf07ee3a027edc3ef07e63a2a742ce851fb60ff47f651f38d1a26ac38e514588ca0b0c086891f08a9253e14e894e917f130c45f492d824224b2492c297124911fe2b4847e93231c344c849838c4a260a78fc5352ce1) (ReplayFast.packedGroup 6 0x286c8ba80ed100220fc24a40f1847259ec11c822d240a03c452793a69197508c46540f1845a03c4527c289178103c6031823900f608b41178a4f04a62f045bb84d523e6341cad380f1084a366486495c69a0f4bbc0f74bc19faa32e48684a4f80c601ec2bfc315034a4b2a1d4c425255903c6ad380f1156e18b455c429b8eba15fc5e040f191c639fa072d4bf03da545402e842280c70ea418883a9047201ec804926901e247cc90280630a52062c09a40638852096400b8227045a08bc1e1806327e217c2031c0e501e20bac031829b23021d746b384dd125e293c681d1af14dd1d762bf875c8537569c94d8a6f2c1629da031d3ff248e0c2c031817d03220ccc14d809b1a050a6e14d8f7b1a0e2a6a934c3a903c649a294dd5a721f629f42678a768537569c14d94f0a4d340241138fe4a0e30d34555502d83da49fc9595009875208e403d81d3193614a47ecc3c30fb70c2c5ca429bab8e45d474283f30fb60a6c8384cd5883a108a647c34d06822f321d4c239075259ec8f980f1085201ec62dd02d0785293eae995a702c222aa1d4c2392cf60ea24e6cc5b187e2e9c5d289cd03aa293a463c9cd0e521ccc630441d818e231a1d4c07b0786323c1ac836d0752162c66a8dab087210741d28fd899ab0ea438a8c8f06de0d6411c8467061a3b8a1d4cc8f06de0d6403d83c30472481421c83a9074a33527ecd0091ef1335618394ae991f01ec1e18239044e1d2c12f835f191e3f9495981f11a824c9c3908cbda1ba1372647c25f06be08e43a584670a8a323c3899326991f097c1af807b0786005c1138fe525663f646a089aa8473139c11c4c6396960d045d945e3a04207e471342398472005c39c864710b64aac2da85bd044e178c00b830b03c633547f245e3802e08e439c864710b6006430388c5109e1364955867b0b6a1b0c03d822d045e034412a84291b32178c4c58ca118c632f46474cd5a83a49fc1268cd4a19350e4868495d8ece257211cc4e721921b9436f80170b6a541c4c9807b044e48bc7f2933b047148be32a935ea193139c8645153a35e558491750c988ce1ba4371822722a64324934929b132a52441ac842904bd454e988843904aa09648a98314a1934c4403d90c926bf09649a7c0f101ca0c5493289cea193119c37486e30b6a16f403d8017044e43241e1823906b2106c77e8018a62b122c5575311a9d2119c37486e30b6a16f403d822726224c54934929b1fca4cee1ac8994a62b005c18690c8a6231ba400b8227045a03c4a6c903727e24f846209144a3cf479c915500d899a403297dc9ed15a2298c92c8ad2a4e31c3c2b7446d8e1a11b2917cc2d26762c42626c5e902692eb60ad8f2491cf239c18a4ba5974a2eb43328c4ca44f17242e38a5e9ffb264c00c4d8fab4e2d148034d21a8f6348203cc07904fd341ead388ab168a3a1c742844d052e3eea3edc7db1db532f6a4a8537276d323e64d8d8f191e32f47fe8d06a2a70d7403d80170b7a16d437186e90ce21c84ae494810785405615582ad1f013eee706901503f23eea864c3c31fb23f92678cca1287233c281bc35d0b7a49c2095c09f0255079602981e4a067021c8f74e0583f2381225dd1f3282a12ea7f2c25f292210e27eccb9503e23b72791ca9d2bae2ad2749c99525353a167e5906d05364352196c191065a501a741c15b1e1539fe7ec93dd21a9398638a8e829c7f48bc9064b4585260ab4851441f84fe26bc1408105083e4d3a52acfd32872433a4e2d1e304bd25fe4bf9594936758c48d68314930707e48ad92a5206d1ae600b86b9066214bca1840e3a886038a4adc27513891ade35a89ae889b3f9471f81f9206508e61e183a7087105f6141811d0269038e0f78edf0d6e264a03dc017044e01ec071812f02fa11646d58239262a0c0c1eb82b701de097c9b2818300b203144a38e9284730c2c0f183112b1e03bc12f417d80f6139c0718545045a08bcb13817d05120adc1e0941508be39fa071c07b044e08b4097813109ce11948f9920504720c0c1eb9145058611344ad80e31365256e944825f010201f410e80c981924dda467c0a701b508e603d846709aa11942738131025e01a4113822d045e020403e808314aa097c11a835f04720c2c46788c90ee60ee4212939b130636647309311201202c45a2895a919f005c113822f2b1250dc91580c90052233ca8f42398106295412f823500f6139c23391f309aa11940978227045a08bc18a842523be4a24abd8d9907720f0448a898329de4c4412880f301622d144ad8238968b3decaa3857f168a06540538bb516b23a062e3969294ab020c03d84e708ce1354232812f00d2089c116822f060e078c21291df2af659ec3b983b91b32260c52a8e611f7e571a730ca0f16c6489c5ad4a559d0a26b241bc9dd106e29524d6cb67068a2cfa4c1c33306621a1c0a38e811ef125fe97d85ea92b74324ae344199e4a0abc8034239a202434473089391e3103b611c895a817f4d3c620407b883226b4181835d002e095407680e3025e0c2c05f807b0a8a260c375944728ca453c338897e930715141ae817d21e251cc791939a80f7273c1ae900908ca01ec4c1814b059e12b27ffc5450b6a156c9a849ad88320d7400b812f02620c1c12f8439010201f41dc89ac9e4718fc36f85650031106607784189367005c16184652b12)) (q (ReplayFast.packedGroup 6 0x4ae0c081890255256e275816102be399a13bc27712b51c6e74384cf09863162141c283281a0a02275cf552156057475d42e589d60b922d8c0170b622642084c2830502042493b441f883e16fe15385bf193e3c622dfc2a305423c9a20fcceb223e3f241578f1684fb020403e8028833f1c3438d418f833a28320c5c19f1b7e107c0c5839306da26a20c5cdbf0a8e107c2df858b2ad21eb4b3d920523e6063c116819f04a6062c7178cbd22d609f41df91ea9c5f0efc66692cf1bfd107e0cf818b083e29226dfcdbf00c608bc113819f0316005c0d18139026e020487085e89b7f018c524819e831f062c6df841f240a067c18091f306de018c2a385bf2ad208b40c782c29b7f08b41624c51898e314265ece8b14e1264621c82df876e108a0cfc22d0316067c6df843922d626443a591f3058a005c113825f29220d7c2f082df24522d2216fc35f22d61d2c8f982df1a7a1c842a38cbd08cd36fe4c8818b033e0b143b9967b033e360c113822f0536551c8c08f7b1ace137426680a71e15264612f818b033e16f42da822706be04e421c85e129220efc4c8944892a713344a942a7854a0a7c1538f7085230a44a9946e38e1a55ca13ec28304fa0a020c5c4e7240a47cc0d2818b06b249445bb92ef00c6151c1df93e10dc5062e31b84e72cf606949028e2f027202046df8017026e06240c58121090a530c8b586870536360c3b94e2f845a18dc1624a1f85fe0bdc50f4ddf877e04e22c4d299027202042f4441f845a107a244c10504fd107e31b83070c6e38bc1298227045e068c39f85b506b2005c0318547083e162409193e1076a12222c4ca6b077a01ea20fc8c9077e107c932927680f7166c3b98ddf0b123a2c1df903900f622aa717c30d0c6d314e96a8c5294570eac2404a25aafe289419e8a2a8c6f018c1c98637033e06944d4c7ad044e08bc00b83bf1899237e1a58c4e8dc719e446f463789ce067a0e1cf6b21d63f4c717902706f603ec0e1419f80c6067c3d683b108db10e40c6825e831f1eb4113858b076233340c18189031e0cdc4d594171de9067e0cf825e889f13345af432da35e34020cfc35f0b6a089c116801700c6151c17583bf08720ef41d88fe50bc2439c371846d0c6e50dc18a9399024207a41b3832d119204d43b98193089e26a487c819f16bb2d842458b5ca1f343ec2668b73898e2dca4d4c8c90baa44cc1008b408c6f3f941df8fab0586499493b86368dc7151c4d482dd0dc60c5273fc195014e050c97240e5972a06340724c41899a285a59cce7f21f11ba626384d118091b8e0e98c9b0dc61ba44d4899318822ce433c4b4196820cf45a7525987624e6a66ac0170762335421c424f849e07b2666c3b11999117e22f8314a39f0d749f75175802a45c6676851d19f1454e5848a7b17e90d0e55c8ab1155e2a0c547834314e1276600b89291b522762866cf6305624352864c35b04fd1c4600b94630e2141c61a39070a13752249064c539862131c629491992320a02804c27f0c460cda7e8cf2d06693e7636f8f209847308c616406780ce00a203dc48b00f53d3696f8cdf8e02337a791ce7f21f23e7414a909a9d0f543462f4e7595b6133c569488d8dd6223473a82951d653a160538a5c9cff39fc157829d20e539fe7a682971ed139ae00981d09bbf1dcc5738b7916c2496450b4d8fa5f62aca683c9eb13da27c44f086ad0e5e22fa527c6eb251d286e05389f094273b5caad90d092431d0c77949099fa232e486648df89ee26ac2df420986320822092c51d230a049244ac033007a377a0cfcb63141e2d2c0cf8b6083eb0b540fa40f1a40a47cc0784671a2e22d2a336c4cd239d14a64848aa088bf19c4473432d803214643134239a2a64632076cd670d0e0faa03dc0a71425018e11c806301da01ea0f2c2d705b20cb40c3819081e317c49d340ed8a5210cca2b407b81da018c11c807b0e8603c4327958506b20d6c14d40f180c601ec0768239044e0c443a186990cda53bc92393ff202e078c14d407b845a08bc03d80f1044e08e403180ed25ce012c15b8545002e50540f284f918990ce639688950d090796144845f1cd503c6078830d00c6089c03d823901da03c41178467045a0bac26a82890b36109421983c31b32097c11a89210672286c46f8d8f197240bc82b81e51dcd286e556920f0b8e3c8a19cc339200e3fbcb108fb51fc222743d9958a92433eac5ca48378b8e1724310cbb506962c6a078c0f10ee603b403182390b36188453c8a7d14e21cb4219834b106e094c537462180f608e403180ed23e603c42338a1b09aa08b4117859b115624842128d990c420ce665c8339205d24867bd8b6304a610941e185eb15c22d6c1ca892110f903c611c80ed00c608b4117846709aa03c45278d07084a3662683cd071b1f18847464d07855a50e48944cf1869a2b6a5a2d4391f01293e1a68ab8943713e4a5e813481e3018c11c80ed08ce48148f9807b01e126be72e81f9207d03c627c822d01e24c02310ce871fc103c612992ef1a0e05f46c78b45052e3f02076c22d00f603c411c852901d903c63108cf081db018c078807b045a03b43468743135e33c497649af8d1a1d0c31092ec81db018c0788743044e08b492394ef0d3258344cb8667228a03c492380630e8653bc4cb93ff044e405c4d7867b045a08bc5e084ef1d0a) (q (ReplayFast.packedGroup 6 0x574c6788adb15ae078455b48df89de237a4a5c0830c8e48ba46fc4cd185112ee27781a1010604d408f926527c20e4c175845d08b6152c314825d0cf62ce44a5848b13060c3415d801711de12ec5fd8ac51846313c46f84cb21f64a949c144bb802e12ec245872f139a27624c1c54b08b6117404183931672252c245867b09de49940d093e127e218a412e8659229e47dc49792c503a20304ae98ac5158e29cc557834d03c1252e33d84ef265a068493289cf026a047480d93f104ba03444c1830d0cb2453c96281d123ee030481c892f212a252a4c1c4ef265a068493289cf026a047480d811f04ba2d2414482bb002e23bc4c1892f097712ec8118b5d8126027411949838cf609740688e511ff2260c4a54b498cf64d3a59cc67b010648ba4a5cf971ca23fe4848894b00ed2cc6266954a93b323846c5958c939b215442b889110f257f434245a995a22acc2d28ad4859f0b3c4f244ab939a2c92167c9ef0b4a27ca166c4c90317133c56441258bee2662085c01903161cec11d846f04b6119421382cd04ae180c2fb91cf1dfa14ac18a82cf08aa008400e810b019e273c09883c3024a15a41d7418b84b611942338431059a006400b86030c0a17dc8e784dd2616062c255822b044a506c39085511ace16646a094a92456117a0c5c603239e17dc3028467097a119421885e505d613749859143089212ac390818b1eea477cb2d829b1f12276409595790446412c2d48a2ba1aa41b414e8f628dcb2ce46be418b85d60c5416382d92cb60a6c0c58f891672232411189d90dca28ac61794ed186127667d4844691b72d743b9458780a607e4854412587864614738812529fd14b6377951126850b362328467059a006421886030c0a17dc2a883030b0e0284112910b0a5a45122c3c2570c06006416685510bee1814213843108ce119429685868b1339b47478cb9006e4d5477387a90f0e044c07c93728b0f0c0c188846500320b0c119958928323de446d83c3026201f404089d8859b180c2328467039e006421884270c0a14b41668f73262514b694e844929ea1372166c2570032109c18183110446096c2188467097a0ad4175852d2b9a161c8c691af185e2e645888c17147e1cc4166921f2c2d161e218828920aa59e41c387fb0ffe4664435858709ba442424b90df19d241322c3c5e50d8616ac8ae452d84ae00642138605060608ac188822304b610c423382b505120bac29684471cda3ea42c386ef1ef203cc4e8967d24a5161e25e917b0662162454d40038b0e000a527d1af231916262c48a24945759f41c385a90ff6160c3e49053208226e479b49d193a24342509c0391b8d275670d83fb1c2d2746894907f20ae249489349b79c7a38dc1fc8dd08cdf4e6c33749319262132ca98493b92760faa4ccd0c9169124ce2f084389257119426c82052b12115246dc9992915232e1ba83772209223626f84e309ca30e206cc0d9221d15169d08545186d1d6e96e84668e8b01f447746e59796122c5e2878f18491b7e26784cd14810b261648b308ce71c3493844c597fe13145f1418f831e2d4a078c4d101e1185622c810e81af066c9eb80d68bfb0cc434389d48be3539c680458997ae4e8c245819d0e5e13cc428885d243a1fdc9588bb51602585c5c7432782820c9a2a2d3a1099a317a0c5ca1302572d2ca738b6081e3133456a407b89ba3d248864019803208bc11380170a8a0d6412d836f00c6151c0c585890726116c03d83010c861954b2e91f3282a26ac33c83b1025501ee2a2801904b6018c0c5845d16ee116c1c9836f0b120db41298359002e03c42da8a2b0c7e541c339801701e23e7436f85b500c6151c116822f044e0efc21c85d326a2405c141807b189a23bc1e292b51bd6166c6c78d070be2403449945f1911a3a1405380b715622a0c557875b156d16261ac95848317151412d81e3031515162ff8589003208bc113801700c6097c1c9845b0a8a19543238fff062915161af8545240a47ccab4941501e217c42f482b706060994465928911e64c9a2c4c0190bfe18da00cc019045a08bc11382c5057a193c32a85ff027202042a280172cba47ccab494150b1217a409b817b0346097c3a5936511b609422f9c7430d4116ceaaf8e568b6317b43508573175509961288c7f138501be1e08138803316c400c825b03c6292497340198b6215141168017003217f412b85bb0b6617cc2fd8431192e42f48a793a71dc63ef4132806f125605fc4db94a6803316c411380170c2a4b9c36f86e5149e1d1400c89931fc91d16372825f06be1d1230ac5b10c8e16c42a2822f044e005ca0a85890b62481409c83b90c291d1630b824d1fc916c62ff8017031627443a285b10b6a16f434e45b1831627443a2920702f64944902869f0aee50542d849d18316005c4e885b50b7a1ce434e49d183161a7c2bb941513a2097cb1383b7248927460c5822f044e005c34f87d913a204e42c48f59010201f4957412b8256120a629cf6b1fa60a6483a4a2b8c7e1b7c3728ffc8897067c2254711a8361c42497c92f18a5093e02e824e8ce719cc51548c789de231a10fc35921950316062821e872f0dec1cb493789c624da5d4c19525c92b763698adc8f2b13243ca48db837634f2348c1950d21230e46d88c28a57005c29549a99752571228bc0170a2d264656684c315a5) (ReplayFast.packedGroup 6 0xa6cad34083956e0b9c03dd3151565008e01181a104ba020c214843309760f0c12c8135023e047499693e1036a01ec18882bb12de119c2328f7908aa088c0e684d909523b4203dc543026a048408e926527e24f840da82eb08060c5411681d10cf612ac7e886950d1e1a5c2b98343002600ac14d846700f621ec1b385c11f1212f425b857d0dca04ac5158371189631ba25dc2590106068409a842927c2047c1d785110a3a146c0da83b70046047412e80d100c6088c25d82bb039a11942f48547a78e115225dc1350242047493293e108060c540e883310956004c14d83e9096e43fc76b90d11c6241442999032896f3e4485944b58a6e1d62216cea51e22249475a4321a0c63c3c7d19167214200d4af241e1817e3b9c78783fb1e1502fe05f912707fa458a05fc40107fe448a04ec9030f69020e175802303420974068804b026a4f849f89265023a0484031825504b23b7c25a82890622005c119842d11de027410b8429086607843a580bf050e0b0c3148083076e0c84a2f93a317ae20dc396890710ee21fc44887f728ea1a14958953886430b2c7c88f291fd60c842c3902081074e7cad390390b12517c9d18bd70106462225ac1a1026a04849f8926504aa3b7c12c825d0046018c08e93e100960bac18a8017046623bc101809d042e086c255829b085210cc1658f910ff2569c34a875b11c912ae3238f791a25113e1ef8844885b1954161892b08cd100e09a8121040a05f21a1c69511050b2e7eb90d31c6625848154185830a060c082901a804703bc0118138847340142989006838713345be40ab96aa46bc5bc408389160b2c6094049889e2dcc5af4023877a03bc99681a124ca273c09a811d002e047c0558259004609540f6808304ba4cb493289cf062a491ca77925b002e04d408e93e127e20bac024859b0a8e089c954864d066e47cc3d688c905362b74ad38a75068629b45378a7d0d5a131c88b4049a65a49944e78315248e496c00b813527e208cc1018d130092085c1c984848093122414d88c92b4e55745368a6f14f229c447493b514ee1aac9ba8a7c80470ef418880ef265a068409a811d002e047c0559265139e09540f68259022a4f841758083070a097401181bd0a9e012415a822d044623bc19885e9010a0f1421483b10866070c21688dd29b2136425e852d07ca1c8c2be84b5047212acab08a4f080512ae44684b7235e0664279885510ae1f5c43c84ab23fa475225bcbd50be22e2425d84b68be32fbc5c88979160512ee1a88b890cbe2f3c2e38979233a2bf43568b20896f30fc4bc8b248807417c8af8925212d08e68ae82390806206c410882310fa12dc0cc91c6896f17ac61f8a7b164912d676b90ff21ea12dc40784bb235e4dc425a94c0897712d461f8b2512f22e9a25ac5a320523db488090d9006a12d2216c25d085a517c5eb8837120e21dc43e887f0f6220a441087f703fe4ac489084cd22a61694201442d84ba3b5c87f90f5085a05747b6442d885a12de8c691af1732305c4bc8b10885b10b446391af033213cc42a88510fae208c8a9936909572e9458282d3172510b621685a515d510b62558bd30d5631720e1c1e111ba136425e94f703865694ad091af0859070e87a85f115262b0c5528a63157e070c56441e19536078425b854509762acc2688ad4896f17c45528ad1157e16a451041e1896e43da011c1a1026a047400b811f01564cb412c825524ca273c9f093f1010609741618391072610a421988ef0046089c2f486871b321eb4a8782868047021416180170156372414481ed04ba034411982032462468410b8463050e12f428e8607017e2b743a586c3004622acae581e1200e3fbc29886350eda33ea011c7f9004646bc553842d95022a349b88a9f15462a84332842c8d0f005ca529277270a47cc1b3464da01205f225dc4cd262912de2d491611f6652d42d28aa6896b03e43e641e1a39225d452887a929ae257481a41c3832e1df2041c08301de04e2060c6870535020e22e894b0342020c932839308b6097406084b7096a1aec3d681c3057627320e1c25d0f5a152c0e8842924164e1a060c45d0866252c0f08083265a068493289cf026a047480d811f0726116c12e892f01820a24327830d05761d2c00b88ef010a1a1c12a8bd71c7e070a060c94b08ba10cc49781e101064cb40d09265139e04d408e901b27e20e4c2a5825d0c9a0c4c96281d1229e4b9c06095d3097519364a5845d086624bc0f08083265a068493289cf026a047480d93f10726152c12e831503a21a54349868d25da26fc25dca770b52400c7d08299213d07864a584bb010649941c9845d08b6152c0d0825d03c24f6425a87ad130619340e889cd802e2d74477498384ba1eb42778083265a068493289cf026a047480d93f10a8a260c144830d0576005c9d188ef21fa3f4c83a90eb1ed6024c0808cc91da907864a584bb09de020c1c982eb08ba152c314825d125e273432683130d2a07444df89d903c229c45588a9d234e2ae24eccacb14f22a9c8d38ad883c3066491f885d0fee078453794cd14f9078696081e0937f4cb40d09265139e04d408f89bf2ba50786555907103c12736277892f01064cb40d09265139e04d408e901b27e2260c186801711de13bc497868727460ef487d49838106152c314825d229e1dcc96281d10182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23243e541b78b362c047938bd9078237c40189325003a52fc2b181ef19ce15ec229830904be0ef44c183428253166c5808f2717b20f046f880310ac607bc16a81b70e2a1eec2bd812904be0ef44c1c0d1264a006c4c1880501d610a43b78e7b2a5233ec7c747bb8a823e042cd8f2717b20f046f880310f7506de2cd8b011e4e2f641e08df10062158c0f782d519ce06dc2a08f810f77260c40287ab1ee256dc3e542098b360f046f88ce7046a091412682091e82160c3dd8e7b04563c9c0188bd9041646543d081cb051206dc4d688c8836f158c0db857b1e5a262a3ddc0a1078250243dd8803077a3e0429983ff142508261228f41049a08d467386011542289c1228f411cf6021c11a8f7104121eec4018e7b04aa00647d383bd116a3e02513c3c11be208ac793803118ce08bc7d38bd90b06072c91b820a8c030b54694949b003a269c34b8601254927365ec8fa500621ea440183bd13070e347c041cd94ea0ffc0e64079a3be24649a380789107176c52842e3a54a59dc17147b587f62f323d7c2ff05e62ec2384cef126811bde011825e8cb7088c1158e9e8b6f16dca0546498046595a30fc7b516c11876702900e8ae318747bf41e58c3e079228bc41f0ee50eee4eb9276863b07cc28e942483f71c4c3868993110506a638682d91331037e582937f09ce06a419e80de835307ec582937f063a4a040d486491306344a0d4cb0526fe07ec18e92810622005c0d4431d9766008c513831d17921cd4582937f0032145c1dd865f05ea23ac3f8889126ae1a145e18629084a1bd4b0595608a2f2ecc2b88bb30046289c18e8bc9032e4d5c5e184252bbe55841008bc4894b1cc417f87ae863b2ecc582937f03f616ec18e92810e62008c513819704ae579c57d82ff06d61fd43bc936f02c210c4252431d86220c7428b41a98b7a16d40d4457185fe579a0d4c5ed035112968d79560863b005c324857083f7318c19e8347167d04b612b8afe81bf04b406f9280825b2ecc1a08b4b160a4dfc00b864903f655840968d17253e4b645e4859b097a16f42da85ed063a4bd4516431da06e497c1af9121193507ee582937f17660d045a5864929662c149bf8bb306822d2c32480170b7a16d44908b0526fe2ecc1a08b4b0c9210cc00c8662825b2ecc1a089831695037e5d99561094a196caf3825d145a1cbc1a08b4b0332095c57f80b7084e2f742e8831d02c213cc4288857243a1ddc45880df03a644840fd812d279d196eab0825d145a2c149bf85bb1766095c57f865b084e2f7232dc0b70e5e06642e8831d01420584119931909e50c762e880b70e5e0d4c26f80dd0dee1dc43bb831d1046215c38493491a8e196c1ca93992311129601189cd0c522f24ab08199176605044bb897b160a4dfc51680190dea12f491f925525ea214438085c30b8a14c442191cd0c1a129426c8be0939b2c149bf8bb306822d2c32a8bc9139a55840118a2d003210e4aff88d3271a46224e6c9cd29652c161a59672960749bc9fb92e09603158c90680110a864af4a4392a48d170a3ca25458b8b161a2a575c2a912712b7604980ae95870fec8c9407380aa01ca550d0a315422a4c7e18aaf919232e2550c3bd210507368e087b70ffd06ae0da81cf039a084c0d5921a952741ec1158eb902b63d4a3dbc7b710d650241a2967094f70d341a58a6e942747044508a1294eb00f401c8e7a911322244754a739e8641ac7b04a6d882a0f0a528c6b126991f9e8ca87e6949f008c00c4941844a2502469c70d11a5198e00b866294431b9c37086172939276639886848fc340543f044bf897e57324c3c535130d27362198018937f386c70586cd1c3926de7e38681200d1f363e68c2883cb079454449ad8a2a14449d9410b84ba042a2f9c5f32a8217b24c1c3110c9e1f6236dd2430db525e62d285ea92eb0f1c97f495d8b4a4f0a4a5d5c30fea1de441494bb01b924ae495873329c524ae568872d15a5198e3318d129207160c10748e9927e3b0201bc0371e95237e32a823a82d32fac5808bb702d22fda463c70f1ae50b364638ad51586112416648c7899e130c5638449159d036e8be80da84db0fec13647c789aa11243e384fb0e2653aa462c29d293d033e2dd806280b3016406746e98dd25472441c2dd03dd05960ca80a702c921fe69b8a8090f70e4c02544bf897e20de54a8abf14c653e456444bf928a2a3452d8a9f097e2a8a40dcfb122dd1fe63fc93bd1e051fe67b48ed302ba43ca35bc7390f5a1adc68947e1a19a3f2a3efce071bee391c6f6943d1cb91f3646f8c508cf3323c4d6461d82b63ba22b4cdcd101e386a23dc47b0ad2187433c452d8f5a14b23dad35b16951eb638787150ddd04de08e81368dff1bfc34242e185c2495c9a0477d8aa23bca3b6c6b50eb71cf437747598fc24f441d7459580a603ba197cdd3136d061e9518688813302640c38595065d1c8e2c185868dcb455477f840122ad04f678e813c8d77026c1f445b38b6642fa343c24d1d8517c614e91008b833b945e04589860e4cac386920686530ca424445878a6216b48dd91b0804703ac0114573a7223f2a0e1c57309a2070a2b9cb67099e2d82077d47100665142011c0ef004604e225dc1f7205d008e07780228963423c9128ee489570d043ef44038962439204ec09d2a9a0b9eaba83f9222106864628d128257) (ReplayFast.packedGroup 6 0x3c1421a8eef076a0e6c6ec44358a6204040d9837b28de25242358835106220b474c8d190f12220416391d32b5237642cf8db70a1d0aa61548435069f0d3c8c8443588ba3c443668ed685530aa48c7439b944e3b5a154c3db1dfe0e6c746834f08ba39dc7888f0501f614c4306846b088a20b444095a9055229d4763434f87b6166c231834f1ced0f6e1cd8e8d08ae116c73b8f0b1e221b2c29883bf1bb200bc1ed8a7502710f6e7888e771d6a52e459c439b9cee0ec477785350b360d3c78882b111261e843d387a5100e219c43585891dfe115c7858f050d96472c318850b0a12182c304867f0b4e0ec47778cb1196a46742e38353077e37621a9c05507410d3e22e845b1e161b941df8f051bb2133449342e78c1e184c788845b1dfd069e17383f107f20d3c77381a7110e39dc1a9845d1e210d4e449858908ae3bfa1a7c0f70056221c17383f1069e3df41ed839b2252434488e853503961e9443585812c4a1b343d388671ac635848dc86310c16182433f8225233a0d4c82b439b85ce0fc444381a7069e03dc0158f7d07b614d41cd40f785ce0fc41a7888701ee10367be83db8556434207bc2e707e2221c1a780f72252069c29a8f7d00760e6e0e587a90f0e45fc07d8459223103de07582e707e20d3c44381a707363df471d88930f42465405780850122415c4818317287a08d4046808f0f4a21ac3d4878723320ac43148ca10a6a06f42c084652116474c07b80f920fe08149159417081a10d40c8819308fa0f6c24b84dd0d86169c16285e519f911f6205942108721f942f293d50b4d10d616b9400881b1194a3184f9240642d423e939a873703a47be862907361834307911920fe50d4ab69057010a224c3d0919512060c5ca0b922b060650021cdc8930f4e219c8dc90d0869f069c44382e707360d3c22e84570252456422e83bf1cba0ec489c8a13055644021a7c3bf01d60b9c44381a707361c7c1d8879711261e9443587a710ce011c22e85810f761b348dc96250a12182c30482b111261e9c43386310cfe1a043f487a90ece1e1c3d08807007606f400080af012210341a78c8b190e10d43ef440d9af635e45a2905a86a71724a1e434f80e20e8c1d0840d26ae24dc1a9834e8f77115c87647979146221a38fc3b10e3e0efc6f6471f910e069c1cd8f8505ce00c402a84571f2618342358b010f42470c7b6439b9f32069c22e915f0736115c8a8439b910e0b9c46583cb0c1a03ec158803b035a0de444987970f4220b43a6844507360ec489841a785ce0fd48ad888705ce0fd47cf803b07f23c2c1f89123037a069c8b2845b077e0ec48aa8e57226a03ec2358a1300aa204c1449553054a1d8430d90bf0e3e01c4ae980d128c633b20d3c62908c60b9c1fa8f9f07e2448c1df82e707ea221c01d8b210a6a0ac459c909d037a395c0d3800b00a601549fd903b226a488c3dd41a785ce0fd4443853507f23c2c1588e5700762c8459c909d021a18941f89123008e06f44c387bb2abe574c0fc82d5050e0894468831720c21f9c71181a72879261e29a82b101d600ec6d98db50b0207243d388670c6a18c430586090cfe02bc0489061130e2d1621a943c96430b9c1fa86cd21f5221e44382e707ea2c848004b3981f2183c6d04b2187ea0fe41158f0a9603201c416839f078e1102443c2e707f20fc44438b011fc11f9e93087e7069d2c1617383f107f22c061158ee680070abc0014afb856a48aa513c0fb055e50a48da488785ce11744438457077e0ec46f68e4b1ca6397472080fb08d6204c44091b51c61221e17383f9110e289c1158f2494eb0ad492d4a5181d6506a513c3f9110e117422b83b104563fec7fa90071fce284c1578fd4942703ec017846b1fbe044a443ce8d077e115c1d88dd91dfe39dc7828eef01f611ac409877f2cde474a173c8871df210048a3859b05ce3e2c1df8e4708ae0ec489e91410a1a44b2443c88704563fbc7c5911119720aac87148638246266c43148879f164504509845d08ae221c8a64a13a28e057c87149cda32a0c5c10748cbac7e46a2443d13d21c603ec30682af236a2204443882d0f0e11148e9846b1c8e0ed489645898f5200ec158941e8777005c1dd41a983461622070c7190351017602e80e0806f0e1401b40c7818e58122edc147225d06160bb818487330de446540c58bb603121cbc399072d260e144957a92b74ac49e24277802e3bb20ddc1bb04ed0b96a8582e486b70d6c80b489b8e763dca431c02310c503b68cf80ec8f77557c85f478d802e4eb20dcc1b92435180615495ba81df14ccad680ee89f71354abe44eb82de443a25dc1a509aa13ea229c0b902860f1c0b2878d1046210c208870111350d0e0a08ba8861329ec555834714f9089e4ad84eb1d8a056c7ae42098c9615dc34f41cd89763f820dbc1b70e6a1cac61a41b797ca1c9c5f441299f4a073479383c11be204a40e68f27036e2d120e6c1b71f02293c7d3853304463d041158e7b039a3dc2094c1f903fa3ccc0948f60836f0ef47d241298252095c1a141298ac607bc16a8aa102523e9c2fd822704120c247a041298ac607bc16a8aa1264a006c7b88603041206dc09483190a2608847a0434399ce09341228f4104120c5c3008aa106130c647b842098412293c7d342098ac6166c10481ef16020b540db85411f023c9c1e08df1139a)) (q (ReplayFast.packedGroup 6 0x14c405d802d006a00bc07c8289260611f41db87c913720b1c1de8543005e03e40d983b307320e2a23ec0f90cf616dc0894399805e0e643b2878502250ece4aa8eca871701141c5439981a209749528feb00e10e2e057941b010a024cb0c83991fd61d3209dc22b1dad03be20a920a81ab03e41ff8938806b02ec01a822d005a0aec06a8e5f1c6603bc09d8e09063223143e78833100626ec71e84571c9a3954a378e430766396a09dc22d006a0354719802d04524afa077c22d006a0354719802d02be396206ac03501aa08ac6eb40d581aa00d471880d5006a03bc71684571c56153c15d8e350a6202ec14483b31c5251bc4a4846b105a37f468c8881058e502c93f867b12cd03be15d803501aa38d405d802d12aa389a06ac02d01aa056c11580bb124a00d41118dca81ab0aec01a802d02b6184a05dc035045a00b415a82bb051204ec2c380bb1c1626fc1de8aa10a62383401e86f3071a4aec06a87ff0cf6142c3fe886b237a45bc0ef86cf0bca1b9470840bb82760ef405d802d056a41b4115838a817700b401782b505762a842c385310276150c14482eb070a0e34400883f0b4e02ec077856120e6124c33d847c81df348c693802f0a620e34400883f0ff6201c8378055073e4ff42e685090aaa248cacf80d50d8e1b1465b8861091e2164077819509e502ee01682b505762a8401785870a620e343fd882d0b4e509c3ff886b1002219c403813b05121b3495d80d50cf6142c284867d27fa421c05d8eaf22de077c56185e5210a4224372d6771a1502ee1ff80ba8cfb0edc09d45a782760edc15a82bb154200b401785870a620e3440287890512474c07792c7000203cc372867d056a00b4017828905762a842c3853101de4b1c1c688050f1200048e980f30dca348c27183ff05ce169a372c0d108d20ad415d8aa1005a161c298838d0ff6201c1c282890d9a057c0ad80d50a12181c1158eb11d663abc22a83a109aa102c353c10b087119fe2548cfe8b0f00b411682b50cfd04ee15a822d21421b9435382b505762a8401a802d0b0e115c1d886ff1c261ff470a8e0f01f646d4235813a8dff161c3538457056a0aec55086e5005a289c8494587856a0aec55086e50d9a00b4144907f00461bfc75a83ff0b0d1bfe83f8aa10d9a011411490430e462b7458246f38d9a37342b485868dcb0ad483b46a7856a41dc15a86a700591b3e4ea8e0c8d4f057c84e467f84560f2233ec22b1d5519de0178b388c2708ac6ee45cb8632022c48145ad8b5a057c0ad8f0c8b5b3b640ae90fc87930f2483c45a7844641022cfd0fb22ca1b348b1459b863241922c4c58902be057476b45899d0643ea2accd1d04bd11c6298853721a50f46550944b21a902ee3668531127900d61df822b044615641e8803524760ad47558955005900d611683d10ab201a401682b508e200d44aa90d2806b00b415a822d00d215641e88471006a0a2405d9049116a20143c48ca6817700b407c8035045a008c15a82bb051202ec1ff830d02261dfc8ca9497046a500c4e840bb8a62008c016803505120c34089877f0f0646544359497017646fa238c03520da41e4820880f116a1d3c39187fb100a055c9ea91950ede1f94a4b943b0ef245da1e8c559005a0ad4144847107a224940ad83c11d690f46366815b1d460f4474e45878b36142c2c34471845a00b42388559045a00b415a815b23063adc01e95e48ab30ad4116802d05760a2454981b301f2156425a80f902b63bac01e81130a66324a2accedb21aa440c8298035116a021c1ba87fb100a1d343c480008a1f056c77544b582b63c4a238c15b1d4d0f4629b803d16710f260ad8eb68717056c7564003924a000c88940d5896a5252016c02d045a03547d140ff84463cfa06ac22d057603541de810a81ab0c4401680d5078237ba06ac02d0a864a94798857b0ac23e1c02b83770aa659dc15d8129056a3d4430781b319ca33847cd828907920ef47bf85372b1600ccad887fb100219f433f88070f3a219c1d083a30c6a172c23886a70716218405c8829082208ac1e88e790e9a035407f929687933e1c7b783c9077a3dfa1e4c05706ee04a430781b31f3614dcac589490ff620047ca88070f3a219c1d083c90c6a102c7c686cf07ca12a47d0402d857604a4144802d0d9a156428785890b3714c431a92b91169162611582bb025200b415a8e65124a398a287c50f0b1200b415d81290446249479c4589857604a40168925077a088c79e450f856a143a2acc22b057604a401686cd0a620ad4285860f1cca203c2d6886d100622d4287cf47077a3d3a18fc543123500b6115802d02cf0f047b6402d805a03f67b183bd1ed902a61bb8558805b39a41118f371bca00b415d8129056a3d143078289124602a418f80870a620ffc8f780d50a620ffc2c1802d114246f463787fb0d8e059c8ca8791292d02a67348de5005a0aec09482b51e8a183c6638ccb05120ffc49188b50ff620143e4876f04de03f405480ff01a6035499a447d821615ea16dc2db1dbd1116a6f87c0886b21cc1edd21d0faa47821aec35d0cee22ca1dac6f90dfd0e6e28e950303e50d3e1b3851913561bca173c0870a660dd42c1815702a600b48de8c6f114247bc39387fb01a64654a4b85c90bde21f40ba80f500a206c2154c3db1dfe0aa475a82e7069e117473b8f112972) (ReplayFast.packedGroup 6 0x1642287c0d31c89142e06992a08a13034c97044ff81a643c2276c0d31dc113a60698ecc896b034c6ea449381a63b7a23ec0d3138111c6069898480bf034c02f442d81a615921f6c0d312510f4606989a68793034c4ce43b381a6266a1ccc0d30c2d0e2e06984e886f3034c8c5437781a62652083c0d3020d0dd6069898a86c7034c390419181a606421afc01904650d669d484492bb50d4e4858aac867f22f48674321899e06649d292190bf1025606980950441042608485d4863f066c2e380b9129623aa161c295052e04a215dc0d3198255b215ac195032e0a2e0118a2c84f71904329836684df2f1c5b28c3084d72ae45418a8f02da29c2134c66d17c5083e3148cf683df46846b341d78e8e12ea0e3c0b9016e18820b3c02d135a074207ec5fb01a61bac29f820e81f30b0c01682c081a300b49834073806e03f2031c53307e2513444e4037806e059c6f24037806e3dbc29980731cd20ffc45087ff10d620143b787fb232a018c78c803301a2088c79b9497237e50ecb3880b70b921c9c8cd824281a300dc7b7853300e639a41ff88a10ffe21ac3fd8807232a018c78c8375198e332c0d78f6d01a2088c79b8583292e46fca049671076e075c2e486ab0e4e3d943ce919d0cc24772068c053006e3dbc299807301f239a2039c06304563c62031cf6d037a01a4a1c81fd18ea3d542b1966d0ac6018c65c82d51a520a240f7801d135a095c12689990d2e4a92031c1bd155d00de7b683c1077a3d8c1168f190a7608bc01b8e690bf6018c7aa8de503fa071c3d4876700320edc06880731ec9083e6d5967b2ad2162a0ecc29f05160a8478a41b5876a1b520d9c4c7067d05664db8ffa8297034c0ac829b0366359c38a833702960fb4199870f0e32005c7bd9379077a08cc45b854309ba10cc12f82050a5d056614d81b30e2a0cdc0c1817706661c640da85150aee544c5448159049a4caa0dac3bd053606cc6b387150666005c075825f0a5e498c1db866f12c906ce10882190ab906c611980eb04bd05661e085f5062a008c09088f3087105568fc8232822f175c49941038562330a07fc379011213b2069c0d3077e4fc207cc3ff2859034e06980ff045603e465940ff81a609a407ccd4b02b6336a069c35906be180c37b40bb8dc21b9c4c940878ac6520a03bc66f23cd00d6016925a801b00b495e802b002a532492d92f9001a338c6f78f7f1cf20dd47b7815502c205647d0803501a6088c3018f3f1f36013409494950ff6201c05d8f3100a606c403b8086817700b492d800d1efe532473c8603257a00ac6718f6f02c23e840268129292a1fec3e482231e7e0044b0c8d29058e09ac7a840779e7e3dbc6728ce123ba24fc23481171f2a0d240ba879910fa040c2f5826106320a5cab1404d8a8600b40da869500ed00d600680ff001a00b4a648e791ede05847d0925b25f237bc67192bd005600540098543009a3cc401a8087876e3e1a01ac08704063dbc7bf8ce3017647bc27f85370ed604a418c80351ea102ee6718e6f095e180c2c88f9b28f60fa4a498337082e3e544c5894912de0a147a8404d805a4af40088543036a158c6a0932512d20954129824d0a42551a006c02d257a00aca64925b001a098402686291f120a741378570809b00b4a64804d005a53242d692f927e2150c0da86950c0601de962827b2cee2882006c02d299200341e4802d25f24fc495e80152992150c2d68035009b12d4881403581c2186c48e901b28261b9c37087210b9e3c82006c02d257a005400894c924b6150c97c803502b615c415783c91bb6562c29b91710ff6494c9639195001a3c048ef922b0c4a0b5c18b82231d4e359c10784550afa3a24a794035805a4af401580150022532492d92f905d60f247198d531aa2434c76c847122e20dd4ac5815702a640ac3fd81af00a6165405180d30e9a180c07a811101f605d487787f510fa477c1b185eb23d62d52016c1b3077a00b40ec804d045a08ac2b8402d80ee00b401a802f01760a2429b8b39051200b405d8035005e03e49fc804d00ee00b405d8345118909be29b8c8883b30a2401680bb03b201da0d9c22b051200b405d8077036607662988035005e01343668b388367013411682b50576088c19041138f66172a06ac9e104ba2a5a03bc02d00ee013415d80d5077a06ca06ac11301a906ce115850e822708ac016804d056a0aec111815b0859035603b802d006a00bc05d80f9045a0aec144912b02261dfc1d8913b06ee0154111822b20ce06c47894077809a00b401a802f017603e411682bb05120e1403b9253117a044c28084fd0efe201c3e4826f0632419c1148447234234442058353227501de01680bb051214cc95b404d845a0aec026910300ee435401682b5051208ac76d83ff07a101de1d882bb009a00b401a802f017603e40d9828921b60ddc02a81130efe1d341de82230456414c0438ed6809b0e64144802d017600d41c5822d08e20ecc06a802f01f206cc868847d26061f244dc91d30a8600bc3c087850ec601340518603063e4a942b090c71fd60ddc3ab404d858e01dc03881d9009a586481043b3873208b415a82bb1f110e6611683bd21fe0ef40168035005e02ec07c822d05760a24298839923a62ce43bf86cb0b3e20b422b90ed28de0ec486c4399877a43d21c5c22d071608ac76c438b8276))) (q (q (ReplayFast.packedGroup 6 0x2b41318045045200e427284e109c6067c221844104df002c280944f073d067e11480ad04c6011401c84e509c620bc41887531002356c1ce40fd815a098c001819f08b2365428386f2815b03f40cf80ad09f213dc1148385082a31e4216861684c735d41148cd1015a01142128433003235fcb1c83ff0e3e35c20cfc0fd015a1394271842508660064246871f06b2304a07ec04501fa0ff40cf83d523321fec11480390711067e07e80450d0e361a07ec0ad09aa0114114819f07e60ffc6c6800301fa36220cfc0ad09ca13842128c14815b02b41fa8044815b139426f819f182e138c61089a109a612f400186290e0e1c0c37e85030902106c1d68459268e46b45e38b9909b230c41a286d7113e229c3ee887904de1754101826316c2195c321864f06ce1b4c61785991fc602b4616448189a6000c22c819f0901140e26f819f09ca305c26984a9082a120626f84e3096630820cfc045014e08a41ff800309c6137c01180170a06292c00c83a509020f746dd853f033d140e27284df182e029c52344d38046140c00c84d28a07011411483ff0a0618c4b1b815d0a6e365a318c0370451140e022815b02c23362269c04519ca05746dc43fd845201141f983fd1b0d1206114804507e60ffc00c8d8c86b313942708481082a30543e3870d06b1120624086e309051236114804507fe0ff46dc43f589c2137c61380a7004629321acc70b06b108a602286cf045201121e9d6391ae1099e3658507101658ec6ca42298006117422d822919b20584039422982ba3694b1c8d96808b011464a40e98d6e123c27e9661107501160228cad09a62002022c045194600f40748caf0a0632ec9f68c9881d30114651803d0006116465496351062200465a80fd197614cc1c640458006116c6549639195900ce63c84f706c5000e00183bd04ce32d4001804508ae000c1de8a4f0cfa36ec6d38db5006636241d88d7b0a0e1c3c645404580060ef4527867d008a36ec66e8d9b144e3532022c003077a366c001867d2c8220b444083bf0cfa293c6468c69236a31da001c00308cd00ce1fa884a8007008c33e80331abe333c0748a4f1ad21d142468cf5008a08a40578d1b1a86021404983d300061b341578819102a34ac3de8867120618c418b868115f634ea246c67d0066357c66784e309be224c3d48841091d0f4e04980910da903a60198ccf0cfa00cc6ae9641105a22045278d69236a350a019c7450cfa03a42468c830066335c1e992e3137636543fd84a9100e488436584151ae91486019803d18d1123607487450e421c8c63e8c690cfa00f464584e309be26ec9718801190220fc2548d0b091a48843408c71084e1482391c7230cf91c8633e8723149e3234390803f045631b235bc4e509c6137c247883b107e201c40086b687a7293c6d68cd71b0a00f439040e9949e0f4c6d6874501d2335c01e87210e2236121e9c757149e33943b18cd307a620446de47638e1e1d123abc67d09c6137c51e89ba8e8b099c33e8ca3195a32d439183c118c91c8e27184df147a562a390c3d310225352387c0e70e211b3e667815b1a8514de27084e309be5934610450789ca138c2834267949e099c3678d69007214dc6bf8a4f0cfa52546dd87fb0782201c39046cf949e0ef46dd426784ce0ec41de83bf09ca138c6bd8c8b00aa0e7c405883f0e89099e27284e30eae0f041db82671abe31ec6ab850780aa0e7c40584d3907e1c8a133c757076e19f429884e109be00e438783ff0d9e099c400884d0a0e35bc38f84d3084a35dc2548c268a0f00e436787ff10d61fec403867d0a62099c1ff870f0eae0f0427284e3073a1b2c2838c7d237a47143618c850e3e109498947578cfa14c427284e109c6137c6b180390e1e14dc1ff86cf04ce35ec3fd87ff1b12201c435839d0a0e47146da84a90e3e109461347459b4e1c8e27184df091d1c863658c8c8e3f139427084e32c92304a29bc70f0cfa14dc1338039149e139427083b7292a20046dd8d89109a0ffc26984151b6a12a460a470f8cfa00e49718a4f1b3e1b3c3fd88070dfe35c41db8d9a8dff1b2c379cd9b07823202372cc3b0892223236acd1b2c86356235bd43f073d067e0cf93b88d0f05846a2467d8cfa3714b19812902b6355233ec6b70d0e36441d88d6d0cfa34241158cbf00721b3c3ff83ff0a66344468f87b71aa91a1e33e8d090d0e35b429982672c551ade6c086b709ca138c02a839f101620fc26f848f1b611b3e2998cc48cfb1a1c6b68b7f0cf91b2e27284e32c5d0f4e1f883d28cfb1a1c6b6867d1aa91b1e1528d148d6f32441e08dc08d0f0ef46e0467da58604a2214c4290031111622288b086eb50dc12683748cc3004400d87448ca7066c5144621824626c490a4619832a1e5230bc425076e0ee462d4613aa0655944618ece894b066c25245fb8e4e4cca2fcc47d09d117d65b6856f069d175e76e89988bab050419141cd839a42da2e7d00503ee40f22e6ce8d175a3f52069c0d310c50b6e06982da869f034c1a7404d81a601322e5c0d3194916de0699424863b034c18e45ad81a633022d3c0d31441167e0698b028b2b034c35b41e581a60792194c0d30651164606986868913034c244458b81a63a4a2c3c0d3213515f60698d208ae3034c30c456581a6522a2aac0d3280d14ee0699488820b034c082452181a6) (ReplayFast.packedGroup 6 0x184ca9146b7a5e24f32325ca99156e16ec56b86b7155209644f888f90c951ade0a0833d0d6e008c4f846b789de16ec49586b68b7709744f8825b15521cdc2dd8a99067a050435bd10f156d16ee12d8aa90e6e16ec12e89f108de1ad432a90e90ee613641a38acd156e1a9e0a1910e8ceb14ec92e46138cea184a351c6b309b22332343c7292b0519f656b8adb15520d2c0cb8ab709a2169432bd2db2671192e1298a66887b18a4a004397887a0e5a2fdcb6d08b2234a2c7c2e72b690a7e9ea8bb2841b008404889c2827b16942fd40f7877e00de07382bb01ee00dc65c80e7283655b4042801901ee518c38882bb006e42e4048905924e608347bf803b21a6163c8408625027a434c22c815f224904f60de813d2802072c14289cd0f4108367bf803b223646cc07d877f188646540fb820d2062449c11a9324806f039c00c829f054a00dc7bf429f89be0aac85740f781ce55b404882bb0e2206f405080f7208e137c01d865705120aac158829f214e4114858828f214a245c2c991bd0c9631ba32bccb901ce0aec07b83c1216d0a7e07b80e700320aec388957081ef0f0407b853501ce55b40488711053e345432b803b03961e843d2919510d6415c888946121a1195e68a8f7c853f0a9414f8f6c81ef039c3888041078203da325c2b50e4e1e5201bc2a5053e00da318d24d25a1185e14d82110465185646084f3235e21445a88b591086561a282c741250d0dde2a183770af50da639583690a09165e0a0939c8afb46842cb857c85cb3bc41724517858a360c34f8516851f01ccab382a5051e3ee2307c043027101960328d288bab26b495241fd837a07f41758d65077a175415280728bab32e4713459b936a01ca2c9c1a308663d6498e453b80fa02044eb42a38bd64a2c467427384e603e20f3c59b220106ae0f381aa85430a8c15081288a6f10cc9f4452f920a38841e090ba8a570b341e14033884a00ca293c03f1129149601e803b1be914860d293e08a3f1b041bb450f8e7208ea283c2110c91140e01d945300e914060d39162800b0a24002841e89fb0dbc3a544f7aba652f42d942ad85560ab4094442d86ee10b41e144e1a11a287c27044e5805a4af20f9c53b03e5138e10a825e89c327c451c82f31445137e4828de307823d7a269c24d2bb91316307829d2b3d123639b872922f1120637086e706c511ee90e961688e7122cb0341b58e4e11cc44881b50d0a229c382922c88e71c9c43b88a52619110e39880b90ca51106217851f058110be0bb842e887f0b143b9443383460484a35432590a2215c3ee8777272e0c9206dc0db1a8d0b2e219843f044a08bc30182cb0e82097415d83c307221a640a494a8886710fc12d822b044a17dc301843305961d0412e8647073212d421384310b26005ca0d946305760f0c023845b08ba408c49790fb06120a6cae98ced0bf910fe3018d3124de17dc334822f0d3e0b2c12e801708820f0c020843e8883180c34f8d310cd249bc2fb822f04ba005c023843fa9a21c72065c423031a032a219c6030853193c188869e87fb1cc432943f58d4624b21e8c6550d4d0b36302822b0762097405085f705960ee41db842708620ff400c941b28c6096ca84843304ae08941759265060610a41e880f9059a12f432a83f52b4e4e8c5eb8a252ab206640e3847287eb2a6c808950526b62a7c9d88aaa859b097416583b9076e0ec4213843107fa0064a0d9463045617dc302825b2a1210cc181822524ca10a41e880f90caa0ee41db83b108620ff412e822b044a096ca8482cb084e0064a0d94630bee1814219926508520c0c14482cd2b4e574c06f84cd17ad0b3654d90fb0a8a1184484847b059a0fd42459114885310a4198443385d60c54090875901c20f241fa83630d6a1afc49784dd2ba653dc184843e88530adc08543fd877204e21d5c3d101f10b2e218842707620ee42fb8603045e1d0412e941b28c60894115825b2a124cbc29583f506c61494327864b07fa0eac4228d670536569c16581a729e10ff600b85270da60a6c26e892f2b4e29521fac50f01dd0f5630a80f887a700c4ace426f8d5209ba1d6c6df1e12294a1cfd55d068e0d04546439da3763c7a1c4c02104f208821acc99324190c6e8be960685cf08d418d852e8007000c173426f80064a5a133c0032339098e00193e28453000c3c54175800605d20cfc0030ebd03a6001879e815b11f40f9404592621312002c1e51191000e00283b70006369a002c003000a35d2001c00301d200f427184df091e20fc400838d0a6602b4022822b045e3412056c0ad000703a40028003033e355c22d83d2833f0ec41db8d6281fb068c9f040e9800a33441db8cdc815b138c26f8a3d27d900160028da7015a139427184df01d102b60568d63000b067c1e080051b5a141c6464005800a139427084df003210a421986e4800b067c00280fc833f0f04056819f1abe141c63d419f800a14cc0cf83fb070e1fec40386ff0a6e109438f419f800a000c290838d0ff6201c3658c8108b2321207ec045045e367a056c3bf0006001422d8d950a0e3202002c43b015a001466b83bf04ce320a002c0ad000a357a056c4e309be02b4417883d091d02b60029635199e0ef466e400589ca138427180ad08861104002826e815b1394271882f10621d4c400839d073e13f4a1f404581fa)) (q (ReplayFast.packedGroup 6 0x169497a43698b4a132c97a42df8426270a12ac34b06d1088606682de83632e841798bf280cf01bc026c53f0d2a008c0268603254a019c0d882b7061a15eca4084590ac2097c1108265048e084c1e0926502a908860118081128e250443d41b18c061a5429f94810d2a180c96280670d2a180c00b96770b4d019e34a853f0c0615ec2b09481254a01340118017078206c448e92c5061a4994996825f22d22504128887b042623bc0338155034a114427e851e836314fc3018695290215ec2af865507824a7495283bd00461184932932d0362068c05741b184be2dec3904155802e019c242810e81d71cbc34292a309e5032e4ec8899170d0136301802d27ea4cb434a804d0a7e008c95295cf0ab1013601693f5265a4d4c34a80fd04b647ac0d1804d2b9e25bc9628f77015f087c27f40878b8e484499040618a4a3c6a02ec54300ba0b1402e80cb293603e202ec53d11a61eb406585430a2a144c030808700ba4c9400d8603044206c2043c5150196021c0578284810f150c29e88d3010e095412282332682506cb0c405d8a8614f4122823304aa095c3d686f50a82144c02e84f9078210e41db81631e0e18ca02ec5af0a8614f412282330196158c02e80af07660644a8b86f480c3158c129821f264a49fc2c3801d00c20db49c940af8a8614f400a8021003a4c946928255015e08ca065c53d08de1eb467b876d0a860edc06580230dc9032e2a1853d0a2603ac112843902aa032a1d5c3ab06291c8691588e68e3f0694069471d9e5a49ba385cd2d0d091c1e266898e8e07048c93346f98df21c042f746ffa1ba45ec98593448dfb2d648d78b7c8dbf27b426789f28d470844a4846278496273c05645b9823a043a2cbc2b713790e0e1b681e480ff0e0c37e8ad100fe2b6401189ef04a6299405b93af1569030e06182230f710e0e03f8ad9154e1bf49988ad080ff01fc0d0c6470033008c00b8019034101fe01189ef0dfa2b440ce892b00fe4b4c5538383097a4d6c27995a510ba165c3fb95a325610e0e03f86550223008c088407f8dfa24ac53c807f0706189c01189ef15a2067455a80cf014e16e2313c02306821b7c54b438380fe008c37e892b026627bc568819d097a136455a8acb014e13cc0a1885510ae0e0c887951911221ddc1579475158a1a8c467407f8dfa2b44553834700fe189c25e94e68c4f2a9c37e8ad100460d1c03f88490fea216409980190dea2db4314840f158a4d643138aca8dfb1bf40678ab48dfb139c56c86fd0e061bfc5654703804627bc55a80a7154e007c56c46ff80462ad437e8aa713de1bfc54b948d04bd1bfe05389128dfb1bf41eb8a788dfb008c4f7825314ca02dc3a4928d09ce55dc25e8ad9156a2b2c1a68e7e8de7033c8d7407f85d60bec176813300fe2a1a313c1970986327229bc3e108711106333862686671f2c9ed8f7c85930b849f441e784a614dc115804303ce13940948f1102b644020f3c1a30446010c903870d0e164cac22092bd03a214541418aa10666431481f910103ce0b22220c223034604dc903870d26561c2c22082c1077e08120a8c53522cd017e0a8805e8dcb097c122835e85530aa47874167805a059c00891748dc7134446a46df80325a2a36ad69f119d1a8e03480fc8b7313cc2dc910e89d70d3427542a18c52234c9c6429185420a4231bc9af200d162e0ca813d814e04f20b1d32d05bd03c617f87ef06d61c14b2540cf8046033c26884c7159e033c07884bd09a227cc2c58a7d16ee2aacb1381d702662b6417d81628b17033c0789577019e13444f980f1097a2aacb1381a503ae4fac56c8f8302c70c7c2128ac08223006437a40cf89ce13340678aa5097a403401189ed014e1acc48088fd109e04cc398858b003243a446e8ad114ee53149ef888902de02cc05a880902c6044421b458b8d6612f44278aa502be56841a3965b14ee09c432a88dd1352137c94f8636819f133427384bd201a1acc39f858b249e2924378845b019d162e01189ed014e1a8c53b86b327b22a5436a83410e7e096c927822f0b163b5a36ac6b3109d1b3e99194cb263d1b2eaa88ac089d71ca427593ae8d7b084c1d9835e8cfb577c21c466192ca03e2309c0170cc117c60b88652852f112c0948073052e3d3a225c44b20ee0abc550444b852a17c21aed29d06ba112ca8383910215165e3098ece8a1f0d042cb42bb8d7a30aa073c0e705750b6e0c082da815306bc05442a1854229ca106c01304190f4e323850e807f00fc1e9464b8a864a922a7c5b511050ca60c183288a5b005c29642e3a8ce0b8a060c289018102762a7809c8b9f0d844ad4453898e114a2d8c5cf2185169e29f85a6835700b40d542e182420b82104c2090b6117f600b85fc865305dc19445bb89be3c940fb8f2e86ff3c3c15481e084b308bc87f413386fe2b6c0998ad304b2096c56b83d70ee60d34393813315a6008c4f8819504b21d2425d8ab7159a169450d823084b304cc56984e704b10dfe09984e715a5096633e813308622b4a099c4ef026639d456d825906fe2aa212cc5bb14ce13bc0998e7504b227c4318825b15ad16ee099825304ae19f2099c4ef0b7624ac325802313e21b2c55486cf16f652340bb8181159a26446c591af10ae0bac3bb8ab7119e01a409946cf8d9616ec37b46cb804627c42dd8ad704a6299c47c8ab68d83) (q (ReplayFast.packedGroup 6 0x506ca3191708207008c76b8711011502f6039836521a102a60458093015212bc0ab90ad04563f54039803b2942293c87f80bd21a20894828838f066a531c68a86c322020a2484784b510ca519490580ef135a102c86c91d1205102f60118149011502a6011808b0292055c85680a904563f548688461044a34549ee8289211e165c03b83b92b4d02a604580230292119a045c073011643441158fd50152117488088a30f7502a604590d1077e293c87f8e3104563f54018802321c643eca0d80a902064402054d0fb0116434487a8047149e43fc0d390e3002e116c1d890ed204612cc86c849908d6307a045c22504563f5452790ff034e01cc054803d21c6414404594c722020e3c68a83351a721fec22c82990e4e46548cc90ed1206227467484a1093e0c8c3f191fc815343ec8288a4f21fe069c8718d49007a0e3c3fd87ff233221aca158ce9093a126c8ca808b0a66160469c81df120622742e386c9017a205c133887d10e620a490e87dd2692090c9e986110151055e0b5815d02ae434403982eb027202248808dc30d1641da0b5c0731faa0a940ae81571a2a43420aec07302ae43440ae83ff1dae069c049822b1faa0a941b991d91c6105760ab90d105d643fc2ff816b04b23b5c0ae83f321c616346d5822d0a2d05ae0ab90d100e643fc11686c71fa905762c4807282af0efc4be413b848e08442aa408980e60efc8688157011242b403983bf21a201c401690ed0772088c03b9024811301cc0b5808921f6057409d4089811205ae03983bf21a2055ea638fd4811301cc11690ff077e43448d887ff10d6200441f87fb2332253c83b807121da04ec01c82eb0c52055c8718581011234e40ef83d90d8a125c0ee918521ea360c234849082af01c487683bf21a246c43ff886b0ff6465409d8039097a0bac0b586290cfe4144a4b91bf21ea360c0ab85c914860dc2038c16b00e238c41df938082d714c40d74071827605ac03890d107fe06be52790fe80e303ec8688aeb215a46c43fd88050ed200bc1bd86291272112c0b39029035e014c3a68071014604ea0b5c629006a42b46c1816a86cf088c8284365827626d47ea4335873a0e3a16dc02302910a3e12b82e0843730bc10d8a3e850730c49e58a40846f06749799240836306c417b82ff1719086eab786dc83b317fc2b141918dfe13720aac9e326b627b209ec0a72509026616d8099032104ae32e819d014e133406e80b102de05c4341842302ca11d41e280fb0c021012092c28f03b2137c15582951f6d047e01184388157377c01a83130622293c08f80192c4e008c1de80ab248e53bc3768125149e232412f81c30c2e43ea092c02302920daa055c0230032377c01a83b1077a0efc3248125026a02ac08f9627002e0e4c21c85df11de031c497955281570ec4349868d0c520efc1de803506260c4452782eb0032589c1c280230c9204940e1875709ee02ac4d2846d0d4a0f140a486171e16187c37e85a506ca1c9c0c7813c824b1a34522411f80320cd496b811f024a0c44a024125877a1a7a08fd2d70c9e4c7200cc335023e1d2c1888019077a0c2c0118017024a2a2498e85230a2a08dca778ef3077e248426e836b0a0a04d41c983df10bd0496092845d025504f6011813d17c62f947a6828a827b471c0538a3482571d2c08f8177077a491c2838336824b047c3a5831100320ef401a830b0626293c17584bd04fe0a04a078489003a147411b8131034a33e414d95a70eae161cadc411f823e11741de80190e821d2c1888a4f0d32199c1df811d061623cc21381250b2a1372092c74b062200641de9247061624648d08282823f1d0400c874b06160c440924019802e1d2c22e80190e82293c1de82cb006a0c2c22b924707620efc1c9839124ca4cb4779811f02aa086c119411f84ae426200cc3bf0bf2115c3a583bd248e1d4c01a8023002e499408f8179034a043c21c812b027a00640118439077a491c22b844107621d2c00b84dd072217641b381eb0c9104f6284873909ba0e4c860412ba48e0c4c1888a4f05d612f4464812b0eb1047e3a5831106260ef49238035149e0bac25e8023027a10e44648759023e04ae32486a31a2604aa08fc3bd248e04d408f87530a121ce401183b1027a1cac21c41518a720542395c017072623bc06384dc827b1d2c1de8035290a04f22fcc74b0ea600d41b588c902790dae0118ccd066b0efc996413d8e86069425e874b05d6293c1888313077a491c3ac830b006a0e14689813d1ef60efc93285f92b4d04f61758023002e1d7c1b58b55141a065409e8b3d066a14ec932436b85d6065c395836b0fea1d8c50c834b11a91d8e17581970e560dac3fa8821149e169420486570142185c12f475f80462e0450e8b590eb70c7c2128b6e8eb3008c03f875713ba29bc5388d6b0eb629f23abcd0314ed1d4e1de845d29dd0b7e010801305bd1d2e1de8e3883ef07dc700402799be009a3a2cb8303211c8e16b931c8e430f941f385131cd51b962de95988d2b54ec6084435886a4cda2d4c3190201169e26195ee8b0f573403f85a50b5246bc5554563834e533a080c10112e5158629a81ca81c70b541b6836f01c5157e22d80f88a8316247cf453f9d2240741ff90188a7b293c75e42c394560b0c55082af1e8d14967d68ff08a3f2cd45708b63141e29c493d8b608997) (ReplayFast.packedGroup 6 0x1c142c24219932e0d8c1ad82190931187e74283f8898f17fc44d40a9898e02a209ec1950279185e0e786e481870c340614543949e198a04ec543013908862f082208c2b1ad4457400d949e0032308c49f0c2912462489526838f071c284429d853a2ce2307ca4f1a5d011636180448a930a7433b409d8a920272084d26302110c6e18d93608c17524437b460983d21bda300c3a50ac917e676395491e0917d68f2816f131d17ce0388fca8bdb52949c291f08baf535c1df8562876b18b444b88a905030ed493a401d84fe0a0400e8d0c8b77093437b4527806e039c32a8a5104fa1bdc0268647062a07a429692090a9d0c06180825303d913a646385ba80c31644274403f8a4e00fc030427d8caa00dc13e86f701ce0db49f0427d84a609f411280e7062a24543228639265a2e54173825085270a4c7a3427d8e3e00dc2eb4099834e4572011c0230131005e00b827c8437008c10d428380460a0a28fc0230a3d0bc601182f08a6f008c29b45e9802e19d22efc0170e39177601186de8bb3008c35e427b802e09ea1aec01706b9175e011867c85cb005c17245d3802e1df2236c02308d9170600b869c8a77005c29d44e38046138a1e8c02307a10d7e011835e8b77005c2fa45b1802e175a08bc023022d0d3e00b834e8ab3008c2ac45a7802e1c222cdc0231281165600b85f280b3008c02c42cf80460b3a1d6c0230759063e011818e8413005c104458d802e393a2c4c0172045161e0118c408b03008c666457b8046335222fc01708bd107600b841c8ae3005c730455b8046271229cc0231b5114c6011955489c3008c270452d802e541a292c0232a85146601195468a2f005c2b8450980462892283c0171de10ba600b82e88a0b005c4e944f7802e3fca262c0171e5912fe00b8f5a8973005c31e44af802e2392250c01711dd127e0118750893b005c36943e3802e0f8a24dc0170d3505ce01181728933005c2f64497802e17a2248c0170bb9121600b85d288ef005c2ad4475802e1462235c017090911a60118a1c8897008c50644418046282a21cc023142d00a600b802887f7008c4f443f98046276a1f9c02313c90f6601189dc8793008c4ef43a38046278a1cec02313c10e3e01189f686f7008c4fa4373804628221b8c02313f50dae01189f886cf008c50143658046279a19ac02313f90cb60118a2e8647008c51b42fb804628fa133c0231421097e0118a1884bb008c4f64259804627fa127c023140d090e0118a0e845b008c4f941fd804628120fdc023146107de0118a3483bf008c51c41af804628ea0d6c0231481062e0118a1482d7008c4f54169804628ca0a2cc27028a2f1a0abc86f1e3d007e55e8ac1003e2a7a0aac5a703162b3a02ec06700b903566ff806701aa38940fb8dfa81ab407c292408f856e519202bd3bf097100e60018057077a389c01c8df3009a166c71a4057877a00e46f98e1f03fa023c23b8e268073180c02b867b007253246e7807324b6389c95e8015076e293c7148e33116a1fec40380671c6a1314705866f01aa37f40b3860e81ab38b449f87551c56102c31280d480af00e4a648dcf24b6389c95e80150a860edc952857b12de38a46fe8a4f0aa6015c71988b50ff6201c3aa83a3081611a403380d58046480c21c403998e60a240168e1f01aa38b4033822b045a088c71a8dcf1c66380c3408583077a389c01c83ff116a49e48de87fb0c12182c393919504ce1724a4b40d5845a38cc1158dcf0446380c2c1953f077a389a003c583035a1e743cd87a10f7a001c2b04099848a07ec12f830106da0dbc12795150131023e0338e34806f180c39d85ff084e095c0ab84bd01420974115803708ba518ca0d846f04b60b2c218808f04761eb416683910a5a05a41e488c90ee619c417f91af0e6244cc50b933f15cd023e2ff873b02ae00dc21382cd077e0b2c22e825b08de095c25e813905d6573411d88d3273220dc19684be806f109c12b8157097a028412e85e50a5600dcab684310122023c12d9277059604cc80881990e5e13cc42b87772a0203544f1833d02a900de295804104561cec12b81570d860974a31941b01ce1c44ab6803701220eec0b582c9201605a41e4416b8bfe17942dd81cd0b6200f440d416986b207b43708faa82bb0be417d813282af17fc87486b316da0974a3182cd02ae0efc9cc941082af04e42ff86f50caa17fc46386f50c06097412d946304560b2c17590e90d6618a435a873b07322db457c83c9125a5424273939b0962040a0a4cc53226646bc9b8958102d1040e024877321f644cc5a081992b0102f62ff86b521d102a60cb801f0d9e0d2c1fc8d3e81171acc26c8089949e493a038c3bd0007055c8568a4f21fe022c03890d100063f544af80892b4e0f0c91185c08113022c0508157215a293c87f80031faa02a487d807121a20ffc044910121ea22d468a87fb0962201c1dc90d908b243b449f90291a6608ca001c157215a293c87f808b00e243441ff8003277602f2001c08b1c6201c48688a4f21fe3524039836707fe000a05ec089220102a603984bd015101c605e807300e2117488040bd80e602a604580a10b1101c622b90ed00e2228c7ea408b80463b5c04581491dae02a40118157215a01cc52790ff21a214cc1fd822b21f63f5405e910108b243b40818e3112c24b1c8148289211e))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c98b892f2ba60894a1b8330811f04e412d80370596453ca23852b0a9629440478257241a117a135c94d172d015e24d805684d30a642b441d788b2042a0dbc46f24ee084437b418f831e0efc232418f9192107c527810d002e0fb42d68232830f523437b406f827201bc07b8fc6830704e41e081799bbe42da0a6c253162d051e39281470e0a1c04447868480f309ac55880792cb5051e39285ef10ee21d44488871050104b66798e36810f069c154850107ee452a022c00f08622f940a38be7008a2f7c32e812d036e2fa4145814d09aa10945ee80b90b8e021c8d583c510e64c5c1318bb2829b003c212812d17d22f84354800f0dd22a742188be5028e2f9c0db82b5008a2f7c4bb828b17ba02e4b5085c7010e3f8c03683cd079e21f443a87eb105221c4ac384130b420e5a0a3c00f086204b40db8be917ca0ad40228bdf05161d0cb09842517162f741aa81190cca02e42e384bb17c2050c137412d89ce003a087c7250d52132436b88a511221a1207fd3850971026e0a18228808b003c0958be70a4201a400782b5051610c42128be52d422f72007cbe301fe2f9c145819d021e0bac9e7809b008a49941458be3001e043c1818b8b01fe2f9c3978a9d084e2f740ce8123028e13cc428921d202604b20a3c4bd12862cc2022c09b149e0a2c5f1800f021e180c01694dd01fe2f9c397842717ba067403483bf077202049208d4f07a21ddc8c68be910ae0f8c022936a821f2f8c07f8be70e5e003c2138bdd051606740eb8139231a01a41dc8123248223dc3bb8be110ae362a04dcbe301fe2f9c397800f084e2f74145819d013601a41dc92411a9e1ddc8c68857024613cc47b8b30813704e407f91a317c62f9c145819d279e003c07f8af901b62f8c1ae938b013503fe0078257001e15e42138bdd05162f8c0ce8aff01fe4bac3e087c50fae1de44149241269201a41ca83c3122a377c5ef82eb06164f245c540ff83a6222c890409b97d244fc9b68be0801f047c0a38be70e062f7c5f1828b17ca1ccc0ce809b09ea21543eb80ff15fe003c188830b01b62e2c08c810e801f003c09c41478136003c5f2828b17c606744be8186813703fc57f8be317ca1ccc145819d028e4634091811f074a026c259818d11ee13cc21d83c517c24d8c4284147823e003c07f8aff17c62f94399828b033a1c0c5ef965301b6051c5c58119013613cc42a87d7021d051e007830b0271043e54e866505de54941698bb303a61a8a07fcbe505162f8cb428be50b920a2c5f1811f24aa026e5f18a4f04d22cc41e9918d02460e9447b400f81022f8c5f2873300d20a2c0ce897712f6026c2178179002e11ac079814709e6367445d8851014a028c05a80b9243a1f74007881901fe060c5f0814d09b22fa48a1810f04c24f545d986bf031d060e0ce873309e6215c43c86f9117d03fe07f94550b865a6a0a6c451021e46949ec8261053e2fa20a3c31b17c5026e097813117c62f943998069051606744bb897b013603cc0c183210b960e2c0a38be116622ecc06f8d8b1b3a22ec47f86ad014a028c05a8c6b0649026e04d808117ca2f8c00b814d0b96107408f414d80d20a2c0a68b31117623fc05c8aff17ba0ee40c6409b878a0c8400b809b078f025c2e54321825e04c45f18be50e6601a40c185cb0716051c5f094ad1765060e5f1828b0162060c45d831b897a09a49a58b3082f33d642178a9d17ca01a41458be3033a047c1dc831b02f20c840c6842315fe5a04b438b8a86431ccc14583c507be2f8459888bf11fe1aa43568aff17d22dec5d9431b87720efc08f8f59085e2a741e08be500d20a2c5f1819d139e0de45c5968715fe17840c682df018e0f141f0928917c214742b5893b06364634230946909b90c6e145819d0a5e5394ae8885128d2210c98f8be883af1cbc14589051a9d063e0a7828b291a0cdc9b38afe825724541dc852081b7112c0ca80db0816075c5aa8b4b0cce029c09586450cc62d62095c44b1696029c06d81d716aa02e45a987330e0d036e5a680db084a075c5aa8b53031e04ac56f85c916961f0c31c412b83422d4c0eb8b5508962d649d284cf10a620745a585a5014e101c1e283210319036e06d8b4d02562d3caef817e82571dcc1e384250bc22d2c0eb8b5508962d4c23988570eee214c40e921710aa20e424580a7063604aa1e3c1d70ded036e5a681d716aa1dcc39683c7084a2d4c2458b4f074a048c25988f708762d4426180db0c210f1e22581950ee6075c5aa866f030f4924a728705030d075e1e381d708562d320ebc44b078e10445a5813d0ee2210c0eb8e488823139c1e3cb530c7a112c2138b4b169a029c26680b9131d036e2258b4b099a029c0ca8b5101b6109c5a680b9078e114c253881f080e14cc96384a3108e210c413885108221bec6c540db949e199c0d0877301b64e3409183a50bf6120a06dcb4b0896029c5aa84cd032a48fc42a8891169e122c06d8069169e197409c82eb0d1119be2128b528ccf112c5a88b5516962d344ba882b0ef604f20d9c0b90365198e05c8e808c8b1364947432188960c6c0538b4a86370e545a98b550896063c3228b4d074a2d3c18d877303422d6426783211b3a51fc59e806915be0844a4887db0271191635b947c8637122c32e937d02e20c6a31ec72f0e521dcc31cc1a116b1174e2cc85d286b7) (ReplayFast.packedGroup 6 0x18a401e8d0f0afe095c17580bd02060ec42ff84e903ea109c24f80df039e052207fc0370146096c301803d001617fc22e8003010e3dea01bc03d001617fc01b805704b60264301800b0bfe03fc03e842704ae08cc29c85cb0a76037c00140ff84ae002c07f86030132042c455805704b601141758431121e05841a391af16c1042e30194bf078503fe08580bf87e6015c12d80450c060bac2138431155a2acc95882370fea01a441483c304ae0e549a48a5c8147180c01e800b0bfe028c2b180bf0146180c01e800b0bfe535c07f805702362be416380a3017e0264301803d001617fc0d3918722ce572c16a90a123da3e8a07fc05704b603fc051860305d6002c2ff81d10551046e0518603007a002c2ff810b0032021a085c603007a002c0ec40ff814602fc02b825b0c0600f400585ff0e8e4a342bf80190ac5028e21880a304b6020c30180028147015c12d8045011e180c57c80a324b2236c07ac347000502fe1df80a38216015a04cc057006a02649dd810a8133015c01a810b00ae00d430183c30bee181401e85ff073251742a682232a12005404c8af909da141c1fa40998c06026412d8083000502660058057006a00f42ff8036811f023c301803d0bfe0262047c431011e03fc05181a100ae096c022831116c20c2c5cc8427182e2acc0cd82eb18624f943f6921d2c2e24d2051c05704b6011417580a2811f015c12d804505d610c404780a3928a0bea047c05705d6096c02284270862057c05f83510016066c5c387f50fda487407f8ab3133e268c60b81450172023c1fe8e7300d6054c051825702ea2c4407a90130235057e4a28c2e828b015c12d804503360bac5c387f510b21cc42188427017e17fc8a4862902be0a0c39d80ff08de08ec3f687dd0fea066c1a88c17184e2f1c0a280b91a6a05d45b0811906062e620afc25b008a55ac218805704b6011417584f116c20c0c0af40bf8862015c12d804505d602fc181894502bf096c02282fb156630bc5cc865f094903fe02b825b008a0bac4a240bf80e6015c12d804505d6037c7bd834719de02f2041c1a11ef5015e09c843104b6127c1e0803d0c0a09ac02280830d421a7c1c0926f0cd218a4040807d00ae163449780bf26b6037c7bd85e901fd02fe6188255184d020e135825b008a095c213843100d202fc041821b235e20941d682371839020e05f825b04d6011412b83b9086257448d1939b05c209c406f808305fe057c61740bf84b609ac0228257084e0ee4218806904d212f405e80df04da57448d1939b017e0bfc041426d84b609ac03484310772109c12b8269097a02f406f86c3078217fc2f2818328da0e1c3ff886b0b5642ba134c04504d246bc10d4269808a57448d1939b0d82037c041935b04d109ae1e08069007a002c2ff85d680af1a7c1c0926f00ae137205fc0bf0f9909a617f8c2e84a33a5c74d83f11d2900f6213803c847317cc7e792c700e5074606780a703ad00f600591a1007a18ba0e7c5ff039e10047d181d12a363fa42868ff683a3002c2ff82691bf1073e00585ff055100f601e802d04720fa428981d10022146c0e7803502160134285944724120d7457c4239807a00b43908035002651749e341cf81a2144c1f486bb078d00f68d0800b007a1c842ba83e721ca0cdc0108257232e04e421883bf039e089c26e8655098d073e1e0947907820ee42188069039e096c144849109ba2114233939b1b8608e406c41ed814e0d9205fc5ff0e76237a01ec1390c06002c8d085ff04ae359c12d83bf0772181405f81830a5e51b40f680df0a7a31e4254807d06b2137c29f803d071a1fec403815b11d23afa0f6c00b0bfe17948228ebb215e2ccca9040bf84b646846b385ff04ae180c0f68605077e10c40218069017e09446e193f3051e237c06cc9a92ba2138424680d884a310c48d085ff0476360c2a2930b001617fc2f2916d209e433c83e90fc817f0efc218800b0bfe037c128823b274617e498580be84a3010c2ff8dc327e60a2446f82398862127c2f2850927462f5c54d82ff05ee556433682c9254e254413584f283db1a7c32792f683af0e8c8d7825c838f133436a415f97b615149ad408f985e1b7417d40378c06158a005c2cb04b6002c0478037077e08ac00580f70e1e17fc03794b1234657441be80df02bd00de25e825b001610c4213803701421c3c07b943509ba359c12b81c70456057a0e3cbd70a12071c246898e82bf17fc2f280730be63f34af58fd6811f039c005c6030015018603082508063069c89383ef2295002e00584310272023c01b852b24ca00c2005c4310272023c1818037001614ac9328a5128b624bc02382db23ee08942c4891f0abd002e0058139011e00b40f695d280630c0c22e80f928b6137413782250c46247a005c00b0862000c09c808f005a0a2412d82eb0bfe396c6f68df702be17fc72d8e3b04da57d472b81d71c95002e21882cd000604e4047802d04b617fc00590051fce3c9402a802f00ea1da4402803104720e347f04239805a3c94175815f82be573416d81a680634e7c11c845d02be4002005c2890062002c8ed944080173e14281800b18850006000807483db04e40478257060629440f6408f859604e412d80370afe023c001829b2cbe1372137c2db2a6d023e09c825b0afe4994047803708ce01c416d925b0612)) (q (ReplayFast.packedGroup 6 0x190c173409d82f251b496484de812f0efc03e822300860644097802d012e359c2fe89652b1203844d8409783220344289822b0446027404b8465005a0f04527922b020e000c1e081e705820a440ad8eb4858300b41608e6d167e0c6479e42c192aa27420f3c44703ce037a148cf511cda399479a8da31e8d041e0c8802d08ca48ac1e08296812f025c319409d81a21454289807d08ca00b4098812f149e0f0402185cb020e14ec28284ad1362234c04e8679000506461e0822b00fa088c0218a4f0d3e064416085fd260e144428a82911eb21dcc6c183212682256419281a305361eb416543259eb210bc23284f72c0204dc2a3809e86431c34469927d053506461159589002e293c2338465085e3d64102809f278e11544e381230322234c4d842eda20e1d548174215842a2362114c23504bd07b62618630827f06840f6813f019e2ae209fc1ed155604fc1ac807f0e66127c279935b153649342f485df275629a209fc1ed00fe584c190842503422aac1168ac715822a2c55c80b9063e04641768a7d00fe2aac39a8351045a065c053933d04522a6c09f9385294a0c921acc1a115a907b603f81ed26620d3e9d2885710f225e402241ed83da2a940f6834f26622aca1a7c1ed093e1b0c03f80cf0b4a195c54d825f0bd2177c9d54325895e1652191c07f0b8e1c9c1d1804501720654053929486430694335862083db589c21286c309aa07b40c3807f0b8e29ec19091e900fd0c8603f804526362a8a0f6caad03da007a0c3d653078210a2005c00b030d0c6e00585ba8047002c01140ab801602aa17dc00b0a3d0b8e005853680ff002c03f42df801611b2169c00b06ed0b3e00584fc859b002c325414b8016052a165c00b0ab10b1e00582e2856b002c2cd429f8016157214cc00b12550a3e00582ce8517002c2c04287801615ea141c00b0ab50a0600585ce84ff002c907427d801625ba138c00b2ced081e005820684df002cae7426d8016517a135c00b2a5509a6005953c84cb002c4e4425f80161bda12dc00b15d1095e0058b6a84ab002c5f8423d8016311211dc00b163908de0058322843f002c12f421b80162e4a106c00b181907f60058b7883eb002c60341d980162ef20ebc00b180107460058b2a839f002c0fe41b780162e6a0d8c00b170106060058b2482eb002c5794161801631520afc00b1311054e005898c8293002c5fd411f8016047a0a2c00b1625046e0058c328217002c5b141038016306207fc00b181d03960058c56817f002c61a40bd8016311a05dc00b175d028e0058b2c8133002c630409380162dd203dc00b1645017e26d800b0126047c02f86eb00f60264aab800b0c150266129942f00ae08ca03dc07b2aae49da049c00b0126047a03dc00b023e019c3758177030215f403d82330127019c32a845d27ea29b203dc00b023e11743878a6c80bf195400586e70dc2264c02f83990dd6191c32884db08ba4a4c08f92a514da4fd4387823280bf002c20b92fd09ae047a02dc00b0ba901660058648803b0b5400e4057801601640238041002a00442738a4f0342016c328863f0272019c13e805f28221b843738ef7023e10b40498a6d0a5a015c21984e280bf016402d8041008e4cb409c8a4f0d661364a9680890016149c2cd405b89ce01640238041002a08ac050813924ca119402d830d060603e40db941680b74994527805b19ee06da02dc465149e1bd426c84bd0f5a0684aa788c902720bac996807b0e7e0db407e847080b3016409c822500be016c043c65501f1016e005805b28b2089402f82eb14a201640d080870c7e117437086e700ce09f404c86f7062a11dc2c8820c813347ac049c3c31dee1592043c00b044a016c52883bb28b61f4425e805909ce293c0d0822b01421eb446988c900f61cfc07e83630af63de203dc00b093e036c2e791af0fea44cc900843880bf002ca2c808d14a20eeca2d8a4f00be504c13f91710f5a10cc2cd405f8016195418683030f5a166c1cd828680b7002c02d8a4f0dea18fc32888dd118e016411281a100be0c5403d86090fa2015a03dc00b265a166a02fc05b09ce293c37a80670c7e19445b688c700b2094c39f968b043e0db48f5834f14d64f842b7805f0042128202fc00b00be024c2bd941080bf017c014405b8272016602c80e71491016600583c1044a139c0d0822b0dee01643878a5128b6039c07b854f077657b403d845908ee504c02d826480f7107c0ac877280b702ec296405980161bdc52788c700b20b7ca2c40598016293c37a865111ba016c1dd945b0fa2039ca0985a701ca047a02bc4750b3247c202ac1b10d9500de01b95ca807b01642e540378d9a18da005c07b00ae00dc181831104b600b430182eb001617fc2138431007a0114001849f01be0d2c3078c37183a2e7c0d68b8704ae08cc05c87ed162e080c90e81d5047900f602a800b007a17fc301856308ba021a02ac00b007a17fc3018057006e00b42b183b10512175c0d382a9010e44dc8a5900500aa054422b880d29a63e8a03dc057006e0c4412d82eb0266109c218807b019e0744047c1d7011e2afc2218aa4811f1cbc8d7898f01722a7a03dc43100ae00dc188813304b6023c17580bf00f60ec4259844929ed00de30180030132015c12d808f006e028c07f864708b626cc2a5873b077e17dc1cc845d0c06) (q (ReplayFast.packedGroup 6 0xc1c59a40f18062020c06d8425015201245ab80f104a62b8a078c049014e02a40ca866281c3169415140a980920654018808301b603643b984e70362094c57680b7266e21f43bc80dd014e2d9a041c0490062139c07087730152020cb09842516762dbc5b3831f05e629f2041c0a901c21dcc0188361084a053c04180f116b5053e6b5804881e3171c8f440e18cf6012401884e7015203c4070875b16cd043629d926481e300c40548049264635ac3f98879084a46ac5ad40a9809200c427381b106964c8c3fa86e302150126024803101b2139c0d280db08d213ec054404981e20124977803081e30f643b9821f088203c421a837a81e3094c024c0db021a00c410f84e708d21c9ca6687f310f21094121895d04cd00c607880310092053c0bb810d235d05de02485870485053e024803126620684234410da1ae0f62078c0f10ee60124018810d0e66036c0bf84690116062c6c5885710f2053c0bb417f81e21dcc0188049021a4e9442b887904a605de99b837a81e301240d084690062078c99880da809303c412f810d009205da0bcc733097a492c968417781e205dc57681e30ee600c40ce810d1492068c175830704022b9409182fb26ba254a0bbc0f1006204340bb84cf25ea16945704177821a01262e480310e662604086803110b2012496840f184a603c2024c4bd03860124359808881e303c40d0817881e300c40ce817701b61dcc0bc810d006212f43998a4f0dea18a407880cf14e105e60e18177821a00c4968885d0fee05fc12980db259a23ac0bb90d7061105de018810d04a6036c96692d110ba1fdc0bc817f11d60bac3ae8183275605dc96b4183a4de019c3ec417f80620434968885d0fee293c02b817f04a6036c96688eb0342435c1cf821116f608cc019925c82ff00c408692d110ba1fdc17588eb029d05e612981790062060c59d80db235e06840bf418380624cc40a7417980620434968885d0fee094c06d91af110a0bd49988773034229f20a7c25301b50436018814f0ee61cbc08680db043e094c12d80b7021605660538706829f04340f180da821b04343b98031029e21743fb968900fd053e39b821f033a13cc266810a821b00c408693090fea21640a781a10361053e10f819d0d0e042a086c1a1069606c2018c10d0872036c0fe8b61006235ac5be403181b600c40d090d714ed04860d09180821b078c0fe843914ee0434018877304a62b9c2e480b7266e21f44398779243a53ea086c195087101ae1ff8d14806329dc0188121020d00c60fe8439020e293c06d88eb0fea1fcc414887903b62b9c0358395076e0ec4a3e8b69082a2d84018814f1ad623545ca82d516fa1854899406b887207f406d88eb0fea1de403588cf16c101ae21c81fd14ee036c47587f310f2076c573819b00da01ac45c8b6916c204340e9814e821b07f406d8439033629dc4bf85a30b4a16142e28705117223ac3f887d70f6220e439a81ff0ac21e843d487a7100e210443383a1021a1dcc078862b2b52123c23c80a70be10436083830b122a043459b414f81b607f4a4886a304062d0c37c93b4824307f421c825306260c1c5738b370f7e1dca086d3c916e1041e02a81388153090c054818a81c3139c86b8a7c81b30c4c92840d1834e401204fc41b2a8902760c48722812f0ecc8ec400f813a30440ef820d001e2c1c5ab8044801f027460881df041a025c007858b291a2efa04ec0971812077c106800f013a23e4583809f029e2dea04fc20d0e66077c5df8f571221027652784d911b9025e04b8bbf041a077c5f3858b09ce304204bc20d012e30445f3814f0d7e077ca468b070b9202dc4868873243a09041018336812f053c35f96630e7a135ca708b47250649dc2da85bd0c4a04348d086f1090a19542d8406f806601542df8033012e0564037409780aa025c1df82a7013a1a0465c9128813b0a9c7ed409780aa00cc153806f8d3e10fa02ac18300864fb440287ab09be4b0c1e08002808700cc26f806f1cfa056c7e24033949e025c01980d127764fd40338289013a137c3fd87c90086137c115822702b6116432d8ea90b523b02021c183051208ac1df90691666512a019c22b012e15349dd8a4f006619ec06880d91eb2010c16391b7085e10cc17092a7139e4d0425f91690356069428382e3002e16e422c8b6d08a201545eb800280ab015417f89310a8101563fc867b09163404001833d1521010e04b93bb00aa494452481a3026e010c7ac84f7085e0de41158223013e047c1df844e80ab00cc33d806904ca138402a89a912a6574202ac2230086025c9dd8f5904be4d94019867b09c2099411580692532069424b83c5084a57441f288cf13961dc43bb88230fe64bfc02a40d9a7ea025a068cdc3012d00ce04b8dc3012e010c9f98643012e4eec21780431eb208ac0198223034613dc04f920704a60b2403392510a9a03441dc867281a30b8c8f84033812e010c9f9822b0a9a4eec1df8a4f085e00cc170929102424a9ca8181b91ece4d048b4929905ca0b8c00b85b901a2017c5b640d181e60a249d1807308a20f5438d916d067d00ce04b93bb085e010c7ac93f304560efc527806901a24ba44ac902d0ad6159c8b480e10caa4e8c06c929908d65744109809f006645b206cd3a301b103864ab809681a3025c9dd80431eb24fcc2a6825f0596) (ReplayFast.packedGroup 6 0x2d603080c5181602d403080c5181600bc087806104d200bc2f5887710fa21d412f87d70fd621c438b86d900622eec09c8303291a084493282eb17222ffc19883372b0e0984389843b272a49ac5fc40cfa4aa1c1407540c580c209a4017849f018a01140d784cd0216029c060815911da13cc97a85f502e21c1442a85a30fae224409c82eb04021a145fe85492bbe0b445cb40c5869e00be030823703ea033c018802f020603fa017c0c500d204e411b802f014e0112017c0cf062a00bc02b80c500d208dc0368061041a09a40fa8a4f01aa00d4111825f01e249945bd40f1846e076413581411db23b2c750910f2a690356017803105fa01840fa8237033a293c119825f048a084491a82010291033e0628069041a08dc0308a4f005e04e41758303005a086c06780ff00ae1954088804504661eb407284d9014e33fc4558163023d033e030826902a6057c0fa8237149e00bc2678869274a076442a87d71122033c05082330422097a067c65f00da17d44c781710e160b42062c061041a09a40fa8237008a03060ce81c6817f280405f40b589a20112056cd9304bd026e91c905680c3011403080f109ce1ba4212809b015a304460181df016a2fca056c10b0b4a17ac43e88750f261de43f5882110e21c5c05680a70106065406e840917da05bc354958702ca168496340ad865a0afc0b4409b846e03fc12a81d7057e211c3bb813c80c3109404d945b09ce08ac07886e9005e018405682f108ba019c327863b077e000c01885b32ba633b406040ad80c2026c528822b02561d0c01780ad018a0f049fb859f1eb20ad2062c02f0256026c1158061015a18a452880d52c2647fa056ca51149e039c02683c30752033cae5406184be026c030822b015a03140c140ad949e026c11580f12442018411280ad0aee1d0c08a85230b820316b098311130600c2056c743248e53bc2e9406194a21d0c178808d0122097c1de92470d3e53bc030409bac4e006421280f109ce026c0538237035e0cb42f38168813703c40959627013600bcb0984f90e86216c52780ad04be0314126895903e615dc15d84c509320d8a062c4e7149e1d0c12880c50312046474781f9065e0f042eb4119806623ca062ca4f04be085410480c50d320f0419781f91d1e0b2c016814b096d031638c84990d1e0b2c2a840ad90b6100c1f383e5015a031412f409b89ce18a432780312c26046c053809b024a052412a821b03ae0d5408c8690813706545fe8bf5172e301405c83550232026a092c195014e198c1a687270f2a2fb208dc237035e0cb415c8168822b15dc25782e7269903c607881a509ce135427d800f084a293c08585a509a2458c03383bd08cd042e0d7808317e903c6273823701fe029c26884d5084a095405c80f104da0d0c0ec40f183de4c5a067c3af0a36482c0d3402f805e03c205ac6a9036500be067802e81671984018402f808a01fc1d192d110ae1ddc017813d153d00be0598a8d028201fc1d192d110a6485c0b288f914b614c40178aa3022a0d041cf8a9b103a215441c8a4f016a0f141ee83df080e10142d1838502362a049638415021612cc9c684a916d9042e085867b1a0214a208dc11b019a1054092814780ce18ca092c61723e207a413b411b8c8209ca05ac5e1019a13bc085867b0a9e0634110828b072a0e941d386171a0221fc13d827323e100be02288f100fe0e8c47a80b3151a4b444288843271e53f40a08853242e042c396895302b205941e5802f016a0492059c07f07464b4442b887910a6485c085872d11e223d408d8d671546050c54e895302b2059401780b501661be40ee812581f610da08ac07f07460454546800b154604949688853242e050c5dc8044824b0454546800b09862a8a08ac07f02161cb408a83a282370e8c03f821114b618c4067c0cf008904560a0910f0089043e2d28044821704cc09f831100620e8c07881a11556040e275804481e32a942738aab084a0c8c54f40e592e2097a06dc36f070502fe15e8125006102f607c80308177107c162803081271b8c43e88a9261d01e69d2885310e221443ee84cf0d560d143c793d524da00c4130862901f1012603f83070062024c541816d060e00c403f80931506197c316834d05d6094c024810f156207bc03c4093869a23542d288a90e2d012603f8a5916ae2a3a012cb77097a00c4012809900622ddc25e802509ce02a402480bb0106024a05dc0310092139c5cf87bf029902a65bb84bd004a01a405481b70206197c129814503aa1744222811511e502a65bb84bd09ce235405483b5017902a65bb84bd11aa029c3a484e701722ea40a184bb076a039204cc4e700620d3404c80bb017e02f409e82530ee211ec051409980620d3404991ab010621cc5cf83db0299024e5d187bf04a62c6a041c13d251646aa012c0d909ce020c1a68c3718922ec404c8253017204f40128b2e810703642738083186e312405380b91752050cabb8c5881070364041811b047a029c05c8ba9028655dc0b0408381b21c9c0418c1b173a02e42e38253162a466c8fd40838e4e065406c80a70b4a198c1189577187901263168146806300c402480f1032a020c2128256810703c408580a90062020c06d804916ee13540538093057e211c3bb928481e300c407880490106036c06c877304a62b849288a710f7e)))) (q (q (ReplayFast.packedGroup 6 0x18b41a686da809301fc27380b7032a2d5c0538ac101ba1dc441189752aee2b3a012c749251a109425e80d909ce0f5c0998ab907e60124928401b804a030a009c0130036085c1dd402580da009403d805d018a07441b4824e80bb097c0f1807b004a01b412f81d1049e2c9c02e834d015501ee036808300f6031459784e7164d020e036825f03c6093a03dc06d04be01ec9698a4900620bac189830715ea01b40e88733004a097c0d184cd12a6056405388e100d205bc2fa8855221e1f5c14a939527c22c7a03dc06d04be078c597406d804a028c041809906d2067403d806d0e5a01a412f80a9014e13340ac92f525a217d40b885a310aa1f5c8f58af705ee523c14e80ce8153020c01280a30132097c52482eb09de047c9698031033a1cb405384cd01aa17d415780ce8133009452780eb04bd020e01280a301060d9c273837304be01ec034842523d60cd41c785c70cbe0bdc1eb94b70061020e01280a300f601a412f808323d602a4060805d07ae0262060c4e70205026612f8425013102a612f807b00d2009405180a923d6029c0418a4f16322bc432f80c10062031c06a834115fa5a2c67b862900ce017c0d3833881ab293c33d8003077a09c403386f500ae03545c240c79652031c02e40c184be01ec034802523d62bc432f8a4f01464b4c1868b290b4a0ce421e8ec88153028c012825f05d60bf417b803125a649445948af100ba235c07840a380f601a412f81cf014606041eb842523d600c404c82fd0151028e0e7825f034601ec034819d23d605d417b820127c208ea03dc07b004a028c0e781810e5e0302051c07b0e5a0094527825f01460d9c07088cf16521dd43b8877925a6292444887dd10fa00c417583070bde1be457887050a1e1a141078afc8147097c01280a301d7066447684cd0e0a171c91f833510ae21e42f585a506e62924175820101d60a8412c40a392a6009203dc10b0062028c31684e701fe097c012810f039e0d3405386192aee01ea087c10b004a00c4051862d05fa16941a681b48147139c0518373004a020c081410b87ae097a081c425163503fe3968725014503c61a28afc81a73c94065cf2f03f237b2063c34d1651011601981a3240e04dc00b91730089009612f81e30186097c1b88195004a2c4458a81a3149e03c41008b0d0246034c0638b0b2bbe0e9406581270066005c02a83ed046503c617b843315dd032e0618b1504be068c0128b1106e2065457782f704024f8458640c786e2051405c94772426130c1ca88f7161d00961b88195028a097c06180d9162a109458596a100d247ac1eb8aef00620bbc01240c38186298c1fc819509ce29a403f8a5d0c3e198c2128a5e8187097c1fc80c30062031c53484eb14b9031e0618031018a04cc03f873307f2022c53081430986362c42a88530fae485c52482eb060e295c52e81590d4e05940b88295291d030e06192d314d1030e03f807914b2030c0d1830d04ea481c8b98017027103160f1825e817f094c2494037806e569a055c3d70061024e1ad80ca80c30ab420c4045817e02ea017c1730111009ea48811e801f00bc01380c7001e03140228187006201842758c0480c300bc01380c7001e061c018804500c213ac07f4061805e009c0ce80c7040e031449884f310a62074022800f00c2024c1c280ab04be05ec08b828b078a029c2024093804e0114017819d018e081c062893109e6214441189752496003c0c3806109ba024c2658bf51612050c887829b0d46119c23092650272165c8b440c5804e00bc0638207001e01142668187006213ac053815901fe51fc0b78b09260a523414d4093833a081c26684f310ae1ddc03488ce804f009c0b480c70125009e06381af0d5200bc2608237040e003c030849f028601149b4968f0b4a22fc28c8509065a009c1e2825f0c52088418280c4818f068400740c58422478a05ac02d0061024e02281af046e00bc9b4800b0a1101be2148030805f0184007802f0342302a017c061001e00bc09081f703ea011402ec7270b4a1344049402f830e003e017806100ba302400781df180601bc60884c10d2a4bd2037c05d001e300c017806118121ccc0ef8a4f00ae362c0f68851160e1f74022800f1806050c39981df12a6443c034813924ca2dec7ab8bbf005a195407c86ad04660984101832680bb00bc0308a4f016a011403781f70106015c0538bef018a03c402e803307823a34773837f1cee26d402f8f1080bb015c06280f1082a105c536827101aa0174063814681ab015c26c80d4818b0ef4154406f808a02d40308269005e293c037839307220ef41d8805705520b7c1e280a7099a23b438088bf02d213641f1915b091607ea037c0b5008a293c03784d900ae078403386f480df02d40628045149e01bc02b805d83c203c412f8cff00ba5242037c02f016a03140228061149e12f424f8a430b92015c078810300be1054655827107c20f0c00b8fdd00dd040e0628045149e03c4a3d80b500be54bc062841500de33fc02280d500ba5244081406f8786172c0374103814e0daa02ec05d12d903c62b1822104bd0356a3d805f2a5e105406a83c30b9617e206ac3eb002633fc1e0813909ca0d7a062c061023d02d605a8069005e018402280c503ee038460540c580c2127c0228069005e19b491f885710f217ac2d28953035d) (ReplayFast.packedGroup 6 0xde00b88ac8013000400480070b26005c0008009000e0db404e813480130004018801d077a06f4527825f046625c4108809b073e000a003c001003a0ef40418030800300e400e8037045e011c14483bd002e097c0078235044a008415b81510606499499682db05060004001807b023e069429081050942189c23e80850a3a154c18e821d062e45cc946834900da04a47d186cd00ce48f40e58de11bd20024306800680cf04a40a887a10f4e465443380672b523cea036c1510076072c3d087a9232a1e1c033917f01f64172000c037044a0084181801d002e0b6c141932d24ca0bac007825f014201fc000811f09ce069408286270a3a247c00f819711710006144801d006e08bc1de8021056e05440e287a90ece1e1c00b932d24ca089415a87150f5a0cdc036803b000101ee00b81bd0c6e0264ae5830f1126160c3d09195067a082a01bc03700730c340104037851200741de8017037a097c0108a4f056e039411981511b92091c10881cb0f521e9c3c3876710ce0c0c03d84e7034a01b42db8607000218dc01b863480032a6c000803880f7097c0de8021149e08cc1088303002e0adc1888dc9051200741de815103961ea43c38249048e039403d86f509b233fc145407b856e0a2400e83bd059e0eac079917f00db01cc04c8a9a80cf240c930914a803b028c0458067037a01ec00e806d00b602ea036c08b00f6028c052401d8146022c03681e3014e007404581bd00ce02ea053c0a3011602960188067002e06f415680730562238a03dc0a30116019c03d401d803a13141ba40a38116019c0368017037a0084527830d0606499499691d7291a08449d582330e261c5415a92230b5e121c330408b811600c4036825301ea003a04dc017037a569c1558099802e032a045c06d0042293c0de82b70aa2005c044c303265a4994129958908ca0814a0b82e7291a17b405684550ada07aca55407980f207e48174079802e38ea036c02104be038c03c8031002e06f40448067055a01b40399439136a238a044c02104be038c03c8031149e005c0de939f007a0aac04480d32871022600b8f2b12c6379a01ec017037a00e4ad394390079020e156800280f3008403ac30d04bd017e00b8e3d03f240c2029c0170bc500f64b19020804304e400bc3bf007a00c403c8021037a01d400b802fa87206f402940178c52186c02f802f04a601fc099872d005e01f4040812f02620bac0188069001e0c54a1b85d902760b64a48801705d20d7c13c94450162028406b839d07f60d9419d865d081e171c919825d0fda139c131822c80bf0c2c02c805f2036516c1af4075804201d203dc031287201b203cc107007a00c4010807900420096012813e80f300bc0ae8253001d01d6a1c803d006201b60de87e0807b00f40108311005e01f4040830d001e04cc3988303149e0bac03481bd077e0ee403a811f00da139c073835f2342084454d84b680eb03340c685cb09364e24282406d86a60fca01ec03d24a2139c0838021034a4fac03f813f001e13847c18d6b2ba100f61df8021005e0a241e08a4f01ee0ee419987a1100e0a2408f840b037a36bc4b882ec8043008412f803d001e0efc07b8107149e0be41e08cb9046a06f403681cc807b293c07b81bd046600f414480f7077e01d407c80671f7d01d6010825f042200f418183bf056e475a01ec02104be04c407b81bd007a020403e8075062a50dc16c8079048e0fb41744079837a03dc1af407584be0c2c1af805f848e0ca42e5403d806200f4033908e807b06f40c7402180be0a240108107051a0a9415380670b263d3a010c05f077e06f418380210006019c4c14021837a0efc0d1805f060e0c4c1b78075037e07041448a4f01ee0aac1568067211e10347978e771f323e8c80d818523be186ca07931d071a00847c983170ff61d3c4038f3d127e091c1958f85007a1084300407580fa020414484d31a824fa494491f50496144428e85cb000a196424d848109fd017e02f803080db0914893809b1dcd017e186804480bb003c284826d2c222f42029c053055615ca029c29300e50126129801a804b094c012404588660112017c25f004b009401784330092006c0f1819900fe17240998053045a1f0c1f9405380ba01fc2e480b700be133c9d280792d3651fc47f88510b3a02940298075243a1d8477d824080bf01fc47c8ab880bb066403f85c900ba22c490e8873120d017603f87330b920d5c11685dd0792197c0368851243a098c074823f073a1aa41018d6702d5012600d825d00fe2b545ab8ab2805f009400d8a4925a60c1c017804901162b22024c1e302662a1432f8031053201fc2e48a4f00ae12ac54a968b19ee1174033805f0ac62aca017d2d314920c1c175802503c60a64099801b00fe17241ab804907920664017805d02e2022c0b5865f00fe48fc42a88510fae03a416886ad04c20e740869282805f12f4261802e80bb078c09983c90cbe0a6439f807f149e2384428805d011605aa036d23f00fd017603f85c906ae487407482410d4a1ab410186ef02120e72024c1a30e7e29241838a6b05d6006c03f8a4f02f201fc47d819d03c604cc39f80890dea1ac435786290ca2019c29684e92b0215c41ca83a726922aea012c0250e92006c9468425097a01fc913807f01b204cc39683d70062139c024822d051e)) (q (ReplayFast.packedGroup 6 0x293c00240018002293c002813900aa004c0374001949e0002003c289000d008e0118030806b0a24aa74033846a0162017c28900b500b61448218805308d41c4401b85ce006a013c235012900961448076804308d414f401f851205f200cc289053500469d5801a80130c0c018400385120a12000c00100660022000c001002200c400280032bda0044018800f00320df41a587af1f050066007896b153500060008005008604e2009c00f05f20092008c15d001d002609c800580220db4002812f012e0014019802e800f1d142aa400580220c4c00280110012001c01a83c306de0db4144932d060e03f409a86131dee079414b84ed073211fc240400580220dbc1b6800705124cb418380fd000a4c742584005826a04743099265265a001c14488c9000a12243268ef7042e0e4c2504011801e03d400340098012001c008836f06da00d4996831301fa184c77b801316da02ba009c28909da119a004c01106da00240038289265a06a425891df263a118a008c25f0012001c144932d24ca0854009801906161a4c00e940f096200d416593f30a9a0f0c38a80110a2e027a00ec25f04220cdc38a80ac803318a4932800705120bac2bf801900020bac007849f05021fc43e9828916da007447340198002003c24f82810fe21f4c12f8289003200761308347056500668b4829b0005004e0038013006a119a009c00100c23f52004c013006a0f0ca5f8253002600d41e181f10ada059c11180070512002425e82eb001e46bc00c81a1052e4fcc2a684b5002a127422c96310752211200cc007051215fc93283312266000a009c009000e004c144801f1192117400e40138012001c0098019119211747ec40138002039412f8245046a0c6c0048007051250dc18a857f1192499416e8013066212041e1803f1fda0a6ca2380ef0051006691180190785007e071824b049a036a004c009006a0f0ca5f8253001200d41e18b95061600240b38223000e074c000800f05120bac2bf9265093e0cc414087f10f62000c0ff839e8013002400f831b004e0082014c0011fae3ebc0318fcc804f589c1858b9500260f0a010c007051250dc258401f8012039200ec3c304a652fa004c36d24ca0c1c05f4007806200241868007025e04c412f802d010201f42ec8029003a08942ed800300ae2a6a00ec03100120c34003812f0262097c01685d9010201f401482330422091c0828003010e2a6a009d45b008e0b6c1434007803a0894050800900620c440998303000e0bac112825f14a2009c03882f1003e004c0104027a3fe009a00fc0a100e20b6c54d8283001605540474007801e01fc39a825f265a0bac2738521034a184c00383c300e2109454d85250016194c05c801e803b00c412f8009005a0bac1198211042600740018021801e568437980de803b139c0d28a9b094201c4025400980620c340188009003a00b412f83bf00420894017c0010b99008e8eb80f8804300c4016830300d208cc0208057292200c4016939f00420adc011805d115e176c0644021800252449cf803101f215440dd805d282e08e200ec303005a4fa40738970801300240188225000200b42e6400980020024018802d0466195401082b7003a4e7c011803f14a20c047f095cb061e3f0418c802f006e069c7f78113238100deae580ed08b21b443da95d2805f00047f0803f071a1fec3e481011fe90086018801d0041008e00085f300e64adc7dc402184be00b41198303265a29441e191ff000e5244290811e803b00c41868009006200b415b800100e208cc93282db0662034406f40098012005e1868030801300c4004825f005a154404480f8801300c4004823500e9002600d8253005a08cc02382eb06061f44141811f0036094c11980470fa2003c03884e7000240148038fb501a23fbc366827f1c324d5c0d64007972a4ca2000ca4f004200741128009009e001c011802f009a000400b81bd1972014c7dd805f089a249430e402f997201e2011c009009e00c400e8a51002e0c0c8ff401d8012013c0038031037a08cc011803d002e06f4ae588ab00d601e2004c04f000e0024112801d037a0ef400b830f05b6005c0de83bd2b9614d4018800101f2026422e803b0da2069c0ab401d8012089402383bd000600c40008a510bfa03e4178808d05b62944175854b0caa1174321858f07620a2c7838b77001e09b4284935717a100260de82330062008c00b81bd077a22ac1de800302b60262003c001000e013402880bc800f0bac00b81bd000e00fc9cf802f006207241818311061a1e843d4800f04be466440183c3172a002411280368013000400b926522d204cc0de804b0466084c2508193034a2e1c08f87f10fda00243eb801c805f000401740078002005c932800700620c3412f803922d200c4186806709ce2a6c0384067806218a4186800f062204cc03f82eb093e024a01cc007007200c2028c00118cd013e0008c67009a423a01ec04d0073000407c4037837a4e7c000805729b600f435c8a9a803b258c1a8813328661e8c027805103364f040cf814114fd002600b840b082a0cbca4c8e3d025a3742003d08f000300746ef800706da005c004801d008e00041839265265a128408280910c99001e00e8ddf003a0004004800704be186c2a582e7044a00dc00b922305aa528c47982db05bd) (q (ReplayFast.packedGroup 3 0x3de2002c0050006000402688c904fa09c41b6836f0092007c16b82d9000e089446483bd08ca0edc012400780020ef452782330096001c0148027083a0cac0108362800b005c001c00107820004001800b006600142ab802b0446003402685430d2e19ec00783bd08ce002425e8f2305861e34299838d0032200441f935b0929002e000804d00061a5c00288c9006600260008577077a0814ac48035003613140164003800a0004996926500060b3413782ca80070134464802f04fa01341de801d2b12000a002d32d24ca000402680bd001208a41de80230016004400e80b30e2601949cc4001800200140228138800b) (ReplayFast.packedGroup 1 0xc1e08000800704e400083c10006078c0008003000a02d42ab801506de0b4c02683bd01fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32537 : (runProg 6 (evenMask 217) (s32537,get4 s32537 0) p32537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h52 h74 h76 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R Z7287 u52 52),(R u1 Z3 1)⟩,⟨(R (R Z995 u24 24) u52 52),Z4808,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1944,Z5744,Z1944,Z1944⟩,⟨(R u88 Z2903 88),Z6778,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3842,Z7595,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1283,(R Z5236 u84 84),Z1283,Z1283⟩,⟨(R Z2236 u108 108),Z6007,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3087,Z6907,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),(R Z4239 u84 84),(R (R Z7731 u52 52) u94 94),(R u1 Z426 1)⟩,⟨Z1421,Z5458,Z1421,Z1421⟩,⟨(R u49 Z2511 49),(R Z6222 u52 52),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z7025,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4532,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5585,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z6599,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3413,(R Z7136 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R Z7343 u94 94),(R u65 Z28 65)⟩,⟨Z1075,Z4833,Z1075,Z1075⟩,⟨Z2022,(R Z5803 u102 102),Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R Z6824 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z3874,(R Z7630 u52 52),Z247⟩,⟨Z1300,(R Z5262 u84 84),Z1300,Z1300⟩,⟨Z2313,Z6062,Z2313,Z2313⟩,⟨(R Z3122 u108 108),(R Z6935 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4348,(R Z7762 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,Z5499,Z1465,Z1465⟩,⟨(R u113 Z2533 113),Z6402,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),(R (R Z7048 u74 74) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4606 u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1788 u36 36),Z5630,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,Z6670,Z2764,Z2764⟩,⟨Z3488,(R Z7168 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3730,(R Z7412 u94 94),(R u65 Z62 65)⟩,⟨(R Z1153 u24 24),(R Z4875 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),Z5833,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2998,(R Z6853 u52 52),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z334 79),(R Z3982 u84 84),Z7683,(R u79 Z334 79)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5291 u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2351,(R Z6102 u74 74),Z2351,Z2351⟩,⟨Z3175,Z6976,Z3175,Z3175⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4412,(R (R Z7809 u52 52) u108 108),(R u15 (R u14 Z621 14) 15)⟩,⟨(R u14 Z1506 14),Z5526,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u113 Z2570 113),(R Z6494 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),(R Z7081 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z879,Z4692,Z879,Z879⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5662,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2806,(R Z6707 u52 52),Z2806,Z2806⟩,⟨Z3539,(R Z7224 u52 52),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R Z7483 u52 52),(R u65 Z128 65)⟩,⟨Z1235,(R Z5217 u84 84),Z1235,Z1235⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5872,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u63 Z3030 63),(R Z6884 u74 74),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4034,(R Z7708 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1388,(R Z5422 u102 102),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6161 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,Z6995,Z3209,Z3209⟩⟩,⟨⟨(R u14 Z691 14),Z4458,(R Z7848 u108 108),(R u14 Z691 14)⟩,⟨Z1606,(R Z5555 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2623 113),(R Z6557 u52 52),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R Z7117 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z936,(R Z4772 u84 84),Z936,Z936⟩,⟨Z1913,(R Z5720 u102 102),Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R Z6733 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3593,(R Z7254 u52 52),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7292,(R u1 Z7 1)⟩,⟨(R Z1044 u22 22),Z4812,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1950 u40 40),Z5748,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2914 49),Z6791,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3849,Z7601,(R u1 Z201 1)⟩,⟨Z1288,(R Z5245 u84 84),Z1288,Z1288⟩,⟨Z2241,(R Z6018 u52 52),Z2241,Z2241⟩,⟨(R Z3096 u52 52),(R Z6912 u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4246 u84 84),Z7739,(R u65 Z449 65)⟩,⟨Z1427,Z5463,Z1427,Z1427⟩,⟨(R u49 Z2515 49),Z6231,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R Z7030 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4541,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5594,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2727 113),(R Z6619 u52 52),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3420,(R (R Z7147 u74 74) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R (R Z7350 u52 52) u94 94),(R u65 Z34 65)⟩,⟨(R u86 Z1108 86),Z4844,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5809 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2965,(R Z6830 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z270 u22 22),Z3878,(R (R Z7638 u94 94) u108 108),(R Z270 u22 22)⟩,⟨Z1304,(R Z5266 u84 84),Z1304,Z1304⟩,⟨Z2326,Z6079,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6959,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4358,(R Z7767 u52 52),(R u79 Z555 79)⟩,⟨Z1490,Z5505,Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),(R (R Z7057 u74 74) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4614 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1798 100),Z5648,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2776 u22 22),(R (R Z6680 u52 52) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3495,(R Z7177 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7434 u94 94),(R u65 Z71 65)⟩,⟨(R u88 Z1159 88),Z4889,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),Z5837,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3004,Z6861,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z343 79),Z3998,(R Z7689 u94 94),(R u79 Z343 79)⟩,⟨Z1343,(R Z5303 u84 84),Z1343,Z1343⟩,⟨(R u14 Z2358 14),(R (R Z6126 u74 74) u94 94),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3191,Z6980,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z657 79),Z4420,Z7813,(R u79 Z657 79)⟩,⟨Z1513,Z5531,Z1513,Z1513⟩,⟨(R u113 Z2574 113),(R (R Z6521 u52 52) u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3300 127),(R Z7098 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z888,Z4708,Z888,Z888⟩,⟨Z1874,(R Z5677 u102 102),Z1874,Z1874⟩,⟨(R u63 Z2815 63),Z6714,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3553,Z7237,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3810,(R Z7567 u94 94),Z141⟩,⟨Z1256,(R Z5221 u84 84),Z1256,Z1256⟩,⟨Z2189,(R Z5959 u74 74),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R (R Z6890 u74 74) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4048,(R (R Z7718 u94 94) u108 108),(R u104 Z392 104)⟩,⟨Z1393,Z5428,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6170,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3217,Z6999,Z3217,Z3217⟩⟩,⟨⟨(R u14 Z695 14),Z4472,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R Z1630 u24 24),Z5562,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6563,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,(R (R (R Z7123 u74 74) u94 94) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z961,(R Z4778 u84 84),Z961,Z961⟩,⟨(R Z1920 u102 102),(R Z5724 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6742 u74 74),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3602,Z7263,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R Z7304 u52 52),(R u65 Z19 65)⟩,⟨(R u86 Z1051 86),Z4818,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2001 u40 40),Z5752,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),Z6810,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R Z7618 u108 108),(R u65 Z226 65)⟩,⟨Z1292,(R Z5252 u84 84),Z1292,Z1292⟩,⟨(R (R Z2265 u12 12) u42 42),Z6027,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3108,Z6920,Z3108,Z3108⟩⟩,⟨⟨(R u14 Z465 14),Z4318,(R Z7745 u52 52),(R u14 Z465 14)⟩,⟨(R u76 Z1436 76),(R Z5477 u102 102),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2525 113),Z6254,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),(R Z7035 u52 52),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4546,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5604,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u113 Z2738 113),Z6627,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,(R (R Z7158 u74 74) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,Z7360,(R u1 Z38 1)⟩,⟨(R u86 Z1121 86),Z4853,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5813 u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2988 u42 42),(R (R Z6836 u52 52) u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z300,Z3882,(R Z7642 u94 94),Z300⟩,⟨Z1308,(R (R Z5280 u84 84) u102 102),Z1308,Z1308⟩,⟨Z2330,(R Z6089 u52 52),Z2330,Z2330⟩,⟨(R u127 Z3152 127),Z6965,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4368,(R (R Z7788 u52 52) u108 108),(R u76 Z608 76)⟩,⟨(R Z1494 u94 94),Z5509,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2546 49),Z6434,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),(R Z7066 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4636,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5652,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2781,(R Z6687 u108 108),Z2781,Z2781⟩,⟨Z3510,Z7194,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R (R Z7441 u52 52) u94 94),(R u1 Z90 1)⟩,⟨Z1181,Z4896,Z1181,Z1181⟩,⟨(R u106 Z2116 106),Z5864,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3008 106),(R Z6874 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z353,Z4006,(R (R Z7694 u52 52) u94 94),Z353⟩,⟨Z1364,(R Z5307 u84 84),Z1364,Z1364⟩,⟨(R u14 Z2368 14),(R Z6135 u74 74),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3197,(R Z6986 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z669 u78 78),Z4427,(R (R Z7834 u52 52) u108 108),(R Z669 u78 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5537,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2593,(R Z6525 u94 94),Z2593,Z2593⟩,⟨Z3319,(R Z7105 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z914 u84 84),Z4716,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1887,Z5686,Z1887,Z1887⟩,⟨(R u63 Z2826 63),Z6721,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3561,(R (R Z7243 u94 94) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3823,(R Z7580 u94 94),(R (R Z163 u12 12) u36 36)⟩,⟨Z1262,(R (R Z5226 u84 84) u102 102),Z1262,Z1262⟩,⟨Z2198,Z5983,Z2198,Z2198⟩,⟨(R u127 Z3057 127),(R Z6895 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4209 u84 84),(R Z7722 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1398,Z5439,Z1398,Z1398⟩,⟨Z2477,(R Z6190 u94 94),Z2477,Z2477⟩,⟨(R Z3226 u94 94),Z7007,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),Z4498,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1655 u94 94),Z5573,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2678,Z6579,Z2678,Z2678⟩,⟨Z3392,(R (R Z7127 u74 74) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z966 u84 84),(R Z4782 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,Z5729,Z1930,Z1930⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6747 u74 74),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3616,Z7270,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,Z7333,(R u65 Z23 65)⟩,⟨(R u86 Z1058 86),Z4823,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z2007 104),(R Z5793 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2946 113),(R Z6815 u52 52),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R Z7625 u108 108),(R u65 Z237 65)⟩,⟨Z1296,(R Z5256 u84 84),Z1296,Z1296⟩,⟨Z2300,Z6035,Z2300,Z2300⟩,⟨(R Z3118 u108 108),(R Z6929 u52 52),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4334 u102 102),(R Z7756 u52 52),(R u15 Z531 15)⟩,⟨Z1452,Z5484,Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6310,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),(R (R Z7042 u74 74) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4598 u102 102),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1783,(R Z5621 u102 102),Z1783,Z1783⟩,⟨Z2750,(R Z6662 u52 52),Z2750,Z2750⟩,⟨Z3462,(R (R (R Z7164 u52 52) u74 74) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7389 u52 52) u108 108),(R u1 Z42 1)⟩,⟨Z1142,Z4857,Z1142,Z1142⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5824,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2992,(R Z6843 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z3886,Z7650,(R u15 Z309 15)⟩,⟨Z1323,(R (R Z5284 u84 84) u102 102),Z1323,Z1323⟩,⟨Z2345,Z6094,Z2345,Z2345⟩,⟨(R u127 Z3163 127),Z6970,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4388 u102 102),(R Z7795 u52 52),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1499,Z5519,Z1499,Z1499⟩,⟨(R u49 Z2550 49),Z6454,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),(R Z7072 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4678,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5658,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u86 Z2792 86),Z6695,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3522,(R Z7216 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7451,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5210 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2168 106),Z5868,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3013,Z6879,Z3013,Z3013⟩⟩,⟨⟨(R Z375 u40 40),Z4020,(R (R Z7702 u52 52) u94 94),(R Z375 u40 40)⟩,⟨Z1371,(R Z5311 u84 84),Z1371,Z1371⟩,⟨(R u106 Z2380 106),(R Z6155 u74 74),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3201,(R Z6990 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u14 Z685 14),Z4440,(R Z7841 u52 52),(R u14 Z685 14)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5541,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6539,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,(R Z7112 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z925,Z4732,Z925,Z925⟩,⟨Z1896,Z5706,Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R Z6728 u52 52),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3577,(R Z7247 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3829,(R Z7586 u94 94),(R (R Z167 u12 12) u36 36)⟩,⟨Z1273,(R Z5232 u84 84),Z1273,Z1273⟩,⟨Z2215,Z5990,Z2215,Z2215⟩,⟨Z3068,(R Z6899 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4224 u84 84),(R (R Z7726 u94 94) u108 108),(R u1 Z414 1)⟩,⟨Z1405,Z5443,Z1405,Z1405⟩,⟨(R u104 Z2495 104),Z6202,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3232 63),(R Z7013 u52 52),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4518 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5581,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2690 100),(R Z6589 u52 52),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3397,(R (R Z7132 u74 74) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z973,Z4802,Z973,Z973⟩,⟨Z1934,Z5739,Z1934,Z1934⟩,⟨(R u104 Z2897 104),Z6762,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3620,(R Z7283 u108 108),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7288,(R u1 Z4 1)⟩,⟨Z1023,Z4809,Z1023,Z1023⟩,⟨(R Z1945 u40 40),Z5745,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6782 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3845,Z7596,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1285,(R (R Z5238 u84 84) u102 102),Z1285,Z1285⟩,⟨(R Z2237 u108 108),(R Z6011 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3092 u52 52),Z6908,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z429,(R Z4240 u84 84),(R Z7732 u94 94),Z429⟩,⟨(R u76 Z1423 76),Z5460,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2512 49),Z6226,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3239 63),(R Z7027 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4536,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6610 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3415,(R (R Z7140 u74 74) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7344 u94 94),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4836,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2029,(R Z5804 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z6826 u52 52),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3875,(R Z7631 u52 52),(R u14 Z249 14)⟩,⟨Z1301,(R Z5263 u84 84),Z1301,Z1301⟩,⟨Z2317,Z6063,Z2317,Z2317⟩,⟨(R Z3123 u108 108),Z6936,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4350,(R Z7763 u52 52),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,Z5500,Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z6405 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,(R Z7049 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4607 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1789 u36 36),Z5631,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2765,(R Z6674 u108 108),Z2765,Z2765⟩,⟨Z3489,(R (R Z7170 u52 52) u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R Z7420 u52 52),(R u65 Z64 65)⟩,⟨(R Z1154 u24 24),Z4877,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),Z5834,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3001 106),Z6854,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3984 u84 84),(R Z7685 u52 52),(R u79 Z335 79)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5299 u84 84),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u14 Z2352 14),(R Z6106 u74 74),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3177,(R Z6977 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4414,(R Z7810 u108 108),(R u15 (R u14 Z622 14) 15)⟩,⟨Z1507,Z5528,Z1507,Z1507⟩,⟨(R u113 Z2571 113),(R Z6495 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3296 127),(R Z7095 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4694,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5672 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2808 63),(R Z6708 u52 52),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3540,Z7226,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R Z7486 u52 52),(R u65 Z129 65)⟩,⟨Z1236,(R Z5218 u84 84),Z1236,Z1236⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5954,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u63 Z3036 63),(R Z6886 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4036,(R (R Z7709 u52 52) u94 94),(R u88 Z385 88)⟩,⟨Z1389,Z5423,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6162 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,(R Z6996 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z692 14),Z4460,(R Z7849 u52 52),(R u14 Z692 14)⟩,⟨(R Z1627 u24 24),(R Z5556 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),(R Z6559 u52 52),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R (R Z7118 u74 74) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z937,(R Z4773 u84 84),Z937,Z937⟩,⟨Z1917,(R Z5721 u102 102),Z1917,Z1917⟩,⟨Z2855,(R Z6736 u74 74),Z2855,Z2855⟩,⟨Z3594,Z7255,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7294,(R u1 Z9 1)⟩,⟨(R Z1045 u22 22),Z4813,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1977,Z5749,Z1977,Z1977⟩,⟨(R u49 Z2917 49),(R Z6807 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R Z7602 u52 52),(R u1 Z213 1)⟩,⟨Z1289,(R Z5246 u84 84),Z1289,Z1289⟩,⟨Z2248,(R Z6019 u52 52),Z2248,Z2248⟩,⟨Z3099,Z6913,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z450 65),(R Z4248 u84 84),Z7742,(R u65 Z450 65)⟩,⟨(R u76 Z1430 76),(R Z5473 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2518 49),Z6242,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),(R Z7031 u52 52),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4542,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1735 u36 36),(R Z5599 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6620 u52 52),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3427,(R (R Z7149 u52 52) u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R Z7351 u94 94),Z35⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4848,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 Z2064 104),(R Z5810 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2976,(R Z6833 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u86 Z276 86),Z3879,(R Z7639 u94 94),(R u86 Z276 86)⟩,⟨Z1305,(R Z5267 u84 84),Z1305,Z1305⟩,⟨Z2327,(R Z6082 u108 108),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R Z6960 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4362,Z7768,(R u79 Z556 79)⟩,⟨Z1491,Z5506,Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6411,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),(R Z7058 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z811,(R Z4616 u102 102),Z811,Z811⟩,⟨(R u100 Z1799 100),Z5649,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2777 u22 22),(R Z6682 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3496,(R Z7185 u52 52),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3742,(R Z7436 u94 94),(R Z87 u74 74)⟩,⟨(R u88 Z1161 88),Z4890,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2112 106),Z5853,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3005 106),(R Z6871 u52 52),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4000,(R Z7691 u94 94),(R u79 Z344 79)⟩,⟨Z1344,(R Z5304 u84 84),Z1344,Z1344⟩,⟨Z2362,(R (R Z6127 u74 74) u94 94),Z2362,Z2362⟩,⟨Z3194,(R Z6982 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R Z7815 u52 52),(R u79 Z658 79)⟩,⟨(R u14 Z1516 14),(R Z5533 u102 102),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u113 Z2575 113),(R (R Z6522 u52 52) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3316,(R Z7101 u74 74),Z3316,Z3316⟩⟩,⟨⟨(R Z889 u22 22),Z4710,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1880,(R Z5678 u102 102),Z1880,Z1880⟩,⟨(R u63 Z2820 63),Z6716,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3557,(R Z7238 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z147,Z3813,Z7577,Z147⟩,⟨Z1257,(R Z5222 u84 84),Z1257,Z1257⟩,⟨Z2191,Z5962,Z2191,Z2191⟩,⟨(R u127 Z3050 127),(R Z6891 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4194 u84 84),(R Z7719 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1394,Z5429,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6174,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,Z7000,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z728 15),(R Z4478 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),Z5563,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z6566,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,(R (R Z7124 u74 74) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z962,(R Z4779 u84 84),Z962,Z962⟩,⟨(R Z1922 u102 102),Z5726,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6744 u74 74),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3613,(R Z7267 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z7321 u94 94),(R u65 Z20 65)⟩,⟨(R u86 Z1052 86),Z4820,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2002 u40 40),(R Z5790 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),Z6812,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R Z7620 u52 52),(R u65 Z227 65)⟩,⟨Z1293,(R Z5253 u84 84),Z1293,Z1293⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6030 u74 74),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3110,(R Z6921 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4322,Z7746,(R (R Z483 u12 12) u42 42)⟩,⟨(R u76 Z1439 76),(R Z5478 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2526 113),Z6270,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z7036,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z758,Z4548,Z758,Z758⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5605,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u113 Z2743 113),(R Z6654 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,(R (R Z7160 u52 52) u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,Z7361,(R u1 Z39 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4854,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5814 u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2989 u42 42),(R Z6837 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),Z3883,(R Z7647 u108 108),(R u15 Z302 15)⟩,⟨Z1310,(R (R Z5281 u84 84) u102 102),Z1310,Z1310⟩,⟨Z2342,(R Z6090 u52 52),Z2342,Z2342⟩,⟨(R u127 Z3153 127),Z6967,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4370,(R Z7789 u108 108),(R u76 (R Z612 u74 74) 76)⟩,⟨(R Z1495 u94 94),Z5510,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6440 u52 52),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),(R Z7067 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4644,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1847 100),(R Z5654 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u86 Z2783 86),(R Z6689 u52 52),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3517,(R Z7197 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7443 u94 94),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4900,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2128,Z5865,Z2128,Z2128⟩,⟨Z3009,(R (R Z6875 u52 52) u108 108),Z3009,Z3009⟩⟩,⟨⟨Z354,Z4008,(R Z7695 u94 94),Z354⟩,⟨Z1366,(R Z5308 u84 84),Z1366,Z1366⟩,⟨(R Z2369 u42 42),(R Z6139 u74 74),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3198,(R (R Z6987 u94 94) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u14 Z676 14),Z4428,(R Z7835 u108 108),(R u14 Z676 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5538,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z6527 u94 94),Z2594,Z2594⟩,⟨Z3320,(R Z7106 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z917,Z4720,Z917,Z917⟩,⟨Z1892,Z5702,Z1892,Z1892⟩,⟨(R u127 Z2834 127),Z6723,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3566,(R Z7244 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3826,(R (R Z7583 u94 94) u108 108),(R Z164 u36 36)⟩,⟨Z1265,(R Z5229 u84 84),Z1265,Z1265⟩,⟨Z2199,(R Z5985 u94 94),Z2199,Z2199⟩,⟨(R u127 Z3061 127),(R (R Z6896 u74 74) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4210 u84 84),(R (R Z7723 u94 94) u108 108),Z406⟩,⟨Z1399,Z5440,Z1399,Z1399⟩,⟨(R Z2478 u40 40),Z6194,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3227 u94 94),Z7010,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),Z4500,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1659,Z5577,Z1659,Z1659⟩,⟨(R u100 Z2681 100),(R Z6582 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3393,(R Z7128 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R Z967 u84 84),(R Z4783 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5730,Z1931,Z1931⟩,⟨(R u88 Z2889 88),(R Z6753 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3617,(R Z7278 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7340 u52 52),(R u65 Z24 65)⟩,⟨(R u86 Z1059 86),Z4824,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u104 Z2009 104),(R Z5794 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2947 113),Z6816,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R Z7626 u108 108),(R u65 Z238 65)⟩,⟨Z1297,(R Z5257 u84 84),Z1297,Z1297⟩,⟨Z2303,Z6038,Z2303,Z2303⟩,⟨Z3119,Z6930,Z3119,Z3119⟩⟩,⟨⟨(R Z536 u12 12),(R Z4336 u102 102),Z7757,(R Z536 u12 12)⟩,⟨Z1454,Z5487,Z1454,Z1454⟩,⟨(R u113 Z2530 113),Z6311,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R Z7043 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4600 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1785,(R Z5622 u102 102),Z1785,Z1785⟩,⟨Z2753,(R Z6663 u52 52),Z2753,Z2753⟩,⟨Z3464,(R (R Z7165 u74 74) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R Z7392 u52 52),(R u1 Z43 1)⟩,⟨Z1145,Z4858,Z1145,Z1145⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R u106 Z2994 106),(R Z6845 u52 52),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3939 u102 102),(R (R Z7679 u52 52) u108 108),(R u15 Z317 15)⟩,⟨Z1329,(R Z5286 u84 84),Z1329,Z1329⟩,⟨Z2347,Z6095,Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z6971 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4400,Z7796,(R (R u76 Z616 76) u108 108)⟩,⟨Z1501,Z5520,Z1501,Z1501⟩,⟨(R u49 Z2551 49),Z6455,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),(R Z7076 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4680,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1854 100),Z5659,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u86 Z2794 86),(R Z6703 u52 52),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3524,Z7217,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7458 u52 52),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5211 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2170 106),Z5869,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,(R Z6881 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4028,(R Z7704 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1375,(R Z5312 u84 84),Z1375,Z1375⟩,⟨(R u106 Z2386 106),(R (R Z6158 u52 52) u74 74),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3202,(R Z6991 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u14 Z688 14),Z4448,(R (R Z7843 u52 52) u108 108),(R u14 Z688 14)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5551 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2619 u52 52),Z6546,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3325,(R (R Z7113 u74 74) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z926,(R Z4769 u84 84),Z926,Z926⟩,⟨Z1897,Z5707,Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z6729,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3578,Z7249,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3830,(R Z7587 u94 94),(R u76 Z172 76)⟩,⟨Z1277,(R Z5233 u84 84),Z1277,Z1277⟩,⟨Z2229,Z5991,Z2229,Z2229⟩,⟨Z3071,(R Z6900 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4234 u84 84),(R (R Z7727 u52 52) u94 94),(R u1 Z415 1)⟩,⟨Z1407,(R Z5445 u102 102),Z1407,Z1407⟩,⟨(R Z2503 u108 108),Z6210,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3234 63),Z7014,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4519 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5582,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2695 u84 84),(R Z6591 u52 52),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3399,(R Z7133 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z978,(R Z4804 u102 102),Z978,Z978⟩,⟨Z1941,Z5740,Z1941,Z1941⟩,⟨(R u88 Z2898 88),Z6763,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3632,(R (R Z7284 u52 52) u108 108),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R Z7290 u52 52),(R u1 Z5 1)⟩,⟨Z1037,Z4810,Z1037,Z1037⟩,⟨(R Z1946 u40 40),Z5746,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6783,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z194,Z3847,Z7597,Z194⟩,⟨Z1286,(R Z5243 u84 84),Z1286,Z1286⟩,⟨(R Z2238 u108 108),Z6015,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3093 u52 52),Z6909,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4242 u84 84),Z7733,(R u65 Z446 65)⟩,⟨Z1424,Z5461,Z1424,Z1424⟩,⟨(R u49 Z2513 49),Z6227,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3241 63),(R (R Z7028 u52 52) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4538,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u49 Z2717 49),(R Z6611 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3417,(R (R Z7142 u52 52) u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R (R Z7348 u94 94) u108 108),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4838,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5806 u102 102),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2958 113),Z6828,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3876,(R Z7633 u94 94),(R u14 Z258 14)⟩,⟨Z1302,(R Z5264 u84 84),Z1302,Z1302⟩,⟨Z2318,Z6065,Z2318,Z2318⟩,⟨Z3124,(R Z6943 u52 52),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),Z4354,Z7764,(R u79 Z550 79)⟩,⟨Z1471,Z5503,Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R Z6406 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),(R (R Z7050 u52 52) u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4608 u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u100 Z1796 100),Z5640,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2767,(R Z6675 u108 108),Z2767,Z2767⟩,⟨Z3491,(R (R Z7171 u52 52) u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R Z7423 u94 94),(R u65 Z67 65)⟩,⟨(R u88 Z1156 88),Z4878,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),Z5835,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3002,(R Z6858 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),Z3992,(R Z7686 u52 52),(R u79 Z340 79)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5300 u84 84),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2356,(R Z6118 u74 74),Z2356,Z2356⟩,⟨Z3182,Z6978,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4416,(R Z7811 u108 108),(R u15 Z634 15)⟩,⟨(R u14 Z1510 14),Z5529,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u113 Z2572 113),(R Z6503 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),(R (R Z7096 u74 74) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z886 u22 22),Z4696,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1871,(R Z5674 u102 102),Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z6711,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3542,(R Z7227 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7487 u52 52),(R u65 Z130 65)⟩,⟨Z1247,(R Z5219 u84 84),Z1247,Z1247⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5955,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u63 Z3037 63),(R Z6888 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4038,(R Z7710 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1390,Z5425,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6163 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,Z6997,Z3214,Z3214⟩⟩,⟨⟨(R u14 Z693 14),Z4464,(R Z7850 u52 52),(R u14 Z693 14)⟩,⟨(R Z1628 u24 24),(R Z5557 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6560 u52 52),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,(R (R Z7119 u74 74) u94 94),Z3355,Z3355⟩⟩,⟨⟨Z940,(R (R Z4775 u84 84) u102 102),Z940,Z940⟩,⟨(R Z1918 u102 102),(R Z5722 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R (R Z6737 u74 74) u94 94),Z2859,Z2859⟩,⟨Z3595,Z7256,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7296 u94 94),(R u1 Z12 1)⟩,⟨(R Z1046 u22 22),Z4815,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1989,Z5750,Z1989,Z1989⟩,⟨(R u49 Z2920 49),Z6808,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,Z7604,(R u65 Z221 65)⟩,⟨Z1290,(R Z5247 u84 84),Z1290,Z1290⟩,⟨(R (R Z2263 u36 36) u42 42),Z6023,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3101,(R Z6914 u52 52),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),(R Z4250 u84 84),(R Z7743 u108 108),(R u65 Z452 65)⟩,⟨(R u76 Z1432 76),(R Z5475 u102 102),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2522 49),Z6246,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3249 127),Z7032,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4543,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5600,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2732 113),Z6623,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3451,(R Z7150 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R Z7352 u94 94),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4850 u102 102),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 Z2065 104),(R Z5811 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2978,(R (R Z6834 u94 94) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u86 Z285 86),Z3880,(R (R Z7640 u52 52) u94 94),(R u86 Z285 86)⟩,⟨Z1306,(R (R Z5277 u84 84) u102 102),Z1306,Z1306⟩,⟨Z2328,(R Z6083 u108 108),Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z6961,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4364,(R Z7773 u52 52),(R u79 Z557 79)⟩,⟨Z1492,Z5507,Z1492,Z1492⟩,⟨(R u113 Z2539 113),Z6426,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3269 63),(R (R Z7063 u74 74) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4620 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,Z5650,Z1808,Z1808⟩,⟨(R Z2778 u22 22),(R Z6683 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3498,Z7187,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3746,(R (R Z7439 u94 94) u108 108),Z88⟩,⟨(R u88 Z1162 88),Z4894,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),Z5860,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3006,Z6872,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z346 79),Z4002,(R (R Z7692 u94 94) u108 108),(R u79 Z346 79)⟩,⟨Z1357,(R Z5305 u84 84),Z1357,Z1357⟩,⟨(R u14 Z2363 14),(R Z6130 u74 74),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3195,(R Z6983 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4425,(R Z7816 u52 52),(R u79 Z659 79)⟩,⟨(R u14 Z1519 14),Z5534,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u113 Z2576 113),(R (R Z6523 u52 52) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3317,(R (R Z7102 u74 74) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u86 Z907 86),Z4712,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1885,(R Z5679 u102 102),Z1885,Z1885⟩,⟨(R u63 Z2823 63),Z6718,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3559,(R Z7240 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z153,Z3816,(R Z7578 u94 94),Z153⟩,⟨Z1259,(R Z5223 u84 84),Z1259,Z1259⟩,⟨Z2192,Z5963,Z2192,Z2192⟩,⟨(R u127 Z3051 127),(R Z6892 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4198 u84 84),(R (R Z7720 u52 52) u94 94),(R u88 Z396 88)⟩,⟨Z1395,Z5430,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6182,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,Z7001,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z731 15),(R Z4480 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1649 88),Z5564,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2636 113),Z6567,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,(R (R (R Z7125 u52 52) u74 74) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z964 u84 84),(R Z4780 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5727,Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6745 u52 52) u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3614,Z7268,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,Z7322,(R u65 Z21 65)⟩,⟨(R u86 Z1053 86),Z4821,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 Z2004 104),(R Z5791 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2940 113),(R Z6813 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R Z7623 u108 108),(R u65 Z232 65)⟩,⟨Z1294,(R Z5254 u84 84),Z1294,Z1294⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R Z6031 u74 74),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3112,Z6922,Z3112,Z3112⟩⟩,⟨⟨Z512,Z4326,Z7747,Z512⟩,⟨(R Z1442 u84 84),(R Z5479 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2527 113),(R Z6282 u52 52),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R Z7040 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4552,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z6655 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,(R Z7161 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R Z7374 u52 52),(R u1 Z40 1)⟩,⟨Z1129,Z4855,Z1129,Z1129⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5815 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2990 u42 42),(R Z6838 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),Z3884,Z7648,(R u15 Z305 15)⟩,⟨Z1316,(R (R Z5282 u84 84) u102 102),Z1316,Z1316⟩,⟨Z2343,(R Z6091 u52 52),Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R Z6968 u52 52),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4374,(R Z7791 u52 52),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R Z1496 u94 94),(R Z5512 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2548 49),Z6446,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),(R Z7069 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4648,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1848 100),Z5655,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u86 Z2788 86),(R Z6691 u52 52),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3519,(R Z7199 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7448 u108 108),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5208 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2135,Z5866,Z2135,Z2135⟩,⟨(R u106 Z3010 106),(R Z6876 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z364,(R Z4014 u102 102),(R Z7696 u94 94),Z364⟩,⟨Z1369,(R Z5309 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2375 106),(R (R Z6150 u74 74) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3199,(R Z6988 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u14 Z679 14),(R Z4434 u102 102),(R Z7837 u52 52),(R u14 Z679 14)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5539,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6531 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3321,(R (R Z7107 u74 74) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z922,Z4722,Z922,Z922⟩,⟨Z1893,Z5703,Z1893,Z1893⟩,⟨(R u127 Z2837 127),(R Z6726 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3572,(R (R Z7245 u52 52) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3827,(R Z7584 u94 94),(R (R Z165 u12 12) u36 36)⟩,⟨Z1267,(R Z5230 u84 84),Z1267,Z1267⟩,⟨Z2212,(R Z5986 u94 94),Z2212,Z2212⟩,⟨(R u127 Z3062 127),(R Z6897 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4211 u84 84),(R (R (R Z7724 u52 52) u94 94) u108 108),(R u1 Z408 1)⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨(R Z2479 u40 40),Z6195,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3228 u94 94),(R Z7011 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),Z4502,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5578,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,(R Z6583 u108 108),Z2684,Z2684⟩,⟨Z3394,(R Z7129 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z969,Z4799,Z969,Z969⟩,⟨Z1932,Z5731,Z1932,Z1932⟩,⟨(R u104 Z2891 104),Z6754,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3618,(R Z7280 u52 52),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7341,(R u65 Z25 65)⟩,⟨Z1063,Z4825,Z1063,Z1063⟩,⟨(R u104 Z2010 104),(R Z5795 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2952 113),Z6817,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7627 u52 52),(R u65 Z239 65)⟩,⟨Z1298,(R (R Z5259 u84 84) u102 102),Z1298,Z1298⟩,⟨Z2304,Z6054,Z2304,Z2304⟩,⟨(R Z3120 u108 108),Z6933,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4340,(R (R Z7760 u52 52) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1456,Z5496,Z1456,Z1456⟩,⟨(R u113 Z2531 113),(R Z6330 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R Z7044 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4604 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1786 u36 36),(R Z5623 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2755,(R Z6664 u52 52),Z2755,Z2755⟩,⟨Z3465,(R (R Z7166 u74 74) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R Z7395 u52 52),(R u1 Z44 1)⟩,⟨(R Z1150 u24 24),(R Z4870 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2095,Z5830,Z2095,Z2095⟩,⟨Z2995,Z6846,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z320 15),Z3942,(R Z7680 u108 108),(R u15 Z320 15)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5287 u84 84),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2348,Z6098,Z2348,Z2348⟩,⟨(R u127 Z3165 127),Z6972,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4406,(R Z7805 u52 52),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u14 Z1503 14),Z5521,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u113 Z2568 113),(R Z6482 u52 52),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),(R (R Z7079 u52 52) u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z864,Z4684,Z864,Z864⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5660,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u86 Z2797 86),(R Z6704 u52 52),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3525,(R Z7222 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7476 u52 52),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5213 u84 84) u102 102),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2179 106),Z5870,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3024 63),(R Z6882 u52 52),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4030,(R Z7706 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1376,Z5419,Z1376,Z1376⟩,⟨(R (R Z2398 u78 78) u102 102),(R (R Z6159 u52 52) u74 74),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3203,Z6992,Z3203,Z3203⟩⟩,⟨⟨(R u14 Z689 14),Z4454,(R (R Z7846 u52 52) u108 108),(R u14 Z689 14)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5553 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6547,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R Z7114 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z934,(R Z4770 u84 84),Z934,Z934⟩,⟨Z1911,(R Z5717 u102 102),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6730,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3589,(R Z7252 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3831,(R Z7592 u108 108),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1280,(R Z5234 u84 84),Z1280,Z1280⟩,⟨Z2230,Z5999,Z2230,Z2230⟩,⟨Z3074,Z6905,Z3074,Z3074⟩⟩,⟨⟨(R u1 Z420 1),(R Z4237 u84 84),(R Z7728 u94 94),(R u1 Z420 1)⟩,⟨Z1409,Z5450,Z1409,Z1409⟩,⟨(R u49 Z2509 49),(R Z6214 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z7015,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4520 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5583,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6592 u52 52),Z2700,Z2700⟩,⟨Z3403,(R (R Z7134 u52 52) u74 74),Z3403,Z3403⟩⟩,⟨⟨Z984,Z4805,Z984,Z984⟩,⟨Z1942,Z5742,Z1942,Z1942⟩,⟨(R u88 Z2900 88),(R Z6768 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3633,(R Z7285 u108 108),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R Z7291 u52 52),(R u1 Z6 1)⟩,⟨Z1038,Z4811,Z1038,Z1038⟩,⟨(R Z1948 u40 40),Z5747,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2912,(R Z6790 u52 52),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z3848,Z7599,(R u1 Z200 1)⟩,⟨Z1287,(R Z5244 u84 84),Z1287,Z1287⟩,⟨(R Z2240 u108 108),(R Z6017 u52 52),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3094,Z6911,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R Z4244 u84 84),(R Z7738 u52 52),(R u65 Z447 65)⟩,⟨(R u76 Z1426 76),Z5462,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2514 49),Z6230,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),(R Z7029 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4540,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5589 u102 102),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),Z6615,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3418,(R Z7143 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R Z7349 u94 94),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4840 u102 102),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5807 u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2961,(R Z6829 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u14 Z262 14),Z3877,(R Z7635 u94 94),(R u14 Z262 14)⟩,⟨Z1303,(R Z5265 u84 84),Z1303,Z1303⟩,⟨Z2319,Z6078,Z2319,Z2319⟩,⟨(R u63 Z3126 63),Z6944,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4356,(R Z7766 u52 52),(R u79 Z551 79)⟩,⟨Z1473,Z5504,Z1473,Z1473⟩,⟨(R u113 Z2536 113),(R Z6407 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R Z7052 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4612 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1797 100),Z5647,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2775 u22 22),(R (R Z6679 u52 52) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3493,(R Z7172 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7426,(R u65 Z68 65)⟩,⟨(R u88 Z1158 88),Z4879,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),Z5836,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3003 106),(R Z6860 u52 52),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z341 79),Z3994,(R Z7688 u94 94),(R u79 Z341 79)⟩,⟨Z1341,(R Z5302 u84 84),Z1341,Z1341⟩,⟨(R u14 Z2357 14),(R (R Z6125 u74 74) u94 94),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3188,(R Z6979 u52 52),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z656 79),Z4419,(R Z7812 u52 52),(R u79 Z656 79)⟩,⟨(R u14 Z1512 14),Z5530,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u113 Z2573 113),(R (R Z6514 u94 94) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3298 127),(R Z7097 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4704,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1873,(R Z5676 u102 102),Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R Z6713 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3543,(R Z7235 u52 52),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3792,Z7488,Z139⟩,⟨Z1248,(R Z5220 u84 84),Z1248,Z1248⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z5958 u74 74),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3045 127),(R Z6889 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4044,(R Z7711 u94 94),(R u88 Z391 88)⟩,⟨Z1392,Z5427,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6166 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3215,(R Z6998 u52 52),Z3215,Z3215⟩⟩,⟨⟨(R u14 Z694 14),Z4470,(R Z7852 u52 52),(R u14 Z694 14)⟩,⟨Z1629,(R Z5558 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6562,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,(R (R Z7122 u74 74) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z960,(R Z4776 u84 84),Z960,Z960⟩,⟨(R Z1919 u102 102),(R Z5723 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6738 u74 74),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3598,(R Z7262 u52 52),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7297,(R u1 Z18 1)⟩,⟨(R Z1048 u22 22),(R Z4817 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1998 u40 40),Z5751,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2921 49),Z6809,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R Z7609 u52 52),(R u65 Z225 65)⟩,⟨Z1291,(R (R Z5249 u84 84) u102 102),Z1291,Z1291⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6026,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3106,Z6915,Z3106,Z3106⟩⟩,⟨⟨(R Z455 u74 74),Z4314,Z7744,(R Z455 u74 74)⟩,⟨Z1433,(R Z5476 u102 102),Z1433,Z1433⟩,⟨(R u49 Z2524 49),(R Z6250 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),(R Z7034 u52 52),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4544,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1737 u42 42),Z5602,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2733 113),Z6626,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3452,(R Z7151 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R Z7359 u52 52),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4851,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2066 104),(R Z5812 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2986 u42 42),(R Z6835 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3881,(R Z7641 u94 94),(R (R Z295 u78 78) u102 102)⟩,⟨Z1307,(R (R Z5279 u84 84) u102 102),Z1307,Z1307⟩,⟨Z2329,Z6087,Z2329,Z2329⟩,⟨(R u127 Z3151 127),Z6962,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4366,Z7774,(R u76 Z599 76)⟩,⟨Z1493,Z5508,Z1493,Z1493⟩,⟨(R u113 Z2540 113),(R Z6430 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R (R Z7065 u52 52) u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4628,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5651,Z1817,Z1817⟩,⟨(R Z2779 u22 22),(R Z6686 u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3500,(R Z7191 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7440 u94 94),(R u1 Z89 1)⟩,⟨Z1167,Z4895,Z1167,Z1167⟩,⟨(R u106 Z2115 106),Z5861,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3007 106),Z6873,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z349,Z4004,(R Z7693 u94 94),Z349⟩,⟨Z1363,(R Z5306 u84 84),Z1363,Z1363⟩,⟨(R u14 Z2364 14),(R Z6131 u74 74),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3196,(R Z6984 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),Z4426,Z7817,(R u79 Z660 79)⟩,⟨(R Z1522 u22 22),Z5536,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2577 113),(R (R Z6524 u52 52) u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3318,(R (R Z7104 u52 52) u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u86 Z908 86),Z4714,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1886,Z5683,Z1886,Z1886⟩,⟨(R u63 Z2824 63),(R Z6720 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3560,(R Z7242 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3817,(R Z7579 u94 94),(R Z162 u12 12)⟩,⟨Z1260,(R Z5224 u84 84),Z1260,Z1260⟩,⟨Z2193,Z5982,Z2193,Z2193⟩,⟨(R u127 Z3056 127),(R Z6893 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4206 u84 84),(R Z7721 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1396,(R Z5434 u102 102),Z1396,Z1396⟩,⟨Z2454,Z6186,Z2454,Z2454⟩,⟨(R Z3225 u94 94),(R Z7006 u52 52),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4492,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1650 88),Z5565,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2645,Z6571,Z2645,Z2645⟩,⟨Z3380,(R (R Z7126 u74 74) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z965 u84 84),(R Z4781 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1929,Z5728,Z1929,Z1929⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6746 u74 74),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3615,(R Z7269 u52 52),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7332 u94 94),(R u65 Z22 65)⟩,⟨(R u86 Z1057 86),Z4822,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z2006 104),(R Z5792 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2943 113),Z6814,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R (R Z7624 u52 52) u108 108),(R u65 Z233 65)⟩,⟨Z1295,(R Z5255 u84 84),Z1295,Z1295⟩,⟨Z2295,Z6034,Z2295,Z2295⟩,⟨Z3115,Z6924,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z525 15),Z4328,(R Z7754 u108 108),(R u15 Z525 15)⟩,⟨Z1447,(R Z5480 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6290,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R Z7041 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 (R u14 Z761 14) 15),(R Z4592 u102 102),(R u15 (R u14 Z761 14) 15),(R u15 (R u14 Z761 14) 15)⟩,⟨Z1782,Z5607,Z1782,Z1782⟩,⟨(R u113 Z2745 113),Z6659,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,(R (R Z7163 u74 74) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7388 u108 108),(R u1 Z41 1)⟩,⟨Z1141,Z4856,Z1141,Z1141⟩,⟨(R u104 Z2076 104),(R Z5816 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2991 u42 42),Z6840,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R Z7649 u52 52),(R u15 Z308 15)⟩,⟨Z1318,(R (R Z5283 u84 84) u102 102),Z1318,Z1318⟩,⟨Z2344,(R Z6092 u52 52),Z2344,Z2344⟩,⟨(R u127 Z3162 127),Z6969,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4378,(R Z7794 u52 52),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R Z1497 u94 94),Z5517,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6450 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),(R (R Z7071 u74 74) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4676,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5657,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2790,(R Z6692 u52 52),Z2790,Z2790⟩,⟨Z3521,Z7215,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7450 u52 52),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5209 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2167 106),Z5867,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3011 106),(R Z6878 u52 52),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4016 u102 102),(R Z7697 u94 94),(R Z374 u24 24)⟩,⟨Z1370,(R Z5310 u84 84),Z1370,Z1370⟩,⟨Z2377,(R (R Z6151 u74 74) u108 108),Z2377,Z2377⟩,⟨Z3200,(R (R Z6989 u52 52) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u14 Z682 14),(R Z4436 u102 102),(R Z7840 u52 52),(R u14 Z682 14)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5540,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),Z6535,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3323,(R Z7109 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z924,Z4724,Z924,Z924⟩,⟨Z1894,Z5704,Z1894,Z1894⟩,⟨(R u127 Z2841 127),Z6727,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3575,(R Z7246 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3828,(R (R Z7585 u52 52) u94 94),(R (R Z166 u12 12) u36 36)⟩,⟨Z1268,(R Z5231 u84 84),Z1268,Z1268⟩,⟨Z2214,(R Z5987 u94 94),Z2214,Z2214⟩,⟨(R u127 Z3063 127),(R (R Z6898 u52 52) u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4218 u84 84) u102 102),(R (R Z7725 u94 94) u108 108),(R u1 Z411 1)⟩,⟨Z1403,Z5442,Z1403,Z1403⟩,⟨(R u104 Z2494 104),Z6198,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3229 u94 94),Z7012,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4517 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5579,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2687 100),Z6587,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3395,(R Z7131 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z972,Z4800,Z972,Z972⟩,⟨Z1933,Z5738,Z1933,Z1933⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6761 u52 52),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3619,Z7281,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7342,(R u65 Z27 65)⟩,⟨Z1065,Z4827,Z1065,Z1065⟩,⟨(R u104 Z2013 104),(R Z5802 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2953 113),(R Z6818 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,Z3873,Z7628,Z244⟩,⟨Z1299,(R Z5260 u84 84),Z1299,Z1299⟩,⟨Z2312,(R Z6058 u94 94),Z2312,Z2312⟩,⟨(R Z3121 u108 108),Z6934,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4346,(R Z7761 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1464,Z5497,Z1464,Z1464⟩,⟨(R u113 Z2532 113),Z6347,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R Z7047 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4605 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1787 u36 36),(R Z5624 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2761,Z6667,Z2761,Z2761⟩,⟨Z3467,(R (R Z7167 u52 52) u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R Z7396 u52 52),(R u1 Z45 1)⟩,⟨(R Z1151 u24 24),(R Z4872 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2096,Z5832,Z2096,Z2096⟩,⟨(R u106 Z2997 106),Z6847,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z328 79),Z3959,(R Z7682 u52 52),(R u79 Z328 79)⟩,⟨(R Z1336 u94 94),(R Z5288 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2350,Z6099,Z2350,Z2350⟩,⟨(R u127 Z3166 127),Z6973,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4410,Z7806,Z618⟩,⟨Z1504,(R Z5523 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2569 113),Z6490,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),(R Z7080 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z878,Z4688,Z878,Z878⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5661,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2800 u102 102),(R Z6706 u52 52),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3536,Z7223,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R (R Z7480 u52 52) u108 108),(R u65 Z127 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5214 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5871,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3025 63),Z6883,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4032,(R (R Z7707 u94 94) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1382,Z5420,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6160 u52 52) u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,Z6993,Z3208,Z3208⟩⟩,⟨⟨(R u14 Z690 14),Z4456,(R (R Z7847 u52 52) u108 108),(R u14 Z690 14)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5554 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6551 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,(R (R Z7115 u52 52) u74 74),Z3327,Z3327⟩⟩,⟨⟨Z935,(R Z4771 u84 84),Z935,Z935⟩,⟨Z1912,(R Z5719 u102 102),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z6731 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3591,Z7253,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3832,(R Z7594 u52 52),(R u76 Z178 76)⟩,⟨Z1282,(R Z5235 u84 84),Z1282,Z1282⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨Z3083,(R Z6906 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z423 1),(R Z4238 u84 84),(R (R Z7730 u52 52) u94 94),(R u1 Z423 1)⟩,⟨Z1412,(R Z5455 u102 102),Z1412,Z1412⟩,⟨(R u49 Z2510 49),Z6218,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),(R Z7024 u52 52),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4524,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5584,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),Z6595,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3412,(R Z7135 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R (R Z992 u24 24) u52 52),Z4807,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1943,Z5743,Z1943,Z1943⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6776 u52 52),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3635,(R Z7286 u108 108),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32537 ok32537)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s29368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335320) (lf 57349) (lf 57349)) (node (lf 1564827) (lf 9298239979323086733370) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 990900776048754758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693423836756623476) (lf 990899676335603760) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 79790579942186610048679940) (lf 981897981551394894) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380318601250) (lf 945830694914506760) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51133398278219) (lf 909801896485978120) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 9002947965552190685254) (lf 2056439) (lf 2056439))) (node (node (lf 44533509398541) (lf 927827290380009496) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443220153) (lf 105015708942372) (lf 16443220153) (lf 16443220153)) (node (lf 7315693637) (lf 6936741465019331723284) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 10330428900450345582600) (lf 138548935098396) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980091067) (lf 129755190755376) (lf 16980091067) (lf 16980091067)) (node (lf 16175194343) (lf 936856480001851428) (lf 16175194343) (lf 16175194343)) (lf 3277139))) (node (node (node (lf 1597575) (lf 107212853379100) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 16107044948) (lf 352291) (lf 352291)) (node (lf 936862535504150670) (lf 990907373118521426) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846250171) (lf 1098993765584617520) (lf 16846250171) (lf 16846250171))) (node (node (lf 2885787659) (lf 1134986279256260624) (lf 2885787659) (lf 2885787659)) (node (lf 15839084684) (lf 882810539720867852) (lf 15839084684) (lf 15839084684)) (node (lf 1126020317460381850) (lf 7453331357280361742344) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162371)) (node (node (lf 936836693155233932) (lf 837769590141796376) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957927) (lf 129749620613156) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892519) (lf 9002839851673342902292) (lf 1892519) (lf 1892519)) (lf 3277107)) (node (node (lf 1286173) (lf 113260972589096) (lf 1286173) (lf 1286173)) (node (lf 1441222253261226016) (lf 1098976173398679602) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 13577380161132323012656) (lf 909818389160394790) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3260781))) (node (node (node (lf 4630683653) (lf 1135014320159031342) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 105013293342740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131955422773392) (lf 666607514057605128) (lf 131955422773392) (lf 131955422773392)) (node (lf 139105067245789) (lf 9003001997752602951730) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944059559941) (lf 783705505637187600) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 860278798225293332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778319) (lf 7231790286609372577804) (lf 778319) (lf 778319)) (lf 3440913)) (node (node (lf 12013756563) (lf 14630469656) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 990883183862710310) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315742795) (lf 9002920916466635718676) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 121506572230797) (lf 1080959575597318190) (lf 121506572230797) (lf 121506572230797)) (node (lf 15302435010) (lf 882808887433527356) (lf 15302435010) (lf 15302435010)) (node (lf 7718199347) (lf 1098971775351783466) (lf 7718199347) (lf 7718199347)) (lf 3506553))) (node (node (node (lf 9597689991) (lf 1135009371618508858) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 747672311309844488) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734814781461) (lf 909801896485879816) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513899808129212) (lf 7748569363040101335100) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9731956875) (lf 1080943082922901520) (lf 9731956875) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 936830092729516052) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925349) (lf 9002839847275296391180) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 3691192343) (lf 8855220867485170778140) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 1098971775352168490) (lf 102816351084699) (lf 102816351084699)) (node (lf 1639378441600868458) (lf 107756703318052) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3375433)) (node (node (lf 270363) (lf 113261912113206) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 936856487451033668) (lf 40136939708425) (lf 40136939708425)) (node (lf 13724936103172250681444) (lf 945857082320945200) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878287698908119056)))) (node (node (node (node (lf 90119) (lf 13087211544) (lf 90119) (lf 90119)) (node (lf 855771900466610318) (lf 16107044936) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 61028197556295) (lf 936859779543466058) (lf 61028197556295) (lf 61028197556295)) (node (lf 1693423836756607032) (lf 945864778902454320) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 79791760605869320014209028) (lf 138549404860536) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745452171) (lf 1098983321566609416) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139091) (lf 1062924286098276360) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 9002956978249003581520) (lf 2023615) (lf 2023615))) (node (node (lf 82209907429036952849072140) (lf 819747494782369816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134153036562610) (lf 107758515421220) (lf 134153036562610) (lf 134153036562610)) (node (lf 6778560549) (lf 882786895388868628) (lf 6778560549) (lf 6778560549)) (lf 3195179)) (node (node (lf 6107389979) (lf 9298239962830412316700) (lf 6107389979) (lf 6107389979)) (node (lf 1548445) (lf 860288695843356722) (lf 1548445) (lf 1548445)) (node (lf 16040943791) (lf 1098986069003108388) (lf 16040943791) (lf 16040943791)) (lf 3391835))) (node (node (node (lf 1335443) (lf 783718705078321192) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 14630715482) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 1098993765584724050) (lf 1712209) (lf 1712209)) (node (lf 68727732084845) (lf 8707691962986127622194) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5033517067) (lf 85771570872336) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 909832137485139980) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 7453367386077380771848) (lf 68725718605853) (lf 68725718605853)) (lf 3293443)) (node (node (lf 1543675923) (lf 981884780365135896) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 105014500917286) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577781927) (lf 7674692292762348781588) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 33537050976269) (lf 11275272232) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 882806688410271800) (lf 680003) (lf 680003)) (node (lf 17248952557) (lf 7453286337776762372134) (lf 17248952557) (lf 17248952557)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 12214362166) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 107764958093380) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512450370236071954) (lf 6936642379230459625480) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 141304224719085) (lf 8707755016679445807160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1206980094170578948) (lf 6863008529720864587792) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7583703087) (lf 81370236190740) (lf 7583703087) (lf 7583703087)) (node (lf 2105553) (lf 828739301008506892) (lf 2105553) (lf 2105553)) (lf 3277077)) (node (node (lf 1220629) (lf 113255335444504) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 1098969576328912934) (lf 66524279021593) (lf 66524279021593)) (node (lf 16846266603) (lf 9002956945263654748180) (lf 16846266603) (lf 16846266603)) (lf 3178821)) (node (node (lf 103914654638221) (lf 11677925422) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 909830485197799484) (lf 1630279) (lf 1630279)) (node (lf 16443662515) (lf 8707691958588081111082) (lf 16443662515) (lf 16443662515)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 13826023502) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 801715506838388744) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045589) (lf 6789149491433807593480) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056863) (lf 7453376426261984362564) (lf 1056863) (lf 1056863))) (node (node (lf 11745222795) (lf 131951059927056) (lf 11745222795) (lf 11745222795)) (node (lf 12550824083) (lf 990873288258060308) (lf 12550824083) (lf 12550824083)) (node (lf 1925351) (lf 9002956940865608237068) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 12282159239) (lf 100066027552796) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 107764957872176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175177963) (lf 115454224236580) (lf 16175177963) (lf 16175177963)) (lf 3293515)) (node (node (lf 221199) (lf 138550679928886) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 990899682979577924) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250566740) (lf 882808885621522480) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 837759150552727568)))) (node (node (node (node (lf 1106053) (lf 837759151358033948) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 119852807913544) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967755) (lf 1062960569982378058) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255135803) (lf 936859778536783920) (lf 8255135803) (lf 8255135803))) (node (node (lf 79174032212100) (lf 837748699420622864) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167055019) (lf 76972189581324) (lf 129205167055019) (lf 129205167055019)) (node (lf 138003542139035) (lf 7231952413996934955016) (lf 138003542139035) (lf 138003542139035)) (lf 8658067569)) (node (node (lf 114908697059465) (lf 92367030124568) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 111057050353700) (lf 1499191) (lf 1499191)) (node (lf 16443613413) (lf 945837291111579668) (lf 16443613413) (lf 16443613413)) (lf 3326251)) (node (node (lf 12550643867) (lf 8855220874082240544808) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 891817741525762098) (lf 1564859) (lf 1564859)) (node (lf 8855513644349823500462) (lf 765703199339659302) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277149))) (node (node (node (lf 872488965) (lf 981877088682983464) (lf 872488965) (lf 872488965)) (node (lf 10773348921001831055364) (lf 16912449656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843385361) (lf 1098999263142862940) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727329366109) (lf 9002857882564526833714) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624254603) (lf 6420223621556246741008) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 990896930777956364) (lf 61026049810471) (lf 61026049810471)) (node (lf 12839492372788973043740) (lf 9002893888271801679880) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3260681)) (node (node (lf 3422773267) (lf 102262634922008) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 882810541465698342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16108011748) (lf 7453367392674450538516) (lf 16108011748) (lf 16108011748)) (lf 3440955)) (node (node (lf 85835946946058649289785356) (lf 100067235512366) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 945860937456959544) (lf 1728707) (lf 1728707)) (node (lf 1153054011731837136) (lf 7674674288259443916838) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3277173))) (node (node (node (lf 882786900221427845) (lf 981884785264377910) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8486322024707362447522) (lf 134153237332063) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698569875) (lf 8707529810309797806088) (lf 14698569875) (lf 14698569875)) (node (lf 141304224653501) (lf 7305793462074738245692) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 9731940485) (lf 819734305072136208) (lf 9731940485) (lf 9731940485)) (node (lf 62125695639569) (lf 846758100181942292) (lf 62125695639569) (lf 62125695639569)) (node (lf 843877) (lf 882782497342357516) (lf 843877) (lf 843877)) (lf 3408153)) (node (node (lf 10182981046451145187346) (lf 8053751832) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 33539064487979) (lf 882810541734133802) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040943787) (lf 828753594659684388) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 121508719730837) (lf 1135002771931168814) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736542807803314182) (lf 990895278490615868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16846315699) (lf 882803388063301680) (lf 16846315699) (lf 16846315699)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 14631329882) (lf 13356032135) (lf 13356032135)) (node (lf 10920724719606218145800) (lf 882810539452432392) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1728711) (lf 7231889363602151653384) (lf 1728711) (lf 1728711)) (node (lf 974959) (lf 9002947964452679057476) (lf 974959) (lf 974959))) (node (node (lf 13892968591) (lf 981863889644453904) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1098959680724262932) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990891) (lf 882786895388770324) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 18143619751945) (lf 8855274910680699322396) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 111063492804656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980517101) (lf 1098976173398310948) (lf 16980517101) (lf 16980517101)) (lf 3178833)) (node (node (lf 778255) (lf 1135007169977974838) (lf 778255) (lf 778255)) (node (lf 12175328519691862294538) (lf 1098986074036666436) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2023543) (lf 945859281344233520) (lf 2023543) (lf 2023543)) (lf 1080971122617221136)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (node (lf 1319069) (lf 131955220676686) (lf 1319069) (lf 1319069)) (node (lf 131405532717255) (lf 990906273606893648) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980598971) (lf 1062963868517138480) (lf 16980598971) (lf 16980598971))) (node (node (lf 92368641532036) (lf 79170474541072) (lf 92368641532036) (lf 92368641532036)) (node (lf 15906201741) (lf 76972189679628) (lf 15906201741) (lf 15906201741)) (node (lf 1126020867820241098) (lf 8707691939896383438856) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1056881)) (node (node (lf 114909770817673) (lf 11677319192) (lf 114909770817673) (lf 114909770817673)) (node (lf 11437233557518980268054) (lf 115455096930340) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6912794663) (lf 6936777493816350752788) (lf 6912794663) (lf 6912794663)) (lf 3244337)) (node (node (lf 12550627467) (lf 9297996775047603634216) (lf 12550627467) (lf 12550627467)) (node (lf 3825606689) (lf 990896933328093234) (lf 3825606689) (lf 3825606689)) (node (lf 70926084186193) (lf 801731996492890150) (lf 70926084186193) (lf 70926084186193)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 11678277678) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137479) (lf 119854821228628) (lf 56628540137479) (lf 56628540137479)) (node (lf 16174948559) (lf 630578717843881992) (lf 16174948559) (lf 16174948559)) (node (lf 114852675792889672658419772) (lf 9002902918560800620594) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13624369291) (lf 6715398548333900709904) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 1098983321835044876) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103053766813) (lf 9003074032256896827400) (lf 139103053766813) (lf 139103053766813)) (lf 3244301)) (node (node (lf 12013707411) (lf 119852807815192) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 936853736994242598) (lf 1515577) (lf 1515577)) (node (lf 16108011688) (lf 9002893894868871446548) (lf 16108011688) (lf 16108011688)) (lf 3350935)) (node (node (lf 86322065875085) (lf 9297978763947629002798) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953868501719538221060) (lf 1062950674377728056) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852679251) (lf 7748542329347709157414) (lf 7852679251) (lf 7852679251)) (lf 3375481))) (node (node (node (lf 4764803079) (lf 1135014320695902262) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 666607518017028104) (lf 1384489) (lf 1384489)) (node (lf 51132995625029) (lf 828737101985251336) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104127525053) (lf 7674737350748855124028) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1171471) (lf 8855274904083629555728) (lf 1171471) (lf 1171471)) (node (lf 32439284424723) (lf 891794096455729172) (lf 32439284424723) (lf 32439284424723)) (node (lf 942183) (lf 7231925394598193938444) (lf 942183) (lf 942183)) (lf 3375389)) (node (node (lf 10537312403) (lf 9297915703657241051164) (lf 10537312403) (lf 10537312403)) (node (lf 11585104750433446215706) (lf 990896932791222314) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1941613) (lf 93461709930532) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 8117414157133615939732) (lf 102266795671606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127007486173319) (lf 891820491177246788) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727597867123) (lf 882806686598234160) (lf 68727597867123) (lf 68727597867123)) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 1597560) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524425) (lf 909801897895477256) (lf 12416524425) (lf 12416524425)) (node (lf 1630359) (lf 828737101985349640) (lf 1630359) (lf 1630359)) (node (lf 2105595) (lf 8707854102468317904964) (lf 2105595) (lf 2105595))) (node (node (lf 26939175854089) (lf 1134986279257047056) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685041813) (lf 12818186276) (lf 12685041813) (lf 12685041813)) (node (lf 1990819) (lf 747678905225494548) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 10330320810210796666888) (lf 10469670940) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860061) (lf 115461539381296) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211023) (lf 1062950674377408548) (lf 7584211023) (lf 7584211023)) (lf 3342673)) (node (node (lf 1319055) (lf 12483231802) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212802) (lf 936857580520210502) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880247) (lf 891820483057057840) (lf 16577880247) (lf 16577880247)) (lf 107214061027352))))) (node (node (node (node (node (lf 90117) (lf 548888) (lf 90117) (lf 90117)) (node (lf 1237135) (lf 13825065032) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 1062958370959122502) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515448) (lf 1062957271447273520) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 79791760605864921497911300) (lf 1135020366734786638) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736874783047434250) (lf 990896930509520904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961242) (lf 936823494652854280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 9003002008747719229510) (lf 2056431) (lf 2056431))) (node (node (lf 44533509398537) (lf 1080949679992307736) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443187349) (lf 105015977410596) (lf 16443187349) (lf 16443187349)) (node (lf 7315693605) (lf 9002776801278559600660) (lf 7315693605) (lf 7315693605)) (lf 3424553)) (node (node (lf 1269787) (lf 8043708243428550230044) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 129749620613168) (lf 12685107357) (lf 12685107357)) (node (lf 16175194319) (lf 945863679390810148) (lf 16175194319) (lf 16175194319)) (lf 3293523))) (node (node (node (lf 1204363) (lf 981874339434151964) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 983124) (lf 417827) (lf 417827)) (node (lf 1071971074416656526) (lf 1062964973599031378) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846119099) (lf 1062970465587003440) (lf 16846119099) (lf 16846119099))) (node (node (lf 5033271307) (lf 6420169578360718196752) (lf 5033271307) (lf 5033271307)) (node (lf 129754989936780) (lf 882782499154460684) (lf 129754989936780) (lf 129754989936780)) (node (lf 1810525) (lf 7674692286165279014920) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 936836693155233928) (lf 100060390408216) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957911) (lf 134153237332004) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040911047) (lf 7231970434992514236436) (lf 16040911047) (lf 16040911047)) (lf 3309875)) (node (node (lf 15944730714125) (lf 11274977320) (lf 15944730714125) (lf 15944730714125)) (node (lf 565315) (lf 860290895269298232) (lf 565315) (lf 565315)) (node (lf 16175194349) (lf 936839987327270950) (lf 16175194349) (lf 16175194349)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 837769597188259894) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 12818571300) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 6272559592575707807752) (lf 1728595) (lf 1728595)) (node (lf 139105067245757) (lf 9003074055346641010738) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9887580933094851559428) (lf 8855220860888101011472) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 747678908379611156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810641) (lf 7748299120674179547148) (lf 1810641) (lf 1810641)) (lf 3490065)) (node (node (lf 14161240211) (lf 16107044888) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 1062954526560845862) (lf 3825541145) (lf 3825541145)) (node (lf 7315742763) (lf 7748569341049868779540) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 88521223348365) (lf 11677630510) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 891817742196850748) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577896691) (lf 7231925411090868355114) (lf 16577896691) (lf 16577896691)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1335368) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 105012487651336) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158293) (lf 936823494652755976) (lf 64327135158293) (lf 64327135158293)) (node (lf 9335178535360133824700) (lf 8117504244514963456060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9731956871) (lf 113259361976336) (lf 9731956871) (lf 9731956871)) (node (lf 12550856883) (lf 945860935041040404) (lf 12550856883) (lf 12550856883)) (node (lf 1990885) (lf 7748515293456293724172) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 3691175943) (lf 783712105122873372) (lf 3691175943) (lf 3691175943)) (node (lf 138001260109995) (lf 105015306240048) (lf 138001260109995) (lf 138001260109995)) (node (lf 1639378441399517284) (lf 108856349163556) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162443)) (node (node (lf 270359) (lf 12214501430) (lf 270359) (lf 270359)) (node (lf 44535120453641) (lf 936856481008582724) (lf 44535120453641) (lf 44535120453641)) (node (lf 13724936103172250681428) (lf 990893079265738800) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 756694357259911184)))) (node (node (node (node (lf 155655) (lf 138549404860440) (lf 155655) (lf 155655)) (node (lf 2214830105) (lf 983112) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 990902981514461258) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056315) (lf 990900775847247920) (lf 2056315) (lf 2056315))) (node (node (lf 92918464454791) (lf 702640708586242064) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772016811) (lf 1098953083654496264) (lf 15772016811) (lf 15772016811)) (node (lf 121510733439131) (lf 1098953083654111240) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958079) (lf 9003002015344788996178) (lf 1958079) (lf 1958079))) (node (node (lf 82209907429036952849072136) (lf 92363808899096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134152768077972) (lf 108864469516324) (lf 134152768077972) (lf 134152768077972)) (node (lf 1941733) (lf 891794094777827348) (lf 1941733) (lf 1941733)) (lf 3244331)) (node (node (lf 85232590957988797898440714) (lf 6715398561528040243240) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2072765) (lf 860290894866645042) (lf 2072765) (lf 2072765)) (node (lf 16040911055) (lf 936857579513495588) (lf 16040911055) (lf 16040911055)) (lf 3490139))) (node (node (node (lf 1597587) (lf 819747502097350696) (lf 1597587) (lf 1597587)) (node (lf 1315073083908046852) (lf 138553095848026) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 62127843434569) (lf 1062970471157170268) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727732019261) (lf 9002839868166017318962) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9597722763) (lf 8043483056850111528976) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 936825694683004940) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725718556701) (lf 7748515291257270468616) (lf 68725718556701) (lf 68725718556701)) (lf 3318163)) (node (node (lf 1812111379) (lf 100063611633688) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 860285396503117862) (lf 100617327796375) (lf 100617327796375)) (node (lf 15503777959) (lf 7748479269057321205780) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 51129237020685) (lf 138549740404776) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 891817741928415288) (lf 1614019) (lf 1614019)) (node (lf 16175177937) (lf 9002812839971183280166) (lf 16175177937) (lf 16175177937)) (lf 3539313))) (node (node (node (lf 10000375941) (lf 13087719478) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 115461539487826) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020455122562727954) (lf 7231790284410349322248) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141304224719069) (lf 9002902921859335503928) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1206980094371930116) (lf 100065222246416) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 62125695688721) (lf 860285395295158292) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712289) (lf 882782497342259212) (lf 1712289) (lf 1712289)) (lf 3293461)) (node (node (lf 15944596496389) (lf 981897974504865816) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416639145) (lf 105014769352746) (lf 12416639145) (lf 12416639145)) (node (lf 15906726091) (lf 9003001981259928535060) (lf 15906726091) (lf 15906726091)) (lf 3195205)) (node (node (lf 121506840682637) (lf 138550143057966) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106405347394) (lf 936853738470637628) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16577880275) (lf 8117414162626811232298) (lf 16577880275) (lf 16577880275)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 1335380) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 860288693024784392) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135043605) (lf 7231871349203642138632) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007735) (lf 8117477227315245695044) (lf 1007735) (lf 1007735))) (node (node (lf 13892706443) (lf 9664659472) (lf 13892706443) (lf 13892706443)) (node (lf 16308986035) (lf 1062954525352886292) (lf 16308986035) (lf 16308986035)) (node (lf 1990887) (lf 747678904554389524) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 1237127) (lf 819740899725983772) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029098) (lf 107758515421232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980484331) (lf 120952453464100) (lf 16980484331) (lf 16980484331)) (lf 3342667)) (node (node (lf 778267) (lf 927841584434233398) (lf 778267) (lf 778267)) (node (lf 12175328519692063694914) (lf 990899676537126980) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980549875) (lf 891816085010481200) (lf 16980549875) (lf 16980549875)) (lf 878304191582781456)))) (node (node (node (node (lf 1138821) (lf 107212853280796) (lf 1138821) (lf 1138821)) (node (lf 270361) (lf 138546787582024) (lf 270361) (lf 270361)) (node (lf 114912858300559) (lf 1098989372571549770) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980599027) (lf 1098989367538040880) (lf 16980599027) (lf 16980599027))) (node (node (lf 756683911430455428) (lf 79169669234704) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 860278797688422412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003407855819) (lf 7453313342881852227592) (lf 138003407855819) (lf 138003407855819)) (lf 1056893)) (node (node (lf 88520417976457) (lf 819750793317302296) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772796967) (lf 114362027737124) (lf 31339772796967) (lf 31339772796967)) (node (lf 15906676933) (lf 990873288056373268) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 14698127515) (lf 100066832859176) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 891810589130145842) (lf 1564855) (lf 1564855)) (node (lf 1974385) (lf 6936741474914936373286) (lf 1974385) (lf 1974385)) (lf 3342685))) (node (node (node (lf 1409359877) (lf 1134999476013858856) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 981897974504915022) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1513271052884099144) (lf 1099008064269221996) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 68727329366077) (lf 7674728338052042227762) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11476787339) (lf 92368640737296) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842871013457934) (lf 990868890211549196) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1567320846287716380) (lf 8707773004689676255240) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3293449)) (node (node (lf 5570453523) (lf 1135009369000722456) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 882796792805621798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131956832239784) (lf 7674728321559367811092) (lf 131956832239784) (lf 131956832239784)) (lf 3506491)) (node (node (lf 85837127663781805736280084) (lf 819750795330633774) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 990896933730746424) (lf 1613893) (lf 1613893)) (node (lf 1990771) (lf 8707691956389057855526) (lf 1990771) (lf 1990771)) (lf 3309941))) (node (node (node (lf 1105927) (lf 100066497855542) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 860264503768612872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309182611) (lf 9002677715489687502856) (lf 16309182611) (lf 16309182611)) (node (lf 139104664527069) (lf 7674728343549600366652) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537279629) (lf 9297978747454954586128) (lf 10537279629) (lf 10537279629)) (node (lf 7583703057) (lf 882810540257738772) (lf 7583703057) (lf 7583703057)) (node (lf 876645) (lf 891789696731316236) (lf 876645) (lf 876645)) (lf 3424537)) (node (node (lf 10182981044251920580612) (lf 1135039055815114776) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 882798991828877354) (lf 32439015923739) (lf 32439015923739)) (node (lf 16846250187) (lf 882796790993436708) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 121508719730829) (lf 1080959576134516782) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736546106338197510) (lf 1062954528037240892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16309182643) (lf 936846584397054000) (lf 16309182643) (lf 16309182643)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 882780300131205128) (lf 101716168335497) (lf 101716168335497)) (node (lf 2023635) (lf 7453250292487068925960) (lf 2023635) (lf 2023635)) (node (lf 974943) (lf 8117513256112264724548) (lf 974943) (lf 974943))) (node (node (lf 7600842263877932630150) (lf 79172890951696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685090995) (lf 105014500835364) (lf 12685090995) (lf 12685090995)) (node (lf 1925315) (lf 945837291111481364) (lf 1925315) (lf 1925315)) (lf 3227941)) (node (node (lf 31337759285257) (lf 837755300651417628) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 111057050353712) (lf 1548349) (lf 1548349)) (node (lf 16980484325) (lf 882806686598234148) (lf 16980484325) (lf 16980484325)) (lf 3211601)) (node (node (lf 10551960966120767406094) (lf 12482838586) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 99740291233317385788735498) (lf 1098986069003329604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 990895278289027120) (lf 8121147495) (lf 8121147495)) (lf 1134996725959720976)))) (node (node (node (node (lf 1138823) (lf 13087506460) (lf 1138823) (lf 1138823)) (node (lf 1319057) (lf 13825409102) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 1062963868517261392) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315739) (lf 1098992666072973360) (lf 16846315739) (lf 16846315739))) (node (node (lf 1138699) (lf 981863889643962384) (lf 1138699) (lf 1138699)) (node (lf 15906349197) (lf 860285394758287372) (lf 15906349197) (lf 15906349197)) (node (lf 990912328639266970) (lf 9002839845076273135624) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249050865)) (node (node (lf 720655664502898824) (lf 1080959575597105176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11437512781245968695334) (lf 120959097602084) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1958119) (lf 7748434233061047418900) (lf 1958119) (lf 1958119)) (lf 3162419)) (node (node (lf 14698111115) (lf 11274879016) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253529727024) (lf 990889780932476978) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 62129722499121) (lf 828753594659766310) (lf 62129722499121) (lf 62129722499121)) (lf 3178861))) (node (node (node (lf 2483134469) (lf 13087653934) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1135039055815180400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448465) (lf 7231754255613330292744) (lf 14027448465) (lf 14027448465)) (node (lf 114852675792889672658288700) (lf 9002920932959310135346) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13624500363) (lf 6862972500923845558288) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 1098955282677751820) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980353181) (lf 666609713080860684) (lf 16980353181) (lf 16980353181)) (lf 3293453)) (node (node (lf 14161191059) (lf 8053653528) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 936839988334166054) (lf 3825655849) (lf 3825655849)) (node (lf 16107995304) (lf 7748524305053594992660) (lf 16107995304) (lf 16107995304)) (lf 3375425)) (node (node (lf 103914386186389) (lf 102266258800686) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940559313576148996) (lf 1098983324787834936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852679219) (lf 8707773021182350671910) (lf 7852679219) (lf 7852679219)) (lf 3408249))) (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 105012487553032) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327672045651) (lf 846751500763168776) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445872513900345131228) (lf 8117459208518689669180) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3154255887) (lf 9664266256) (lf 3154255887) (lf 3154255887)) (node (lf 63225878470707) (lf 909832138022010900) (lf 63225878470707) (lf 63225878470707)) (node (lf 942187) (lf 9002812825677532119052) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 10537312389) (lf 6862972507520915324956) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 1062954526829281322) (lf 103916399648939) (lf 103916399648939)) (node (lf 13429788193594314408036) (lf 97859890708516) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260743)) (node (node (lf 8117414157133615939724) (lf 837769591886659638) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503777927) (lf 891820484734795844) (lf 15503777927) (lf 15503777927)) (node (lf 66528306159701) (lf 891813885987192880) (lf 66528306159701) (lf 66528306159701)) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 16912769148) (lf 40133852274697) (lf 40133852274697)) (node (lf 101166412513416) (lf 936853734980976648) (lf 101166412513416) (lf 101166412513416)) (node (lf 2023575) (lf 846751500763267080) (lf 2023575) (lf 2023575)) (node (lf 2105591) (lf 9003002007648207601732) (lf 2105591) (lf 2105591))) (node (node (lf 44531361898505) (lf 783712100156669976) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443220147) (lf 6375735332) (lf 16443220147) (lf 16443220147)) (node (lf 8929278100447367282850) (lf 6936723450620822208532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 10330428900450345598996) (lf 119857237147676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107741) (lf 115455096930352) (lf 8389107741) (lf 8389107741)) (node (lf 7584210991) (lf 936852081955274788) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 1564833) (lf 138550948364346) (lf 1564833) (lf 1564833)) (node (lf 981897982089117834) (lf 945864786217418822) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023655) (lf 909834881834975280) (lf 2023655) (lf 2023655)) (lf 107214597963800))))) (node (node (node (node (node (lf 155653) (lf 1597464) (lf 155653) (lf 155653)) (node (lf 1564823) (lf 688200) (lf 1564823) (lf 1564823)) (node (lf 44535523139655) (lf 1098987173548294214) (lf 44535523139655) (lf 44535523139655)) (node (lf 1693419988264583224) (lf 1098986069003108400) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 79791760605869319544422404) (lf 1135020368882270286) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736881380117200906) (lf 990866691188293640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357895706) (lf 945830694041813000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 9002947967751213940810) (lf 2056383) (lf 2056383))) (node (node (lf 82208726765350394861289480) (lf 1134992876326060056) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16443220117) (lf 103360468844580) (lf 16443220117) (lf 16443220117)) (node (lf 7852564549) (lf 828743699055116308) (lf 7852564549) (lf 7852564549)) (lf 3506473)) (node (node (lf 3959660571) (lf 85769960718364) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 134153237332016) (lf 16980091067) (lf 16980091067)) (node (lf 16175194287) (lf 990899676335603748) (lf 16175194287) (lf 16175194287)) (lf 3342675))) (node (node (node (lf 1335435) (lf 89620667629596) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 16912449620) (lf 1368227) (lf 1368227)) (node (lf 1071971074416623758) (lf 1062964968028889170) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9298289549712696230074) (lf 1098999263142838320) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2885804043) (lf 6715317483540607893520) (lf 2885804043) (lf 2885804043)) (node (lf 129754989936780) (lf 891817738975625228) (lf 129754989936780) (lf 129754989936780)) (node (lf 68725718605909) (lf 8117414143935113560072) (lf 68725718605909) (lf 68725718605909)) (lf 3219847)) (node (node (lf 936836693155217544) (lf 12214255640) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669491) (lf 134148203995172) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040911015) (lf 7305757411287486660628) (lf 16040911015) (lf 16040911015)) (lf 3326259)) (node (node (lf 33537051025429) (lf 119858042454056) (lf 33537051025429) (lf 33537051025429)) (node (lf 581699) (lf 846777891391242296) (lf 581699) (lf 581699)) (node (lf 132507192107217) (lf 945847186716229670) (lf 132507192107217) (lf 132507192107217)) (lf 3375473))) (node (node (node (lf 9463472261) (lf 12214255651) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 105014501302310) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470512453668838203458) (lf 666607514862911496) (lf 12470512453668838203458) (lf 12470512453668838203458)) (node (lf 139105067180253) (lf 8707746009480191049784) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1206973497100812292) (lf 783705508053106704) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719401) (lf 860280997248581652) (lf 3288719401) (lf 3288719401)) (node (lf 2105565) (lf 9002677717688710758412) (lf 2105565) (lf 2105565)) (lf 3522833)) (node (node (lf 14161436819) (lf 983064) (lf 14161436819) (lf 14161436819)) (node (lf 8120639529) (lf 1062940778773078054) (lf 8120639529) (lf 8120639529)) (node (lf 7181262891) (lf 9002947938064399990804) (lf 7181262891) (lf 7181262891)) (lf 3522881)) (node (node (lf 103914654638229) (lf 119858445107246) (lf 103914654638229) (lf 103914654638229)) (node (lf 125357547602052) (lf 891816086688284732) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846332147) (lf 9002812842170206535722) (lf 16846332147) (lf 16846332147)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1597512) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 74773166424072) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045637) (lf 1062924286098178056) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445872510601273245884) (lf 8117513251714218213436) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11745239183) (lf 9664364560) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 945837291984273428) (lf 12282388627) (lf 12282388627)) (node (lf 1876163) (lf 9002893890470824935436) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 12282159251) (lf 9297942725255005323292) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 105015708942384) (lf 138001260109979) (lf 138001260109979)) (node (lf 1639378441600868452) (lf 111055640854564) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195211)) (node (node (lf 778273) (lf 131953610063926) (lf 778273) (lf 778273)) (node (lf 44535120437257) (lf 945863686705791044) (lf 44535120437257) (lf 44535120437257)) (node (lf 13724918087124272316500) (lf 1062950674377408560) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 878297594512916496)))) (node (node (node (node (lf 155659) (lf 756694358065217564) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 16912449608) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929465358) (lf 990902975072010314) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615707) (lf 1062958370958917680) (lf 8389615707) (lf 8389615707))) (node (node (lf 92918464454789) (lf 783705503086870544) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550758539) (lf 860268902083624972) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139083) (lf 7231925392399170682888) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058960071049406) (lf 9003074072938827055186) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 79724190736521) (lf 11274616856) (lf 79724190736521) (lf 79724190736521)) (node (lf 134153036513428) (lf 108858027065380) (lf 134153036513428) (lf 134153036513428)) (node (lf 2007269) (lf 909808493555744788) (lf 2007269) (lf 2007269)) (lf 3260715)) (node (node (lf 10537361555) (lf 6862972514117985091624) (lf 10537361555) (lf 10537361555)) (node (lf 16980091037) (lf 882810542271004722) (lf 16980091037) (lf 16980091037)) (node (lf 16040911023) (lf 990907372917112868) (lf 16040911023) (lf 16040911023)) (lf 3178845))) (node (node (node (lf 7158066364012550996100) (lf 837761900606865448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315106069458231330) (lf 16107110512) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 44535523123217) (lf 1062970465587028060) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926889558125) (lf 7231970451485188653106) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10403029131) (lf 8855139796094808195088) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 945860934504169484) (lf 26941189316623) (lf 26941189316623)) (node (lf 1567320846287716436) (lf 8117450172732132589576) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3326211)) (node (node (lf 3422724115) (lf 102259413696536) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 860288695038050342) (lf 135801968418983) (lf 135801968418983)) (node (lf 16175128745) (lf 8117414150532183326740) (lf 16175128745) (lf 16175128745)) (lf 3359035)) (node (node (lf 51131384569877) (lf 6863008546213539004462) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 891813887665029176) (lf 1630403) (lf 1630403)) (node (lf 141303419347153) (lf 7231952430489609371686) (lf 141303419347153) (lf 141303419347153)) (lf 3178869))) (node (node (node (lf 13221601413) (lf 100066497560630) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 120959097626716) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 7748299118475156291592) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141304224719037) (lf 8707773031077955321912) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731940491) (lf 819734302656217104) (lf 9731940491) (lf 9731940491)) (node (lf 3288670225) (lf 860288693830090772) (lf 3288670225) (lf 3288670225)) (node (lf 2105505) (lf 936825693676011532) (lf 2105505) (lf 2105505)) (lf 3326229)) (node (node (lf 46731190542357) (lf 1135020364117164056) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416630952) (lf 93464864096298) (lf 12416630952) (lf 12416630952)) (node (lf 15906726059) (lf 9003074038853966594068) (lf 15906726059) (lf 15906726059)) (lf 3227973)) (node (node (lf 103914386137229) (lf 1080959575597416494) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027628456416746422278) (lf 945860937725395004) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16577880243) (lf 7305793452179133595690) (lf 16577880243) (lf 16577880243)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 1597524) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061833) (lf 860290892048072712) (lf 31339370061833) (lf 31339370061833)) (node (lf 12544308438262509879364) (lf 7305658325498614562824) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007727) (lf 9002920942854914785348) (lf 1007727) (lf 1007727))) (node (node (lf 11745222791) (lf 138548129792016) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 1062930883168428052) (lf 16308920467) (lf 16308920467)) (node (lf 1892547) (lf 81367081975828) (lf 1892547) (lf 1892547)) (lf 3522847)) (node (node (lf 1499287) (lf 102265050841116) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029082) (lf 108864469516336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139104396091621) (lf 129749620228132) (lf 139104396091621) (lf 139104396091621)) (lf 3490127)) (node (node (lf 188431) (lf 100063611879478) (lf 188431) (lf 188431)) (node (lf 12175256455500754599946) (lf 1062957277017636932) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980549861) (lf 909830483788398640) (lf 16980549861) (lf 16980549861)) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (node (lf 270353) (lf 13825114190) (lf 270353) (lf 270353)) (node (lf 131405666967751) (lf 945870283775557712) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980599019) (lf 945870276460675120) (lf 16980599019) (lf 16980599019))) (node (node (lf 92368171745412) (lf 9663873040) (lf 92368171745412) (lf 92368171745412)) (node (lf 12684976269) (lf 860280996711710732) (lf 12684976269) (lf 12684976269)) (node (lf 138003407855771) (lf 7674674271766769500168) (lf 138003407855771) (lf 138003407855771)) (lf 8658034801)) (node (node (lf 114908697043081) (lf 837765192095219736) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239992635415) (lf 114355585286180) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443547845) (lf 1062930883168043028) (lf 16443547845) (lf 16443547845)) (lf 3506479)) (node (node (lf 12550627475) (lf 819747499211669544) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 936846585403932722) (lf 1564847) (lf 1564847)) (node (lf 62129856946257) (lf 7231889380094826070054) (lf 62129856946257) (lf 62129856946257)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 819750800632234030) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 981897976518230094) (lf 1368103) (lf 1368103)) (node (lf 1513254010252492816) (lf 1099008059235991647) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 68727329235005) (lf 7748515314347014651954) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13624270987) (lf 756683907872915472) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842871013425166) (lf 1062954524816015372) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16980353243) (lf 8117513223126915891208) (lf 16980353243) (lf 16980353243)) (lf 3326217)) (node (node (lf 10134659219) (lf 589848) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 891817740720455718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131956832239784) (lf 7748515297854340235284) (lf 131956832239784) (lf 131956832239784)) (lf 3178813)) (node (node (lf 85837127663781805736280076) (lf 8855256906177794457646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734143692805) (lf 990893079467360312) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986913395) (lf 7453367402570055188518) (lf 7986913395) (lf 7986913395)) (lf 3342709))) (node (node (node (lf 1006706695) (lf 107214598504502) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 630578720997998600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361344659) (lf 747672307484622856) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664527037) (lf 8117450201319434911804) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537246853) (lf 102264245534736) (lf 10537246853) (lf 10537246853)) (node (lf 11216124826914795094032) (lf 882786897200971796) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 942181) (lf 936825693676109836) (lf 942181) (lf 942181)) (lf 3490073)) (node (node (lf 10182981046450943836164) (lf 6862945485923151052828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104750433446281258) (lf 909832139498405930) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16846250155) (lf 909818389160312868) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 6936696433977169445004) (lf 9298239972726016966702) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503843527) (lf 1062952873400983612) (lf 15503843527) (lf 15503843527)) (node (lf 9224480056519836713138) (lf 1098976173398310960) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408255))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (node (lf 12416524455) (lf 891817738707189768) (lf 12416524455) (lf 12416524455)) (node (lf 1728663) (lf 8707628889501600137224) (lf 1728663) (lf 1728663)) (node (lf 909407) (lf 8707809066472044118084) (lf 909407) (lf 909407))) (node (node (lf 1187857) (lf 1080943083460100112) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 91265840758820) (lf 12416606357) (lf 12416606357)) (node (lf 1925283) (lf 990873288056274964) (lf 1925283) (lf 1925283)) (lf 3260709)) (node (node (lf 31338296188937) (lf 10469572636) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094124061) (lf 114362027737136) (lf 4094124061) (lf 4094124061)) (node (lf 1135039063399416036) (lf 891813885987192868) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244369)) (node (node (lf 1319067) (lf 12482936890) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 909835982755938374) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 1062952873400696880) (lf 8121147447) (lf 8121147447)) (lf 89620666875928)))) (node (node (node (node (lf 1204359) (lf 927831143905607708) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 138552290541646) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 1098992671106433104) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315707) (lf 990907372917112880) (lf 16846315707) (lf 16846315707))) (node (node (lf 1006739467) (lf 1080943082922508304) (lf 1006739467) (lf 1006739467)) (node (lf 12617859212) (lf 860288693293219852) (lf 12617859212) (lf 12617859212)) (node (lf 1126020867820241050) (lf 7231970428395444469768) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105597)) (node (node (lf 7674566190327676371080) (lf 95665565057048) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11437512781245968695318) (lf 120952655151140) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2023655) (lf 9002812830075578630164) (lf 2023655) (lf 2023655)) (lf 3195187)) (node (node (lf 14698373275) (lf 92364614467624) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253529727008) (lf 1062954527366152242) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13577380161132323242032) (lf 846767993437683750) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 1080971124630487086) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 105012488036360) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 132505178595473) (lf 7748263089678137262088) (lf 132505178595473) (lf 132505178595473)) (node (lf 114852675792889672121417788) (lf 9002947954557074407474) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1155085) (lf 783705504831881232) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 105013292859412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138553297944732) (lf 666609713886167052) (lf 138553297944732) (lf 138553297944732)) (lf 3326221)) (node (node (lf 12013723795) (lf 13825064984) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 945860936248999974) (lf 3825655833) (lf 3825655833)) (node (lf 1925227) (lf 9002902902068126203924) (lf 1925227) (lf 1925227)) (lf 3408193)) (node (node (lf 121506572230805) (lf 837765193840148526) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115941660810297348) (lf 1098979471933562936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986896947) (lf 882798990016774186) (lf 7986896947) (lf 7986896947)) (lf 3424633))) (node (node (node (lf 2617434119) (lf 13087752250) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174565) (lf 74773166325768) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132995624981) (lf 882780298319003656) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445872513900345131196) (lf 7674755365147364638780) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5301739535) (lf 79170474934288) (lf 5301739535) (lf 5301739535)) (node (lf 11289668611578869858322) (lf 909808494965243924) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 106994141370981130044981282) (lf 7231952416195958210572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925)) (node (node (lf 85771907383428) (lf 95667980976156) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648923) (lf 1062942977796333610) (lf 103916399648923) (lf 103916399648923)) (node (lf 13429788193594314408036) (lf 101158828245028) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293511)) (node (node (lf 8117414155484147122316) (lf 12214403126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 909834889686761540) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867109) (lf 909828284765110320) (lf 68727597867109) (lf 68727597867109)) (lf 89619861536784))) (node (node (node (lf 40134926016521) (lf 16913031292) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 936823495659749384) (lf 1400875) (lf 1400875)) (node (lf 135254024700054) (lf 882780298319101960) (lf 135254024700054) (lf 135254024700054)) (node (lf 2105583) (lf 9003074065242245660740) (lf 2105583) (lf 2105583))) (node (node (lf 26939175837705) (lf 837755296490422296) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443138197) (lf 105015306240036) (lf 16443138197) (lf 16443138197)) (node (lf 1876069) (lf 9002758786880050085908) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 10330428896601853558792) (lf 131951865233436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1423205656064114716) (lf 120959097602096) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449731119) (lf 1062952873400696868) (lf 7449731119) (lf 7449731119)) (lf 3195219)) (node (node (lf 1269911) (lf 1135009369000935482) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 945864779774967878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781943) (lf 936856480001851440) (lf 16577781943) (lf 16577781943)) (lf 102265520603160))))) (node (node (node (node (node (lf 286725) (lf 10939727896) (lf 286725) (lf 286725)) (node (lf 1564815) (lf 14630469704) (lf 1564815) (lf 1564815)) (node (lf 61028331806795) (lf 1098987168514957382) (lf 61028331806795) (lf 61028331806795)) (node (lf 1693423836756623416) (lf 936857579513495600) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 79791760605869320014209030) (lf 1135026963804553306) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12550791339) (lf 1062924286098661384) (lf 12550791339) (lf 12550791339)) (node (lf 121510733439179) (lf 990866690986606600) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 9003002010946742485066) (lf 2023663) (lf 2023663))) (node (node (lf 82209907356971112272592904) (lf 783718697226534936) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 103366442500244) (lf 107764957872164) (lf 103366442500244) (lf 103366442500244)) (node (lf 7852564517) (lf 846758097833033748) (lf 7852564517) (lf 7852564517)) (lf 3162411)) (node (node (lf 6107144219) (lf 1134992876326518812) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 134148203995184) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943823) (lf 1062957271447273508) (lf 16040943823) (lf 16040943823)) (lf 3490133))) (node (node (node (lf 1597579) (lf 1134996726765027356) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 131956025983066) (lf 1400995) (lf 1400995)) (node (lf 1071970524325265550) (lf 1098993770618060882) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072701) (lf 1099008059235991600) (lf 2072701) (lf 2072701))) (node (node (lf 2885902347) (lf 6862891436130552741904) (lf 2885902347) (lf 2885902347)) (node (lf 15839232140) (lf 891789698409218060) (lf 15839232140) (lf 15839232140)) (node (lf 51133398294557) (lf 8707709954294892953608) (lf 51133398294557) (lf 51133398294557)) (lf 3285391)) (node (node (lf 1204243) (lf 100061195714584) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 860280998456541222) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577781959) (lf 7453331363877431509012) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 33537319477269) (lf 131952670539816) (lf 33537319477269) (lf 33537319477269)) (node (lf 614467) (lf 882810542673657912) (lf 614467) (lf 614467)) (node (lf 16175194321) (lf 1098969576328527910) (lf 16175194321) (lf 16175194321)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 12215148598) (lf 10000343173) (lf 10000343173)) (node (lf 127005338443943) (lf 105015977697340) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470404363979179180050) (lf 6789068426640514777096) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 139105067180221) (lf 9002893914660080746552) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1206980094371930122) (lf 9297942718657935556624) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3288719377) (lf 105013292957716) (lf 3288719377) (lf 3288719377)) (node (lf 1810593) (lf 76969035464716) (lf 1810593) (lf 1810593)) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 16912449560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 1098983323579875366) (lf 8120639513) (lf 8120639513)) (node (lf 16040960235) (lf 8117513229723985657876) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 121506840682645) (lf 131953073193006) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357547602052) (lf 909832140706365500) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443662547) (lf 7453313361573549899818) (lf 16443662547) (lf 16443662547)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 13825761358) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061861) (lf 860285394489851912) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132995510293) (lf 747672308155727880) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056887) (lf 9003002003250161090620) (lf 1056887) (lf 1056887))) (node (node (lf 13892722831) (lf 119856431841296) (lf 13892722831) (lf 13892722831)) (node (lf 16308953267) (lf 990896931314827284) (lf 16308953267) (lf 16308953267)) (node (lf 1876131) (lf 9002902897670079692812) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 1237139) (lf 6863008536317934354460) (lf 1237139) (lf 1237139)) (node (lf 138001260044443) (lf 105015977410608) (lf 138001260044443) (lf 138001260044443)) (node (lf 139104396091627) (lf 114354578391076) (lf 139104396091627) (lf 139104396091627)) (lf 3244363)) (node (node (lf 221207) (lf 12214796342) (lf 221207) (lf 221207)) (node (lf 12101424440460528091144) (lf 945863680263340100) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13724936101522781798484) (lf 1098979471933243440) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878301992559493136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752848519196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270365) (lf 981897974504865864) (lf 270365) (lf 270365)) (node (lf 114912858300615) (lf 1062960575552520266) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389615675) (lf 1098987168514752560) (lf 8389615675) (lf 8389615675))) (node (node (lf 756683911430455428) (lf 819734300642705424) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772115115) (lf 105012755988492) (lf 15772115115) (lf 15772115115)) (node (lf 121510733373595) (lf 9002812823478508863496) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067577) (lf 9003074078436385194076) (lf 8658067577) (lf 8658067577))) (node (node (lf 114908697059469) (lf 92364614205464) (lf 114908697059469) (lf 114908697059469)) (node (lf 134153036562580) (lf 111063492804644) (lf 134153036562580) (lf 134153036562580)) (node (lf 1876165) (lf 936830091722620948) (lf 1876165) (lf 1876165)) (lf 3309867)) (node (node (lf 10537361547) (lf 95668786282536) (lf 10537361547) (lf 10537361547)) (node (lf 16980091037) (lf 882803389875388466) (lf 16980091037) (lf 16980091037)) (node (lf 16040714415) (lf 1099008059235991588) (lf 16040714415) (lf 16040714415)) (lf 3244381))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (node (lf 10773348921001831055364) (lf 138554572243056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843434513) (lf 1098999268176199772) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926889492541) (lf 7674692309255023198258) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11476770955) (lf 702640714760290320) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 945832893937762316) (lf 25841409253391) (lf 25841409253391)) (node (lf 1567303803656110108) (lf 8707745983091911983112) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3211529)) (node (node (lf 5570207763) (lf 12482723864) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 860290894061338662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16175112361) (lf 8707709960891962720276) (lf 16175112361) (lf 16175112361)) (lf 3391803)) (node (node (lf 51131384569869) (lf 819750794525327406) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 909832140437930040) (lf 1663171) (lf 1663171)) (node (lf 17248952529) (lf 7305739406784581795878) (lf 17248952529) (lf 17248952529)) (lf 3228021))) (node (node (node (lf 13221666949) (lf 107214598209590) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 129755190755423) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309248211) (lf 8117233999950018412552) (lf 16309248211) (lf 16309248211)) (node (lf 141304224653533) (lf 8707809059874974351416) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537246859) (lf 8855256889685120040976) (lf 10537246859) (lf 10537246859)) (node (lf 7583703081) (lf 860290892853379092) (lf 7583703081) (lf 7583703081)) (node (lf 140752254009504) (lf 828739301008605196) (lf 140752254009504) (lf 140752254009504)) (lf 3375385)) (node (node (lf 10182728842672787832836) (lf 119852807913496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 860290894329774122) (lf 1531963) (lf 1531963)) (node (lf 16040943819) (lf 91262686642212) (lf 16040943819) (lf 16040943819)) (lf 3260741)) (node (node (lf 121506572181645) (lf 95665565368366) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 990896933999181884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846315731) (lf 7453367404769078444074) (lf 16846315731) (lf 16846315731)) (lf 3539325))) (node (node (node (lf 13355901063) (lf 14631067738) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218145828) (lf 846751503112175624) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12544308438262509879316) (lf 7674593206973476683784) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007711) (lf 7748569367438147846212) (lf 1007711) (lf 1007711))) (node (node (lf 13892706439) (lf 8043708236831480463376) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 1098983322371915796) (lf 133603213598867) (lf 133603213598867)) (node (lf 1892515) (lf 846758097832935444) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 13745439023113) (lf 837755298235498524) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 108858027065392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16175177957) (lf 134148203610148) (lf 16175177957) (lf 16175177957)) (lf 3539279)) (node (node (lf 778263) (lf 9298239977124063477814) (lf 778263) (lf 778263)) (node (lf 12175328513094792527882) (lf 1062957271447494724) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 138554908754148) (lf 936852081955274800) (lf 138554908754148) (lf 138554908754148)) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 119860592590926) (lf 10805813393) (lf 10805813393)) (node (lf 114912858267791) (lf 945870277333106768) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980599003) (lf 990906273405468720) (lf 16980599003) (lf 16980599003))) (node (node (lf 92368641532038) (lf 927820693310210064) (lf 92368641532038) (lf 92368641532038)) (node (lf 15906349227) (lf 105012756086796) (lf 15906349227) (lf 15906349227)) (node (lf 138003407790235) (lf 7748461248061741924360) (lf 138003407790235) (lf 138003407790235)) (lf 1056889)) (node (node (lf 114909770817677) (lf 95662343831576) (lf 114909770817677) (lf 114909770817677)) (node (lf 65424633258023) (lf 115461539381284) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892455) (lf 1098959680723877908) (lf 1892455) (lf 1892455)) (lf 3178801)) (node (node (lf 14698111123) (lf 102265856147496) (lf 14698111123) (lf 14698111123)) (node (lf 4094107697) (lf 945860937054306354) (lf 4094107697) (lf 4094107697)) (node (lf 62129856946225) (lf 7453250308979743342630) (lf 62129856946225) (lf 62129856946225)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 107214061240366) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 1135020364117508174) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513271052884099088) (lf 630578717038575624) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68726792364093) (lf 9002893911361545863218) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11476885643) (lf 8855193839290336739344) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 1062926485121916940) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832853149) (lf 9002956938666584981512) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 10403094675) (lf 5637734424) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 909832139229970470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15436906664) (lf 8117450179329202356244) (lf 15436906664) (lf 15436906664)) (lf 3277117)) (node (node (lf 85837127663781805736230924) (lf 819750797746552878) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910847266882) (lf 1062954527768805432) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8255348851) (lf 8707745999584586399782) (lf 8255348851) (lf 8255348851)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1135007172595253302) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 860268901815189512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970752647314) (lf 74770012209160) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664395965) (lf 8707746011679214305340) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 702640716170477700) (lf 7600896307069098344464) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 891817739512496148) (lf 1466419) (lf 1466419)) (node (lf 876647) (lf 945832893065068556) (lf 876647) (lf 876647)) (lf 3277083)) (node (node (lf 10182981046451145187332) (lf 92369446043676) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11585104750433446281242) (lf 945860936517435434) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15772246187) (lf 936839987327189028) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 8117288054694580748428) (lf 1135002771931463726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893165191) (lf 1098983325056270396) (lf 13893165191) (lf 13893165191)) (node (lf 2007157) (lf 846777889042399280) (lf 2007157) (lf 2007157)) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 1335416) (lf 40133852209157) (lf 40133852209157)) (node (lf 11342766217) (lf 891787499385962504) (lf 11342766217) (lf 11342766217)) (node (lf 2023623) (lf 9002776794681489833992) (lf 2023623) (lf 2023623)) (node (lf 14093889000144529899614) (lf 9002956971651933814852) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 26939175854093) (lf 9298239956233342550032) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443187379) (lf 105014769303588) (lf 16443187379) (lf 16443187379)) (node (lf 1990851) (lf 1098959680723779604) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 84626873552489231146975240) (lf 113260167282716) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 114355585286192) (lf 8389107771) (lf 8389107771)) (node (lf 1957999) (lf 936849882931986468) (lf 1957999) (lf 1957999)) (lf 3293521)) (node (node (lf 1319063) (lf 131953878499386) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 936857586962661446) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023667) (lf 1098981670956531760) (lf 2023667) (lf 2023667)) (lf 107212852920344)))) (node (node (node (node (lf 1335431) (lf 89620667334684) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 14630469716) (lf 319523) (lf 319523)) (node (lf 1071971074416656582) (lf 990907379560972370) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846250203) (lf 1062964968028782640) (lf 16846250203) (lf 16846250203))) (node (node (lf 1812045835) (lf 79172890460176) (lf 1812045835) (lf 1812045835)) (node (lf 15839232170) (lf 860290892316508172) (lf 15839232170) (lf 15839232170)) (node (lf 1126020867820175514) (lf 7305757404690416893960) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105585)) (node (node (lf 936828446616682632) (lf 1135002771930857496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437512781245968597014) (lf 129755190755364) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1892551) (lf 6936804515414115024916) (lf 1892551) (lf 1892551)) (lf 3227955)) (node (node (lf 8043618171440365453450) (lf 92367030386728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253529661472) (lf 1098983324385181746) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 111225898279995991998988336) (lf 882796790993518630) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 107214061633582) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 105012756471820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948497) (lf 9002641686692668473352) (lf 16174948497) (lf 16174948497)) (node (lf 139105067245805) (lf 9002956961756329164850) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15944059559947) (lf 95667175669776) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 81370236092436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778331) (lf 6936642381429482881036) (lf 778331) (lf 778331)) (lf 3375377)) (node (node (lf 14161207443) (lf 688152) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 990896932522786854) (lf 8120639543) (lf 8120639543)) (node (lf 7449976939) (lf 7748542319452104507412) (lf 7449976939) (lf 7449976939)) (lf 3440961)) (node (node (lf 103914386186381) (lf 11677532206) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940565910645915652) (lf 882810542942093372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255332403) (lf 936842186350526506) (lf 8255332403) (lf 8255332403)) (lf 3449251))) (node (node (node (lf 4765048839) (lf 102265521111098) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 860278797419986952) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158341) (lf 891787497707962376) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445872513900345000124) (lf 8117477222917199183932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5301985295) (lf 981863889644355600) (lf 5301985295) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 936853735786283028) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892581) (lf 8117396131735627300876) (lf 1892581) (lf 1892581)) (lf 3473693)) (node (node (lf 1237015) (lf 783712102706954268) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 1098983323848310826) (lf 138001394393259) (lf 138001394393259)) (node (lf 1639371844329750628) (lf 103358119936036) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342663)) (node (node (lf 8117414157133615890572) (lf 100063611781174) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453701) (lf 909834883244310596) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727597867093) (lf 936849882931986480) (lf 68727597867093) (lf 68727597867093)) (lf 107212047581200))) (node (node (node (lf 40134926082057) (lf 981897979403911246) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994520702000933650442) (lf 945860934235734024) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1794139) (lf 891787497708060680) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 9002920943954426413126) (lf 2105535) (lf 2105535))) (node (node (lf 44531361882121) (lf 10469212184) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685090965) (lf 97862910623780) (lf 12685090965) (lf 12685090965)) (node (lf 7852630117) (lf 765693303735009300) (lf 7852630117) (lf 7852630117)) (lf 3227943)) (node (node (lf 10330428900450345598984) (lf 10469965852) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548475) (lf 120952655151152) (lf 1548475) (lf 1548475)) (node (lf 16175194347) (lf 891820483057057828) (lf 16175194347) (lf 16175194347)) (lf 3227987)) (node (node (lf 1269903) (lf 981886981401952314) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 990900782491205702) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023607) (lf 945863679390810160) (lf 2023607) (lf 2023607)) (lf 286744))))))
set_option maxRecDepth 524288 in
private def p29368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c33b47998faa19da376c7d90ced1bae3eb86768dd31f4433b44dd8f3213720f9c6eb03e51b9637681f28daf1ba40f946ad8dca07ca0c5c6d70315003e356800e8d531aa400746a18d42003a241c4bf09050fb61d383ec87e30e9c1f843eb874e0faa225c3a908950f1e1d583c69b0b0e446c243c587560f127b8c2251ee12656113899499eb0e4467a4f7387623dca750c52b1d413d5e2a28f569e6b0ebc79a4f25875e3c92772c3a31dc908ce28182329e0b019c7824f29875e3ca21e8c3a507a1077e1d581de9d9f0e547674fa5809a3ac2754c4b91d513e8e0278768857b0e5415e42c3872a0b0a1e0c3ab078110061d7840087f70ebc1fd43f9875e0fe2198c39306610cd61c98334866f0e4c19b437187220dc21b5c39106d50da61c8836884ab089412a4251844a094212bc22504ad0cbe1c9832e86670e4c19942f184520bc2149c22705250f761d683dc87fb0ebc1fe43ff875e0ffa22bc3b108ad3a661d78e989ddb0e4c7764fa1809a1da2193c225064d3e7e09187bf80d2094a369c7bf0da53e766b786311ad5122e24582088dcf1b9c0f94f9b80820ef2381c7bf0e051ca63df87289f3301e463c4f978bca0ef47cac7510f6524ae096892a9f271b2c3d943c78a260f1a7c8c5670ada13ea7c7c2290c32184c1784f8d81da03a401643bd87460ef27c5c6170972197a7c4c39501ca3b3a7c3c20f06ea3e160c281b29ce7118c7394f83833603841044f818a1614da371c7470dc5361630c836a9b0733cc6c18cf108ba36121e2c04907893dfe29085369efb16042bf84fa8f7b1efc3de4909868a0d1c19f89089d17034c0ee45338a4214ca73dcd4b1cf611847454f7b8cf61a0432d492b874601040a98f510779244649589109ef3063c06781d49eef1a6c2b8865c9eeb381468b84611c4126561d7855709f50db61c8836c8e231ce4388492b86860cf44ca491192560cec4884f738276115a7b8c06504a93dbe29485250d193636143836a85bf088c16f4cf58c320db2679cd8d19e6116467a4d8d88ce11846c64f6d92fe0dd44fc4f1b8d363c6a359c7950d653dae02380949ed30eb428f83dc8eaf089429082508e271d5c3894f6781b60ad21b7c39106dd3d961c8861906dd3d8e0c881da9ec3085c069812085830e541604f5f857a3d762c6858909f50ee61d183b89eb7088405082849d770e9c2a28ebb1ead3d6601e8f549eaf088405482849eab14041df47518f2a1d427a9c12f007e118c7708edb02a51b2e3ca86ca9ea31d4c366c7390d993d3e27484eb0c493d363d487a70b413d2e2bd82cb01b60aca7a4c0e502413d1e349839c8ccb034c067866500d200b27a2c3a30a020eea7a1c4ff006a3bea7a0c0a11e113cfe27f86330ac53cf638386ee9b13086c796471b81520a0a092c7c50e35047e09281f9023d0476073811c9b0f361c28385031cf9361e6c384ff1b11354e13482631aa53cee6b0825f1b3d3ce6357874a9e6f00dc1dd4ea186423a8279ac0b107f53cce3e987129e6333b412f8cf88db71f3436d4f2f8c2a184c27d4f2d81ca048a795cd671b46097c6414253844a094a794c0b107f93a861128ea09e4f185c25c86609d8703c47614f2581620ffa791c38f0cc53c860258f1f9d8a00b278ec3910c423c6e2bf868c87870e44311868c83bf013c1e141dd83ba07d40ef4f0189ba3c042b14f1988d604b40aa43d18a32017c1e84f1784be3c5641e80831e271bc4357c7c70d5d3c462c285b08463087437782309e1f18643464f0d8ac23c2e3cf86f29e1300c407f80c49e0f1a8c3a44f0589ca137c1ee4f0389ba3c063cd87c50f313bfe31884690bcd08ce10e803b04653bf62a0855e9df708741194ef98a86157a77bc3bb1deb158c779c74d0f3f1edc3cf4ef18c66179a777c1a102b91a9e35387b10bcd3bb62ff816d06651d8e3b187c50e913bae2c984409dd31d8c3e286ee845f00f41108509045d3b9e08a80909dcb1414020846b077d3b8e2d485a30d193b8628382329dbf0ea42dc812f08953b760aa8edb8dea1b263d186c89db31d8c3e286b69daf05fc76ac6071da71b543cb87c09da3160c2d84ecf8b0a0b02766c1610bea0c7c3038ec98e4e1f4c3dc40998c2e127204bc0990022025a2b2c3af1d910c9e2908275064e01b412a45618aca134c2b04ecb8a82158a764c55701760ff2763c4fb0b2217143464ec5826e04d41044ec38b1e108a760c3950b1e0b0215fc395057d3a462c784268ccb06e40e180cf041204d474846638cc619e43324e91844a035c01681b903863a423aec7950eb93afe33b85a10fa21d5e3e987a48eab1f143b146a38d461d52003c007000a1d5a383c7c50e0d3af635287648f031a9c3c0475786a216ec17047218d4e1c82352c6a50ead1bf637e87c70e393aee1f78eb98d561c3a75bc5631d6b1d8c3e2879a9d671f1c37e47698756143c1e142bb872a0aea355c6ab0ed11c2637e87c70e111bee3e286fa9d630eac1e14eaf8e3e1c2e3db870a9d5b059c0b5802c9d5705a40b2802c9d53185c753c19309393a9606d82c702153a8e28585b09d4301c412a4e9f8e5a1f4c3e44e9d811602340164e9b83ee07f40ed4e99831e064c1ff4e97844a008427682569d2b07e40ff81da907b087411747f19d2a20f416387f09d2b0b2416987e49d2701a4748c06d0411231616482d31189) (ReplayFast.packedGroup 6 0x17bc2e38b3d08c2425a85acb2f05362a4a853c5bb214e2caa859c12f025a2cf48568b2aa16311ac857cf17166142b61c88393215705142e982f0a153152c2ba50a787220e4c2d985b905e2051459e4b37877e2cc2593c543166e2c9a852c79f0ab9428e35c80c49d5f000c00282851d5e0b82850c43d0245427e597839716513e4e19f833d02a63e4c2f2509d8142032259bc391072a14f42a0829301762cda7adc5431eb51ae635c86f29db700fc0a98edb1079426e2e081330891426628a83c4a12f0f0459850959df61794849c7b10de942462dd85e4a11f09a4594508d8b8e3dca827c57b209d3b3621e8ecca117183c37450898e4e1cea7ebc699042a0b4c7eb508789d60f742295085844e089415e445388a611f2802c5d12009420e307863ca10300b47c69038a0ff00fc115507d8a2a3e9283dc69f043610fc2675079857e0b04145824709f541de2bd84310596168283acf13107941ce02b8037010a3ce41dc5071833a188c24e506f81c2038c0164fa99f520e82836c1850c1e0d5a6bec5fd066d329e6be8ca704d237d2835c2d70bae0c32834c50907791f3e1bc87cea0cf3aac01682e506654196174836c8dbf1e9c36f4f21815e089c7905063868205842fa831ea0c3183c2bc86e8828705b423e413f828604fc104505f87220644104505d896e133a82dc6790c3a188475184faa02301ec808500f8b1e03c42124fcb86b23d2e397873c8dbb0e1c807453b8c223f2a29cc4bb04323d8a126c2151e961a64799873b074105de29c84df0a7503e6076824d058103de0c2820d01f206c407b80fd0dae1b4c0bb40f98dba1b6436986ad01f205da822c58f2089416615d905784060cda82ac07b02fd414e22084cea0a3183431e504f8596167a826c6d50e5540fe81f81b2a097011c048416582ca0cba824cf8d0581411e1d883af0935411607882c08edf1b943b7504383fe108a820c6e3036940fe37087328f9f061430787cf036940f636986d6a0771b8c31d503985120afa81bc72d0d5a0d5c0af82d7066540d612182bd05761a1c1018334a0670a1c79bc0f11e6d40c62c282bf205f0a64788502d8d0a1982815c2191fdd401e1c89006a053011c778802ca04f07fc091404980921da2812c6d30e7e0e82811c5710b6140860c984b703b5407e0ce836ca03b0e7c0da901b8dc21d0a80ccfe507793efe34e8fbea02f1a6c2b88f10a02b1a0c7e84ff1830a3fc2809c18d031e00b27f8c3791fe140460b0817e9dff01f477f500f83223d92806c67b0d021982805c69d0c321982804c5f70d19401e30e836d200b1734346500380ce0242800c55505253ffe310836e9ffb185c25a86609ff71bbc77d4ff9850e3f440ff8f649fef06141ba81b49feb0dec349839e9fe7036c16381089fe3183c1ac4fef8d3e133a7f6c693073e18f47f5c7a30e793fa6121833504063b3a7f3c07b021507a606c81e91f5d1b0636986c09fcb1be43a94fe3811a034408f4fe1873a3d4c0bf4fdf8c4612827eec56f09f53f6e06880cd00593f6602580d69faf0e7c7d481089fa718747e94fd581c6048a7e9c19505de0dc27e8c287057d1f3e31e86e38dc61f3a7e7c21b01ce048a7e6c1890c220d627e5c18909093f260af82089f8f0a4c1504fc580ca094a7e1c52104a53f0628983c09f7f086425d84ce9e37160c0738ea31e3610927aacf5502f13ef60c9849e9f7701f40854fb98c1a12127dbc50304663ed678585629f670674311849e9f6305340d94faf86b209f415f4fad841e3eae34c839e9f531b0c3a14fa781ca0afa7cbc0e51e753d7e28685368f571d143d54f558db61b427a9c6d50e853cee2c282be9e6f163c15f42b58afa0ad278dc51f0a6d3c6663e8c8b08d6311278bc50f07813bfe08586c50b413bde3c0874e890718342414ef180c2018c1044ee183e61bb2362c6c50f553b362c184249d77006c0474ea58a0a3e5a6c6c0dd0215354e6b085051add244622f8d089213161415e4665809619923edc3a31ded1f661ca8f5e8faf00d478b47d59aa63cea3e9c4ff1dfd1f462838ef08f9b0d0476646158c2a3c6a3e5c0a91d751f1e1ca8d8c8f8b242448847b7843a3d4a3d4c3a31ea91e5e1d18f368e37151438d4795807e3b823c5c5071df51d1e0208f1885bb088c16e422b843a08aa140c22105010a1611082848507088414143f3874e0fca1e5c2151d490e961d283ca8483087c120423d843e08f211fc21f047d08ee10f823a87df0e9c1f7422d843a08b213fc22104fd0b8611182e087770e8c1dd43b787460eda1dfc3a3077d11261d48448879b0e941e643cf874a0f3a1e9c3a507a511161d48444889b0ea422644478752111a242c4bf09091036260840c8dcb1d1c37247458e8e1d12362c7470d8907ce3cb81f28f0f1e5c3c346e18f2e1b823b6c7970ed91ce63cb878a8d871e5c36146d58f2e1b52007c739001d1be639c86f88d7b1ce435e46b58e721ad2392c7390e491aa63ca86a88eef1e543bb46bb8f2a1aea3c1c7950f051e9e3d487a68f471f343e547898f9a1e22397c7cd0e5d1ba63e986e88d5b1f4c356472d8fa61cb2393c7d30e4d062e3d1818a8f631e8c3d847918f461e4239bc7a30e6d1e3e3db878e8eeb1edc3ba47678f6e1d9a38cc7b70e311ae63db86b88ee71f1c3b944dd8f8a1372350c7c50d411dee3e2877a8cef)) (q (ReplayFast.packedGroup 6 0xe4c1ca875704ee09d412c8b391616296c55e8b2307c200dc0b9850d21b21ac43648a6702a6119c2308b1b162e42b42e390ae94cf04b40978afd215a2c5a3dbd0cd07260e5429082570036014c008875704b209d413b8b3921f21edc2828a671616296c55e83e1006e05cc23590d91e720ef2533c5050bae010c41e86f70ea2299c882817315ae0f841de845f15c642b41854a678a0a010c41e86f70d661b2c88580f50102295c2358153025a04bc53390ad14fd442e2828043107a1bdc35986cb2216441652b846b2209442e04290f707c2035c56b81a108d6055a3dbcb0714e22da45698507006a05cc41e86f70d961acc04080f501fa2a8406b81a10f6e053c5f2812d215a2e3287cd0cd07260e5429082570eae096413b90f9160e2da400e8011221605740e6910d872e2efa885c50714e200d441e86f70d762da455080fd018a441e05080a316a2432c5ee50f98bae0e4c1ca852104ae007400d805300221d5c12c827504ee2ce428290f9220e119422f8b1b15062df45ff8c1f00860f84856883d0dee1acc0ae8083061203f40e68ab0a20f14148828037220e0ef487e875301ea1be4885883d15f203f4547510b81ae073441e910996060e5c57c5107806e14141f09101161544162828a5b2207010c880c83d21f7430c37b50f987260e542908257003a014c008875704b209d413b8b3921f22a4c87d50fd806e43f287dc50521f62c2c57c8a5b151e00dc1f080fd21fb0ef479c8082a1f7081c0fd811b0a0a0e4c021883d0dee1acc3a883bd21f643dc03d833d119943ee53a83df098629ea87cc5050bae117c549815d03a243ec021883d0dee1acc87e90f914fd43fe153829d0a9a0a4a87ec309215a2ab45bc8bfb01fa0f8404150f7a1ee021287dcb1721f342b418450f781020f845b680fd154943361c983950eae09d45d38393072a1d5c13a827714d62c04021825916722eac1f08509219943d62d58530a1ab2a3486a8aa4a1e730cc2328c2aa1e31ca436b50ef89d215d2876c38b0ae943ae02190cca1d30e441c990e782720bc2872c1152095413e769817a8e270b2c82787131ecd438e1828b22a1c3152c79450df8a22437632985eea1b71ec42f2492b88d624aa86cc0590109435e80c883ca1ab01640b98084a1a702bc14950d181420312867c38b0cc1433641e86f70ea20eea865c391072a43162ab80bb052542f628789db07260e54290825700223ac285dc6cb02a942de2a283eea16b251419e89e6a16722fc16488e8a16313a41fe50af860e195c2f75099825e16e42244f138a7a3ca2775cf1301092d1e26080df03e52cfe19f888e967b100c07a8eea8d531aa437b4b3987260e5459ac52b00e2095a598c54b1e492bce2818efb1e163b2a4edc9db215d2b060488a5f8036035a4edca5f167e276c5608af308ca4262579caf3165f010c2848b2d877e1d4c594c6f91df5297e4ed8ac115e6130c59c90b1166214240218efb0dee1d441df83bb07be0f9459a8a5f008e019c04a827908e22ca45968b3d072e117c5978305168d42c64ed8fa31581429e37786f70de61d5435d879f07de0314217855ea13f406c0d95099968e0c0c182909f1659425e05190c0a11f103c2b24b2b80962a4e0e7815c93b7276c54990b1168d2c9e2438f249527276c8598af3007e2c9c5958b3f08ce2cc428a83c5211e1bdc365814f03563e945494b2b964e42cc579803f218a1bbc37b81250d96053c286909706020bdc5978b2b06ea0dec17084d50b6642f42f7509793b605241e08b3108c22cf485683070cae42ea5a1c0a90a8a0fc2593c9db164e2cfc2338b31166f14541e04b2795e62cdc1c9834d04b241fc379879f13b642dc59486270ca62d0c2818b270aba166c2618b38966f276c0a48b2d02e6297c84c8b3108ce118459f8b3d166e42b41834b3793b6195c85b49dba1662bcc01f8393218a1bbc37b86f5024a1b2c3d8815502a6425c8538b4713b62cbc1808b2d067a29161a389ec93b742d485990c50dde049437a87b115e600fc37b86cb02aa054c84b90a7168e2cdc5a18b270de61e7c5228391072a0dd41bd855d0d32276c59682f716560b742df85bd02c20c7c39489bd0af61baa4edd0b3218a2bcc01f86f70d96054c1c88393067a276a85ad0b3218a1bbc09286f50f622bcc01f86f70d9605540a99097214e2d1c59b8b43164e1bcc3cf90b5165e43261bd8562a16b0c0417d8b2d16560cf416f50a7841e429c2f385e506f61a4c1a38b2f073a2cb439f82f30e522cac83182de966f42d459f85110ca6432452f909715e600fc86286f70ea20f1459b50c995e600fc85990c50dee1b2c0a981550dde04940b98b2d06020bdc5978b2b0bde0dd4863c5b305c1425e57984fd0a12425a862caf3007e3bec27e850916620f1484750b595e608748628b470f2a43145a390a715e642cc01f86f70dea1b2c3d881550fa642d2862d0b315e600fc8628a5f211e1bdc365815502a606b40b990c6a11f297c579908f20fd431e597830116594316579803f21322cc428490c50dee3bea862caf30a1200fc861c751077d42d685a8b429dcf019c773472b8e561b540bd50c18dee1aec06450bf809a0f1a85ac1ab035a42d285ecaf3007e3bec379879f217e2cbc0d68b3f0ca642f285fc655217b2d0c5938562a17714342308b3d2173171c2f750b78a1a) (ReplayFast.packedGroup 6 0xbec5818b1f0bca2ebc36345e582aa06b486e8b1a82e342b4357817109aa13f428485070a062f945f88bed05ee0bf42e48ba715a60974541907f0dde1dec224845d21ba2fa20b8d0ad0d5e0e441c985e5136e010c52b8171155a2a34097846115822ae42e482f705e22a7400a801d04ba20f437b86cb02a605cc0488a52958326dc2f28a5702e22a348568aad008643dc35787d184b62a5a0b8d101008642b4357817108c2119c2358c27183e14342e482f70bde2ec4313865304ba20f461186f30f3e158c29e854322262d5a0b8c1710fa2175c56090f187120c3a560c6af046a0e441c98ac08fa31f4402186af046a0e441c98a83107a1bdc365815503422b0648982f109d6138c8828a7f808a2b02489c0150046035a3e8c9130d5d0ab61df8ef30abd05c61c98171069a0bdc12c827915122a0c17b804305e620f45eb86f70d961d440aa83bd035a0f9461784c3183905c619c8043215a0b5c357839107261f4426c85b30b7216d41788a4b024e0bcc5e6911504b209e441e8b7914fe1bbc37b80570df61b2c120823f02a605540b0831d055a05c40d290f097f7097c41e47d187260d3402190ad04b209e441e90f70dee1bd453f87510f620ef41f283e1182a2fec28f90f518461f441798bcca203010c8568ae322222b3417b8aef08be445412c9100a2234464888511b8c4e17ba88cd0ad05f61abc12e8ae30086446a87ec0090475295e4db80430bca42b43578a5704ba43f4571911922372bbc22f9100a2330bec888cacf072e2b1a87ec6af14ae09744db8043215a20f437b87511dca43f42308c2716f20bec886c397179943f6357804322212a0e0938a8294d71a2c33f84fb0a6215a42d84a57936e179488680f5008642b452b911914d643f441e86f7221f1d4477250fd85ee010c856910f184d29ae02186af046a2ec4535846121ee015c87e8bbb07c214345d5851f2209446652b8043215a445c5d8910f88c2440287bd0f71079295e566910f14ae445e13c911587260d32887d0ad15c60bdc57785b908be03d402186af040e07ec03a805721fa048c1f08ad70a3e43d4575883d0dea1ec43e882f3159d43d628590f4a21b1abc12d8ac70d5e096c8868b8505ee2d92886c6af04b6010c8568efb21ee2de24dbc5e5215a1abc5f28ad3007e26dc87b883d2217096c5b450f78b72118c09786ef175f1dec22449b797e20bdc17d89b697470e5c5d345e585ea0be42f289b7974e44345b445e585ea1abc02185e50f6a1be441e891384b609745b245e585f20bd487484e309e216cc275813905fa42b410282070d1217945568ab9153e117c2f387d10c4e2ad488580470aea05742d58f61200611f22f2c2f905ea43a427885b302720bf485682d70452012c87b910f0bca444c4db85e712262d3c31a8a9316b1244e3578393072a2ebc5d18b6705560cfc1a38912975f16cc2f3804b008613dc27184eb0d5e087c3c586350dde1c1c88a82ab072e1c6c5d98baf0a6e073c0588e9d01ad44560258a9316f926de4db8bd7072e2e12889c391072a434a2f2d0ad05fa04e488780430d5e1794888c25d2201443e025910f0096444a87bc04b05ea04e417e90ad21ee4444889c45f08ca2a4c60f5111a1ee012c887cc2708b22a4c61750f78086443c88045e585ea43a42d982d7136e43dc2f2510f8d5e097412f8a6aa2171abc11a910584f614da87bc2f5215a0b5c4db90d588be2ec2773c0451dcd43365a890bd85562da2857c391072a15348694ebd845a3abe785855e980b0d447574aa9955200dc0188aa0955329c401e8a52952b2a548658aa897ff019482546b78d6e1d541f74bf79d7a0fba5c4c2cb0abd2ce62868eb093b716c429849b797760bf45c447b787220e5487f46f187c20f945fb46af93b60e4c1ca90bd0eae09dc86687b70d5e1bc44db8043006e296a4dbc9b715f22c8c1828397160526de2848393072a1d5c12c8277167220f437b8751136e2db453183e10f2d277e19e834713bd26de2848393072a1d5c12c883d0dee1d443598393072a148412b801b00a600443ab8259167226dc60290f7215e02140e683e117fd30161c983950eae09dc60249b787260e543ab8277136e3016544830507260e543ab8277072e29b24dbc393072a148412b801d00a600443ab825904ea2ce44db8c0507c2020c1de80fd157205740e781cd185e0c2422c910a936f2ce44db83e1060a2ffe1cb8bc2936f0e4c1ca852104ae014c3ab825901060e4c1ca833d058e0d1c4db46f18d5e1edc8668b6917e20c1488646b189e20a4a357c7b7219a0e4c1ca852104ae007400d805300221d5c12c827504ee2ce43588bd9160e29c45b48ad317e200d40b98bff0a062fb486a80850d5e1bc411550d58a1a0f8c87a8be097ff2c1c5698173006a20f437b86cb0d66020407a80fd1542035c0d08389029e0c1c541c12f22151ac61c983950eae09dc0fd82750a42095c00e801b00a6004412c8b3904021ac428480431506295c56b8ac707c220f437b86b3010603d408180fd15be435406b838909860762541c0430a1220f437b8751077e119c230910b17fe05cc8828a82a2170e441c990ad05e217246134bff8086142441e86f70d66119c5ff8461220a43dc85781d3060d441653f90f9860e0c2c86cc50d0cae42e2857d0f7010203d406b4bff97fe2a0c1f090d88d63))) (q (q (ReplayFast.packedGroup 6 0x42bc5a783a30d5e087c02b86a1013602a45e3854b07fa053c1de83e107ca2f0c2078bca829f11842338bcd164e2f3a098c6af107a096c5b340a7801e05c40988aa115362a340218509025a3bec37786f70dea1bcc09286cb0e6e1e7c183830d029e0b842d980a7156a144486f85ef1562189c0d6837c814f049409682e10b661c1c51f80a7152a3b2c3138734829f04b41a88a9506ea05542308467155a2ac42e390df156a0ddc7654131801e05c40c58ad3007e2e345248307061a15742df8bed0a063bec37786f70dea1bcc38381250d961e7c0538baf16a1029e39b8339025a1abc1a88543034e0b8416e8281050a18bc31585bd062a0aac15882af014e1bb40a781f3041604c22dfd0af0a222d441a88b69025a1abc12d907f0dde049486385ee8abb2b4c357839103f608041ca86270bda15745f690af0ca62d445f481d906a206b485e895a8abb00fc52485031df61bbc37a86f30e0e049439b879f034e2d44889853d09d215742c98530834f04b435783510a860a0414282e106fa0b742ae82b1055e029c2de85bf0d32069c18a8ee08317010c2848307061a3bec37b86f30d961e7c0c58acb0f5e1ecc2308467172e2e642e3850d0bde189c3298b9d1243150c2b147b395961abc1c883950f662e7428889210ca617bc2e38b9716c604bc1558155137a0de44e8492195961abc0fd8201072a2e640ec81ad12be0aac5b147b384fa1c423d7c0430a123bec37b87510f5e0efa0c5c0430a123bec379879f0dde04943838b2f0f66062c56290af22262bac29e84e109e2241a0c5c35103160a0413f84db0f5b0034170418b8f5a1aba098c35104261a4c1d087430e7607cc3748131014e18340c547b38086142477d86f30f3e1bd439b86ef024a1c1c357812d08c2119c3d7835105ba3d5c17084db0b660a0414282ab055e029c3d989210e69053e1bd814e9243189c2b147b392421ecc2f7492189c214446158c0f164e308a3d9c3390c4e0df40a681a70f6629343298a4e8f5f119c02185091df61bcc3cf87af215e444c29e84e109e2241c615911309e613c427084e9044e130c5354907a236158a3d7c46708c214245ab8b590b8e14342f786270ca62d6c2b1853d0a822c9c5aa47ad85562b1a380c04316591b6634b860307420c5e3a287c2801f05c45838a8f120e003c5818b0115fa0c5c55e8303164614142dd87010db22bdc8579113163e14f43d746d996020c0c59187010a0a012c5818685072219fc1a886d9024e1eb40ae81cf0cbe27f23d6c3910c6a2c6c0e7837b12dd1b661a885bb05c21c8c38f81250f061c2c3d686d88e03012c86446d98bce18cc31a8b1f16363d5c5878b3108fe121c2258b16862f2c0c57e81fb0402052418683170342076436c86271f260d4438087358a1a17ba380c041025a16cc2e382e1162e1c8c23090ba8db304b436c8b1f215e14443298af70bde0d442d9837d05c2049439a46d9825a1b6429e854314891b6628080410e021f6c2308921162d0c5e2eb804116061b642308467162e2c6c2e3831715ee42bc8898b1f0a7a138428085ef0c4e1f6c490c4c308e22c4c1ef8b0a862f1abc1c88393072a0d44490895b12ce25cc15583170d2e180c3e1874511fa084c1d0492186a20e441ca814d034e069448a8a430d5e0e441c982ab055e24843d9c6af07220c540f9874312621c9634b83a08db304b458186af07220e5436c8af706a22be415589bc8e23156414f46d9a15e444c58f853d0a021c02007c171160e241c5808afd21d20bfc1808abd164616ec282804106e60e8c5478a430d5e0a6c14a8b1f15ee2be42a182ab0f661f4c0078753077d003e09686af0d9a1c44392800f02aa054c14082df030a082c0b086d88f67010486187b28db31ab436c81b4801f087c052805b001d43a617f830121c72af42358b22920f2a3c483910921d22c5c230845f21c62af2874d109067243a455e846721f22c6a874c04b039a437609d815ca193117c2328b17163604ec5494f9395ee2ebe8898ac189c213c42f74a6787220e4c52bc96906ea2762522d11315ed241e57e86af06260e4c52286af06260e4c49345e5847a136416f417182e2179459182f705f6295a380c041077e1d4c3a686cd0f3e43240aa45e582e242b42f28a8f160e1c048748abd07220e4c1788127162e117c2dc89070f021122483c74f1dc91c068568b1708be16e4278911315ee1c0458f8a671582179c3d6877b089611fc7928b0f015215144834ac1a15a2c5c22f84f122262bdc3578391072a2be414d82ab16060ddc4de4a8387220e541bb89ba94cf299c55e82f505f2295e8848b00920f1c1c8898af7120e1aba380c4f122262bdc8568b1708be16e435785430e0200345338abd05f22c0c31985e70f5a1c1c483ca5705051c06278911315ee150c8568b1708be16e43808abd05f22c0c3d7c6330bce1ebc3cf8f3e8e0342b458b845f0b72443c3d985e709e2444c57b82ed09ee42b458b82290d5e08d41ca863316060bcc5808af904c20aac5418701008a296c13d8173120d2a0e8898af70a86026c141910f0e1d1c06357911315ee0aac130804108be16e40168053221e1c047c9823a94af0aac57c4a5385562d9a4dbc6fb047d17960b885e50a0a2c1a2f2c171215a0e441c98b071646172417882fd024e2c5c55e84610082140427e84d50b92) (ReplayFast.packedGroup 6 0x58461140c78bea181a001c0cb0006031a887c037221d44460338f68a21f020c885cf390f2d44260c8836c831717d40c5510581ca0aea880c01b012143f60fa81ff023543ee10b81d4a1f3104479450f780ce0f72874c5bb025a0b8286bc155001a0322866c12d1715432637487b90c051996112866497a710c45e94ebd8a063af22dfc5c10b7d42068429080a0f33d7483c505b8d06416a3edc5010fb528fe0188a3e8e2715ec3895011842240427a6c51b1e99431e01d883ca12700fc41e4a9587222a52836c03d077d3b2e2808eca849b0b4c1264ff3842a3fca596c5091659417613b90929dbb05a476e462b808618aa229c5f708a540861bc906c9feb086482e4f59841e3fd2766c21920411c6e1d18f588443088438d4795843a1e52430c0e71d99209e0fa81ff02412046408886106ea209a408c37706f6204261bc103186d430e00b80191ef91c0628484670e0142f605090bb8a860a0a857c48707fd429e0338f6aa12714347bf50878a361474346507f8bea0c7283ac4b72055407605780ab057d3fde0118015022e072c06b4faf89da13942984f93803a059c8434f4d8a8e142c27d4f3d84f2025a787c52307b93b8603582089dbb092419a4eb7a0ea020267ac6af04be096c5314c2f81ce0822611c21302f52fa611283ad0a563cba5f2c20f042a084c4454bd78f1e1dfa5e9c57915692f3e2c384fa979b17242f74bcb8172123c1ff4bc78cfa1a0c32d4bc3843610fc0904baf8c320b8c1c0836d03fa0cba5cec18303fe3eba5ccc20f1fed2e2e2dd82de96c700fc76e883c96b308743ca8f3d0e351d763ae86f696af424c41e4b4f807e054a5a3c04321ad2cf611082ab0e352cb602183ba8faf015c3eb4b29817a0a82585c13305c10f3e20283ce8edf1dbc20643c7809e0f1a240c38f03b504c6240813096071ef437543cf80be14641e74af78a821dfc3c087670e9e0fc400187a895c71a9c3a747af8f5e1d4a200c0bb0aae100256bc38d0cb92b161698ac4959f0ccc19a82e7049613ea565c38f0cc12b1634c8579042a10bc55cc3a1156b3d343a04ab1855608fa157c5bb025a0ef43a487530e9e049436682ae955b0e84552c73f0f7a181a54fc623033a0dba54ec541055b14041564a9b870233d254ac69b1e1d2a3e02f823e951b2ca43c249318a4224c2536c5ab0aea13a487a4a6b814615048534a538c2e1262527c54b07f929362748252948b155c1ff4a4381fe047c46d4a3f81fe032a4e8c54107de25cc59e855e937b0a84153837f052525ce05180c492cf03f4062495f8c6212b21f7c0a30a820fba498c32104a9241e17982a68fa308743c286f90f291ece3c287af8d9a054a39bc6810cf61bfe2f6865c828717fc0a146fd89c2137c20783dd00360ff2317c0a30a823adc1f74539870e14e2315c03b006a30ea2f2c28d03320da22dfc13305c20b6c77d4285807e0d4409682850e1a1c1c39086ef05c2135477d45bd847e0b5438c86fe8abb3bdc1df437d84b620f21a9c4871ee50abe3d882e10e8e0de42f341b58d2e0e7418b860283171ba43dc8606814f003c0b886af014e06d45c68aa115a60a5401f812d16a2062c15790bd04790b7628385bb107a0b7c16dc1250ddd0abe88586ae847b0abc377883d09aa134416f86fd04790abe37d81250bc9062e007818b154205c45c686af06262e9c15782db06022fc216dc6af052a2d4410f846317ca0a6c3ca8bed16d21bbc2a1825b0e0e1bec1418009047e14642388bd8855f1abc55082952199062e55082dd02e22e343578aa1055e0c4c5d3829516a204b41b9821f07220e544de830105b62fc414d838907161e545f6895f13a21bbc1078631024a062a16ec29516a242f435742af852a2d443578393072a42f44d941b5814e003c0b886af008614240da8a9b151a04b416e8a9d0626097441e86ef0df6049416f84d90b8209041578aac85bb0b74235830115710b7628480430d5e43ec3e8883c855f017c2388aa4836b2cbc1578acb08c2119c2358b97173206d45cf42af965e142402186af055e0b74233846508b22bbc571850d0b8e17bc18086270caa2b34575825d0a860c567da883c85bb2cbc15782dd08c211ac18a8c2f183e14342e3838b0bdd0c562358461025a0abc284804307461abc10f868b040e0c5441e86ef024a0d4c613830b222e2a2402b86a10152304c2438f35098611c421243538cae0c04230812d0d5e143487c8bb10bde0c4c2d982de862b1abc12d825d170a0c045b242dd8d5e2b9c18a8aef05ba096c56342dd88be2b8c35782dd0a3211c456b43158a12010c357830105363bec5668aeb158e1bbc189825d0a860aac38386fb21fa0a0a16ec50900860e8c357821f0b76117c41e8ae30dde137429e8545164e2b6a158c20f20390abe14a8ac508c2119c2358b5716b22d7c0dac30121f1062e16f82e106260d4c0da901b1e8d04c60998130829f14240218efa8263170422540a7801e05c40538bbf153e010c28481310dee1d440c58bd30f52062c5e980430a122b3c09886f30f3e11842358bcd17ae171c0a78b4f222614f42708906829f2b3c2358bd708c22f342e3818b17a6010c28481310de61e7c37787070d5e087c2a185630c4e17bc270814f178e294c38d41a7968e1bb20c5cacf008614245c5812d02621bbc37b8751031629b488b83068317)) (q (ReplayFast.packedGroup 6 0x2702276c5bb161506de0db84ed109a034c0468fc9087e14bc8d34fc9844e0e2414e49cf871205640ea41b7836e13b442688010917023421f852f234e033440290a2836f13b429785830afe16048f781b7068e13b40db884d20f6023421f852f0436022c2c18f0f0afe01d44e78571097a122c8d38227053a0dcc8968161108d273e297821b20f6022c2c18f0f0afe023403a868b139e0334086848b097a45b488d90a306e60e14014912d033e3f228b6c6830d0e0ec423e821302be44b40bf83730daa3ddc3e091a4939f10fc4e7448b8d160434794916d08ea122a8b6c6830d0e45b2851c5830d0e45d47be4f938146428a0dbc4ed087e14bc2c1884d011a022c34381b723d621548d38f7d1f263f6a0dbc4ed109a01d44bf88791446082c0a6817d0da21b6c0db8571231628c20dbd07b094610fc297808d22360dcc0db80bd139f46f48d3496392c6273c4eb4fe186f63f828f7c34b2331446e15380cd0226043488d47fb867e1fea8f6c38b054d215619e8854a3d70cf442944eda36e13b22dec05f0b7917961bf82e30bc947a62888574a3cf17ac1738308a2971a2c09ec13d22952b2e341867d159547961c482a6a263066489851e38436039c21d812089db086c27682a1054e0dfc8e680e1238a04828f0c6990739477e1998273066d477605b91cca3b71b845cc51338452050474e511b853e446c1138e9c89db213408a84ed021a044c066808d0d1645e413c91c909ce3a747628ead2265476634b839c89db0eb42765133a266082288dc68b0d060a7c88d91cca3af0ddc4b6484d909a1a2c34186871dc646dc426431982c20c6288ec2c9139113b61d784ed01ce10824dcc697223923ee1648213041e23ea4d9c39d0e7e1ef48ad86051366177c4dc51d58d060a541b691cca3a7016478ac0351e29448e34b9122a3a31a0c14f90652399473e76e9066a39b154414951cb871606048bc51c98a1a45e28e3c21701a6046a88ac1f722292136426868b0436471c8c49027185e27fa8e3c84d238b10ec4ff4903841e084c48182c911f5470e4a182c9123145f61c585eb1eed21368df80cd01a2169c29791c32312086c09181ff109a09ec112917c909b46fc2d3852f2386462410d812303fe0334068834b0672086c8be8227053e0dcc1c58801042621dc34b839d0e7e1ef40638605109a177c42b518983ee46228e1c5a70b0616048d8821b0245470600d8292a37f169c08f51bd844e0a828ddca09059226fa8dcc551054146de285917893ff1a2c341867d210e45e4270859089e7061c0c289fe89db13b427951af8d161a0c33e91aea36b153c1fe517d8d0e45f28d9c0ad015608228d8c06b07b946be7b78256a04f07d481351ad85c62a6c8d5c1fd066546a6011815ca34f086c2c085830d0e2f0c413811f0406038487b917d88fa0ec42c1868b0d0e3df47568f9322f946962eb8604939f462c4e7518583ee46128cdc6830d0e113c8cd51a3868e462a8c7d18f0d9d413e8278606a343177c89d519f8982422a8cec095008a0482884c2eb2211466e17585d4a0b3089c112822920b146663438edd1dda05b4787917108f931be63782691aad465e00f83dca32b089413d5193889e17528c8c20f06f63d1c18b9176a31f061c356518d89d613c42c84aa58d2e0dec5528f46a27b082c89e839ca3170534109837b09563d1c89ec73f0e861b4c370913c81ef13040b080f6a27705842fa9166a03f0bac80f46d7a2761b5a8c4c2030245461e12d8cfca30b080c0904fc589563f128c1c25704f513ce2798590a30308941148330a27b44f40bd4ad78d0619f456b517fa116183c1bc87c90c7545f68378208a2f740841bc8185207d45e628d8530979f162c5e751778d1e177c3014acb89762b2a8bacf931d3945ce025815ca2e308a41d885d309f5199e02280948c13089c11291048c0b18243338604a2df0ddc30785df0c7545b6250916b83fa11f27e2c63b0dc71b8c0d943558c1e0d527cfcfc51f3d45a61a59164897312e47de5167a09e180a083c1070d8240428b2c2e31dd9458e0b68336a2c30bc4185515f85c60c3288dc19522360db28aec34b061d456e19f80c6a2b307f419b507f82c241fa8abc7a30f75455625a849ea2a7130c32f515180860efa8a7c5f50682181a8a6d03d02f5452e0a082089973039c65c51498bea058476b4cb9815a02c461784790841314628c83d296b332e45ac8c509da705fc7698602a28f05b419a51458d2a1f328a1c043107926de4db86eea2830074048513f8bbe1822852d0a50de52a3e28c8a8ea0a314341875041841e0dec7a34ee98436046a3c4c7890e791bfe01d86b921a1000e01d80030d731ae441e43f1830e410482841e39dd20fc20c0c6830cfa1bfa0bec18103c605f289ec1e7036544ee394907ea27311ac59740ed87ba03b415d5137a24e01c42c78f0ea26b24d41a38a0aa26705041855131832a3a72897c35b061544b634b8fe0a25701b412a4c5584da098462a4fe184263f82894c06308f9449e0388252a24b3ce40444ed58bea3b54808510f80ae443a844c69704264222891c2132239362e6318d8b1b0144860328063066d1c266b9912118b108fe384823ea203004c8804d8b87c2362a844d06321120e72890c3e11ae9447e0198c5ca23b2a941ce511b827a082288cc70704414456101811a8197) (ReplayFast.packedGroup 6 0x1e5c01b9124938308a44e04ea5808211ac75248fb8ba623ea74bc03f18952326281883c914b14046c3448b9f6216142bf88c90cfa1a0c1c591ed019a0a7c32e82270526258c45283ad1d2e422c03a87fb091645b443c508b819a161413d82f70b4e409c8ea503787c2381a80fcdd91bb60f8463c4e0d9c0638341f08c889f6323248e54ab58d322ad47d64f2792fa10ac4bb4d47830a0ac269bc14d128131460a6820b068244ea404c697081a0e823fdc7fb10112b3e6a3845f1a6d26d619e89b493ab1a641d049b38a1243aa48ec33f068e24923fdc3470ff5244609682dc919f1a642cf48cd84ea0c22464c571236d231e4888d10918304e40ae48af8d321672456c6990b3a229e3d58faa8cd719ac1ac489f86964604567489b869646040b68ace912f0a2406682a08c7b183c0c2863c911f0e2c14382eb1b091b8e05e829c8c7b1b8c31e488ba2960bc242ac28706fe0a7a2dec5190b79202642a88088fe3233c18747eb936623aa3f3c38f1e4d1f7e64d80fd19c115462a7841107f106de345855105264774059820881e706dc3f880f3071222b20dbc0f3036e1fc42c0c57123d9103618b8604836f10340db82c7123106de0db840d111622841bd8be50fe21f7c2c185810afe14bc8f747df836e1fc42c188970982227c34787dd0fbe15dc44787f90bea476439d86e921161834448889b0b0215fc341852f06fe22ba206c40d0fce0b1c4ae47e7836e22a4206c40d114e1db416387e5a346270a3b6c2c713951c5e113829c881b06dc3f888a70a5e1c5c1bd820b0b0215fc0798687068e3d1c39d89d5098210341bf88c10fd61f9427d88c9234606dc466820b223510360db80f3114e1c5c1bd820b068e3d1c39d872d053a09f47f888d501e60a7411387f1036e229c20684290a5e1c5c1bd820b114a1db488d87e68edb16042bf86830cfa13ec80f82eb123a0db238bc1b711d9103645387f1036e23b41bd89d5068e1fc429781b70fe20964079820b115a0dfc46084c10b0215fc2c985770d0e3d1c3a1873b0eda1cb420687e50fd613ec38b88c711930d2c1738eec918f468c10588c7225a2332463d11b11911c5e16a88bb0e2e44647f847eb8b4646f23f2c20b0fca1fac0c2860f225a231c3f348c181be468c46049d58b06238a4e9c05f0481231e1a59036915f407c27d48ad8b460a9a452c34b1149229e4d988ae8fe303cc3f888a7071e086429c84bb03b6477414e48a78fe203cc8f2850b1fc11fc64e980f3036e1fc445681b7113a229c0db88c505a6231c4ea49cd89563ec2463c2c712c2468c4e648a7836e1fc44e980f3114e22b6343834b07160a9c14e9181114a151c1498013004631447a648a7836e22744e988c7036e084c462834b114a229c8b088ad11b20d1c7a38f4b20420b5c7765161836e428a896c7270e5a418c1558ff093a706dc4e98373113a084c4628837223717d41a089b893a703cc8db82a6906f274c41b5109808a035a861c07b0986313a453c37706f6229a851c2c9117d31461738c5093ab0b1c4ea4fe18a8e15d2723c37f06dd31460ae8306967f0ddc4764ad78ae613ea4e9c2d313a527068a5802c93670b1c4e449638d0645f42b888a31ef923ee0a284568cb712d432d48f599360f8472348f3a36211f2468d0a3053d233e1bf9160914b1a0c343837f05c646ac1b6483f8bea0cfc4dc40f3914a14bc2d180f30a3606dc41f857f0d06234447d88ce91a3008474b884f04f5233e52f8a7f230522be0db88ea914b03cc28d81b70d0e231444e91c90a6246dc45188a5109a22bc76e884f068e01ec64d82d3058e27542ef89cc915f0d1c42682d3058e1a5c76a89b4914b06dc85948a38716060244cc05f18a1213e0228090907f146c297857f0b06466241bc9c1119d1fe63fc8347167d1fe644f833d11a1041e03d810681e7229444c80cf1146160c2bf852f0b460ce428d81b70d060e241a588fb053e008441b90d301e606441b682d705ee2b5c10c905f02be0b1c3fc884f107d2296451857f113214bc2d1851b036e1a0c3f788fa91330ce405e81b71fc20dcc1a5838b1132229410a8697058e26ca452c96311e922661b9833906960dfc1c588af11e6222c450889917ca12ac45248f38d2e084c8ec89b90e7e17d43de88cd227e234a457c89f115e23e48c588f29fc3228c2d3852f0b4606dc7f0829e909f084403d817f0d9e1b5439387c120fe181442c85df109d258e16389629fc302bc7f090c301ad3f862bf90d3015e1a0c33e917d203e0bac48e91d493ff07d42674837858e20da48ec1f5097a133a451c27504f2146c4ff8faf0a6246dc273891d1145274e16389b493830b2445c491d819e03542c38389053e434c0c891d1005a03bc75688e187ae01ca451d1b7114606dc19c834b113a0b1c47048fb871223ec14f4903858e271a463c8c7059223da47dc22721a6442427d48a5937247642fa87431192476c452484d85a62132470c1b7118a472c16989c1136a25844ea869700f605847f048a3836e231419c834b2396228c16488cf115a23dc48188e09147230c45188b9118e23ec470c5f5154922f645e88e091eb0b1c48e48bd859222f2462c8f5118a0b1c4e948f5918a23d244ec89d05a60b24446489d913a0b1c48d4f018a823c02851c0af01ad3f2600b802501ad2c2e2a187da94bf004452f484d858e)))) (q (q (q (ReplayFast.packedGroup 6 0x20d45788173164a1de435a8b87020609b40434535898212fc2a083ea810720d45788535151600cc59284c10eea096413a8b871692040c02b843501061ad43bc47758a6a2a2c59284c114a21d643ba8c07a4aa10d2528c3a517e6143c592902f0a6e2d2428f83d1180d14d61d2804917e50e9641a8af100822c9426083a509fa0eec3a587730866142c65c8c34874b20d45788b250082130429a8c3108ce0ee43a4874b0d461dcc2198593074a301c28f85308a6b20d45788b2524b630a452884c124ba1d2c3b984330b2649821d2c4c1074a0f341e8851700b22d2429a82771515498625f8a070912131490e525f81460fb292ec83515e22c9492d8c29008229447a28c35097e281c24484c508e63b8c90e525b808211841dc8ef724ad2c9641a8af11e2e2fcc02083df180e11c4614846124ae1e043a783bf0a122c9292cc1ab095d495e25f812f088d494e1f692518eaa1e3241ac83524a143ae09d802ca14f0d1c8b34cb98b362e1a5b0c059079920d659288351516494c92a8abb898232e241acb2509822e1c41a8abb02022d8465ccb2d17431d3421a4b61906a011c1ef8c0700ce44448f18090906b2e1c0238a51085243ac1ef8c07214e0eb4033911108f209dc13c809101ce449c5a48ec1177a044c65c8f211d8a08245b08e9d22660aac41a8313174143ae592850909822cb4921874b0ee610d416890eaa4871304921525582062e1a929c3e524a33e8c5f942df8b820b7a1bec50906f91b5e0188082825304ac094812d0dad3f762b48fdc948b02ec5224ea38b0a16c428f923f1e6e3b0c2a680bb07fe16141ca8ea3132a401491a85cb0bee186c2ea524f887a0394767852b80e214aa926c4292496288421888e5240e039c33e8424a4971a7c2c184cf03f2109212bce9304ad14ae29583dca49313a42708536a12b141c84a503f830a40fc7f852458aca49141fe45cb8b9e172c34652478bee1a342e7847ca48b03a415f5243965a1d34219524188c2239291fcf690a3e46c40388ecea47b148412a523b8416083444a4e9f9d3e0d6291cc68f0c1e3fc474f863aa46f24d446d807913351d363ba874ca46b17142e1868ca05f09d47bf4fbb859a08542168fba9f2f05640ad8f8c856b037c15a49919f2e1a7c21f902f1321488e91186710c0d1b162858530879710c434c83cb0d8a41da919c3a103da1cfc36990549f53085419e902520212b5e2b58ad68b3f15e4217859e821708540854ed992e63b641f7410b9f52042a918c2d313a9415610890549ea73d4c4ea522f804a0ffa914c1d708ab02f4053408988aa1282043c0890002021a4c8c0e5178522de9148991058e22da293c5270d19487684385309c9748740bb48bd8a4209ea426c84d117923d647a8e4aa45b0f84702522b9bc637943188de6a4530b4c16488b0a44f42140168f8d00ca0b02912c017003e024a1cfc215073d2f4e10a869917a60e7a911c6950b4104267d48108a4430854404521f9bfa385c2338d0ea43b09ec2908530a43713ac298519789de465a8f9c4eb2361344e8f98e011c4a11ac689521988ce37fa90bc4a50bbe39ea87dce011c3a118468949cf83f207fc06990fb139e056c83752158aa60fe2909d0d3053d0a8e05e82a2a4230e2c331520f8d0619e42d8520d8a5a14bc79741578a1211840978eda82a3055c00281508d53147c29a421d843a097c02b86a90455482e13a8176a36f09a489b4e35825e04b471a495586ee25524c4c37713110a36235901883330a340cc51a5839e4692452c5591149455630b9154a2fb184c8be51478b4646da83fc34120fd44de28190c68973185c25c51278bfe451a87cc52b224d114e2a790f882cf059c229476f89821dba536c50b14d93bfe2188efe8917122c1c58f0f8d0619f428d91751e1e1972894c06722513c3e2f685368a4b149489b4415882a3c3a904c3070caa0c2a8bac5a322e9481616782c9131d47768ee83452409481e10d84cea40b0d0c4a25203802a007404a5201822a0a9a8ffc2710e061cfa8fdd1fb12ad47f64fb837512f947ee1ba8996911f223c7ae51f980ce3c3a8fbc51b0b2147d66b390191bf9466628983c49eeb12b43c7c78f0e993c9e79389749c8f118c67141998332391a463d199118e3dd28f9d1f31a2e119468451f388d2119c70245a58b4a047a3cec7730f3a158208ec21b087604728f8c0e50235267e1438e468f571eac4ea490b933e0d1c485513d85c636126e3c5410a86371a457c14d22791eae3d588ae919f233c7d551ef88ca0efa467c7ab119d42de05490b69fcb3f940a75161802e45828f5c465165d40660a78509008640628eec90d068e26a2633c26b18cd476e0a78fe51659474618788c10611472e1878321061946ae2838e26a34f389c2358d149aa7354c28385091c09228e2b988a2996f32dc6258c4d08be314a65bd1a708d6118465b51a79962118c65551a5809643728cccf7508c611ac6ff51838f62422e2dc85e6a06f097c8454c7f98fe37f48c18c7c98ff40dc8c183df18fd40de81b8c82a31711ac54e518387c60f946fc51758a3645b62858534938f269c16289c6a2c300a4114815d0619452e8c49027024630bc8d8513b8bda44ea0c0c6830cfa19740c0913b8bd63df26a3c3751a8d44b61a18934a24b0d341799162a233269c21589a0a117015c2818f149f63) (ReplayFast.packedGroup 6 0xb1c51689c924961a7c7514a5181ce41ec7608a3da23a28b251cc33d1136279a519c3470f39257e00084c1142a2814511893f249a0d1c1ea895f0a6201ec83d88e49423141c22d8635211523c6235846917d51f460bb85370a3e492a3cec67303ca07bc334904e8ee712fc3cb8a39129e28441a3895f00ea01ec7e788f0869301fc1a4895e8e970004214874b0ee61f4451983f907fe004c05a8eb1149228f421284c70f3928f633e86830b064872519c7730e96276a3e8c7730e96131c3e889db81720ffa4afc67303ca07bc3348ed68fa31dcc3a583f90fa211c4214895f040e1a2c212495f8fa211d43a58209016a42ba3e8c7730e96020c25f83f90fa2117c50f47d1897e292c3ce8bfd07be281a3cec479083608223cbc4c1097e28ca3b9c74b090e12343b987d107ee131425b83af0002020c4af87970eea1e74017804713b648742c1868c93b714145258a3d07ca2a2a3cec7970eea3ab40ae847d0272147c3ce495f875e0004041895f08d63b94502886b0e920f7c3ba877b1526292c5fe84190d19257e5728a4108be487443585830eea1a323e8c77101051e762ea84fa8ee71234243874b075e00040418773078229245f3846315aa131425b921d0ef20ff42c1868d0eea1e5e00b802902b91de600991a88eeb14742fb84fa8ee712343a583af0002020c26283c114924874843877110d6160c80484fa8ee3130425a8a150e9b28742ef8a1a8e97153c2a584e9000210a426289da8d6b019c427455b8a9613ea27ec03d011e1d8c1dd4435898212fc054854507e5000628780008867150429a8eb50ab50ede29a925107d90e9600e815c84631be411940018a160edc0008083046213045f78435074a1dc435a8432874b13843aa877b0a6a2f7c59383a517cd10d60008aa300022fbc0418231098213f421a87790df208cc58444fd800229421dbc001010608c42858bef17d618c45b584c10b361e74219422f8096244c0ae408f898212fc92f4001810608c427180010a160edc3a48753045e1d5437c808f150e297429a8043010e29e454084871ee61e5452c408f8e961dcc3a4875509c213f426080371516023c29a843501fe3f945488b19164e2c421dbc4fd0f2e2a1c52e80431e8908be3a78791045e2a1c542846507d908be3a486a309fa130401b8a8b045e1194610847116c23002117c74f0f2213f404783ed0e9a040c5bf408f8fa22aec0818b828003020c118808f09c613f4260800100a6019c3ba83b70e921d3c35187550ef61e441e6853515260fb45fe8bf518020d4c11747758002019c029808f09821194235845f12be1d2435183cd161a1dd45fe495f965a3d1458e8abf163200f48d28a9080030004825822f811e13041178abf1dca1d2c3b984330b362bea1f6c4bf12bd08be04792430b362cb43a986f90f2a2b22047c00109fa1f440218a8b165a1d243a987550df21a8c2858c25155e023c3ca8aec811f139c27284c1097e011c09d802d01360fb460880b101762adc5ae822f04b2023a557c4c100a6019c1e68c029517117c557400181ea130457b845f15162aec21a87710ee61a8c3a58f4500020f34586847116312a2e07a84fd09822a2c5d083ba95ef03d427e874c955f0ef477b8a93897e16e42224a8b80861f462858b208e9b130421a874d076d123e0228f25083602c424782090226035a1d2c5b9097e1134093812f16562b52118c50b074a2fbc27e823117b60f8c53987d10dee1bcc3bb879f15262a8c54584311df215845a98633052a2f02545c4c115152a4e2608a5115171ad421b4a5182022daa3e8c50b17de2c243e8823315451f462858bef1612292427384e509fa01143ca8ad514a22fac3e88be7027643740e181b908ea46cc81447d1897e16e422d87d117ae1112528c045039e0574901825904591f4625f863108b612b2118c3a5161211c45f3823115aa118c3e8925684630e942388be70a162fbc58484fd14a229cc01a8aaf15462a2c0388b3304be08c400e804b0b7212fc3bd844508b62a4c5f54aaf806a16e425f80ff04661bbc37b877b0d76113400680c4951700d42dc84fd00962bdc7fd4a518b72142c5f78b091492139c27284bf2222019c0238aaf15462a2c0168127089a1dfc3b3853517be106c5288ec49517019c524847915152bde27384e5097e1d543bd8535089a2f7c0938af1816200b2557c0470b7212fc01d82330dde1bdc3bd86bb089a00340938eef01912a2e8d98a518226213a41ac0af00591ad62cd8b6a874b0f941ef83a50d6a297453b8043010e11c45404087897e021a35ac4bf0d6a2c34021877517fa021e22f85b9010e1ea23bac04309c6138427e8775154e053c5978a6b08ca11ac5fa8c0106a62b623bac4bf0eea1ea43a4874f0eaa1e4429a8bf5164e257c600477588ca11ac60091a515b11ad627384e5222211e403384710d6a292c58c877508ca11ac6108ae5008e024407384c723c646cc78f4775808611c403387a90ea61d2c37c87730eea2abc89b879504b23dac5724775808a024426080f5086e166c5bd46b580ce139c27284fd097e117c2dc84450f022bdc3a783bf1dca1c6c0178043157e2a440078b110162106c048802d02263b121d2c50b09fa12fc6018b21008611c4612845f0b720efc043cef70889020e1d28bf3010601245454083964a13046038083177a)) (q (ReplayFast.packedGroup 6 0x88438386ef0455016e86580bd160e00ec88386af040e07ec1ca8b69135e096c02e805f17b2444402d840f174e2f840908279020222c202ecb510d5e26bc12d823e80b7432c4d78393072a44442078be100b60e5c5df805d020222e419e888c80bb0a6c550405ba222081c0fd805b081e017413c8b0716d204845d3839712362efc14d8bec80bb44442078067040e07ec8ce405ba2221a2c1038423087a016c354850b139d016e4ff820722221a2c21181151542441c5b4843d08522f7407a8403079229243578393072a01d412c8279160e2e9c01d89b50732260c5f683e7136e1d845a8854504420284387805b00ba1aec35586ad0186061c1f949ff840e4444345842316d210f44d789b7139f2fb44da8b06936f142c354829704f22e8c5df491b923626d607a84030d16081c2118bdd022a2a8401d8ed8923715645b4867f07260e5420790cb17c23b444d7859b136a246a4d7c6af05562d424c1c9af067a245a4a5c33b046e366a49cc50716ae422a477c12f08c616e422548df91be347422f8d1a91bf11ac2308e3e8143028411f48ab832e051a11fc8ab09a6134411f8282915720f444086ef09ae1c1c1414881936e20f243fd0f901e214aa3fcc193043212dc0ec4773a31e05ea03bc21701a6076a000c66903de079425f84c10ce600042eb80770ee61e5c4a58a350ff228cc4c147f9897e01dc2608773000210a451a894b141e21fc44085d70ce607940f78669068e3b4c03d88ef13720dcc4e78f608ee71dcc03b800108521fe410c8fbf1fea064c20e8679093e17bc2708f291d9a0c140eb47f980ee00042eb8673098207940f7866912ee24f450a8a3314351dce2608077096e25dc25a80770002175c33784c103d607943348a1d127a047450a419b833627fa3a6c04515e11d2e5e88bc108ce2b422adc61b0ab6127a03bc0770d3a1d2c39a80008e9701dc34f863d89d6138c298446d8e9a109203bc07708da10a43b9446d88da12d42148ff500ee1d2a236c0770852481c4728077140a00042eb867303ca07bc334893f144601ec1a38ed288430cfc8c8441d8b8a171c7534419833a188c1b6411d86f6291a03bc4bf023a28a40008b37083210a403b81f9099e128c08e80ef01ce081c10180010bae19cc33486010f821e1c20e842108da0f7c53b905d109e3cf48938aa7175a2dbc08087f888db14342eb846d14e6110c048847d0ee2005c34085c30bf6156c768921c88430f941f18bda883b00042eb8673097e07940f786691272237c1a38ed30206488220cc07703f210a426782070002107423b92350d1a190439a411d80ee081c0fc8001085222ac91a84cf096a1cd204cc4e709f217ba03bc09900ee04742148ff508323b0c21184210b0611c431e8587094607943348a4b128e24bc47f891912860de48b782c91fd63eaa20cc09900ee04742148ff50ce622ac21284191496251c47f9191123a0e4c5204a4b800219cc0f281ef0cd2292c4c0896d068e0ddc8914a4b8bae28ca523c4ab2076273204cc11d08520262519c14d214d01de08e842900ee026625a84cf03ea02642388a4680ef04742148ff500ee28cc20c8a479156109220cc47708320f0a519c11d08523fd40008b37115610942388a331483000451cd2350e6928ce0008a4b149211845208f6d060a291a03bc001166e10a4210808308e218f42c384a3128a282c4bf8a3100ee27e208ec429023a22ac21149298b160f54212411d885222ac21283d5023922ae000858323910476214842508ee047400088ab12521a32515c1bd02b924a62a983af0a1a1f42455c1fb099e143429890df1da10476515811d097e28a208ec66903de079425f8673000217242eb811d1156459c4a048ab868e22aa08ec4bf140e138c278811d128122ae19c8eed067e24a208ec149029a0d1c00085d70ce612fc0f281ef0cd2180c3e086d502fe415403a83e5146622ac792811c946708641e08f251d322ea418081d4945710a4211858309c645e22adc3af0a22156a4ffc1970059257e1a08ed491e3406c1ce47d1a45e13ea3cec3c5023d1dc620f84210d0e1d36101847c8c7b126424d8683208501de0a680768c3f29ac1194587833a3f7a03bc1eb03ca07bc33483790c7a06cc03b8f5487eb453c764907e8693147c23e407787ca01dc03f8bdf0a6a1dac58486f91191020e34e874c80030fd4000808308520d2434e85870c3e1d3625a89ff22a9187e26084bf10e2285c437841f084611dc1ea82071e5e1a322c3c4c1097e45e48a38583178e1dc450b434980021f441fa8083098210a41a4867d0d3e14c428f841f0e990d2647887d107ea000404184c1097e0794214895f1fea0d2450d894510ee21e44bf8a31029a12ac2c386870d062f3c8cd844f0baa27e416b917a8b0f107c211847107aa07fc30d84a0869313042ef887d128e28744c08349029a26ac3ce834113d20e4c0b685ff113e187c2c3868c92bf28a42ef8a2a91e31f440418a0b0bbe283230dc61b0c3e13ea3e8c95f08521dcc25a84b70e97288c33981e5127e28944bc834715490fd63a580010782020c4af88f10fa228cc1fa8a0a8fa312fc4a089450bbe251c34e86170716197a1fac429075e000426084bf03ca07bc3348a331452286c43b83f50fa21dd451c817b0da61cfc1d08a8111d6039c10d8a5104ee048a540c4290862) (ReplayFast.packedGroup 6 0x21620d3c57d034d2fb66ae89b31bb12f86073842697bb096c63645a18d320b242d04ba181ba036c5d04bd9a13e0e7a5ebc02b0042009c00c870e97a33d2c8104131808614242ae8130978314248a1471d86260b7c38e8eb313a51e868c187a0977f06441b44bbd897e11325d6c50922052e9e01a85031d5e20f245cc48b1f4d0cc61718331065e1a0445c4ba38af615e45d0c83b16c221a2042d10b0109274e28c89d2973b1a0432e4b8d858e31fa42cc14310b12e2e1d683af0b0610e420f440b88164532529c4a30f9d204e25a881286530ca412a48218286212a409c3af0762294a3fbc8210fee204a5b7c2870539064e25b819296d30de48414b618b1e0eb41d780f1084d1fee06980908fef1fdc01083ab00321f8404887fa96bb21b401580210756006483d81070fc2204c04887f702ba1fee03d87fb16ae32b42308c4e96af117422c8c4a8ff70eac1d88c4d196a119c65541078032009c83d8b57017a40ac214805d005600841d683b10fde21a443280dd042a050c387884b0ff6041a0c9c193208d2d5e10c907b00423a6c0ee8ecd1ec6412c5ab887110fa219442e84a506ee0eac1d68e551cb60f846524b57875a0ec42b8900d08f92d4654d861905fa197a5a4c0f11d212d1e0c6815903b12cae1bb860f17392ca6897830e964b0b344724095812a05dc55d8b1915a6493c04b4b198d3e05da500cff11e9641024d3ca01134d124e346849315e12c3e32786450d192c1e18082a695ef2a745874af18b96115a414c82911652b4e2d8851f1f012b46171833695930ddc841409580ce147c9248f81012926362448624812b0254333898d06fe0a9a55dc58323f1263e2a385490d1920a6163898e8fc71f8c1638828955f137c8774a0185a622ca4c4c2ff053925c64c4897106f628024c4c37513112a9e82291b5154d2aa616782cd11d12a9e2b282bc954b171c22b4aa184360482545d0450ac9240e48188e8950700f41dd4835844e019c1d6804510692a0601e8a77820243424e7c4f1139d230e16782c5118522fe16682c5117d230e16688c294e32f341834a6b80820eea528c0e701c20ff2526c0cf0ef1292e2c280f2834b0a9c057829e825706940958154949315c414f4a418a122d1a51ac65323d128ce07282c09453039c2c1843d0845283e2ff916293ff121c47d49cf85161f621fdc3ff07f62932246c553091a0ffa4e3c40f0a550fee5228f3707f5104e05a841307f526de12a875700d20afa37ec6fd081e3ac4008801321620f724dac40f07b926be2438456935b090c16043f189520fc24c6c013008a3f1a26ec50b0b5615d211cc46520d9087e092821f0b7604b426e86a104722e2a4c5c4eb09c614da4c1d00505e1228e2718574911f228c447435d86ba0bc24b0c45912c1259613b914705812586284906c92b7011c875494b8d2a1cfc3a087bd0f4e488a48dc1610dc922ee3578a5b04c62be245cc1fd06d922c6349818709520ac2446c3751f5a06147e5480584ba097c63c47ad98ce366a1ccc50307311d8647d81428e1f2014400802c82fb05f4356c213204901de1c4807685bf04cc16f42db82660b6c16f46ab8a960ffa354c2c51295187e16489e487e71fec43c886d10fa212c40282130d1e46821f3d205138d0f2627784e70a610e9e47d908d06110e6601d861e85b313d4273857484ff13a42708530847f0e5434f85850d1908f6167880880bb10e4815405b96d21abc11f8a7104c608f402d805d014e0a7c17f82d8847f08fc16c827904fd0b6602d8bed160e140c02e829f047a029c0b88b8d16a2150c5b489af0d5e2e9c189822d0dde0c14383812517e20a0c0068b8a84ff016c02e829f047a029c0b88b8d16d226bc3578393072a262c18982ff174d08f602e805b1651030e207911080bb2c1c5b4805d1542030c07e8a71047e08f41ca8391218a2f7402d8bed0d5e44dc37786fb0eaa2a3c1f78bd908064442061c0c3047f2da4357825b160d08f65b482c5072a0e448628bdd00b62fb402e8aa10a822da406182cb160e08ee2818eaf226d030e02e8aa1072a0e448628bdd00b62fb458380a1a26e00ec7c9405d80b62fb41ca8391218a2f742a08b0700ba2da4357825b00b62fb41648ebc80bb2da43578b0704b60a545df805b17da140c11686f30f3e0e541c890c517ba1504541856280b7016c5b48391072a01744d7854d05320a4c5508b0700761abc12d822b0dee1aec05080c303421de2061cb0700760e541c889af218a2f7405180c301ea03f48808a7081430e541c889af218a2f740518ad303520b1c061405d96d22c1c02d8391072a01745a890c50a9a0a645ee829315420e9c051823b01422e8a11dc03b0d5e096c1b9839103f60e545698f79035208ac4ad8377047e2594169857112c10286550803b16d21abc12d82f5171a0284115823d0dde002c37d823a81432a845b486af04b60284357825b007608ac16c821d14e208fc07a9100847f1bdc35d8375018502865508b690722081c0fd8395131a09e4538811b01fa22ea02ecb690d5e2c1c12d837307220e4c1ca827d053a02f40b880a7171a0d444d68313174e0c0c5f885070b7608b43778707024a1eb413f405b96d21abc5df829716a226bc02d8a7100ae098c14d8aa115520284583405b96d22efc14b89af16a21abc14d8aa1160e016c01d825b17ba))) (q (q (ReplayFast.packedGroup 6 0x204442d86230552089c349820f05460b143f18717053e41ec05e855914a50a8e0d082a3094641ec1d542a39eb21cf43d18693030a089c56482a305610a1623c848e800f21ec114822706d20644368834f0c46089415a833b073608dc162871709f21aa46a78d911b323d5c2a280a9050a1c343838cf90e421bbc18180071b4d13e600c8623058a067411b84f909ce13d411284ef0ee21f440ce834f09f208a40148225044e36ec6aa8d971b52140c2a183f108ae36e23b8cb311b41001e003878a8e4f00f484e4711803213e427384f509de1f421f8c5c1180a16fa1cdc37b101d0cee1bd880c856b188c19d82b5046e0e6a19dc229044e0da40c8836b0c161b440ce862310a220ac40782c5041e12a419d42b5856a0e6e114822706d206440ce8831101a1a4c10783f0867722c41518fec856b0d3c0ce8229044e0da40c882251b26060c311871110460b14349833b07361d0c39d87391e660ad439387cb1f711c9e252881e8e23089c114836b0c16188c3888727058a083c7f64727833a12a44374711844e1c42368c229044a089c1b583690d024562151c5590545026604c91608d9f0374085463b8af2084c1a181b289ef037427b439f86ee0e7a311c8390c1318248428225044e242434390590052007c01280170fda21cc42388770e1e32e443143f1844e0a7c14e8559017a0fc2306c6170cbd0e0e114822707062efa301c0d30e2d161e1138a48875b0b6414f419d833a0eb229cc229044e0e046c244f78d2e042a056c01901ce0e4c0b685ff23be30bc89980ad024113961c78e8a88170064447417b8bea058436987290f7a05ec83f8603029241aa204c50907ca1f5a203c52104ee3dc21f9c0e721410ec60e783af81623f621d6c229044e188c1b843ab9f921c5a1c3c8c3116d0c7655489a683671a6455c41078a1615d206fc2131ea6308a042c505077900ae40287ac804f1a0c32f4021806e021200cc02b0042009c00c870f07560eb41d8814307e6041c43c885d10da161c4258619070e12fc2fa81610682206c105814d094e061c0bd914d0d9e1b4439386db063a06cc16b83731b0a0db40fe847d0d0e2f8443480df050e20ea1d5c3ad0762050c1f98879075612ec436858710961fbc3f0881b097e05841a08ba1029a1dca1d5c8650042006404883af07e6041c01583ab10ba21b43f7838700f605742038b57029a313a203c02b003205743fb43af875a0ec40a183f3020e21e40158021004e006442e886d0b0e212c38781610682101c1c3881b075e129c6558b60870f186434e83870a710ebe2c384bf0042006401580270e1e21b41d683af0762206c0ae81870416053469f840b1a75101e1f983ad075e0ec47df877110d2206c436802b0042009c00c870f02ba053463643f390fa0fcc43684a50b0d0fce1f9860d09ee13942f7840710da21e42ef8813104e2104204868f09820eb41d8863b0f9220843744841875a3a0c2618e8087e721641b9837b07e6130c42043f390f221b42ef840709ee13942f783ab076239c4744846107e521661d683b1028521065ae8fae8c1b18342c3c107075e0ec442e858710e1209e4348b8b1f5d101e4368827108200042148879075a0ebc1d8887d10e21a3c2ef860d02861dc4425886917ae17d41a084072191210627b84e50bde21e41d583af10b22104736485989ee13942f783af10b20eb473f83df10c9216643c88418bbe21f2413c107075e0ec42c3885c90270ebc74284c31d0d1eee30c83851eed1bb672a845f1cc91b76340865e8a731b7425d85390532198211ec3450479064e24585b0820f0eb41d8814310da204c0838879032621c442585f5094a1a3c5eb834122ee1eec3d1916e820f041c40d41e183c23a7a083c1a109ee139408385ef10f200ac1d5801907621bb425e881310e221b40ae92169027041c43e46ed820e1bb4307887c8ddb041c43c83ad075e0ec442088130be21a0434384a1093207fc2518a47084e130c41386ed020e21e443e886d10d221d434785df09822e8c8bf4841875e0ec433c84c50931204e0838879075a0ebc1d88813208e12842518683148e2f841ba887d10da21a434785df098248e431d827d0f463e9c41d857d10421e62376c0bd17c226442d885590d2e083c5cc87cf0dc221644428841098215f43764a47830a041c43c802b0042009c00c887d10da1fbc34783790bbe0834523870e90270eb41d8916a820f204c0834b0387160c3a083c87910e212fc3088ca51606041c43684a716c321943f7886d034200ac010802700320244387815d029a430a581c02b0042009c00c83ad076210fc43a86951746050c425870f0bea2c0c8a7410796c2100c0838ca499731a544af4cb582c20d0481e9010820f21b440d84bb020e11025b0cca5085221c430884bf10f20eb41d88cab10d22d845c5883b10ea1fbc2bd82cb0d2a208475f4cab887621a2652c8711f7e3292457c697115d329643c869700560084013801910da206c38784a706ea22be1a388ae904317d44104107871e041a636c3ad075e0ec469f8d43080a34ea633c48b1465313605e91ec986b1dec84d4be1875a0ebc5f04217842e034c8f847e1841608443f04859875a0ec442c435584fa0b5c1aa4c3186fe0b8c18342d185a23bfa614c2350569301e1a3904097e71a7c21f85b097e30de47c248598bea) (ReplayFast.packedGroup 6 0x463440746378c6218dc6fb42e987220ba48d9802c95732a7c19a4aab835600e437b412183f6081c09044998c361262554c0170fba0cd45248a9f8cf61a1c2d8403980721b2c35d90d694fb15045c44a499492018c0484a53a18208aa524c3350a3a14c2523c685093d28a66ba8daf04b6376a35cc50721251ade35c84d30d6d274628185071a99273e83890c48d73040401d86b912e51ade08080a30d6e25ce01d897283c715040f149cd9aee377c12d8db0938309841338d56892b12543c549ad8c36127a3d0c4ff0c621e843e5436786ce0a4a4d3c3e512c709a44d9495b867a0d1c4f3479d9f42012408f4513a17e144c3ce4931a29631fa21ec43d1da124ae29784fa91fb2a7c47d48f18a124542461c03f0a0e20f4377877b0b72112245dc5051f351d1e23587471ea2021245bc1b9041122c645888b71a92119469a48b788b2116c69c48b1959e352a44fc0b70411204e1a58812913717bc44785c30b8a169c2d7868c911f486c2f7422d8a0608b2444c20f06ea23c47c3488780de0f72442c00d000a0312441c06504ee3f0a43ecf0b1df921ee3aa86bb0f3e274243cc5c105c121d6282892a90e309d4498486f9dca1d24092812d0b7643342828ee50f5e1d3c1a090da90db0c4c16f43f184d22e9a1a8c35107e121ae2dd881690d308b437a86f30f621e7c2f384db1e7d1ebe77280410f5d219e1c681d88c27115c2e386130cbd2196109911a90c314bc3f485b10a5a209a42fc69b204521761bd837711f920ee3fd883a90b71a6c2b8881d0b61216610986972291112609784610891205e28284650c622b8c3d447ed85e20bec54f40258af622b200bc017000e0e2c43d4017802e188c16387ec802f1fb40038373004a005c1c4837f01ae205c42d91bd041a183c2ac8fed095621aa241c4a90905215e10081fb245101be0378ee090a72cc41ff85530cc107b6077802c82ff07b40bf473787020064147873709f51efe1b88209056e1efa3c4c0d5019e1f5a241c18709061e2482048518a96144c28f8eb100260ffc3ba861b1dc614c2425c0fd006a3e4c8db4843808609ac7758bc0889704bc225484189de148428f80730059149e1c781dc8a47148c293401980322b5a41dc019209120e600c89ce906700644ad455b8032156a3a6c0190e99186e00c861a8eeb00643ba419b8032066a418c019244d20be00c9012905b0064906482b80323e5a413c0191fb9209600c89c09047006489d418180320602410c019113d207e00c889a903b00644b1481b803244c2409c019239d204600c8bce901f00647a6480d80324202405c01920dd201e00c9078900b006483347fd80323c823fdc0191eb91fde00c905a8feb006481447f380323f6a3f7c0191f211fa600c8f7c8fb300643ec4665803219923f1c0191e5d1f8600c8ec68fbb006475547d780323ab23e8c0191d3900b600c802c89f7006427d47cb8c6215823e4cefd0ac239b43188e6a8f5b00fc2dd90948f17080434644e789ce13bc29b477385a62f4a1cfc693073d04c622c81308b4315ec2d04771870a3fe2390c37b11611c5e12d880486fb010c1be471181ba3eea386c0af23a91b4667a88ba8c7316144d6435d82820d7211cc5050471065e10a92308113065c0444603870244f22c3c00115c113e60008b7689eb00045f143e9800229f21d6c00118310eae0008b3a873700045ca438380022c521b5c00115550cee0008c1a85b3000460442c58002305a15ac00117f10a8e00c82a90c463e32142c20b139909961a39122843b1a4c8b741e18d1e44fa0d3c3412021067619e908883071a5c8ad40cb8056353c6ae826518ad026621c8fbe800f001c2c383c881271a747fe405d8c1e1a4c56481e11fd9007e01a821c800f001c02e822504f6026438b801f002e1fea02ec339044e0a7c38b862304520d2c02e82a30d260dec065809310221fd4412880f033a0dac1b481610bea2cc4411860b030612fc0d382851039024e38b8227053e0a8c1bd80cb06ee1a4c311838301a61ff4421885f01261fa2151c62310ae202c444821302c21a5c2fa82a301a61fcc049c2c701260e82151c6230452089c408819d06d60da459888870c16060c25f81a711060a167e48a2905b1017602e885710162224109869723b2024e0bd873e80bb089c14f85590e2e1a4c02e80cb1e8e1cfc39e82850f46024c31c42858452089c305860f06d61ff4421817b10bd024e38b805d0126032e10a82130fba034c3fa40938196024c42940cb9e8e1cfc36982290bae0c340a480930196201a049c5df10d501763498227053e156438b80bd0452083c82087430e7a1b843d1805d0c72175c18681490362060c0c2836910b5017611482270c16183c1b5885a800f01741f480070c4613d41128227105e0b140498717053e034c16c8811145236746af825f09ba31ec6f791111bd610144334093905e001c31182c50756007c11280171b3a357c12f809318f5017600382a3044a089c19d805d10220e6c3018717053e0ad491285ab20ea1c443b88d6504be320202ec33b004a13d4113805d04361c5c14f8b671bda034c1fe82d910c20fcc142907a80bb0cec1138717053e37b48708b311f920b6425b805c875721ec1bb885a873720cc1bb882c8677188c15482c50fc61c5c069880c854721ec00382a3056b089c1d642a38342)) (q (ReplayFast.packedGroup 6 0x92c070832f0052001c1b9870f108e219443b432fa3c62f0c8d8843f230a048434f9247104d0bb621f869f0452209c8028171017a0482089c991110602242b7821b09ce14dc28e811305da034c06880cd053604343f782ef1b3a0c1a176c56f0a6e2644441843f230a35f4177843f0d3e3c6c2d18ad300ea26443e28407121a264c42c89a8822702242b785370a3a262c4c88883087e144c83d821b022602f406880cd021a05c477182ed06ca3bc433342ed8a6e14742738d910fba2b442488ef0822702242b785370a3a10fc4c88883178604848c2806101c23b8c7b5811305de262c90182f106fe2552089c32f066902264c8907b087e086c34f8bf3241e1a2c28d857f022646fc091879d14a2034c07182ed01e624c443187f301122182176c43f02260bb45f991bf1322086c06880d32312146c34f843d19d22a7c7cf8f5f066e0bbc18590dd08f90bb610d843f0226048c0718bf3237e1a7c11487f306ba0bb4430435d97e6044c8df821b087e048c2bf8a5101c608a43f991890d3e10f467480d10f3a146c4c880f50b263e7c17282ef0f8a31a411482e9036e16f46e386a91d7a1c22089cbf3087e086c34f843d19d22a7c4c8804902260d7406880cd1062096413c80f3162a34ec445cddb1bb235746a88dde906310fc10d899111062fcc28d811306ba043406680d1153e3d7c27387ef05de0d740698d9d06151fbe8908d9086bb2fcc5e180e1132236ba089cbf30d16086c41880d1019a0434412808b1de2262c089888b06ba1fba089cbf3043620c4066810d01a22094031899102260b8c17981b7053d20c65f9857f13222f0c0708830992b169c2d7878a962b0ccc8c087dc9573339c29b483185420d6c14947ef86c20a7a2d2cc9504d235da089c0cd045203443ee8393022a044c55c435b85420d6c15341418aca0a82089c22902260434032814104110cbe1798ad121fd092e3f7824b0ade15a444185ab230a0cbc19a82290bf1092e2b78569232a047c88a85a50bf216b469a8335049620c20a0c1410fe516f66d98dc91c9216f46f24a2987160a7a4e6c007162a0dba4aac29d12aa43fa4e0c6af04ba098457c49599ae61aba203c407138228a44e686a892ab0d8c183437192b225520c9c57103250bbe72880d1087e086c4c8869f1cd60e441a6852f1cb614b481391890246452c4cc8bf3241e15fc1b882270e1a2184177880a9cd741ec251869f043610fc72880d3017a0d343ce8e5b0a5a263c8c4914b13322fcc5258c7f141627cc6a3897493330a6c2d18007248e2182044c089097925661bd8375133125564aa89589cb306543f94e51887e396240dc81b1ca12b3e14d8ace9ccb029c5b04b15851e2c541b64e5b84f20d3272cc34d04f2047a24cc5cb0931395604687d10fae04fc23e4e51816e0a4a6f6ce7b181239cc4584deb8fae11c40394dbb827e2bc26d7c57f137936b6416868c8fdf090c7c4456d8ada1a6c3f787e32011361629591269aa30f7c4d94ce99ed244447ea45bd855616f208cc119022208222fdc5fb0d1931a60158d5d18b2098c6a847178d3619821b8cce904520dc2015c02b0e2e09a41338c689ae72d9412d8b00939b01246d783df1ae6096c6d649c1939a27046c24db99abe2cbc6f44db19bfa2cbc6b34daf809244446d4cdd907be376a6d0c20f074135fe0ac815b00590f8e1f18d7e9b3b011c901815c9b3708d41288d998d5e3dba6cbca0f21f2050a248c4911e9d126e2fc8ad08337066c24d4a478402291a6c9c5110bdd0d961b2814105e136461c987dd005a08240a0833693b7066c4ed4d478d2e351a6c7d2350bdd32ee0208cba8d5326fc4cd86a913b936166b38da304ba377a6bac7d518f92fde01a8eb69743119c5d0454589be13ac2f740a98a8a02a42028bf7079d355e23c82089aab05b42ff8ad0920b21744824d4b80e620ba6a4cc5707ca35824efc52b18fd24ee62b8d6307c23582491c9df12760cfc49145d18ba20c220c9c69b0325350e0208cec9a7f140c8d54d3b923a42d269ac5f906651cae0b0872b20c50c9e10183270581346e82b8ece99eb17e419b47af88d61eba12bc25704f533a627d8fd31015339e7bf8d7c99871a543034cab821a3b143e848a58a0a14244528d8e994b1434321921c8c430dc430e862084af148412b415782e6055a651c2b904f5051e17982ff028d327e41980a7027d2fe61c8868d1e3a2fe264cce4519320f847244c6d8fae0822627c1fb040e046a0cfcc2f2366067a210c5f5084130be08b810f0411306e2fc868c84ab01a412a41cb8036072a60cc33505e60cda5d0cba11d1d305e23388b0981322c42358e7a980b15245fcc61d09f5072e00881ca8bf740242fd84fa8c43188427d4be399ce33941f08c3e97c3186c8c94bd788c211ac6744bd39982331422f8cc2979f148c1ee4bbf88ba39da2fcc5fd0bf213ea24fc19b093d2e8e2a9868c974311ac2348e78972b153427d447b88f61a325c5c6470ca21a32570cae11716327c1ef8c9c97170f8c1f28e50971320b4330498f83f6081c091452986224332194c529065120c611a86af200a0cb44c784fa8397007441841c1839607041044b778d06472432f4b61a46a40141864b5d808e0c3a5abc8eb11ca177c4764b3b9dee112258ac2ef09f52b8672c8ca307c2394a56bc64924692b3e2d5811e9593) (ReplayFast.packedGroup 6 0x2ac1c784bb1f7e482c5bb85310a3e067c73f816b01a611020cfce770606215a0b5c38f000e08647df84bb0d3a3e2c73f8b3101aa109c5a380ea815702ac0bb411b9ade369c12f8c8a8157046c05e80ab1cee0c0c05340ab823602ac34e91470a1614c428e829b049a481c08781950436197c342816b027a3b14186416b8cbe185c34280070fe605ac0cf424d8986263c58740ab8236244c14d829904ea1a7428583390a62451c28f82bd1cf6487430b8b31049a39dc055424d883e236c5018ac5141102ae426869d0882130c32f86171662109c0558fd91a26281208dc69d0a16093410d8c4f1c16046c0708e830c8e4872741c50b21fe186490e424d87160ce414e827d1d0639dc1ca824c9d070a7413e801704ea142c19c8531228e13ac28f851d1cfe0934740c69d072a0b0458781f9099d39fe3b88df28207040c0808c3a9cf702f48b980a69083098c12d8c6283fb09fc0834195870a142c14c80cd01a23d940fe81ff032a21042984e778a1639ce31f8649243902ce822829d21fe2a2c0594e6d82b61f5c0e34e6b9366359a545ca8b218902ce05984269ccf0a8c15d4e5b9a9e40646cf4e5181fe3ec2724c4c31161391e51d82d311f1382e10d91f09bef37fc702845b1c011dc68228a330881102e20587709beb43ec22e9218849b236c504824d137d37ce14e869d0986132c32f80270c3243fc86280b3084e046c2204c41806e01046204ded838e0e924c6c63f0c9217ac4c64c1b846a1abc60d4ddb9ade26cc70244919e6e14ac24891f3057537262328d2283db35ac4d98e0081d703ac0f640278cfa009a6e3c13d13051b7633d86dc8db317d436c498d87e600620e3c1c7037a08222e7c6450b9e2632674c51d161d0de649a8a0b141a236c1bc89dc933b283c1a64937800e15cc3f1865e8ddb1bb473348dd944a0ddc4fa4079926e267403c88dc8c273e2c30943a580220e9247ec8fd21550de610883788aa7154c7944c6999d2157a5ebc541193d128630d84a097a72f4c5eb8e4719c92f668038c6917b136ee0d28fd89b67380464383e11c1536be6cf89d31bf136a60208037189136960378209110e03ac0164d9d80b62dd41f28a6283031a6c0c085b09b331a6c5c4489f8166227a5ecd00717b1317e2b08f0b04590f8e62f83e318b9317e1ef83e518bd2e26044801717111e7613d8089005622cc4d4890d133601ec893879d132527b619e89ec892711cc2494d9191b60b1c4df4bf386c62fca6c1cdf71bea18c46f940ef82d603ba6bec08905dd17462e88c549aef150c64f4d739366331a69ac0891165261e05d898691c3073c7ec40ef81de2382688c543055933e605a83fe99d33bcc1dd4ce7a366035a65dc93513ba06745054cab92f20dd44fa4c9f8a063abc77d480d8b0a2032634c28f09f5315618490e7061d306e0ac866497f7099c1368c628f43116c3d04933865a0c2a482d0a51079217642e890506ea24ca5f9c5550c492d0e5a182088b1f10940778fc28197359c641826b1bbd00ae0658c6900563152161d08709f503c62c780f105852f667ff84fa936f14844db4bc38a163dfa5dfc13d05e117a676291728bc717a426a85e293ab084c4ea49fb9022107a4c0c9fb06ea26024fec9f706ee28ba3fdc7fb06f60dd44fe4bb186fe457a2a7ca451d8507260448176837f07240df820882cb0e4c09e816487f3153c1fc4ba39a1211646884b51a15e13c44d74b43892a36ea58ac54f07fd2b3e2908a328a9f153c5d14ac99a26121c4634aa78af61eaa4e6d0451379270655389bc9217010c4854999881e42c487b49918726306a4c3caa7117d25be3ae83d092b3053c485822a90d700f443548b19bda360c458870108d22efa437c46b10dd0d861b086b18d620bc24aac2ff054d24c601e8cba921700ec01f8cc08907120c4be48bf948a10648624039835200e2451cdf71a0e11ac6f448779ada476c701485999f2367c2308da4908f15348f4483989163f823fdc96f06ee261a0eac1fb03a90b063fd82c09063357c4d98de8905344b4485480d81f220323f7c54d020d0db63f7817685c70b8c1b6868115a1207e6af91db1bd1201e26f84e921d9201627888a2890728bc2418a268fdf022404b47ed84423ae45a147d9806a2fea3cec34710b10de6347837881530f7c05447478b462b22387c0410e8d1a2e28189208ccf17243f6440b8a72102a2dec4e1107115fe2ff881e89cf182440344918c121f6221fc9c112b110f60219068880f121c27083ff0046138c22b43f3846a36621c0c20d17b10476349811c86f30d048d0405d86ee01721b2c38116a10d761bc9238866f0de481f4335a30220120c0c00703010cbe0968d5a85cf0b9c18342ef917e20a2176c1951399092e855828f22e1064e6d48dde8227004c75d4089887e064c21f821b0d3e022408983f3131e047c8c48ce91332022421f811304360fcc674812301c62b3c8c4856f132241ec4c585371f8614741258d7d05de437c184424b887e047c068821b0246001c4059189028a11f2089c089087e144c2d1907b0436044c12c852d04f2022c12580bd01a6033414d810d000e209c3e885b3024e327c176805b001e1424021883d0dde12f43bd847f089a2de48868bb085db044c04485a30a5a09e4045824b019a0a6c003843f0a260bb410d8cab060d092e21f8fe31786))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4441b68277058245e421d8565079209fc888808b011a04841c88205052611f42618023093e115a090c4c90d1904360868121011209fc04482a1053a142c2ba86590c8d0436066836d011204341e487d0821b19441b6810d04361554090829f06e6034c13c827702ca44143a68d3b08862d923a6c651021a086c1b6827901123b1409e830b0e8f143444746518aaa0484514455586da023413c808901a60a6c2aa856b0c8e28d48e84555811207f2090c1210aaa022413f91128aab0db4090810d0436089c3a6829504f23b14740412186da089c3a685550242086c7a491e30046089c044850b052e1d1c87f880b0a3a1944557480b8a9a0a5c1138c0505d91556044827f04363d242aa8aa08e9b023440587d1015e2a82050c115011205dc13c825904ee03d43a691271a7637946ee8ccf014235724edce05175a35ba3a6c08902ee0f2413f874d022a10ec0a0474d94a2022c04689db04f2086c13b8aa101621d340b28d3b16ca31b24dac51f13693a4e22c88f09c17011c6e6d12901212a6e50488db085e280a4e4c5ab1be525e62b880aa834f069c826907e922f232c44a886511d5224e4ae82c711511c86033904a8a27245c163889289070a5c5b043dd80f622ca194c3a507b90ba67498328828f469c70140e3828e038c0448dcc828f038c4aa82e90a260ba4071814705ea0a7c044827f1b12034c813848321a6106454d84bc85d3038c08781171d8a012c069815c828f0bfc071cc6501c6051c15340e39f4202240558147053e034410d808904fe001c1a5830d0e4246240918f2d01c60ba4869472181a2033410d80890c7a043c09e82f110aa1f5c1b04483a04e0344003821b1b12481c09190d30cf2419440541478716051a221c0891d2227240448943145e25f48d18a2c81cf086c073843b0245051e0a3808904fe041c7748e0b0aa9051e14a838912f23f8c8c4902701123e8405e83c906960dcc13a83390436048c40581470886114425e84831a261c82241d1050112120c4e4c2c9139125e613a833907120a5408782bb011210a47d08e951d1228944bc8a211446252c7ac4e958992022408b810f1f4203cc5a18e491d23288416489c2939327244d88865123132ce85f80aa8c3f187c4d845138112144c0554721944a287c390897898eb282c50685df1bb5272e16489ca98cb02246f9447b899211ea5accc6519662d6463a4e8f811246ea744c4c31a2518de31a86371c4d31be71186331c492fce8028bf30d19197633e86830cb921064208c6e8aab03844de44978a063ed489b43678c321a7432e40b9884e02e424b878a816f02dc3c5855506cd3a1e4be82c912b91d863b08eec9b0f190434648a5914a361a3d9c7b31dbd3a1686a8bba892f125c1ff4e838eea11f2740c13d060d39fe33f902c9aeb36cc3188194810300dc1df8f3901012b8e2828ae286a3150c1a84361841204f41b04c6b851e0a7a192c3c3064a106262ece3516c51f566ba87d518ba096c635496f92de2f0270ec243208935ce6b98cd09bd7119422c8e2097f731f407f8cd09207240c70249118a22363a481cd091ba224446b045a5a1660b4c48140cb81962fec2d242ed80460bb41494d8b92860b4c44a44a18a8a42e42504c179c3a117c7124c09949a2382538ca71061d214e319885287c70f8c6c5484d94be21324c6c225131928ae09b8a2a86c302dc1b04839811220e2160c6090581173e60484a3182d15262a485ce8b7b18242de4b95844e2e52439c017011221ca0bdc34102f532960088dea8f7f0e443df489b8c9a3292174c22905d121a6286889a90a713fc43447378162214a29cc5390e6d156e288855a823b084c08e4c098766302260bc3b3182d294e01d8a529a9720bc0ed454f835a37ba078c54f01e1183634e84b50c1930fe1219126930b3a5474d8d4b03b5199611a86af0cc925ae4b5833f130930f661d8c3d08be30fa410c5f9104139ee47582d31459291e47688a90952239a24cc4eb148e126273bc8ed05a628ba6f9cfc1015537361e380aa804f009c7f040ab8156372613c836c9b8f07140dd8ef0836f06dc2134da788d237226cac015228132e646d82d314112dde58d81ab15792d0e23a847316852cd6511893f10ca278a562c7070df608846e68a8f1b2929ee4c3829c94eb29b46878e1508c237f2536cdfd175a359a4c7cb31053920462f58810909b005c489874c832b383c9168c8a815702ac0ca850b131e09fc2989147020e1474328cb0f0c8f1a749034195832a29b4055850b0536313c3238651243906560fe80ab0a1602cc426869d017a065434280a70606454a0cac177069602ac28580b3109a1a740878117032a034c8a38e771b8e23162f4830c913b47f41ba82c9137521368a38a330a1614c428f8c4f1cee37ca378c035010112460768b34883f147c362424d88ca2eb2055c50b04fe43b4055419f89824182059c2750a6502ae0fe80ab01661a740bb82750a16005c298914709d6147c28e8ae118fe3a04462816b243a18647df834b113a20dc8fe8cb9214505ae02d816b07be0f9453a416b80b61bc453d40b382ee02cc13f84dc8167110413a850b0a62451c28f816b0a1614c428f914704ea39dc1818391014e02f4059416b89860d2c220869d02d6197c73f89131f1e45cc18640ed9e6e124429584df01d902ae0fe850b0d3a) (ReplayFast.packedGroup 6 0x261a240c50310fa0df2165c0b31b560aac6e282a91ae2015c72185031f4238dc1be86f30f3e12046478115052a261c71d8efd0b260b2c85944819f4238dc2488e3907c21202248cd71016636ac7d08e3706fa1bcc3cf82ab1b8a0aa402b8e430a06423c71d8efd0b260b2c8598117021e2e7c06982951189015e0598dab0922015c15582991b89015e0598dab0976323c02b85ab0a1635c425c8e370086142412d88810a2e14c225dcd71016636ac25c8e3706fa1bbc37d87070922096c14c8dc505562a3c1108e39018638ea25cd0bf092335c466d80b31b56096c25c8fc11c6e14241be86ff0dee371435d84bb092112e66b880b31b5603f464791991c6e0df437b875104b62eb407a8b9f097238fc46f89612096390403080631bd912e66b880b31b5603f464791991c6e0df437b86bb0a12096c25c87270cf2371471d84bb852e261a25ccd71016636ac07e8c8f233238dc12d8bad03420f5c68e8467087f130c72043d7808e4372059c2c3191e02cc66d8dd51ae200ec13483d70dee08aa1ebc4b91c6e143c6ea80b319b60b0c64780fd1ae209a4359843f1c7201643788fa31a3a05cc1eb443f8eee1aec25c8e371baa02cc66d82c3191e03f46b88269044a2e7c2958403087e38f435b8e3b10a2390c2cd8436887f12e471b8dd50166336c1618c8f01fa35c437e843e897337540598cdb0586323c07e8d7104d214245e086f70d661aec3a88491097238f425d89c71c7112ee02c83e10dad12e61f28a828923336c6b8843f92e638ea059c43f1baa02cc240cd7104d23e844d98e36816702cc2408e39092209d487c887f0a4a0a5415f4491890238e40598eed052a1242240c3e1072d02ce18680b3087f323c161c27706d902ce1618e431f4638dc21f8e3d0b56142c0598308887f35c44d38dd4883b2f0437b875107ca2cb21cbcfa11c6d0b0e46685591c6237540bb8089072e0b0c71543d98d763c221ebd02f1c550e3e7768490871b121c52242dd809238da161cc1b05fe36ea124c50d031a1cd2120cb5d0121085e016824905e1076633d8b9c83ab08040ea418d8c96190491a82c2820b085408240ef87260c0c6cd879c816f0c0c3ce407181123dfc04b879c804f3efc077802700e2132c34e84bb071e2b2c0ec900d016e0a7a077c0ef0112005c7df802700e2132c34e84bb071e149c06a81d90cc62e242868f5f131614840c6883a83bb140c48241db8a1e3dfa077c071097603bc293418f927e28845028a2308862392077cfbf01de10ec00b802700e2132c34e84bb031e1f9c1c78acb01aa0764330873703fe20bc21383d90bda1f8a0c7c027042d03be7df8441097601c42724027871a009a04cc2dd077d009e7df84bb00e2009c74585710881009e0c780711f7e132c34e84bb013210ec00b838d03ba07640ff857301aa20bc013801707ae204421340278ae6009c077418f80e23efc26584bb0a963a6443340719f7e132c25d8071031e152c74c81db087609020edc0711f7e063c2a58e99099612ec0ed8241a1c212020edc0711f7e063c2a58e9909961a7425d824109d60e3c0ed8937083a2cc2120cfbf00e210442078403002e063c2a58e991f46132c34e84bb071e1edc2b9801903b6145c05e8b310162012c14c8ea90c2e183409d89910bf6199c01686af00b610fc007805317821bbc35186fb07a609045d583131721063e34e8217031e1f9c846418f80e21a7425d8ea9031e073439b418f9d5201c47df84cb0d3a12ec1c681db1cfe40340c78b1487b71e3c1df421789763c8a0adcdf71bd6305a077c93707b2109a038c38f000e12e47df84cb09762d1c0ad861310163a6c6a5881b0ad615cc10b80ef131a01c436e847c842f019c74140ef8ae615ac2b8838f09763efc26581db0402001c6a5869d0fa203bc3ba83db088224dc10b87e090370e3c153880b89720e3c7df84cb09762d1c309815b0f6e001c06981b9019e306c016880b1cfe1fd43ce80ef0881202e1c780070ae21e2408647d1800e26123dbc4bb06063c8c7d189788e9b313c0714135826a30ba309c69d0976423430946798076425c8634651807600d461c45a182b6204c62a45758ca624422b3c69b0a1a18fc2b385a315ae0b0a2aac50d0d1a20b46c744df8faa11ec1f283df07c62f7463f449f88723b4223dc8411e55110e169843106910ed6169894b032d0d7e167834307410d26108807b0d2e0d1c919810a8117022c1b6412386da048a16ec90b12610b065e88f5883370b2445385a082cb11ac5d6412186260b72088c05b175a003a086c3c904fe142c3628775069102866ec8bad1ab901de08680890876130c13f80a10a1615d434e86c50a3a444408a836d04f209dc89381110402081423e90ad071601dc90481198ef21eda088c0890d8a147413f850b0aea451c90e8b8b0c7e18642e840a1821a10ec024836d04f209dc888808907920284090850d04360444261819b147a46ec74891271a76046402d8bbb176e2ecc1da85db102d04661b68277021a10ec888808904fe0f2409081150542086c08884c30336206c26f85910aca4804045808d0232059423d419b872a225c51986871ca90486086836d022a0a8490080890222022c0469179024210ec15085650436130c0b2c2a106be1a1433c8089079218f413f8b43033647b43124121811214c428e863d021a)) (q (ReplayFast.packedGroup 6 0x7e40fd81110a5a142c2d185ab0b52022400b856910c22f642fd92470c3605c42118f69247e006c52f90fe82e329144c741118b4616a42d584cf03f614b404480170ada24440fc81f72056142c1b9856910c23c5c2fd85cb248e186c410817107fe1de4088417188460ca4088c8b1166904362d585a90112005c43040ef9af239147268e4f026238a2039cd830c6e31ba016c0bd1f46003c1c88395022209fc869802d09160814086829e805b1abc11a80ef0916001c08882050d0a081c025813b234a437431e84711ee601cc7de80b1005903be88b848b017a3e8c0b880ef0611122e0e680bd1f4605c402d80ef00960dd45e086ef024a2eb4090c6af21ba057417f8e85024e0484006886d184d048602186af08be04845cb448580ee29fa1bac25906da1b42088c111068b1abc11a839306da0d343ce41118a5a0964044801701de1a14344804b017a044485f90f5104e05c42ea90dd234a40aa088c08901de02f47d0805b001e22945e086ef0de61c1c3cf834506ea128c08843758112164c35783751dfa30ac5c088e1015e2cf45ad43758d5e303c6058b7111c2026c0578b55055642ea1a2c3af2196073414f4111817a003c02d8bc10de61e7c07788a50b260d148798110868b3bf43e58ef91826432c5af40ef868a1a1433f839506da03bc0bb43458d5e08d4181835f0606143435782350d12012c13d83451b9a009c85c435f80ee09ea1a2c04b02ba01dc6ca432b9f6640047de4317808205547a883be85cb14442b38e72847b3654427917300c6018410c88b6842f472428685c70fd1048e0728122827b04f45df8217065646ca0ecc5431e063be20bed0150f8d05ee046837501be24ba09cc697068a0b3455640df811a037c09c834b1eda295c34b837513e605ec044895f11a905ee06f8339011a082c09c8f6d0d2e0d2c52b837306ea27cc0bd873f074212944c091fd113a110c8a288d5046a319a09cd1fb011a0dd44f9807f01be3db434b833902fa022446a82cd027105f6046837501be3db419c91fb13e61a5c03f91fd059e04e60be814d1955037e046837513ea3db41a384a5130204e42b891fd01be47ec242835e81bf02340a68f6d068e0dd42528981027215c48fe820b03b2037c169889d11aa319c11a82430e56295a0ecc4a5130215ac2b98373000e057c0b0882114ad04e67b68697011a082c25289810272175c2f68cab18a2299c52b81d9068e30fc2bf85ff0c2a227440441d9a3f6023425289811eda17b42eb820b06e6001c1c9823d23fa1a6c40e85ff1dda05b4893868d0c2a0b9430b8be9154a3a0a09cc4a513020dcc0ec865d062e04e40e44485811a0dd416789f309ca08d4893435f9eda1a54046820b14ae0d7c39f81818f7a453a09cc007061e060418482a702720a7c0d286b10fe60914519431786e612944c0830f1b7647b20c0c007061e3b7418482a702721fca046c97f030222a447f8347042602248fe8699062e0e8439f87bd011a19c46614317830222a404491fd11fe1a64252898109160c5a046c96d094a260424284b512f618440468caa890b0604454808923fa23fc10d84a513021a741a382130d32122c267842903660c5e16482cf12ba47ec519823504861f344b4408d897e060445488ff094a260404491fd0d3a084c34c837309460c5c04689690bea05ec375408d89160e4c2ff8d8701190c5e4b68189097e060445488ff068e084c04491fd0d32205440c84a523f60b3c1af823d0f561d0c39d84ff0bb61ce437484850be63c020c0c31712fe12944c0869b0ae206041b984bb0986198225dc697030210a4252898106e6001c41691fb12ea0b341a2807d0d9e12ea0c0c4a513020dcc18b857103010c5e29291fd1eda0c5c16982150a4d149629291fc8a4f06cc1a388fe8a4b10c44ba44e580fe084c34c91ff06bd0c5e338869909ca47ec1a28607062e065a272c57b12ba15e44bb9045048625a419f81970e7e1ef40c1408da2ba0d2c1848139000e47448b9808d23da44542b9856b104112ee21c8976894b0dec8eb444d8b52142c8438536887f2ec41a6424d99923374670824d19bd1076290802a881311ac45d439786da09644d9415784d6055a16ec50d0a610b2e0bb8f7f0f390976283803504d620f2059c0ff081100360598dab001a0974647400d85ba0b2c03b80b31b5635c40068b2d0ea61be41be8dd4801b011c0068e3d07be400c71c42cb8596323c03b8f3d06150b2e0598dab04bb35c412f800d1c7a3c5c20e8e3680af0974849400d9baa02cc6d58d7104b6015c7218503001a1bbc1be90931c6e3e8c68e400d872e38ec1658d7100ae390c28180b31b56096c38386fb0ef62a3c71c86fd211e103c71b8dc50086150c85e828319b600240068f35110211fc26c844d08e238fa1cbc4bb19b635c40598dab087e0df41cb443f8976336c1658623016636ac6b8825b0dde1bdc38386fb0ea208845478dc51c7202bc28f8fa11c6e3b9c21f8f69098639047498e3f2362329221fc4bb19b6015c7218d710de61e7c7d08e37016636ac12d86ef175a140c2a085630eaa100c1f584a5087d12ee02b8e431ae2140c0598dab04b600ec89b86ef0dee21ec37942cb9ae2015c7218503016636ac12d82cb19b644dc37b86f30d761e7c25d8e3b14fa25ca25dc0b31b560aac6e2898709730dfc5454491852a) (ReplayFast.packedGroup 6 0x2fb20b5c5711412236c1698d72823328244df857b11b60b4c34c8559023208d47b38f330f4a167208cc0bd02260464013817b175e248a08cc373141a0ddc4f9829d051e041a089ca090d32156446d82d3042a0ce41d087410f4e167c501873f0e5224d41a589dd1416418c11a9045154e26fa062c51f00723e02061c5470b21026634c8693145d01b6593848709e2104c22b8ff7027d00360068d451e2e026469c400d99ee003478b80c31a71003678b8d3900da314c00683e11a7a130c062811184b205da062cbad08e222c2059c25906d901ae051913703c6150433c84a9092d00360368c531a2e01ac66280fd006202cc6a6859319ee09a44e891b70dde1bdc37981250d761c6416a82a907e21bfc44280c509b614f4681809b05260d3c1ad82e1001901ae67b806b1f4234e2035c06d18a6345c13480b313a200d441e86f30f3e3534044859315de269c77e8d451a82030c1f08d3d136a423c23c806b14be06fc14f40c39a2e01b44b18c528167345c059825900da314c1318bc319f902ce0598cc5217e34e404c85ab1a8902ce01c806d18a6345c07e8d348133026467b89a71a2d0266629806d99ee345c0598099009234e40368d45012a34f480783df1106461c4d940b39a2e01b46a280491a72444469e83df00ee26cc13381108133012469c806d1a8a096413b8d1719fa0df437786a30df602648888d3d07be017c28c83cf156235042b28d028133012469c8d1704ee33f41be86ef0df609640598d4d0072026466282991a060aac547841f1a7902660598d4d04ee012469c8d1719fa0df437b86bb04f201b46a28a81013102ce13b8403009234e468b8cfd06fa1bcc3cf86f70eee1d4412c8509008601b46a28aef1366166c3d483df0902157c69e8d410a7a11c42e784790166331408084368167106c0e0848e80db01b40248d3880db01dc1b6825904ee09e467b8d1719fa34841be86ef0df63654880806d1a7a017c28c8a8f13a62ac415483110626340c0068b290d6101b61b68cf71a2e09dc67e837d0dde1d54036807700ce030c888851f109e35042018cc507de1b146a640999a060a5c187406d80ee01b413b809680db16ac6a680491a72345c2c98cfd00da35042408cf680db16bc2d38d170b5635340248d3900da34f467e80990a0233dc03b81130a32017c68b825b0086220415482ab1a06155c14980b302233cf469040b386722ca204cc51900be164c577825904f214b42978cf71a422f0424086ef1a821bec4e98ab10626340c0069005132901b62d58d4d1a2e164c04a80c319ee09dc6a0848119f9008e2a58487215e1544011845715e2138c32785ad215101a628591470a6233a4557405d846a1abc52f806900da070201cc5a90b4600e405e81111f820224604829b0b56005c7328860807304447e085ab0b52022400b803900ba1a2434286af046a0264059827b0606046423885d510c10466357823504f60bfc08c816b07260e540a480271b2208aa059c6891e7a011c6ca815d1b9a074425b83a681331abc11a868901120bd48568e0b0f3901762d185ab0b52022400b805d200a218202ec5a90b56022400b88610b4616a408885750a5a142c04480170ada02cc25e8089002e14b408880390b4616a42e585f70ada15d42858171098e2fe42d5809909e23f042518559037a0a740fd9247040601741448e6c80bb050c14e827d034213c40a4825901120a4c04d910100ba08ac6c88ae107c623745298be3187a01ec5ab422b98fe0de4502405d84560ca402e89468653144c570837711420b1c1bb891e845722444968b8d122907ee23c8887113e3b0c14941718b52168c2968111007215d432c81d10a16022400b80b30979043647588cb084223b204cc4f10a162f2c04c40b38bee2f8204cd005246a172c2fb900917c24854246846d0026008c23c84c71b4900e604c80b302223f0425185a30b5616a42ac8259011204342e59235200a07ec0b880391b0204046b04039a46a40140b882590ab2128c2e581fb12b2242c37786f70dea04943d8822b020234cc7388e6f08c600e2115d2350b96096446389db007340142e585b3212a141c2f380391a663424080817080731aec36584a30ab238d401c8b4f045638cc7168dd1052e29dc6e1422b8d1e43a4866908322ae453a0fdccd91982332c6728ce317a604cc3d6803f0456141c49c8b630dde1a3c91d81250f9e13b204cc0b31f82168c2d585a904b2022404c810d0b9640140b8923517a60c2c5d68f3d198e30dc6664099816604447e085a30b5616a40448017013207ec14e86591472218480282590b9629d40b8830b01fa3cf465b8b2f18c507ee28580b30a5a168c2d48483172902660598fc10b4616a4044810d0b9648d4802809902e3401491a8b6106160dcc1a58916813304046a988c701322cbc3a48d69186a356a059c5ab0b52022400b886102223f04053805b0946168c2d58259011202cc2eb85c70ca60e440b88bad040a07ec56f846118290816563846116f107ee5e086f70d7614240808a8111d623b446a835d000505c65898af9157a2c5c08092408167029c02d839504b202240b88f3d01662c4c57c8a5b07ca3642059c05b0d5e02244d98d9d10be07ec059810116ae2a220fdcadf227230720b8c3931a76016c5668b0122722eea088c5ab0b52133c81581f503ee))) (q (q (ReplayFast.packedGroup 6 0x164c2d24207800e13ec149861d05d9081667d82a9208a2a3c8888d24840333bc0348d07053e269c1348d2917821bdc3a882011a4a0f845964201801e2f04379879f00d234bc8478bad1a4e3b2c31384c310d234b40eac465001904066838207001e01a414f81011a4633bc0218d2f0a0203d44d382691a522f0437b86f30ea21e7c0ea8d25211e349c3d48ecb0c4e21a40068da7098634b20eac3e123a504062878fa504b502561538069801e040404a8d290b5601a2070c077023d02567e08d07000e025404481d5004a2014070822b101e3e9a0eac20d1a4502567e08d230402025410241019f8207542d581008403341c46d82cd040104060ea869f0112341c6948fef012a07e446d822b020240c465f40959a460f941ef8c4900720254692420d87ca081e03b8c4883ab075469482050c8e07f2102cd231a0e169418e8cb907ca0f7c62482771a4a411488841d59a0e07541028441063a16948228e1d04e634ec68f4205822a096a0eacc491a46341c0558d1f04da0754100c9b319dd07561f08d250a3e43d20e8c287057e0aec122868316de39641b74171870a0d9a086c28706d207fc0be40c9a232266a053c0a7068e0cfc49340a793da254202dc07b116900b63568c22801f3c5c007802d00b605c41ca8201054d016e05e82ae805b029c0078b4b072a0e448628b7100b604340168a97007a028c0ea81a101921aec37b805b06ea07420eacb67072205ea086cb67072205ec22a81d4814f043413e800f0dc6029a086c27d001e00b414e400f801e08141ca80a7017a05c408682018b4a1abc11a820700721082086c0a7017a05c41ca85a5072a029c05e817105de164c1ca8391014e02f415090c502e2005c02d803d04020964297838b021a088c10684a1071212f2111cbad15ee2c7a106c6af21c6088c2408adb08d6304a086c0a700b61abc1ca885711262ddc1be8509175a1bcc3cf810d2172083411184ab1dfa302a086c05b07260e54086876d09562b9c2308c1e841b1abc1be8f0d044508160078ac700b62be489c8b2f0e022e1410290d916f907465e08af8801f0dd4016800f15f205c402d89b303a20f941ef8a630e422db20e8c00f005a2a5c02d8af90a120dd401e883d0dee1d445ba802d152e016c1828b850472130c5be41218a1200f441e86f70ea21c6c4d986f30f3e1aec37787070dfe0834393400f870e0d1402d81d1060a0be4090800f16462bf44358b1e868b00e41a24387805a05c41ca85a483a30bfc016817105f21abc11a8393072a048457e8b1b1602074418988370f3a0c5e023831682430bfc1828375005a05c402d86af046a0e541be8bad0dde04941d18387024209ea1d1c05b060a0bfc1ba86af046a1e74357837d0dde04945d6812187120be40238120862f36540ae42af805a029a106c20d1df242f47ad8727124212ac3488bf10dbe41da111cc3322722baa10fc6991b4101f612c807c80ff34b46958459175901f691b807d00fe22520d1c46b0a0a0aba02ac5bb0066107c2048ea50c5a18a402a8748830311ac02083a30b7604b420d871b0f5e0c5c31686290e921d3c10581a3024a1ec486690e9212205847f885f50e621ccc397872903e61e6418f809d0a7e087a052c0590a32098c55840558e1e21d4105812521d20614866812d044601041d1818106b210dc02a80a50d4106060c0873088db04bc3d9443f8352335221bc91b0f86453a211c2cd11a910861778ecf0639107e5718084883713fc2f38f950e3500c6018896688273bb44914407817a01d42148a4287ff101c7588013002a2d421fec50315190d462818350816b02d407583fc87e30f4c26c87d2879f04d48b943c784d63b6a09bcedb00162fda09ac137026a244a155c617089a0aaa091c1231f3d01ae281806a874f140477e42e98d120ba21bcc0391b310d9601687fc85571a74155435d8d3e127a070c08901c10ca60e1802d116d0bae03b8aa885cf01dc52442e18a0231a216ac1c115a50b3e49b86628557185c32d428f87120a3a12dc08904b60a9a147c08901a6479412dc0e1053908ae7478d90844f14bc2968bd883f714bc2b88391070a1eec5c48c6b0319078e1a58c30838300e42d841bd8716024a0ccc34b21e20c1c1738c31179a364c270921323c905ae02581cd19cd038610d80e10532046603b91f081c31fbc14c81190a9a15cc03b80e10e9a02ac1e38eb1002610fc14940e1853201dc87e811902d60a5c18780e10d3a0d92070c29900ee153414980e11dd105ae14c816b02e301dc627416b8ae6153411387750532153458791e323ed046603b88470a22192431f8299189e153411388390bf500962b88573023205ac01280270a6605ec0b88baf0d5104662b88119015505ae2b88a0902d60b3c012899a82d70e2c6eb882904b2046441841139e6e09f444640258ae215640138975041e06640de802502d60ce408941998ae228242b991bb05a6236c07284e709d61b12012c02712ea083c2b88a090ab206f401289be8227009c12c886306e605ec30c8199022609ec4c6852106120bac00c4113804e01dc8848112837b009c4ba820f0ae228242ac8171115a15e43628a030a4241120b8c40b02f505ae50489bf23762a9a08cc5730781044e2b983c10ae2009c50488db05a60e2c0b588310ae2282446d82d31336044c0bd840b0232) (ReplayFast.packedGroup 6 0x98616989f6849f07844654241848616f430485850446089e29785f8841b17ac2f684fa83a3039430481d083fb27940ce8a2c834f0a3c06fc0f301be04fc1c481fd0b120a2c0e581a683fb03cc06a80df027e0e24013810710aa47940d2884f071218240e58687239218f42d090f0834f213c14e40df81e6037c42a840b03f9037e06a80f3187e069c6c580df122d069e6c5820d03c20cf40d3420d81aa30fc07941e185a627920d3c1891b16084407982d313ca069c3a19041145e102c06f91d91459069e36a81a7197106d64328a2c834f40446c5418992fa0b4c454413f81aa03cc09f8189034e091c1c490f1060e172428684e7056e1b1414f41a784f603520c4c0d5031209ea0cccf69197211045704189827e03cc06a8609048a06246bf882b207106262c48027020e05f209fc13f01aa09ec01c817d9836479209fc02701aa14bc1c48a70821b10c421588e282030dfc0be40d581aa05da07cc54105c1035607980d5208a2f0c1ae40d586da03cc08680d50b0a03e409f9249248a48fc3e280890202164c0c48c990e1209a46488c9300862f5a0c4c0d5069904fe287813e81f30354086856f01f204fe1e28eb1002248f41a6802a81f30224079856f021a04041b6813e81ab0db407c808901e603542b7810d020204fe91f85ab1efe137a07cc0d50ade0f0206ac10d01e6182492480d501f2143c02485371efe17e4153841d05e6346a07cc36d01aa03cc0cc810d027e1434153818901f20be477640f981e6035409f850d033204348ee80f883130ce417f80f8827f49243048f7f0bf20b2c4838d1a81f3022403e80f3247e040409f8b250d3e3c4472484cb01f104fe47a8c9118b244e462340f9801e241c028880d027e0adc50740d5821a03cc04481990512161407c836d052a069c7d09249248a262c0c4834f0c1203540da8d7f1fb106d6079859303c206d40bd41e1993a329c6508da917ad06d601387f90c4a17fc11f40d58d3e03cc1b68f1118b605ec10c80d5101a130c5a341a7811201f20ccc0f30b0a4924922810d057a3dfc286850f06da066423f800f011203cc79d81f904060a7c150816b01d2164c154838900fa035c5ac802f034e31dc6398c712316310a0d3c7ed1aee31820ccc00f011203cc79d81f90406161415e8f7f053e0a840b5850d03fe262c9248189069e0e2c312823f05d224ca0c4c10d011203cc2c2860908460a1c7e882bd03fe07e410181b50112108c0798585050e26dc15e410d811203cc0cc88b3133606244cb81e113260dfc08682d7034e24320f0c0f30b0a3f4410181f903fe0a1c15e8609036b093c0da861d104e21520dac24f047e0cb43df418981e616143048189134a06d4924820d13560ddc0f0420d801e1a7c15586170a1a26420f0c089116608540cc89ab23ba476439f87bd03c2268a0dac089116606644c9834f042a20fc1bb817b004e26aa0c4c0891166268406e84c1133606640c4820d132606d4486420d81e611fc1a7923f001e262c924869f0b0a17fc0b681430d1a23ec3128ab9202e15c4261850d242106664d481c9059a23aa079c19901e63a42102c0cd102503ce1028207033228f434b85a501e60804147838b10ca3a1c12d817b18a203442eb817123a242fc4bc40f38332169407982268403066430f40f3801e08140cc820101e617fc12084a70d3a1a3430b820c840b0814125c199139628ba120c1a1033228f41038201115e45a40bd40ad815a039a113c28f1d0d083651382c91389081e0cc91c2840b06642d2828f1d0e066451e820505921f9448c42059286468c51041b5842232d20ccc199011206d20fdc0890ae21a6c111917d071647b43408717034a07ec013891311c24424183827b065a0bc20dac919058e22520ccc2050112081c106822b00f61db41088201058e1fac4e183472346177c4ae81b50bea26c40b6834b0712066476e833305fa412c64d41b58d260d1c76981b502c20ddc4d8834b22ca26ea106c205040e1db410880890be208ac03d82c70fd61a4c4e183470bbe3b4c0b085ff1361081e044859310e60804079869b044617c40fd802702f609943f542058112164c439820101e623ac1098347041a17c433d820503f6009c0bd89b8840b022447588e5068e084c2c9887311da2d5c8d181b511520dcc10382048447003c34d8dac841b003c044859310e60804079869f0d1a08344168b56841b022410088eb01e60d1c206869f011223ac34b83470426164c439839d06e6081454a88ed180e22a4103c191044d081606f88d5004e2cfa100cd7d07cd06de0078453081e154c6ab847709921e2a098d0c5036d040616688da812b003c0e190c515160adc762866480ff38bc7308e531af604c472e40698b06403c2c7405f80be348c7d0809480bf0804624805f00ca04046e4905d0481017e1008c491b92341c67d82011892347c1308cef06fa1bbc37d8205040e349402f905100fd017e00780691a0e33bc1be86ef1a4a017c28c8d1f04c2354469486fb156234044e983131a3213a415390d306c61324843407f9a0e347c130805f19de0df437786fb0a322ac468089d306263464188820d049601fa106cd0704560f7c2618d28840f08046248cfb1a0e347c1308cef06fa1bbc37d820520a2147c6838cef0402312408080691a5e0a7c15381a5106a081c2ab8d270902)) (q (ReplayFast.packedGroup 6 0x394121834b146603bc15d428b8caa001c14542ab8a060c52036c1d508f9003e007806c826b003c09a416b801e05aa011c00f004504f6007813c847b003c11e428b801e0b92143c00f1b8d0636007818c8493003c1244285801e1132139c00f0aa9038e00780e284cb003c2f44257801e095a130c00f06c1093e0078dec838f003c0e3424d801e124a120c00f147106fe00781be844f003c1fc4223801e2e2a10ec00f1b1d082e007889a8413003c5e741fd801e2b5a0f0c00f10d1077e007888680df003c03741d9801e148a0eac00f15e1072e0078982836b003c92341b1801e48720d3c00f2469067e0079086833b003c8024199801e1fd20c4c00f1f05058e0078ef082c3003c346414b801e082209fc00f0d36185c8434129801e06e46bf81c300dd04064c5873481ef119c0ea40f3975a33b2074c20311e5037e007889f052503761088fe681ab003c1e740c184ea2f0a052c0d501e603042c280a501ba04fc0e580890072213c8f240dd801e03cc0608585014a035430480dd0b7a3b3c1c4882b01be2d84296892a81bf1a7c06040dd84ea0352060c0a501aa069c1478d8b1cf61a5c060834b0f9a093a060c0f301aa02940d3828f0696093c11a85bd208a39ec34b8d8b04260ce4063883f0f72009c0838e7710aa03a416989fc817f0d1c8ec40a58182029406a80f3017e040406a80f301ba276205fc16101ee04a406080df014a022405f809901aa03cc0a58213073a25a439d8243141e1cb41aa91048297058407b81290182037c0a580a482c3030405f80d501e603744f4414b830a035407990410e861cec370872d050a3fc413e91050486278a094c0d501e60ce461f895a81ef030405280bf01aa03cc47f8925128e090c882827d050e24bc7f8872d0e76410419c8c3e8183029406088ff041e02fc4a3808901be026406a80f3020224bc4a2808912860c442fa891d01ee1cec8f0410186fe074207bc72d01e63fc413e8f371f4e24f42bb919e81df01dc65140c18182037e05280d501e60dcc0e8817a81830cf410980a5011202fc04c80f3073a1cfc39d87bd0e5a0304882827d050e060c4bf8a311fe227e2060c33d014a022405f809904260e7439f87290e861b8411a819d063225fc51882d701e6039408089f9030a0a1451140bf814a0354079860904e605ec05f838b1172319c12d827d046a091405e87f3018223fc0ce897e81830c4469d808901be250c4a2892f041e47842fa81850e7e1d0c39d80c10e521b84396815f063606c47e682d70292250422888aa81bf0c4469d8089041605840ce80df13f2061406040dfa3c207f2060c73f0e761ca4396866b063d02fe07980d5014a09cc0bd838b18ce096c12180bd1a7627644b4892513ce061410791d90e861b840d8814d13c5029606a80bf01be0d2c12780a501e602fc205817b01aa037c1a580c105a6245a060c1b51b15029606080bf013239dc0c480df01aa03cc13a90450b7a041c42a8d8b02f6029406f833920821cec07482d303c2286407b89f681d3232c46a88eb11d2238c2fa819e814b02fc06a80df01e609d42de810710aa39dc19c8189014a0a8413e90410e761cb47f8826111a9029605f80df01e6035413a85bd020e03a418081891b1605340a5904512260a547948e67009a229407980df01aa09d415e858d0576411413c8259055232e422091b107c620f45d686ef0df62b146da8dcf1952029473440e9817e035406f80f310aa05ec13a904504f2069415380d714be01340cc40c1817e037c1a580d4817f035407986090b0a0aac15b80bf0946030412182410c7216f44848a8b03fe080c007852d0a5e16bc4d685f917e633d2060c0bf094603cc06a86090d3e03042b8882d219d030600780d50a5e0adc21c869f01e6161430480e90a5a0302074c00f0252035429782b708721a7c0798d3b017e128c15585850b26096430480390a5a03a40b182a1049a0a2c2b284fb0b96401424c80ef0616291c07e81d90396412a0ecc7df0f42325a0b1c00f01e640744898fd902c503a600782b7087203cc06a923f0a5a00e4094852f0d3e34ec155817b0b0a164c304923509f6139c29e828b0b7a03a4150823504ee035c65d802f0e12327c64c412981aa14bc34f80f3055616140948b37001e3ac40ef801502c7260c1854129801e0adc21c869f01e603542c286090a5a14bc060d23f04ea0c9c2de924709f502fe06a80f3017e090c2de80c081bb0d2c61f40c181e6035431c82030c1214bc41040bf844e0adc21c82ab02f62f9469d81d911fe22543ff8803124a24bc49e869723b2061426080dd11121d0c39e81f302521b843d18163173202f405f80c10d421b1c2c0892f128e08740a941d99a76089c155817b17ca164c8ec873f0e761cf43de872d0f46088c34b914f0c0a09944ec8969109221144f485dd0bb217cc5b481d91fe1088e07980d50b0a182411185f11371089e15b843905562f944fc897f11d6251450d81850982037411382af13ce058437381f30db61d0c5cc9041017a160451842af81aa03cc2ff82ae844f035407986090672256c81a8fe90516089a15bc0f30b0a035434f81c0855f0d2c7f442ab81e6161406a8609050e3f4448481ff048e0aac3fb899e8557035407988550b5a15a42b785850c120a1c7e8890903fe091c27d8bf90b9a1882139c38503a1) (ReplayFast.packedGroup 6 0x634600826d1805045e011818d163a09b459040f580460634574826d15d9015e04080870076008c0c684bf15462fbc5f58631076e2f7c02b86ef0f1a12c40d083af058e2b5202bc03b154606340118bef010e2fac1db8bdf0c62020425f80f5096206841d78ad500ae0b643da40f5831a008c5f780530f261be407a4057831a1dec5498be70d46008c5f7808717d6014c56a82cd098201641f840538102005c043803b0046063425f805315462fbc5f58a730c62015c1db8bdf109a068408b84b115aa0b643c94117897e06840dc81c30962058c3c687550ef602bc549883317cd015e0298a73010e2fac01d8aa301020634234845b15aa015c5f340538102021c0c6811700a6119422f82c9150a308402bd04b07ae018c030832880a7045c0408017010e008c02b8c2d150a014c5748b1d0086023c60680b1075e06e40e181590331014e0118087185a014c0c68041011e3034058899918020b0c5a082d30ebe1be43ca8b1c80af045c011818d026e01041368a8700460634020826d05862d1402285051b922ee40a78c0305a61d7c37c80571641053e0409002826f020408b8137004606345908abf14ba0fb48258bff0f1a019c57a86a305a62c3209bc05300460634021826d15da2a1c87282c300ce2d14601814f0eba0b4a08bc18d010e00ec55984650632010c54840818102045c01d807714a9045e18d805281eb3d0c5844081810e020407a805300762a8c56a810f022e01d48e3826481eb01d4029803b031a03d40db846508be0b245598c210096043c09b41b7806e014c0c68319011e045c087826d181a06dc60083e1057a3c1c042426d8a0a0bba07ac02315da008c029803b156e012c087807501ea309409bd1c721b903d60c68023185a119401b85050aba2a4a040c0f5010e008c0c684bf02920ba4019832d02e604dc28282c9066611b41938b8304da1ebc0058080826f0ba4196817301ea06340118bef09fe021c5f5846916d609b409b8b08865b0ba4043832d055e2ea2199c3e1057a3c1c204432d806606340a482c90a0a008c25f83bf0e921a8c3bd82bd11de0c9c133c26718050c9e0c68505077e1d3c3c883ed063f308418ec47118010ba60a4808700a6063417482c900820c6418dc11504610c660c685050076008c55b8ab305df0f6c1f642e980a600ec551811514e502be05880af05d10bb635282d285b31be4163c79516110a660e780d484630294532408f8a6a1d8c3d440878986014e01d818d06d6014c0478231058a021c27a846b234a161a118c45f0461023e01d836b011e08c67d084f4811f014c0c68023067613fc25f83830086023c16283bf0e921d5429a82d9090e287a047c04305d9014e0c6802306760eb4029808709ea0fb43c8874f11e20e0a043c03b1f420daa029c18d08ca11a427a8fa30b0d00ee01d818d00460cec02983ad0706021c2c38469058d021e31882991f4613d2029c03b031a008c19d8053058a02f41c1808f09ea021c2c38471056a08cc8ed86ef07c21a8c1f482d301c2412c03283aa811f014c16283ff04620b62043c053058a13fc05e84bf07663b94235808f0e921d3c24389ff0d4604943d8839b08e2433484882b505de253a029c0531e2e13d2029c03d010d00ee01d8315031a014c01e84ff077e1d3c3c883ed0ea61be411984c316390c5678b82e4860f325424e42ef8cd20b4c3e642ed87fa2a4a118c4c107de08c43b542e1814a2dea169c4c1113100ee01d84c305c10a1e00b83d722020a1c419423987c2476a01dc18d08ca116c234803b17ce3e8c572403b80a6063431884ff098200ec1668fa315b21bf411c42cd88e22f6a01dcf1715aa2c24318803b16d60b3453991b70eba0b4a166c4bf07ae068425982cd04650b4e260805904d20f4c26b82aa847318bc56e40a38146130425f823880a7008c0298f1717dd08e692982d280a7008c0298c030472099e2388c248473008c0c6845f15261e04261874f047230b2029c18d0046014c1f08a871b922ee41768c2508be2a4c3c286f91706099c59042ed8046014c1f08a8705da130c61642ed8046063425f823908ca1d3c3c884af034206ac1eb8aec80a7008c0c684c1097e130c616823908ca1d243a786a30f220af41e684af150e014c0d5807720962bb2174cb53086a2f7a172c0a516d50b860528b7e85a712fc92c408f86d60b6427a850508d6023a14cc4bf047211947ba408f811e1d8c8364023814a008a133c50704ce431a011c29900460632166c6f90f25008e54c8afb0a0e00ec1668b7f1f822dac0a784f90dde1bdc3aa8751011e0efc5b9845f00462dea166d1eb1f822daa163caab0f290a660528afb05360a645a682c7217e2dac0a7850b0dde1d5421a8b731662183485442c988ca11ac57442c78b560afe05284f8857b130402c83e1079906360528b8682f349244c580070e6a1434787818c81bb01ec06e86c102f10aee03b8089217e02ac13d85210d890ade2d580770a1642a434e91010d8a1aac30b819e83a30db41654109842a0422098cb49026105fe05582a6821705fc08540ef94960702037c06f1ed103964e180ef01ca0db40448d8901ce10a40528a21127e18ec50a40ef934603964e180ef06e60744072828f0ff6096c63380d1056e09d48e842b78bda17ac27340ef938603bc59a42af811201dc071817681df)))) (q (q (q (ReplayFast.packedGroup 6 0x2fba026c00f057e0f8401e8a868077000415f8023022a00bc426400f801e001600282e0801f015c00782e4805f009c0f0400f857e0014026875b0eb21a8c3c887670e92003c5968023097e078401e86271642140429a802f0076014a017cb2d077600bc5888001098202c4501843b01ad014e50280230bae19cc334846f0f0e1f043008a0a801f130425f804114d60ee4269850108ce0fac01e80011822003c616404d857a0b4c11883970046417457a4005800200140268b3900450016002805301022b52029c053000a04bc92b877d0d4a0b4c59984f50046143482e803d205e29cc5f78ba902e62c2428183c680a70014040805308ba2fac26184f48103001427a80010102021c3be877f0d4a1d9c16980af1666028c0478a7281470b4c5998225000213d414c804b0046130402c83d30a2e3d7c28681e10a620de404484cb0fae05aa040c02305fa2e3a029c001004641f456a4005800a11642308053010e1e143be86f90d4a0202029c0010046028c06e829900a5037601182fd1735028e2c384c315d1014e17e839a800b00143a487530d461dec37c92570101001601184c1097e014c92b8087088e1114002800b09aa13641de83d307c21d7c37c80a314b20bf453440a38146161c01e87a915d9028e011836d05fa09645e08afe80a71e143be86f90d4a014c040c2d30002008c040905d00ee08f4561408f822a2ffa040c2d3057a298401183e90a1a00f47bf8a8714ba096402188c880a71df435282d3057a1e1437c802300a60fa4530850d007a3dfc54382590a02424c52e40538efa1a94169802300a641741d5405380821df435282d3058600f43d48b44807b06a40114001857e130c051808f057e014c18a8023097e037401e8001035612bc3c687910ef61d3c08b871b0102099a000c2bf0992023c000802315b2103c8cb850d0a3e14c429b84770b4e09ca01ec053062a023c00082bf004600f40408aed0e3603d43a4403d80a60c5401e84c1097e06ac257878d0f261e4435186cd0e9e41b426883d30016055206ec0a3011e0afc18a805301ba0634600811d0d460adc3a4871b1859063615f84c9011e008c2078067082a3c1410481a70f2e185c2f740dd950a2c740008ae9062a14240c680dd176a09ac849418d80022ba405183150dde1a8c3bd82bd24ae0c7a06ec023062a14348178b7f06fa2d02051c3150146119c2308c2108e2300401182bf00a6078414580dd023a1d7c37c82331639047601182bd05a62a1482e8b408147000418a802315d21164572847115b2028c3c680f58d460af41698a5920ba2b0a051c02300020c5457482bf076612fc0f08627096603d41c5874a811f063400082bf00a60c5401184bf011e303456e81ab08ce12bc3c8874f0e3606a4608408f831a000415f8053062a00f4011811d011e028c0d4c5ab03330a2c3a3411d831a000418a81af15d2116457282bf004607840d4828b033204720d7c18d057e0c5401184bf08ce118461081e10352009c69b897a8353132428681e122aa185c0d884731929053e2309256823b000418a805315ba2bb428084fc81eb000402981a9035e2ba206ec001062a2bb42338c2c8003008c2eb866f097e07ac0008a05140e24d406e84b7096a25d408e8a0c81bb000425f8a07029e0c540118fb3036e0c140bd91db160900060a78149057e008c2608199000210ec49e84c31f6606dc17e8303060a3bb40bd81fd13c1000615f8149033202940a780530046000433a84c103ca037449e84391286130c7d981b7060a05ec4678bc901ea2c1206ec149014a00040f281ef03e203740528149004607bc33482fd06063bb4465833d005906660528001098212fc0f281ef03e2285c4a0843b01ba239a0a7c149057e000425f81e503de07c40cc843b014a053c473894101ba281a0a7c023029e06de1828ecc829f0afc0cc840f0876053c18a8023074a412c182841902f62f14582823914dd06660cc8023060a097476681b684bb291415241b78332008c1818305029e130404984191dda06dc4a487fb13d607f619e8ba4836f053c0118305083206640498149036e008c2eb866f098207ac0f286691202253442e8fc4836f008c18281990126130450e80230bae19bc26081eb023a25da0ccc2bf004606dc2088198836f1594182829c8333152c15f80230a22053c21c843b23d2005c34e86550c7e07f427d83f314f5063626182be829f0bf401140a395da30b40518c10826f42e4162411788ba495a07ac4c107de1d543cd876b0df21af433a81e503e219a4281913712e60b4477e40878b8204cc5de40818a960a2c26e4057966e008e78b802280a7029454c403b834212ca011c03b00460634043808100a6015c07a8aa317de2fac234845b15aa2f9c58481170dde3d0a08bc6a30eaa045c29a8bde822f04ec1d784710cca2f6c1698b3281eb015c029808700460634232845f185a308458e8f430dde1a8c15e831c80af014c043818d00ae141401b80f5022e04dc1df814f0ea61be412e4137810e015c0298037022e008c0c68c2d1e861bbc80c877b07c204da0a7c18d0a0a0efc3a78791004612fc13684ad177218d417f8bd481eb021c02b8053006e063407a814f06661dec09bc1371526008c0c6819904da02945c1419988e230820a7c08700ae014c01b818d0dde1e5408b41378046) (ReplayFast.packedGroup 6 0x292c5d684591d1a1a7c0ea402f84b2008c0778f1700722e845d6402381de3c5c090852f0a5a096404480170b2606dc01781bf014a38046b08c7d19a2064c2818ba7035601ac29e85430006008c27d8dbd01fe170c2e285c7148a0c1c6fe41bf9e2e00e40528e02805f0294017403d81de00f41808378834f005c85c80271226069a0d6c6f509b61a9a01ec69f048100be0db80ef1e2e0484297803904b2164c7008d611c0631f42818193035a42e401e8dff005e37620d6cf17036e052402980391c06358407782590b26189c1bc81dd052a150c6de403d9c0200f40d683011bd1064e6b085030292014c41e86f50f62064c702403d9ac2052485c82f7007a31720dbc1b71e2e02946b041b781de3c5c090852f007214b404480170d3e0d740db81810f3a0c0c45281bf1c0639e46578e7d1b6e292c3ec86f50f620bfc72b8a111cea075609d81a6837f22943ce82590b2606fc315883d0de61e7c15085650f9106fe12c859305fe029463e8073006a2bcc0ee8f131bf506de78b80a51a11063601a8e9681df130c78b869f038206dc00f803901de131c1ae81210a5a0964044818d037e3da423881df002228ac46388e5039728542168a04837f31fc63a8a04836f130c0dac089002e216a0d7c52f0112005c139869b2171069e12681d5135a11cc24a41938c621f4c26d81dc82430224090852f0072440413c8277034e0114175869f01de01240d78d3b032506be044823c8243022401c81a7153e0a9c090904b050e44a2074c47d082e03a20d4c061037d069e0448d950b4e16bc08e827704f2069c35a884f00c6449c0da823d0fe1069e13c85a70b5e047413b8039011247946ca9127034e0c5c18541a786b6072a090c049007209642c980a5034e04840d48cd11c06358411d811d0a82150c68988c71bf60e346de41a9814a11ac0d4811d1add06a601c80a5035e11ac024805304b2164c28490930de61e7c6bb81a9023a37020d7c11d234d06a605282590b26317c1d38627026e384c5648a448243069c0528049007209642c98d091a2a33b465e823b023a04842a08d13118e33fc1c68d0c834f01240528053034e09640d480f381e634220d4c0a5009209dc01c82590112164c0d48cd11c06358411d853d0a8237ec88089c0835302940248277007209642c98bad1ada047454e8d1113b635946ac886f15160d6c6ad41a7809209e405281939a0a35746ec9139023a379a0c6c259014a3c5c0c982791bbe069c01c8a9f011206320d3cdfd1ace343c5d6846b023a386a0c9c0a5190600e470c8d6704b2164c5d385410a8638446df835d0ac906368258edd1a7505160a287f083170ff484d418183163e8c13b803904b2164c1ae852b03020a9c052893b1c1a31fc1828c5f098635d20c0c18d019e06020c6c089045d062e89a8fa30a5e40bc12c80a517d906060448c1b1fb104766e4850d00e21a7c08e801f048104766e4811c82d70b6c11641378e6a170c0448017003e1a7c139403b9e2e37f200fc7350b8a16cc28690b9179a078401c82590cfa292c2c18585026e00ec13c830106062cdc029816b003e31fc104801b02f206345e0818b0dde38540c08d0e831b380c6e88dff0a060d442df8dbd069e47320c5cbc107ca1bbc6428c4503031dec22441799a92359a00fc053003e35b46b48ced1ac22cec7a2401f82f226cc00f8c7c82f326cc6ff401f875226cc7018dd11b3e140c09983510b7e007c6de834f013647320b5cd5f1bd2017c63d8df11bde11841f28a40807704dc13d8049007504de286902f0b0a2b042bf803b235e004459c403b8b06292c28690b9179a078412c8137060a05e40b582771576064c01d8dd11bfe367c38e8df88077060401d8d6683032eb45e088590dde1bec0c083df13a60c4c6e941819c1211846854179949609645f6850d179a104a09bc5850b06292c560850d179a078401c8259011229c409b817902d6104a0bcc23d220226f20b5c9df0f3904de6ae8ddf1bb226cc44583e5157631e208ec089002e208c34d811d026e0de208ec6570239053e12c8bac826f14341c5821c823b05e4044801703f5045e8e4827f0c7a092208ac50523dd03d6134826319d503761f98252800300040c5405580020152057c0010301028e00081f2811f00043724087800219da040c64d0c86058202bcd1508ce388a029c0531a863582029c043007e3422026c063209500f66fa8ba321f500ee1ef8d62804702946fd40058a1a069c27d400180460004002907d05c9001601e803b000a008c286851f0a623d7c27c83ad098a03ba01dc03b000a147c0118f5f04b21434298803d09f203bc5d6869b08b204da01ec0050046143428f85311ebe169c2d78089002e11dc139403b814a2bea002c005161a001415a803b0986300201dc00500020ad47d08bdb008600f4601802300762ff42e380530e6a2fd43138af2807700140008fa117b6008c74987490ef6053c0438ad905fa2e4a017c173025e117476d400f827619947ec400580460afc007800503c2189c18a83e1005e013453c85010a6a00ec3b282ed14c100be0008023008a0454880802f01ad00ee011850d20ba148453c85310b2610ca002c005057e00ec026855900a7000401181e100a60224105827f01263c92029c02303c2171c000802f0716244c0498456809b0afc02b804d007a)) (q (ReplayFast.packedGroup 6 0xa400280330602001c08b405b800a01262868e4a8067012470d80330052096478b8dfd243e0242024cf170066343c70b84691b6100ce014801d000a00cc70d850d0606392a019cd671f4637f401d8e170052096400e8465009209d46d1847100b500a678b803b006600a403c8e1b08e200746418dfd18fe00dc23584651a1e385c4c581771ee626bc2c984891c220a1407c8e1880f304540808aa5027e05da014c03b006611c400a80290276059c687817d0ed237f490f846b1c36085c124405b9c0e37f463f896e809300ec00e80b31bfa00746b380cb148100ce00e80331a1e3e8c6fe803b1ace11c463f9018806700ec238801d190600cc0b28fa103b6047c23d805b00f100ce040803b003a320c01980490d92054c0968dd3024e243c2e9822908f6032c290832105e613ec1788757052223f2040c0811c3600ec2388d67003a143c6fe8c7f051902066b380490d920074641803302a605440968dd305ee032c04082fb1bfa37bc83e843e80931d3c01d8d67010a386c2e380490a2a2ce40bb85ef002a045409f8aa4809300746fe8049087902166b3874f0dea0074641803300761ae423d81db1bfa0214059c47118fd00ee70a801d190600ec70d85b91ace00d428380b71a1e04bc23180b30dde1bdc37a877b0d961ec42258155211611fc0d084a90c4e12f470b40b3816e343c6b3803b1c36007435c825908f6076c05940b78076385470d8fa31bfa117c6d8403b8076377c70a801d1ace032c05b8d0f1f4637f417e8dd317821bbc09282df062606ac6d140b7803a359c01d81491e2e02da01dc1371c2a0c0c6878461007504de00e8137035611ea09bc03b0123359c040c3b3003a2904024c12118fd0076024801d0102343a00ec077008e0244024836d1ace011c00e815d004e030c70b82591bfa2eb423280050e8e386a059cdfd1c2a118404080b3026e142c70c814502cb31fc8fa41459bfa02040b282590289059670d8d67118637f20a2cd6708c2010423d8ea10316374a09bc081028a04dc63f41459c2a02046fe8d6708c2290412c8f7f08f502ce0a480b71acd0206040836d1bfa3854230825914d902066e48ddf00ee005c0a480b30a1a045408e84e90a36147485c811702ee009c0408e17243e15fc2a7896a816702cc6b38dfd1b92377c2388e0702922f040b286ef09d6148437d8da30382274c6e98311028905966fe8d67022a059470d41d59dca386a0e2c0050a1e392a0e0c3131bfa2f0437786fb024a274c16f8e0708e238520dfc50b026906ee322864f0a16064a0c2c1850d8906de2388de0835f35746ec901f23b506ae2908114835306ec0e2814a834f010c620403f808200fc88f407da46e01f41ee890c833f2b3c09a4193833e04d20c2c8bd02ed06066bf81d682fb13a4270813482af143c09bc51f026b14dc002853081470614051873306b1048628f811585ba00147af40f7814a341205cc1ff017102b607f8503218e3c5437b800907b101c6002833907121f14056836d0f3a472c2868070815b00141b683390f3a14847c0817c811b25fc34b80f712d217fc0b68975014a23fc109834707421cfc39d86d30e061cb405680890d3e22a403d834920aa10b40f389770b060584305811512ae09c411a8a0f15a20b5c4b6808d06ad0456056869f011222a44ba897f11fe02941a4842d12ee160c21481c0815b02944bf88ff068e1a5c10983a112ea03dc4b4897d0886252c45484291e4e086c056817681ef23fc4ba897f068203dc4be80a50bea330c3e1874513a903de4bf8697011222a40528fa881df22a4044897c819b164c08840c380c2018c12740b79bbe320c6878dfd02ae385202bc3e11a1500f628d803d00ae022415d916c80af02dc157808902ee02dc0448077079200f406680d1021e10ec069821b0a3609ec061824500ae209409a830a818702248e2403d843610ec28d8077011247c4061803c816f02248e4405781121fcc8f8803da3721642011ca5f00c606a200fcf0b0f2900364c3829e800b0454002800d00722c1a002c0b7001a008c077803904b20454002801f175a015c525803c803f001408a800d04b2164c62f8627003e00f2002c1370242008c05b8c41001a045417b827501de00e42c98005153e03dc6798a9d014a34446b284911ab1001609b8121004602dc620800d01de14bc2968089002e164c2d785a7000a069c29e8cf3055904de01c80a51ad9045605281211e2e02dc006802301de14bc01c852d0b26014c08a80b7001a008c077803904b2164c5d68057026e189c62f41159ad6315c6b68ced1aba14042338173077e2a7468887531aca3564366899502a6172419740b7801a04840c080b681ef00340448017042e06ba035c179141900362c980390242008c006806b014a315c6b68d6f006e1f2c779811480d7003407780a51ad500360118259175a003478b80ef014a344a017c0f717590036006825900462f04379879f0dee1d4478b81210b2600bc3e589b31d2602940ca84711c4100be077802f014a3892017c1211e2e03bc0c0879d0b2609640118bc10de61e7c00683a700722294297852d0112005c5d68ef90ac2157c319853d05fe13ec1ae8dcb0dda397c2278400801b00e4077800d014a388a006c25900462f0437b8751008604540178039004603bc297852d04b2022400b8e27001a) (ReplayFast.packedGroup 6 0x146c090851d0116110405c81770a421dc40cc850d032610a407284ef09d609242eb829f034a03e4153900121720bdc05e81e3017e032c5f280d9014a0332045c17d023a001408a851b09de13ac1248b3700fa029404540e5822a009c2a240cd9a76033407240db822a148406d40e5814a202447540db823a1e72062cf0b1df503064638080814f0e148054085854200e66f98039010902861239044810b37cc042869f0b5603145e180db052e0a6c1808989069a2ec460c80c103ee3fba042c69f18ca005c28591750b5603145e1898b1b9206d42b4834d0142092406080850bca2ec405381691afd030628581930a92050a053c34d064a12f2050c34d036a40ac7f781f503ee07e41718ecf1e2e02846c88ae109be0dc2050cc7f0201021624d834c81032814031c081031e0094109808114421a64052808506720e8439f87bd00c60d2c511818313c502160408a21010a10ac0608a14810b02140508a25051e0dec04640a180c63c5c0528259004e05ec07880a701410216012821301ca02040cd8a2081030014031c177014a018c5118a05011223941a4802480c705dc04488e503962c640bb8429014a160c1ae8fc106da02045024061800a008e1b68077021209dc82280772202008c08380848047041c03b80450586440406b8219109e058c031806700c2008c0c8829f151604c4084c0a5088200ec00e410780ee0db4023819904f2142c0838b031fc1041e03b836d008e066413c817d01b6041c111830e820b17fc0b6876103120cd2061c0c3209501a600290f900d1003e17f800f054d0406052817b103d03e6153829f02fa064c8178619208a434a07ac295061d036e28e81be819f0e2c30640cd81320422065cb490e1a109a05fc9cf1489003e003804b01ae0bfc4e481a4801b3c447e1400781a6070c0dc81cd000e1e240a580cf039e012c05f813b001e0bd4151899d000a32cc31e829f001a0cac7b940bf81a6070c0dc81cd000e1e240a580cf039e012c05f834d02520564002847d01d619ec82940bf85ea306c507408b98ae31f46438701188901a600280688047022c01140438086063205bc213017d02ce0298902812708a409e406581ea3cc2026c10317f5011e023836d000a142c4038134808f011c08a828b0a89011e023904b00ca0db46e480050a160b9c880804d01260c24285836d000a01842a68965052609841b184cd0361024e11e829c80270c3c00991d0804b24d405b8895012602340668919004a08d4048894301960e2410a8091128602947d58197067202cc1988d3a804b02444a1857b086200944a38691014a3d9c38987150ab21b0c7f980bd23c903360668093011a086404880b7014a250c44a8431003a11040128947100240cc8228f37057224bc122827d0512183c1bb839f0e761cb47e68b2b03d225047eb84b7017a0602066c09102ed024e04880b7014a250c44a8431003a11040528025128e02444a18f59019a024c0658918819b0294012894706f602444a184310cda2ad205bc0b7018301dc07340b7804a251c0488943014a24f42bc842b051e02341bd8ab4812702444a180a52066044c49740258122250c01280cd1219009605b8027011a083c052894501820094049817b01e205c44928d3b0bae1b62049c38b0182009449f8027011a024c4a084a7030e02444a18699014a313415840c1928a030444a8027011a083c0488943086203e40bd87730336036c49e89191c3a34ea07cc0911286030444a8431128a02dc0788d3b076903c61c591e7235a180c2fe853881b702444a184310769032e3a087a70d3241da060c945016e009c046820f014a03042148fe3019620241c585d723a1032e05b8027018210a432381bb09463f8c4a2808d1002029469d838b054e479c0d2829f017a204c6a385fd0a7224ba060c08d041e02444a180a5003a10ec49e8579156a06cc0bd91651a7502de4a2809112860ce40528027011a087c39f87bd0696060c49240b3814a24bc0bd839f0157009c4a34091800a47740558089112a085405289450e4a1d0c361873f0e06243434f8935012e01f40be898b012209c448c823501b608dc0828925017a022444a8215014a251400291dd0e4a1d0c361890d0e2224f42c180db0e763ccc09c879d0be219c40b082b31aaa09f489286250ae20a92055c089112a085405289450e4a1d0c361873f0f7a1c0c002890d0d3e24d403e871104e224f411a8583087241d40468139030617c449281610786283c30b892f05ae0b044a340918e861b0c39f8703121a022444a80a5126a01f43888271127a08d421c80f081030b5463f404f837e0a92009c04b00262554027801301560bd401c80c11339004e023809104f6148412c80130486045402780a5008e34ec05940138096020400980848123012c04082a705f2011c048802b00223bb491e40918096020415380a5008e013c17c8305012202ce6ec81af1bce028422f81b681233bb43e240818a16011c04080051c9502060238080810b05f44de40818a160b2a03cc0a518f100ee54d810d143210b447440339f4246641534029814a00760198fa31bfa00ec00e8c7f00520964735403b88e200ea019c01d190600ec68780331bbe11c4703805902e6359c03c8dfd18fe210a03cc01d00520714019cf171a1e359c01482591bfa2f0437b875103aa))) (q (q (ReplayFast.packedGroup 6 0x476c22f8c7f07ca11c46424011801e0034597845f0022476c00d801f07ca034a00fcc850086320200dc39901a5004666b91db18720f842388cd2801f02042eb846502b6476c2388db2801b0014006802319110036007800d10ed003e0078e03001b3e8c006400f80ea0ecc706804908e2389c70f845f165e35b2006c0051e2e380c02481471ada053c0bb4005812e0294068800500fa32240078c810a8200342c98c570ca2327a007c0b3001a03440a0400d800a0db4006801101a2003c008804900020034186808b02fa3e842148005098610e4265834d01222ec419180df247e029406885931b66015c0ca8e0d1276007c3e5400d802205f4034801b015e08fc04590d3001a01245d88005069901766b68d5f0c6635ba00dc00100233e8400884c30022006c06a80a500ba00148ee405d9bb203dc6f184670101006e0388079000a01f2008c79d000a01a4057869f047e0374008801b01ae01748154007800e012c17f802a816302c406b40638c6211a403140bf814a31f205ec6990701010606d8041034502de01c8906801b034400640b381a20d72057c0d1153d01a6068920e80cf13fc0574065840603a2031c503046606b47db4057988a015c684404f80ce0402006c04f01b2013c00280070096230434f899d000a0e94006404f800a0db43ce804900c6013c02591d1039e40aa027c69f0a4205f400280631e22013c128825322ca4702031c52105f23bb491e912b04aa06a41d2405582b60202021c48706a613c423a90af19f2071c3bc403f808602fc01f80930d2e1f0c063404381260dcc3a280b7019100fe19f8092805f069c021803e80030e247d082ff014a014c242805504b200e419c804904ea22940328069107a1bbc37a86fb0f62018c0ca8c7f1c1a3a2426180f31b6600bc3e986311b3e37e46d784db0b6e07742f18a8f0d2a15ec000406388e2231c031406999da35846b7846b00c50196052805500720124452827505fe014c242825906e601946b68ced1ac235bc05e8c5680cb012441e86ef0ef626cc6848e0500ca11c40344065907a1bbc3518df907a2367a02ac0a51f4204641b680ed023603b403280550072012469f82ff00a620f437b87510dde049408280b3028e04741a682f3141d02ce01c80491a7e014c41e86f70ea21bbc37d843d069a0c4405988711b5d03b614a8471069a03b41798d9680d337fc463909880ab04641b682ff19da3e846b08c5700aa130c0bc4055809235bc23580391ada0dcc02a406580d201941808d6e817b11ac02ac055023d019603485d706da0bfc67682951ab2046408280bd18ae3e840328080823f0bcc6ad40bd807235b42a184a3067208d47e18871247a09bc1548d5b06221c1486687390e461c7c3c1870b04420a0c1408d650a76026c1fd88ef090e35a2034cfa1020a0bfc1b6811906020a540348f190072051c46380531a7e11c405e86ef0dee04943a88065023a046e2618c7e80cb01943ea846b02350476179923d06223d146848e05051a43346e84069820a0db401c8d3f023a097c05e86ef024a01a472d90191a123814438923d0a523742034c10506da0474261801d18fe0f940bb8f6901da01a43ea411d965e31f208ccfa106020bfc0528d13010100ae01588d0818700ac061400f8056003a00bc0170419011e0158046822f00ac5f240b5802e02d201dc02b00750176015805c822b00ac60440eb802e03aa089c02b1c8d01f6015807c821f005c3c4410d80560ec2084c02b1fb1006600b8018820f005c2ad41058056297a080c02b209503e600b87e281e3005c3ee40d78056035a073c02b11b1039601588d6819300ac45040c5805623aa05fc02b11a5024e01588f8811300ac47b407780561102037c02b11d9005e015801680a30314345402b805601dc044809302ed00f66ec8d6104d631f2015c21b00de00f403b80bf0bfe086c037803d00ee02fc028802b044a3f8c102406f8056086c03b803d02461074037402b80560d7c037c07701ce0224064806e81c301243314091800a024419c802908720394052806f00fa038450140e580de236a048c06f11b6025c0028091133602941a18f988043380c3198e048017002c01040e382e61eba04bc089000a025a070c4f71415036e235805481b300e44aa406180c20db2069c4c30039034601c856f000a0742066c039030901be01e802880a300f4070402b80ee00aa01ec03d00ee43f410d843b00de3c5c06680d1014a407c028825a819b10a401e80cd045626fc21d8a030afa034c2ac808914120a9c1478373156a0232069c0891412009410988cf06e6096a068c03d00ee07240718039160d033601e821b023100f60e48077007a024e02480e2807b01dc06880d3021e086c264827b007a012406a801306160dfc0ce809280a3086c19c80771a7647746c28eed0bfe0be476e81051e2e0142065c13310f102fe8138f2d04ad02f60218efa817300e415340a18072479201fc03f19e1022e01c829e8093022c04480490332045428d850d033e13bc0be84eb04920a9c14f90d3014e1512045c08b00930c0406d804881170454290850d01160c0c0e880db004609ea045c1150a36048404580a101b61a7c01c85b081431484011817703320a7c13d810909de13ac28680a113f60bdc45f408b811602e4024c023009102e60be84c9022a) (ReplayFast.packedGroup 6 0xbc00f84c3014a00060158017001a344c0138001002100b619c80290056005c016800c8023205c26d8010804b00340158017005200940208020805b021405b801304fa019c012400180023e72015c0011ac100a60008cec804f00046b540258002356a011c0011abd00860008c56803300046ae4017800235ba00ac0011ab1004e0008cc6801f00046a740098002358a001cd650003006c003800100c2003c02d830a800300e400980070006003c02480010619000e05c830100063c5c01e4003860209640308f17005e232437781250072003c0018c7d189600646468cb1054243a41a784c30041000e1808f1700060294702400384b2018478b802f1192005c00a83730dee1aec281834b0072018c13a8023085205f48f291ed010a0dfc08b827d004e03f44258031004a000c004803f0136027c04e816f0b2e18a44e6876f01460392013c4c31c01008e12c80610052009c05640159e2e0052010c27d00c200a4081859b0011005e78b80391a12330413a884b054212e46984015814a3342007cf170036003c00a8275208a010c02840158036003c1a5803905ae005c103804f04020fd43478695002a00cc01a40178046003c01c82f705ea00b412c8017008a231c68989ff001a01840178037004200aa00bc057002d011605288a2805b003c1a582f505ee0b5c0308047008a00b2023c00f05ee008c01c825905ae0d2c00b8045840e013c100869707e9003e024800f0047001c17d82f3014a008c01bc061165e00b48ed4023804602946ec80371a1100f60308b2f23b60294016ce8900e1008e03080be8033018461d8caf189632c40318cac802f2eb40068e0510a636e2004c039067247b4050800880270294006400f800e0c3a004c0ef009a28040254007814a003c0048006801f130c061800e801300e4285804700b9001e024800900e600cc003400980c200340248fa3002a0bfc0098009141a48ac0118f9d04d6376c31881ec802701247d1847100a9001e030800f099601247d1801500e628341d28013000e24ec034829f08e2147c1b2847700c9004e0248012801301247d18195001224ea00ac01509860e2c070802d002a010c00b83d5003100b601e802d00721d8430c863f071600e42e8403d87161a74035865e802f0e2c2b5869d09d6005c167402d8d3a0e2c306861700d5009e0528070802b018400a85730072017200ac049002a02040528027011a0e2c251804506ce00940a6817b115e00f406284f301790056022869d004e133c0fb81f90716029c90885ed0cc203e480680151252089c0168025011a02040bd814d00be398c84682fd00fd005659b876902ae3dec5e3801500d901160de869d096a133c0fc81f50106033c32a804507ee0146052802d0039011630b865f0cc217ac0838a4f0b160764212403b808a074c05840358496016401d803510aa0144432403782e60092019c027014a02ac01b80930066284c34c807b086201bc0198093142601ec19c8343067a26a44f88077146e38741e589d680ef00cc049843100f608446c686bf187e449c7998c2913ad01be10983a10e7e1b4c0854037804e01bc01380370156110c5064037804e00da03ac12b0c66107c04785b70b6a021a038c049001e3c5c63f8471018101ae2868192800b00145044069800a05fa02ec0051c950166002811280af00147484051800a25c2027c0051479013600280e6809700140444043800a01da01ec005145900ee0028952806f00145174035800a27ba019c005147500ae15589b30a8237ea011cc8b0c62321a00dc00502ed00462808ef50f51003e0248fa3003e029400d8179014a3e8c00f8049001e004400d8d6f001a008c31881151ad5008e0068c571ac2356401b8b0a8023003c052801f0022007c02480a5001e0a5401180730cc63e8c0354023801e0a5400f80a5001a3e8c024810d0036315c6b0805d1aca00dc2a081790fb5003e00f80a5003a3e8c0078cc718ae05e4203401f800a033200dc01d003600140118008803738148ed83e507be322c0278e0e8023012c0038011039a293406b401180960694015829f0022007c00e801b005b001401d401f800a01dc0258011003705640754011800a012c01380990372070c012814906ca052c60d816302be03c413d87c50059001e01c800f000a001c00882ff02fd001e01c800680230bfc019400f801e00140248c8b1f463814008801d07ca04444d94011800a04447d18e0513b626cc0ca84710986056a007cfa3001300340078c7d006a0024700863100222bcc6fd40118022003400780091c0218c463e803509fe175c0288dbd003633441198fb70dde135c3518565211e100c6fc805907a5006e040801b02b50046006800f001238043188c7d006a13fc2eb801d00a236f400882951bd23d0c37a87b1142237fc00dc13b0096155c05d8109016a070c087905f01290046026921100dd0026261800d001e31f40088cd104661bd43d886f70d761acc3778125094613fc0a4801d01fe3d0451f8f090012006c63f84711bfe16e415382ff05f200f46ec8dd10de205ac065817506820cdc2f0401b800a334463e801d022202b2008c035001a13fc14c810d003a37ec2a08efb193e1bbc37987550f3e3cfc6f482ff052a0be46de90b7085610bc20290371bf20e3c6cf400f801e004414c801d165e)) (q (ReplayFast.packedGroup 2 0x9640528f17061e0a6c45280f5005200ac0298019002e0074000801508d60efc3a487550006008403880e302e6002a001cf1700560b0c01d800f000642dc054840322220022009cf17002600e4052802c8027004478b825900c2007c45280a5005200ac00980190042007403881731ca100460248f1700c2) (q (ReplayFast.packedGroup 1 0x9d4052802f00722294014802b002e0074006802100e2003c23583bf000a0094839910f0ea616642ca82f3042205bc07d86cd00ea008a000c0130022) (ReplayFast.packedGroup 0 0x6c003804900223c5c12c800104f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29368 : (runProg 6 (evenMask 217) (s29368,get4 s29368 0) p29368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h100 h102 h106 h108 h116 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u107 := (R (R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108) u124 124)
  have u112 := (R (R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108) u124 124)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z5706,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z6587,Z1923,Z1923⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7527 u88 88),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z162,Z4632,Z162,Z162⟩,⟨(R Z1045 u22 22),Z6007,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2300,(R Z6798 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z7781,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z369,(R Z4913 u76 76),Z369,Z369⟩,⟨(R u90 Z1327 90),(R Z6186 u82 82),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u49 Z2547 49),Z7071,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R Z591 u44 44),(R (R Z5164 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u90 Z1533 90),(R Z6394 u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 Z2837 127),(R Z7250 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4164 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u111 111),Z6659,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z3165 127),(R Z7556 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4750 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6062,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2347 u111 111),Z6831,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3317⟩,⟨⟨(R Z403 u88 88),(R Z4979 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1369,(R Z6227 u82 82),Z1369,Z1369⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7117,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3559⟩,⟨⟨Z671,(R (R Z5277 u38 38) u102 102),Z671,Z671⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6447,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R Z2884 u52 52),(R Z7312 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4368,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,Z5883,Z941,Z941⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6731 u82 82),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3209,Z7629,Z3209,Z3209⟩⟩,⟨⟨Z258,(R Z4806 u106 106),Z258,Z258⟩,⟨(R Z1180 u88 88),Z6106,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6891,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3394⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z6279,Z1404,Z1404⟩,⟨(R u49 Z2706 49),Z7151,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨Z706,(R Z5470 u100 100),Z706,Z706⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6495,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2932 49),(R Z7410 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4510,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z975,Z5967,Z975,Z975⟩,⟨Z2145,(R Z6756 u82 82),Z2145,Z2145⟩,⟨Z3227,Z7712,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z328 79),(R Z4865 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z6143,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2526 113),Z6981,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩,⟨⟨(R u15 Z518 15),Z5099,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,Z6347,Z1490,Z1490⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7205 u82 82) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3652⟩,⟨⟨(R u15 Z726 15),(R (R Z5617 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,Z6542,Z1822,Z1822⟩,⟨(R Z2987 u26 26),(R Z7506 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4116 u76 76) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5758 u38 38) u100 100) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1989,Z6603,Z1989,Z1989⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7533 u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z167,(R Z4730 u124 124),Z167,Z167⟩,⟨(R u86 Z1052 86),Z6026,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2327,(R Z6804 u88 88),Z2327,Z2327⟩,⟨(R u127 Z3259 127),Z7822,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z377,(R Z4924 u76 76),Z377,Z377⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z6195 u82 82),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u49 Z2551 49),(R Z7085 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3519⟩,⟨⟨(R u15 Z634 15),Z5191,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6402,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 Z2847 127),(R Z7256 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2030,Z6671,Z2030,Z2030⟩,⟨Z3182,Z7576,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4759 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,Z6070,Z1129,Z1129⟩,⟨Z2358,Z6840,Z2358,Z2358⟩,Z3325⟩,⟨⟨(R u1 Z408 1),(R Z4986 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R Z6238 u88 88),Z1376,Z1376⟩,⟨(R u113 Z2635 113),Z7121,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨Z688,(R (R (R Z5283 u38 38) u102 102) u124 124),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6455,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2896 116),Z7324,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4435 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z951,Z5915,Z951,Z951⟩,⟨(R Z2107 u43 43),Z6737,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z3214,Z7658,Z3214,Z3214⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4826,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u32 Z1191 32),(R Z6115 u88 88),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z6905 u82 82),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3417⟩,⟨⟨Z459,(R (R Z5029 u76 76) u106 106),Z459,Z459⟩,⟨Z1414,Z6291,Z1414,Z1414⟩,⟨(R u113 Z2731 113),Z7162,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3632⟩,⟨⟨Z711,(R (R (R Z5479 u38 38) u102 102) u124 124),Z711,Z711⟩,⟨Z1765,Z6503,Z1765,Z1765⟩,⟨(R u113 Z2947 113),Z7432,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4592 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z982,Z5979,Z982,Z982⟩,⟨Z2155,Z6767,Z2155,Z2155⟩,⟨(R u63 Z3235 63),Z7733,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4873 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),Z6155,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2530 113),Z7026,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩,⟨⟨(R u79 Z555 79),(R (R Z5118 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z6362 u88 88),Z1494,Z1494⟩,⟨(R u86 Z2783 86),(R (R Z7209 u82 82) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3668⟩,⟨⟨(R u15 Z732 15),(R (R Z5624 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z6554,Z1871,Z1871⟩,⟨(R Z2991 u26 26),(R Z7512 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R (R Z5769 u100 100) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2006,Z6623,Z2006,Z2006⟩,⟨(R u63 Z3140 63),(R Z7539 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4739 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1064,(R Z6035 u82 82),Z1064,Z1064⟩,⟨Z2331,Z6819,Z2331,Z2331⟩,(R u63 Z3266 63)⟩,⟨⟨Z386,(R (R Z4935 u76 76) u124 124),Z386,Z386⟩,⟨Z1341,(R Z6203 u82 82),Z1341,Z1341⟩,⟨(R u113 Z2572 113),(R Z7089 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3525⟩,⟨⟨(R u79 Z647 79),Z5219,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6414,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2855,(R Z7293 u88 88),Z2855,Z2855⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4234,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z888 u26 26),(R (R (R Z5816 u38 38) u102 102) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2049,Z6699,Z2049,Z2049⟩,⟨Z3194,Z7587,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,Z6086,Z1142,Z1142⟩,⟨(R Z2371 u48 48),Z6847,(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3355⟩,⟨⟨(R u1 Z423 1),(R (R Z5000 u76 76) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,Z6254,Z1389,Z1389⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z7129,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,Z3593⟩,⟨⟨Z692,(R (R Z5434 u38 38) u102 102),Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6470,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2909 u88 88),Z7336,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3847⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4450,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z965,Z5951,Z965,Z965⟩,⟨(R u107 Z2122 107),Z6746,(R u107 Z2122 107),(R u107 Z2122 107)⟩,⟨Z3218,Z7688,Z3218,Z3218⟩⟩,⟨⟨(R u86 Z285 86),(R Z4836 u124 124),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1201,Z6127,Z1201,Z1201⟩,⟨(R u49 Z2509 49),(R Z6949 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3433⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1452,Z6310,Z1452,Z1452⟩,⟨(R u113 Z2739 113),(R Z7176 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩,⟨⟨Z716,(R Z5493 u106 106),Z716,Z716⟩,⟨(R Z1789 u43 43),Z6519,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2956 113),(R Z7491 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4604 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z995 u52 52),Z5990,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6783,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u63 Z3241 63),Z7753,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4884 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,Z6167,Z1287,Z1287⟩,⟨(R u113 Z2534 113),(R Z7043 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3489⟩,⟨⟨Z576,Z5135,Z576,Z576⟩,⟨Z1499,(R Z6370 u88 88),Z1499,Z1499⟩,⟨(R u86 Z2794 86),(R Z7226 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3689⟩,⟨⟨(R u15 Z739 15),(R Z5652 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1896 u38 38),Z6566,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3018,(R Z7516 u88 88),Z3018,Z3018⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4155 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z5793 u38 38) u102 102),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2015,Z6639,Z2015,Z2015⟩,⟨(R u127 Z3154 127),(R Z7550 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4744 u76 76) u106 106),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1112 86),(R Z6047 u88 88),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2342 u111 111),Z6827,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z397,(R (R (R Z4957 u38 38) u76 76) u102 102),Z397,Z397⟩,⟨(R Z1362 u31 31),(R Z6211 u82 82),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2610 49),Z7096,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3547⟩,⟨⟨(R u79 Z658 79),Z5257,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1623 32),Z6434,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2873,(R Z7307 u88 88),Z2873,Z2873⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4334 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z937,(R (R Z5845 u106 106) u124 124),Z937,Z937⟩,⟨(R u112 Z2064 112),(R Z6717 u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3199,Z7604,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z238 65),Z4800,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,Z6098,Z1168,Z1168⟩,⟨Z2384,Z6883,Z2384,Z2384⟩,Z3375⟩,⟨⟨(R u65 Z440 65),(R (R Z5016 u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z6266,Z1394,Z1394⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z7136,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,Z3613⟩,⟨⟨Z702,Z5442,Z702,Z702⟩,⟨(R Z1734 u38 38),Z6487,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2920 49),Z7371,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4468,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,Z5959,Z970,Z970⟩,⟨Z2141,(R Z6752 u82 82),Z2141,Z2141⟩,⟨Z3223,Z7698,Z3223,Z3223⟩⟩,⟨⟨Z300,Z4846,Z300,Z300⟩,⟨Z1247,Z6135,Z1247,Z1247⟩,⟨(R u49 Z2515 49),Z6961,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3451⟩,⟨⟨(R u90 Z491 90),Z5072,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1471 u31 31),Z6334,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2753,(R (R Z7188 u82 82) u88 88),Z2753,Z2753⟩,Z3645⟩,⟨⟨Z720,(R (R Z5589 u38 38) u102 102),Z720,Z720⟩,⟨Z1810,Z6534,Z1810,Z1810⟩,⟨Z2966,(R Z7502 u88 88),Z2966,Z2966⟩,Z3885⟩⟩,⟨⟨⟨Z158,(R (R (R Z4616 u38 38) u102 102) u124 124),Z158,Z158⟩,⟨(R u116 Z1016 116),Z5999,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6794 u88 88),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u127 Z3248 127),Z7764,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z359,(R Z4903 u124 124),Z359,Z359⟩,⟨(R u90 Z1320 90),(R (R Z6178 u82 82) u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2538 113),(R Z7054 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5158 u38 38) u102 102) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1510,(R Z6378 u88 88),Z1510,Z1510⟩,⟨(R u63 Z2814 63),(R Z7236 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3696⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1918 u102 102),Z6575,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3057 127),(R Z7522 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4064 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z6595,Z1977,Z1977⟩,⟨(R Z3094 u44 44),(R Z7529 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z164,Z4646,Z164,Z164⟩,⟨(R Z1046 u22 22),Z6014,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2318,(R Z6799 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z7793,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z372,(R Z4918 u76 76),Z372,Z372⟩,⟨(R u90 Z1330 90),(R Z6190 u82 82),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2548 49),Z7081,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3510⟩,⟨⟨Z618,Z5167,Z618,Z618⟩,⟨(R u86 Z1534 86),(R Z6395 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 Z2840 127),(R Z7251 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u111 111),Z6666,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z3166 127),(R Z7562 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4753,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6063,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2348,Z6832,Z2348,Z2348⟩,Z3318⟩,⟨⟨(R Z404 u88 88),(R (R Z4981 u76 76) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1370,(R Z6230 u82 82),Z1370,Z1370⟩,⟨(R u113 Z2632 113),Z7118,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3560⟩,⟨⟨Z676,(R (R (R Z5278 u38 38) u102 102) u106 106),Z676,Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6450,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 Z2886 116),(R Z7313 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4422,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z948,(R Z5887 u82 82),Z948,Z948⟩,⟨Z2083,Z6733,Z2083,Z2083⟩,⟨Z3210,Z7632,Z3210,Z3210⟩⟩,⟨⟨(R Z268 u22 22),Z4810,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1181,Z6107,Z1181,Z1181⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6895,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3397⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1411 32),Z6286,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2707 49),Z7152,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨Z708,(R (R (R Z5474 u38 38) u102 102) u106 106),Z708,Z708⟩,⟨(R (R Z1761 u100 100) u102 102),Z6498,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),Z7413,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z976,(R Z5974 u88 88),Z976,Z976⟩,⟨Z2146,(R Z6757 u82 82),Z2146,Z2146⟩,⟨Z3228,Z7714,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4868 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z6146,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2527 113),Z6995,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩,⟨⟨(R u15 Z529 15),(R Z5100 u124 124),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1491,(R Z6350 u88 88),Z1491,Z1491⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7206 u82 82) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3661⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1825,Z6543,Z1825,Z1825⟩,⟨(R Z2988 u26 26),(R Z7508 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4118 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,Z6614,Z1990,Z1990⟩,⟨Z3124,(R Z7535 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z173,(R Z4733 u76 76),Z173,Z173⟩,⟨(R u86 Z1053 86),Z6027,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2328,(R Z6805 u88 88),Z2328,Z2328⟩,⟨(R u127 Z3261 127),Z7839,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z378,(R (R Z4927 u76 76) u100 100),Z378,Z378⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z6198 u82 82),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7086 u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3521⟩,⟨⟨Z643,Z5209,Z643,Z643⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6406,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 Z2849 127),(R Z7258 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4202,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5810 u38 38) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2036,Z6694,Z2036,Z2036⟩,⟨Z3186,Z7577,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z221 65),Z4763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,Z6075,Z1130,Z1130⟩,⟨Z2367,Z6842,Z2367,Z2367⟩,Z3326⟩,⟨⟨(R u1 Z411 1),(R (R Z4989 u76 76) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,Z6242,Z1381,Z1381⟩,⟨(R u113 Z2636 113),Z7122,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3578⟩,⟨⟨Z689,(R (R Z5284 u38 38) u102 102),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2897 116),Z7331,(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4436 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z952,Z5931,Z952,Z952⟩,⟨Z2108,Z6738,Z2108,Z2108⟩,⟨Z3215,Z7659,Z3215,Z3215⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4829 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1192,Z6118,Z1192,Z1192⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z6907 u82 82),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3418⟩,⟨⟨Z470,(R Z5031 u76 76),Z470,Z470⟩,⟨(R u90 Z1422 90),(R Z6294 u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2732 113),Z7169,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3633⟩,⟨⟨Z712,(R (R Z5480 u38 38) u102 102),Z712,Z712⟩,⟨(R Z1786 u43 43),Z6506,(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R u113 Z2952 113),Z7440,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z984,Z5982,Z984,Z984⟩,⟨Z2156,Z6769,Z2156,Z2156⟩,⟨(R u63 Z3237 63),Z7744,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),Z6162,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2531 113),(R Z7037 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z5120 u106 106),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1495,(R Z6363 u88 88),Z1495,Z1495⟩,⟨(R u86 Z2788 86),(R (R Z7211 u82 82) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3670⟩,⟨⟨(R u15 Z734 15),(R Z5625 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1892 u38 38),Z6555,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u90 Z2998 90),(R Z7513 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4152 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R Z5788 u100 100) u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2007,Z6626,Z2007,Z2007⟩,⟨(R u127 Z3151 127),(R Z7545 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4741 u76 76) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1075,Z6038,Z1075,Z1075⟩,⟨Z2338,Z6821,Z2338,Z2338⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z390,(R Z4953 u76 76),Z390,Z390⟩,⟨Z1343,(R Z6206 u82 82),Z1343,Z1343⟩,⟨(R u113 Z2573 113),(R Z7091 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3536⟩,⟨⟨(R u79 Z648 79),(R (R Z5238 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6415,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2859,Z7296,Z2859,Z2859⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4250,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5818 u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z2051 u38 38) u48 48),Z6710,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z3195,Z7590,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4775 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u31 31),Z6087,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6861,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3357⟩,⟨⟨(R u1 Z426 1),(R Z5001 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z6255,Z1390,Z1390⟩,⟨(R (R u116 Z2695 116) u124 124),Z7130,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3595⟩,⟨⟨Z694,(R Z5436 u106 106),Z694,Z694⟩,⟨Z1712,Z6478,Z1712,Z1712⟩,⟨Z2912,Z7341,Z2912,Z2912⟩,Z3848⟩⟩,⟨⟨⟨Z88,(R Z4462 u124 124),Z88,Z88⟩,⟨Z966,Z5954,Z966,Z966⟩,⟨(R u107 Z2125 107),Z6747,(R u107 Z2125 107),(R u107 Z2125 107)⟩,⟨Z3220,Z7690,Z3220,Z3220⟩⟩,⟨⟨(R u86 Z287 86),Z4837,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u32 Z1202 32),Z6130,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u49 Z2510 49),(R Z6950 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3434⟩,⟨⟨(R Z483 u26 26),(R Z5055 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1464,Z6311,Z1464,Z1464⟩,⟨(R u113 Z2743 113),(R Z7178 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨Z717,(R Z5506 u124 124),Z717,Z717⟩,⟨(R Z1791 u43 43),Z6526,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2958 113),(R Z7494 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩⟩,⟨⟨⟨Z139,(R (R Z4610 u38 38) u102 102),Z139,Z139⟩,⟨Z1004,Z5991,Z1004,Z1004⟩,⟨(R u108 (R u107 Z2218 107) 108),Z6785,(R u108 (R u107 Z2218 107) 108),(R u108 (R u107 Z2218 107) 108)⟩,⟨(R u63 Z3242 63),Z7755,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z349,(R (R Z4887 u106 106) u124 124),Z349,Z349⟩,⟨(R u90 Z1315 90),(R Z6170 u82 82),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u113 Z2535 113),(R Z7047 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3491⟩,⟨⟨Z579,(R Z5136 u124 124),Z579,Z579⟩,⟨Z1500,(R Z6371 u88 88),Z1500,Z1500⟩,⟨(R u86 Z2797 86),(R Z7228 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3690⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R Z5663 u38 38) u100 100) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1897,Z6567,Z1897,Z1897⟩,⟨(R u63 Z3023 63),(R Z7518 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4156 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2016,Z6647,Z2016,Z2016⟩,⟨(R u127 Z3162 127),(R Z7551 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z194,(R Z4746 u76 76),Z194,Z194⟩,⟨(R u86 Z1122 86),Z6050,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2343 u111 111),Z6828,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z400 u88 88),(R Z4963 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1363 u31 31),(R Z6218 u82 82),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7101,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3553⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6435,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2875,(R Z7308 u88 88),Z2875,Z2875⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4336 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,(R Z5872 u124 124),Z938,Z938⟩,⟨(R u112 Z2065 112),Z6721,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3200,Z7611,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z239 65),Z4801,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z6099,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u112 Z2390 112),(R Z6884 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3378⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5019 u76 76) u100 100) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1399 32),Z6267,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z7139,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,Z3614⟩,⟨⟨Z703,(R (R Z5445 u38 38) u102 102),Z703,Z703⟩,⟨(R Z1735 u38 38),Z6490,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2921 49),Z7375,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4478 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z971,(R Z5962 u82 82),Z971,Z971⟩,⟨Z2142,(R Z6753 u82 82),Z2142,Z2142⟩,⟨Z3224,Z7701,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1248,Z6138,Z1248,Z1248⟩,⟨(R u49 Z2518 49),Z6970,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3452⟩,⟨⟨(R u90 Z502 90),Z5090,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1478,Z6342,Z1478,Z1478⟩,⟨(R Z2774 u38 38),(R (R Z7202 u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3647⟩,⟨⟨Z721,(R Z5591 u106 106),Z721,Z721⟩,⟨(R u107 Z1811 107),Z6535,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2968,(R Z7503 u88 88),Z2968,Z2968⟩,Z3886⟩⟩,⟨⟨⟨Z159,(R (R Z4618 u38 38) u102 102),Z159,Z159⟩,⟨(R (R Z1017 u82 82) u88 88),Z6002,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6795 u88 88),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u127 Z3249 127),Z7765,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z360,(R Z4906 u76 76),Z360,Z360⟩,⟨(R u90 Z1321 90),(R (R Z6179 u82 82) u88 88),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2540 113),Z7057,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R Z588 u44 44),(R (R Z5160 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1516 32),(R Z6379 u88 88),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 Z2815 63),(R Z7241 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨(R u79 Z745 79),(R (R Z5679 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1919 u102 102),Z6578,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 (R u107 Z3061 107) 127),(R Z7523 u88 88),(R u127 (R u107 Z3061 107) 127),(R u127 (R u107 Z3061 107) 127)⟩,(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1978,Z6598,Z1978,Z1978⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7530 u88 88),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z165,Z4648,Z165,Z165⟩,⟨(R Z1048 u22 22),Z6015,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2319,(R Z6800 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3256 127),Z7802,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z374,(R Z4920 u76 76),Z374,Z374⟩,⟨(R u90 Z1333 90),(R Z6191 u82 82),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2549 49),(R Z7083 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3514⟩,⟨⟨(R u15 Z621 15),(R (R Z5176 u106 106) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),(R Z6398 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 Z2841 127),(R Z7253 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2028 u111 111),Z6667,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3175,(R Z7563 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z206 1),Z4755,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6066,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2354,Z6835,Z2354,Z2354⟩,Z3320⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4982 u38 38) u76 76) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1371,(R Z6231 u82 82),Z1371,Z1371⟩,⟨(R u113 Z2633 113),Z7119,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3561⟩,⟨⟨Z677,(R (R Z5280 u38 38) u102 102),Z677,Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6451,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2888,(R Z7314 u88 88),Z2888,Z2888⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4433 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z949,Z5891,Z949,Z949⟩,⟨(R Z2104 u43 43),(R Z6734 u88 88),(R Z2104 u43 43),(R Z2104 u43 43)⟩,⟨Z3211,Z7650,Z3211,Z3211⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4811 u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u32 Z1187 32),Z6110,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6900,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3399⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1412 32),Z6287,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2719 49),Z7157,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩,⟨⟨Z709,(R (R Z5476 u38 38) u102 102),Z709,Z709⟩,⟨(R (R Z1762 u100 100) u106 106),Z6499,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2943 113),Z7422,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z978,(R Z5975 u88 88),Z978,Z978⟩,⟨Z2153,(R Z6762 u82 82),Z2153,Z2153⟩,⟨Z3229,Z7719,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),Z6147,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2528 113),Z7000,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩,⟨⟨(R u79 Z550 79),Z5101,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R Z6354 u88 88),Z1492,Z1492⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7207 u82 82) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3663⟩,⟨⟨(R u15 Z730 15),(R (R Z5622 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1831,Z6546,Z1831,Z1831⟩,⟨(R Z2989 u26 26),(R Z7510 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4122,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2001,Z6615,Z2001,Z2001⟩,⟨(R u63 Z3127 63),(R Z7537 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z179,(R Z4736 u76 76),Z179,Z179⟩,⟨(R u86 Z1057 86),Z6030,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2329,Z6808,Z2329,Z2329⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7842,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z380,(R (R (R Z4928 u38 38) u76 76) u102 102),Z380,Z380⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z6199 u82 82),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7087 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3522⟩,⟨⟨(R u79 Z645 79),Z5210,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1545 90),Z6410,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 Z2850 127),(R Z7279 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4206,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5814 u38 38) u102 102) u124 124),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2037,Z6695,Z2037,Z2037⟩,⟨Z3188,Z7578,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z225 65),Z4765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1135,Z6078,Z1135,Z1135⟩,⟨(R (R Z2369 u38 38) u48 48),Z6844,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3327⟩,⟨⟨(R u1 Z414 1),(R (R Z4992 u76 76) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z6246,Z1382,Z1382⟩,⟨(R u116 Z2680 116),Z7124,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3589⟩,⟨⟨Z690,Z5431,Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2899,Z7333,Z2899,Z2899⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4442 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,Z5939,Z960,Z960⟩,⟨(R Z2109 u43 43),Z6742,(R Z2109 u43 43),(R Z2109 u43 43)⟩,⟨Z3216,Z7665,Z3216,Z3216⟩⟩,⟨⟨(R u86 Z276 86),(R Z4831 u106 106),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u32 Z1199 32),Z6122,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z6910 u82 82),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,Z3420⟩,⟨⟨Z472,(R Z5035 u76 76),Z472,Z472⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z6295 u88 88),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2733 113),Z7172,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3635⟩,⟨⟨Z714,(R Z5491 u106 106),Z714,Z714⟩,⟨(R Z1787 u43 43),Z6510,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u113 Z2953 113),Z7444,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z987,Z5986,Z987,Z987⟩,⟨(R Z2157 u44 44),Z6770,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3238 63),Z7747,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4875 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1271 90),Z6163,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2532 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3467⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z5129 u38 38) u102 102),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1496,(R Z6366 u88 88),Z1496,Z1496⟩,⟨Z2790,(R (R Z7213 u82 82) u88 88),Z2790,Z2790⟩,Z3686⟩,⟨⟨(R u15 Z735 15),(R (R Z5636 u106 106) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1893 u38 38),Z6562,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u90 Z3009 90),(R Z7514 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R (R Z4014 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4153 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2009,Z6630,Z2009,Z2009⟩,⟨(R u127 Z3152 127),(R Z7546 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4742 u38 38) u76 76) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),Z6042,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2340,Z6822,Z2340,Z2340⟩,(R u63 Z3269 63)⟩,⟨⟨Z392,(R Z4954 u76 76),Z392,Z392⟩,⟨Z1355,(R Z6207 u82 82),Z1355,Z1355⟩,⟨(R u113 Z2575 113),(R Z7093 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3542⟩,⟨⟨(R u79 Z656 79),(R Z5245 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6423,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2862,Z7297,Z2862,Z2862⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5830 u124 124),Z917,Z917⟩,⟨(R (R Z2052 u38 38) u48 48),Z6711,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3196,Z7591,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z233 65),(R Z4777 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u31 31),Z6094,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u112 Z2377 112),Z6870,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3359⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z6258,Z1392,Z1392⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7131,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3598⟩,⟨⟨Z695,Z5440,Z695,Z695⟩,⟨Z1727,Z6479,Z1727,Z1727⟩,⟨(R u49 Z2914 49),Z7354,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4464 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z967,Z5955,Z967,Z967⟩,⟨Z2128,(R Z6748 u82 82),Z2128,Z2128⟩,⟨Z3221,Z7693,Z3221,Z3221⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4840 u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1205 u22 22),Z6131,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u49 Z2511 49),(R Z6952 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3437⟩,⟨⟨(R Z484 u26 26),Z5061,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1469 u31 31),Z6318,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2744 113),(R Z7180 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨Z718,Z5507,Z718,Z718⟩,⟨(R u107 Z1808 107),Z6527,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2961,(R Z7500 u88 88),Z2961,Z2961⟩,Z3882⟩⟩,⟨⟨⟨Z141,(R (R Z4612 u38 38) u102 102),Z141,Z141⟩,⟨(R u116 Z1005 116),Z5994,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6791,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u63 Z3244 63),Z7757,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z353,(R Z4901 u124 124),Z353,Z353⟩,⟨(R u90 Z1317 90),(R Z6171 u82 82),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2536 113),(R Z7049 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3493⟩,⟨⟨Z582,(R (R (R Z5148 u38 38) u100 100) u102 102),Z582,Z582⟩,⟨(R u32 Z1503 32),(R Z6374 u88 88),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2800 u102 102),(R Z7229 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3691⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z6571,Z1911,Z1911⟩,⟨(R u63 Z3025 63),(R Z7520 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5795 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,Z6650,Z2022,Z2022⟩,⟨(R u127 Z3163 127),(R Z7553 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4748 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6054,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2344 u111 111),Z6829,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z401,(R (R Z4964 u76 76) u124 124),Z401,Z401⟩,⟨(R Z1364 u31 31),(R Z6219 u82 82),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7106,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3555⟩,⟨⟨(R u79 Z660 79),(R (R Z5270 u100 100) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6442,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2881 u52 52),(R Z7309 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4360,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z939,Z5875,Z939,Z939⟩,⟨Z2066,Z6725,Z2066,Z2066⟩,⟨Z3201,Z7617,Z3201,Z3201⟩⟩,⟨⟨Z247,(R Z4803 u100 100),Z247,Z247⟩,⟨(R Z1177 u88 88),(R Z6102 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6887 u88 88),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3380⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1400 32),Z6270,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2700,Z7144,Z2700,Z2700⟩,Z3615⟩,⟨⟨Z704,(R Z5447 u106 106),Z704,Z704⟩,⟨Z1736,Z6491,Z1736,Z1736⟩,⟨(R u49 Z2927 49),(R Z7401 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4480 u38 38) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z972,(R Z5963 u82 82),Z972,Z972⟩,⟨Z2143,(R Z6754 u82 82),Z2143,Z2143⟩,⟨Z3225,Z7705,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4861 u100 100) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1256 u26 26),Z6139,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2524 49),Z6972,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3454⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5093 u38 38) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1479,Z6343,Z1479,Z1479⟩,⟨(R Z2775 u22 22),(R (R Z7203 u82 82) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3649⟩,⟨⟨Z722,(R (R (R Z5608 u38 38) u100 100) u102 102),Z722,Z722⟩,⟨(R Z1814 u100 100),Z6538,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2976,(R Z7504 u88 88),Z2976,Z2976⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z4620 u38 38) u102 102),Z160,Z160⟩,⟨Z1023,Z6003,Z1023,Z1023⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6796 u88 88),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 Z3250 127),Z7768,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z365,(R Z4909 u76 76),Z365,Z365⟩,⟨(R u90 Z1324 90),(R Z6182 u82 82),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2541,Z7067,Z2541,Z2541⟩,Z3500⟩,⟨⟨(R Z589 u44 44),(R (R Z5162 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6386 u88 88),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 Z2826 63),(R Z7246 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3699⟩,⟨⟨(R u79 Z747 79),(R Z5692 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),Z6579,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3062 127),(R Z7524 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4074 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4114 u76 76) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1980,Z6599,Z1980,Z1980⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7532 u88 88),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z166,Z4706,Z166,Z166⟩,⟨(R u86 Z1051 86),Z6023,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2326,(R Z6802 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3257 127),Z7814,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z375,(R Z4922 u76 76),Z375,Z375⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z6194 u82 82),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u49 Z2550 49),(R Z7084 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517⟩,⟨⟨(R u15 Z622 15),(R Z5177 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R Z6399 u88 88),Z1536,Z1536⟩,⟨(R u127 Z2846 127),(R Z7255 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4186,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5808 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2029 u111 111),Z6670,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3177,(R Z7566 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z211 1),Z4756,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6067,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2355,Z6837,Z2355,Z2355⟩,Z3324⟩,⟨⟨Z406,(R (R Z4984 u76 76) u106 106),Z406,Z406⟩,⟨Z1375,Z6234,Z1375,Z1375⟩,⟨(R u113 Z2634 113),Z7120,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3572⟩,⟨⟨Z683,(R (R Z5282 u38 38) u102 102),Z683,Z683⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6454,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2891 116),(R Z7319 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4434 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z950,Z5911,Z950,Z950⟩,⟨(R Z2105 u43 43),Z6736,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3212,Z7651,Z3212,Z3212⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4812,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u32 Z1190 32),(R Z6114 u88 88),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 (R u108 Z2493 108) 112),(R (R Z6903 u82 82) u88 88),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3412⟩,⟨⟨Z455,(R (R (R Z5028 u38 38) u76 76) u102 102),Z455,Z455⟩,⟨(R u32 Z1413 32),Z6290,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2727 113),Z7159,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3620⟩,⟨⟨Z710,(R (R Z5478 u38 38) u102 102),Z710,Z710⟩,⟨(R (R Z1763 u102 102) u106 106),Z6502,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2946 113),Z7426,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4590 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z981,Z5978,Z981,Z981⟩,⟨Z2154,(R Z6765 u88 88),Z2154,Z2154⟩,⟨(R u63 Z3233 63),Z7729,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4871 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1265 90),Z6154,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2529 113),Z7008,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3462⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z5115,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1493,(R Z6358 u88 88),Z1493,Z1493⟩,⟨Z2781,(R (R Z7208 u82 82) u88 88),Z2781,Z2781⟩,Z3665⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1841 u52 52),Z6547,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R Z2990 u26 26),(R Z7511 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4138,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z5763 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2004,Z6622,Z2004,Z2004⟩,⟨(R u63 Z3128 63),(R Z7538 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4738 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1058 86),(R Z6034 u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2330,Z6817,Z2330,Z2330⟩,⟨(R u63 Z3265 63),Z7851,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z383,(R (R Z4930 u76 76) u106 106),Z383,Z383⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z6202 u82 82),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7088 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3524⟩,⟨⟨(R u79 Z646 79),(R (R Z5213 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1546 86),Z6411,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 Z2852 127),(R Z7292 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3745⟩⟩,⟨⟨⟨Z35,(R (R Z4218 u38 38) u102 102),Z35,Z35⟩,⟨(R Z887 u22 22),(R (R Z5815 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2040,Z6698,Z2040,Z2040⟩,⟨Z3192,Z7581,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z226 65),(R Z4766 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,Z6079,Z1141,Z1141⟩,⟨(R (R Z2370 u38 38) u48 48),Z6846,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3352⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,Z6250,Z1388,Z1388⟩,⟨(R u116 Z2686 116),Z7126,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3591⟩,⟨⟨Z691,(R Z5433 u100 100),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2902 116),Z7334,(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4444 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z5947,Z961,Z961⟩,⟨(R u107 Z2121 107),Z6744,(R u107 Z2121 107),(R u107 Z2121 107)⟩,⟨Z3217,Z7676,Z3217,Z3217⟩⟩,⟨⟨(R u86 Z281 86),Z4835,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u32 Z1200 32),Z6126,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6947 u88 88),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3432⟩,⟨⟨(R Z480 u26 26),(R (R Z5037 u76 76) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1447,Z6306,Z1447,Z1447⟩,⟨(R u113 Z2738 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩,⟨⟨Z715,(R (R Z5492 u106 106) u124 124),Z715,Z715⟩,⟨Z1788,Z6518,Z1788,Z1788⟩,⟨(R u113 Z2955 113),Z7445,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4602 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z992 u52 52),Z5987,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z2159 u44 44),Z6772,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3239 63),Z7748,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4878,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z6166,Z1280,Z1280⟩,⟨(R u113 Z2533 113),(R Z7042 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3488⟩,⟨⟨Z567,(R Z5131 u106 106),Z567,Z567⟩,⟨Z1497,(R Z6367 u88 88),Z1497,Z1497⟩,⟨(R u86 Z2792 86),(R (R Z7214 u82 82) u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3688⟩,⟨⟨(R u15 Z737 15),Z5651,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1894 u38 38),Z6563,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7515 u88 88),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4154 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R (R Z5791 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2010,Z6631,Z2010,Z2010⟩,⟨(R u127 Z3153 127),(R Z7548 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4743 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1111 86),(R Z6046 u88 88),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2341,Z6823,Z2341,Z2341⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z394,(R (R Z4956 u76 76) u100 100),Z394,Z394⟩,⟨Z1356,(R Z6210 u82 82),Z1356,Z1356⟩,⟨Z2594,(R Z7094 u88 88),Z2594,Z2594⟩,Z3545⟩,⟨⟨(R u79 Z657 79),(R (R Z5249 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1617 32),Z6426,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2863,Z7299,Z2863,Z2863⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4332 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z5837 u124 124),Z922,Z922⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6714 u82 82),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3197,Z7596,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z237 65),Z4781,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z6095,Z1167,Z1167⟩,⟨(R u112 Z2378 112),Z6873,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3372⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z6262,Z1393,Z1393⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z7133,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,Z3602⟩,⟨⟨Z697,(R Z5441 u124 124),Z697,Z697⟩,⟨(R Z1733 u38 38),Z6486,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2917 49),Z7360,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4466,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,Z5958,Z969,Z969⟩,⟨(R Z2134 u106 106),(R (R Z6750 u82 82) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3222,Z7695,Z3222,Z3222⟩⟩,⟨⟨(R Z295 u102 102),Z4841,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,Z6134,Z1235,Z1235⟩,⟨(R u49 Z2514 49),(R Z6953 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3446⟩,⟨⟨(R Z485 u26 26),(R (R Z5064 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1470 u31 31),Z6326,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2745 113),(R Z7181 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨Z719,(R Z5508 u124 124),Z719,Z719⟩,⟨(R u107 Z1809 107),Z6530,(R u107 Z1809 107),(R u107 Z1809 107)⟩,⟨Z2965,(R Z7501 u88 88),Z2965,Z2965⟩,Z3883⟩⟩,⟨⟨⟨Z156,(R (R (R Z4614 u38 38) u102 102) u124 124),Z156,Z156⟩,⟨(R u116 Z1006 116),Z5995,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6792,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7758,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z356,Z4902,Z356,Z356⟩,⟨(R u90 Z1318 90),(R Z6174 u82 82),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2537 113),(R Z7052 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495⟩,⟨⟨Z586,(R (R Z5157 u38 38) u102 102),Z586,Z586⟩,⟨(R u32 Z1504 32),(R Z6375 u88 88),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2806,(R Z7231 u82 82),Z2806,Z2806⟩,Z3694⟩,⟨⟨(R u79 Z743 79),(R (R Z5677 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,Z6574,Z1912,Z1912⟩,⟨(R u127 (R u107 Z3056 107) 127),(R Z7521 u88 88),(R u127 (R u107 Z3056 107) 127),(R u127 (R u107 Z3056 107) 127)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u111 111),Z6658,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z3164 127),(R Z7555 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4749 u76 76) u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6058,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R Z2345 u111 111),Z6830,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R Z402 u88 88),(R Z4965 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1366 u31 31),(R Z6226 u82 82),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7107,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3557⟩,⟨⟨Z669,(R (R Z5275 u100 100) u124 124),Z669,Z669⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6446,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2883,(R Z7310 u88 88),Z2883,Z2883⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4364 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,Z5879,Z940,Z940⟩,⟨(R u112 Z2076 112),Z6730,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3208,Z7622,Z3208,Z3208⟩⟩,⟨⟨Z249,(R (R Z4804 u38 38) u102 102),Z249,Z249⟩,⟨(R Z1179 u88 88),(R Z6103 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6890,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3392⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1401 32),Z6278,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2701 49),Z7146,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3616⟩,⟨⟨Z705,(R (R (R Z5464 u38 38) u100 100) u102 102),Z705,Z705⟩,⟨(R Z1737 u38 38),Z6494,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2930 49),(R Z7404 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4506 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z973,Z5966,Z973,Z973⟩,⟨Z2144,(R Z6755 u82 82),Z2144,Z2144⟩,⟨Z3226,Z7708,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z320 15),(R Z4863 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),Z6142,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2525 113),Z6978,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3455⟩,⟨⟨Z512,(R Z5095 u106 106),Z512,Z512⟩,⟨Z1482,Z6346,Z1482,Z1482⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7204 u82 82) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3651⟩,⟨⟨Z723,(R (R Z5615 u100 100) u124 124),Z723,Z723⟩,⟨Z1819,Z6539,Z1819,Z1819⟩,⟨Z2977,(R Z7505 u88 88),Z2977,Z2977⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z161,Z4630,Z161,Z161⟩,⟨(R Z1044 u22 22),Z6006,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2295,(R Z6797 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3252 127),Z7775,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z366,(R (R (R Z4912 u38 38) u76 76) u102 102),Z366,Z366⟩,⟨(R u90 Z1326 90),(R Z6183 u82 82),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u49 Z2546 49),(R Z7068 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3501⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5163 u38 38) u102 102) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6387 u88 88),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u127 Z2834 127),(R Z7248 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3701⟩,⟨⟨(R u79 Z748 79),(R Z5700 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),Z6586,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R u107 Z3063 107) 127),(R Z7525 u88 88),(R u127 (R u107 Z3063 107) 127),(R u127 (R u107 Z3063 107) 127)⟩,(R (R (R Z4085 u38 38) u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29368 ok29368)

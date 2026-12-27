import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 121506840682645) (lf 981890282822516800) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 131955220676686) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 74772159856648) (lf 16040911015) (lf 16040911015))) (node (node (lf 79790579942186610048679940) (lf 3309875) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15369314469) (lf 9150449830861283524624) (lf 15369314469) (lf 15369314469)) (node (lf 15906611341) (lf 122604942393356) (lf 15906611341) (lf 15906611341)) (node (lf 16980484325) (lf 1062930883168108564) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723143) (lf 3211625) (lf 5301723143) (lf 5301723143)) (node (lf 129205167022219) (lf 6715371533333206204444) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995510293) (lf 1004418176765280294) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 11409063978) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408773) (lf 1116999920173121560) (lf 14295408773) (lf 14295408773)) (node (lf 2007205) (lf 8855301941074556616748) (lf 2007205) (lf 2007205)) (node (lf 139103053766813) (lf 129757338239032) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 97861098733618) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3440913) (lf 1597575) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 14227767363) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 136355548954736) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 6272640659568023879692) (lf 16712016103) (lf 16712016103))) (node (node (lf 11342651529) (lf 3522881) (lf 11342651529) (lf 11342651529)) (node (lf 127005875314855) (lf 8855139800492854706200) (lf 127005875314855) (lf 127005875314855)) (node (lf 999912930287337614) (lf 1004400583371014164) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 97867541135396) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 3342709) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 95119232770189) (lf 119857237147676) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839052823) (lf 1099000916034355242) (lf 5839052823) (lf 5839052823)) (node (lf 16443547861) (lf 1062942977796112426) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429905047) (lf 819747502097350696) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161190) (lf 119858445107246) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876647) (lf 1062958370959122502) (lf 876647) (lf 876647)) (node (lf 17249050869) (lf 990907372917112888) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 4630683653) (lf 4630683653)) (node (lf 2214830105) (lf 6420151563962208682000) (lf 2214830105) (lf 2214830105)) (node (lf 13893165191) (lf 1004393985495842824) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 134149814779916) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3244363) (lf 13624369291) (lf 13624369291)) (node (lf 31338833158153) (lf 95667712540696) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605092925651) (lf 1004393987374891044) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 90165322645540) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570453523) (lf 3473791) (lf 5570453523) (lf 5570453523)) (node (lf 131403384971431) (lf 8855256902879259574312) (lf 131403384971431) (lf 131403384971431)) (node (lf 189124053745748) (lf 14094426194) (lf 189124053745748) (lf 189124053745748)) (node (lf 2039929) (lf 15570108472) (lf 2039929) (lf 2039929))) (node (node (lf 87971199107208) (lf 864785697394393132) (lf 87971199107208) (lf 87971199107208)) (node (lf 32439015923739) (lf 8855401025763917086774) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 5460866824533992112136) (lf 1925283) (lf 1925283)) (lf 2105595))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9597689991) (lf 9597689991)) (node (lf 352291) (lf 7822176171160722800656) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 1062954524547579912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 8707628896098669903892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537246859) (lf 3277145) (lf 10537246859) (lf 10537246859)) (node (lf 127554691563656) (lf 9150449835259330035736) (lf 127554691563656) (lf 127554691563656)) (node (lf 5704933445) (lf 945860936114782244) (lf 5704933445) (lf 5704933445)) (node (lf 16443662547) (lf 11140530214) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046451145187332) (lf 963859940119330832) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16308953267) (lf 9150539916047970631720) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675210) (lf 122607492431922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 120959835799626) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 981884785264377910) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532061) (lf 9150512907644345892928) (lf 1532061) (lf 1532061)) (node (lf 16443580645) (lf 93467615510536) (lf 16443580645) (lf 16443580645)) (lf 8658067577)))) (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 121506572181645) (lf 13087801408) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 119860995244116) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 1062924286098440200) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740061028098951421958) (lf 3473719) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1368103) (lf 9150539902853831098384) (lf 1368103) (lf 1368103)) (node (lf 129757137682572) (lf 1062972117002059788) (lf 129757137682572) (lf 129757137682572)) (node (lf 1957999) (lf 8707754996888236507156) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 8633913990596238000266) (lf 94568469331996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330785941) (lf 14966669354) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114419) (lf 127554758180906) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910023) (lf 819744752848519196) (lf 1677910023) (lf 1677910023)) (node (lf 1499191) (lf 117659287601196) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 115455096930372) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658419804) (lf 891810587452407858) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 1564833) (lf 14362894422) (lf 1564833) (lf 1564833)) (node (lf 1459221260487139394) (lf 12818571320) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712016101) (lf 6567806579146423091212) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885787659) (lf 3227973) (lf 2885787659) (lf 2885787659)) (node (lf 6715398561535624495238) (lf 6420223625954293252120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434513) (lf 122605479165972) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 111061680865316) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 3506553) (lf 79724190736521) (lf 79724190736521)) (node (lf 130303739125901) (lf 6715389554328785485864) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038389123694614) (lf 1564728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 108863597101106) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 963862690173468712) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 7822257256844736544822) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 1062960569982378058) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980549869) (lf 1062977062656868408) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 11074084997) (lf 11074084997)) (node (lf 4362346521) (lf 7822104113566684741648) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 860285394489851912) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 1062926485121597452) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3211601) (lf 15944059559947) (lf 15944059559947)) (node (lf 10920940896786378440740) (lf 8855256894083166552088) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 133604958691475) (lf 11006631972) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541480) (lf 1098968476816965668) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161191059) (lf 92369916026920) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664260750) (lf 102265856147496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 15570821224) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 13556596804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 981879287706239020) (lf 6107144219) (lf 6107144219)) (node (lf 11585104751532957843482) (lf 138550679928886) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069)) (lf 2105535))) (node (node (node (lf 11208351879) (lf 3375405) (lf 11208351879) (lf 11208351879)) (node (lf 1400995) (lf 6715389541134645952528) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 738667311078342668) (lf 13893197963) (lf 13893197963)) (node (lf 13429788191944845590572) (lf 108861583835156) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537279629) (lf 3539291) (lf 10537279629) (lf 10537279629)) (node (lf 58827831877675) (lf 116558433779736) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327672045651) (lf 1062939679261450276) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 11140726822) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 1116982327450206224) (lf 10537312403) (lf 10537312403)) (node (lf 102816619585683) (lf 136350717116456) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 1004418177570586674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 14764703824) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237020685) (lf 1135007172595253302) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581229) (lf 9150539929242110165056) (lf 1581229) (lf 1581229)) (node (lf 16443547813) (lf 9127362568) (lf 16443547813) (lf 16443547813)) (lf 8658034753)))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 270363) (lf 981897979403911246) (lf 270363) (lf 270363)) (node (lf 1441222253865320504) (lf 9298276022413756923988) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 13282196226605860044900) (lf 81373255860236) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268778631) (lf 3506491) (lf 10268778631) (lf 10268778631)) (node (lf 56628540153895) (lf 131951059927056) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535523139655) (lf 1004392886789505044) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 91270471270436) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 3457393) (lf 11745222791) (lf 11745222791)) (node (lf 59926403964965) (lf 9150404801462079504412) (lf 59926403964965) (lf 59926403964965)) (node (lf 120960574963860) (lf 122606955462698) (lf 120960574963860) (lf 120960574963860)) (node (lf 139104933028069) (lf 8707664936990316838954) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893331) (lf 954870333855924252) (lf 10268893331) (lf 10268893331)) (node (lf 30239992635415) (lf 7822239238048180518958) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 129749620613188) (lf 778319) (lf 778319)) (node (lf 14020088513050675347548) (lf 9002956961756329164850) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 872488965) (lf 3326229) (lf 872488965) (lf 872488965)) (node (lf 1826971) (lf 16107724912) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 129755190755423) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145129) (lf 97865930522636) (lf 16175145129) (lf 16175145129))) (node (node (lf 5033517067) (lf 3162439) (lf 5033517067) (lf 5033517067)) (node (lf 8486322024707295297670) (lf 92369177608216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 184725470322704) (lf 1004413777510744084) (lf 184725470322704) (lf 184725470322704)) (node (lf 70926084186193) (lf 127554355527716) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 79724123619464) (lf 3375485) (lf 79724123619464) (lf 79724123619464)) (node (lf 15906218125) (lf 9150359772062875484200) (lf 15906218125) (lf 15906218125)) (node (lf 999917328870719638) (lf 1826884) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 129754318340146) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410057) (lf 11274838056) (lf 3825410057) (lf 3825410057)) (node (lf 66524279136297) (lf 8855301946572114755638) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 129749620613200) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 1098993765584617540) (lf 1056891) (lf 1056891)))) (node (node (node (lf 738671712145571973) (lf 3178789) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12953329821) (lf 9150269686876188377104) (lf 12953329821) (lf 12953329821)) (node (lf 1622152) (lf 891817738707189768) (lf 1622152) (lf 1622152)) (node (lf 16846250155) (lf 6567779561946705330196) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 3227987) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447402149) (lf 7822257240352062128152) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605361344659) (lf 105014366765092) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255348851) (lf 1098968476817063972) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161240211) (lf 734170311808974864) (lf 14161240211) (lf 14161240211)) (node (lf 32439284424723) (lf 8855301938875533361192) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961242) (lf 15839256684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 15570108484) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 1116987276527599660) (lf 10537361555) (lf 10537361555)) (node (lf 12550758555) (lf 113262180548666) (lf 12550758555) (lf 12550758555)) (node (lf 7047258149) (lf 8707529810309797806088) (lf 7047258149) (lf 7047258149)) (lf 2056383))) (node (node (node (lf 13356032135) (lf 3359023) (lf 13356032135) (lf 13356032135)) (node (lf 55528357437477) (lf 95667175669776) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 12818939916) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 127553281785876) (lf 16980484331) (lf 16980484331))) (node (node (lf 11611119757) (lf 3318163) (lf 11611119757) (lf 11611119757)) (node (lf 90068884532266470469812234) (lf 117657945423896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 1004396186532397094) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 134151559610406) (lf 2007157) (lf 2007157))) (node (node (lf 10537345173) (lf 878294296514854936) (lf 10537345173) (lf 10537345173)) (node (lf 8929061901273685835922) (lf 7822203208151649861676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 6375899192) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 120960372670546) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164982626875817996) (lf 981886984287633466) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980123805) (lf 131954281152576) (lf 16980123805) (lf 16980123805)) (node (lf 7047274535) (lf 120955406614536) (lf 7047274535) (lf 7047274535)) (lf 17249018097)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 778267) (lf 1135020366734786638) (lf 778267) (lf 778267)) (node (lf 140750441922720) (lf 138552827412566) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860028456) (lf 6272631652368769122316) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11342520453) (lf 3408193) (lf 11342520453) (lf 11342520453)) (node (lf 100617059377319) (lf 6715317487938654404632) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 12819005460) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 765702100364902436) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3178869) (lf 1187857) (lf 1187857)) (node (lf 1351139264859291684) (lf 113260167282716) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1761367) (lf 990885382885965866) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 1062942977796014122) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159251) (lf 1080953531236483100) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 105564793733166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 945864779774967878) (lf 843877) (lf 843877)) (node (lf 16980599021) (lf 127550328700984) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 1409392645) (lf 1409392645)) (node (lf 1564815) (lf 16913031292) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 1004384089891045384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 111060070252556) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3293511) (lf 13624254603) (lf 13624254603)) (node (lf 57727112241189) (lf 6715389545532692463640) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438002440724053245970) (lf 1044916484390510612) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323209296) (lf 7305712384087305895972) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 11142328850567594852390) (lf 6863008542915004121128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120885333) (lf 14966931530) (lf 8120885333) (lf 8120885333)) (node (lf 16577781975) (lf 13556596792) (lf 16577781975) (lf 16577781975))) (node (node (lf 720660063086346376) (lf 1116999921246863400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524816023577) (lf 116560447045686) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 1098993770618060882) (lf 1892547) (lf 1892547)) (node (lf 1007711) (lf 8117513257211776352326) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 4764803079) (lf 4764803079)) (node (lf 864779649611399312) (lf 85771570872336) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1900680) (lf 105012487913480) (lf 1900680) (lf 1900680)) (node (lf 68727060930667) (lf 747678906567671828) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652997286160605188) (lf 3408215) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 127554691580068) (lf 7822284261949826400280) (lf 127554691580068) (lf 127554691580068)) (node (lf 8929206032956583854226) (lf 1004411579561197604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 6567806593440074252326) (lf 8255332403) (lf 8255332403))) (node (node (lf 46731190542357) (lf 819744752043212816) (lf 46731190542357) (lf 46731190542357)) (node (lf 11289920813158002606098) (lf 113260972589096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139091) (lf 16375513183) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754200477940) (lf 120959567364166) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698111123) (lf 13087653934) (lf 14698111123) (lf 14698111123)) (node (lf 12953542829) (lf 119859250413626) (lf 12953542829) (lf 12953542829)) (node (lf 7852564549) (lf 738665111048454152) (lf 7852564549) (lf 7852564549)) (lf 1958111))) (node (node (node (lf 22541129293831) (lf 3506479) (lf 22541129293831) (lf 22541129293831)) (node (lf 10773348921001831055364) (lf 100065222246416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 122604942196748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 7748434233061047418900) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301739535) (lf 3309923) (lf 5301739535) (lf 5301739535)) (node (lf 129204227498123) (lf 136349643374616) (lf 129204227498123) (lf 129204227498123)) (node (lf 7852433477) (lf 122606687027238) (lf 7852433477) (lf 7852433477)) (node (lf 68727329300565) (lf 1062940778772758566) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14295441557) (lf 837759151089598488) (lf 14295441557) (lf 14295441557)) (node (lf 12013838485) (lf 100067101294636) (lf 12013838485) (lf 12013838485)) (node (lf 14832853205) (lf 122609103093816) (lf 14832853205) (lf 14832853205)) (node (lf 16846250203) (lf 134155183489116) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361549) (lf 1116999922454822970) (lf 10537361549) (lf 10537361549)) (node (lf 16979959965) (lf 9298276011418640646208) (lf 16979959965) (lf 16979959965)) (node (lf 16577798375) (lf 7305712368694143107080) (lf 16577798375) (lf 16577798375)) (lf 3162371))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 90117) (lf 90117)) (node (lf 10805813389) (lf 12885426211) (lf 10805813389) (lf 10805813389)) (node (lf 516143) (lf 136353267253326) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 1062924286098341896) (lf 16577781959) (lf 16577781959))) (node (node (lf 9739988966106397196292) (lf 3326259) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 113259361976336) (lf 11611185285) (lf 11611185285)) (node (lf 15839494346) (lf 945832893937762316) (lf 15839494346) (lf 15839494346)) (node (lf 15906676909) (lf 1098959680723943444) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 3260777) (lf 5301985295) (lf 5301985295)) (node (lf 6862972516324592599178) (lf 7084306414808068325404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045589) (lf 1044957720237375526) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 108863060230186) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7822122132367603810436) (lf 1134996726496591896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2007189) (lf 9150449846254446313516) (lf 2007189) (lf 2007189)) (node (lf 16980353237) (lf 134155384815672) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084845) (lf 891810587452309554) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1204363) (lf 3457297) (lf 1204363) (lf 1204363)) (node (lf 1319067) (lf 14228676692) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 138554572243056) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 91268860657676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360903) (lf 9150287705672744402968) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998050958) (lf 105013293023252) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 11006312484) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512728588) (lf 3252619) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 130303739125925) (lf 131951865233436) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426781003847) (lf 12819251250) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513108) (lf 9003074050948594499626) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7896026202252887867526) (lf 837761900606865448) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974220161174) (lf 131953073193006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942183) (lf 1099000917913403462) (lf 942183) (lf 942183)) (node (lf 17249050861) (lf 1062964968028782648) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (node (lf 2214830097) (lf 6715299469142098378768) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 860280996443275272) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 7305712370893166362636) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3293515) (lf 13624500363) (lf 13624500363)) (node (lf 57728185999397) (lf 7084369463003828371480) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211795902611) (lf 765702102982148132) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837160) (lf 945846087204667428) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971407) (lf 9150404808059149271080) (lf 131403384971407) (lf 131403384971407)) (node (lf 189121772027928) (lf 14966997074) (lf 189121772027928) (lf 189121772027928)) (node (lf 8121147509) (lf 15838576696) (lf 8121147509) (lf 8121147509))) (node (node (lf 87971199090824) (lf 927836092177694764) (lf 87971199090824) (lf 87971199090824)) (node (lf 67623924949035) (lf 119858981978166) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 76974940848136) (lf 1990851) (lf 1990851)) (lf 2105591))) (node (node (node (lf 10134560903) (lf 3424553) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 92368640737296) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 1062924286098661384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 97866467393556) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11610988683) (lf 3391835) (lf 11610988683) (lf 11610988683)) (node (lf 1400875) (lf 9298023787849274884120) (lf 1400875) (lf 1400875)) (node (lf 7852433491) (lf 1004418176631062564) (lf 7852433491) (lf 7852433491)) (node (lf 16443662515) (lf 11140628518) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657363) (lf 981874338628845584) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824083) (lf 117659019165736) (lf 12550824083) (lf 12550824083)) (node (lf 8191345281055680184474) (lf 1004411580500721714) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 127556905664586) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 12215148598) (lf 1286173) (lf 1286173)) (node (lf 2072763) (lf 7896161332227578953792) (lf 2072763) (lf 2072763)) (node (lf 15638241445) (lf 765686707202113544) (lf 15638241445) (lf 15638241445)) (lf 8658067569)))) (node (node (node (node (lf 155655) (lf 3178761) (lf 155655) (lf 155655)) (node (lf 14832345237) (lf 1116998271643877440) (lf 14832345237) (lf 14832345237)) (node (lf 1564847) (lf 131955623329876) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 1098953083654275080) (lf 1908841) (lf 1908841))) (node (node (lf 9740061028098951421956) (lf 3277113) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 30239724216359) (lf 117657408552976) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682572) (lf 1099000914021089292) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584211023) (lf 8117513229723985657876) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3285391) (lf 13892722831) (lf 13892722831)) (node (lf 8633913991695749628042) (lf 95667980976156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470319253) (lf 801734198536060970) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 129753781469226) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796967) (lf 131952938975276) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 122609640030276) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619436) (lf 945853783786160178) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 1826977) (lf 14631067738) (lf 1826977) (lf 1826977)) (node (lf 1459212463387459588) (lf 122608834625599) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638241449) (lf 765688906225369100) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033271307) (lf 3260741) (lf 5033271307) (lf 5033271307)) (node (lf 8486322024707362447522) (lf 6715371531134182948888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 184725470322766) (lf 891794096455729172) (lf 184725470322766) (lf 184725470322766)) (node (lf 62129856946257) (lf 11006509092) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88520417976457) (lf 3539321) (lf 88520417976457) (lf 88520417976457)) (node (lf 11611185293) (lf 7084324435803647606824) (lf 11611185293) (lf 11611185293)) (node (lf 135804116164807) (lf 1826872) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 11946033202) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893641) (lf 981877088682983464) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558553) (lf 102266795671606) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 1062972121162809418) (lf 1892581) (lf 1892581)) (node (lf 16980549853) (lf 1099008059235991608) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 10000375941) (lf 10000375941)) (node (lf 4362346513) (lf 7895891089861657165840) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 1004400582565707784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 1098955282677432332) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582155) (lf 3244369) (lf 24740152582155) (lf 24740152582155)) (node (lf 10920940896786378440712) (lf 9150404799263056248856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605361377491) (lf 14966620196) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663525096) (lf 945846087204765732) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013723795) (lf 94568939282476) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176664227982) (lf 9150422822457658785832) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278219) (lf 15570108511) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121131065) (lf 655428) (lf 8121131065) (lf 8121131065))) (node (node (lf 3959644179) (lf 11544059948) (lf 3959644179) (lf 3959644179)) (node (lf 12550824107) (lf 9150666024534118629430) (lf 12550824107) (lf 12550824107)) (node (lf 7315726437) (lf 666607515399782408) (lf 7315726437) (lf 7315726437)) (lf 2056439))) (node (node (node (lf 13355835527) (lf 3391789) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 7084324422609508073488) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 1004392886252634124) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314358828) (lf 111060607123476) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11611021453) (lf 3244381) (lf 11611021453) (lf 11611021453)) (node (lf 32438747488267) (lf 8855392002071987912728) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995624981) (lf 1062972118612672548) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 120957419880486) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670547) (lf 1134996725959720976) (lf 117108525670547) (lf 117108525670547)) (node (lf 133603213631667) (lf 138549740404776) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 1044932977064927282) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 15570108496) (lf 8255135803) (lf 8255135803))) (node (node (lf 10477894764999764770828) (lf 864793393975787578) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581213) (lf 117660629778496) (lf 1581213) (lf 1581213)) (node (lf 1099008067021611172) (lf 108860778528776) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 8657969217)))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 1138821) (lf 1138821)) (node (lf 270351) (lf 13825761358) (lf 270351) (lf 270351)) (node (lf 11806492703664705568800) (lf 119861129461846) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040680) (lf 666609714423037964) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11342520455) (lf 3522875) (lf 11342520455) (lf 11342520455)) (node (lf 88859811084653856798556166) (lf 136349106503696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 1004393986301149204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 747687703466000420) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 3482023) (lf 13892706439) (lf 13892706439)) (node (lf 59926403964941) (lf 102265050841116) (lf 59926403964941) (lf 59926403964941)) (node (lf 134154714497172) (lf 93464864260138) (lf 134154714497172) (lf 134154714497172)) (node (lf 139104933028053) (lf 9002812842170206535722) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10268893319) (lf 981874339434151964) (lf 10268893319) (lf 10268893319)) (node (lf 65424633258023) (lf 100067235512366) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 134153237332036) (lf 1827035) (lf 1827035)) (node (lf 14020102025498824900700) (lf 108856349327416) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 1409359877) (lf 1409359877)) (node (lf 1237135) (lf 16644333688) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 630578720997998600) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 9395699724) (lf 16712016041) (lf 16712016041))) (node (node (lf 9597722763) (lf 3211591) (lf 9597722763) (lf 9597722763)) (node (lf 1384489) (lf 8855193843688383250456) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 945837291984273428) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 129753378816036) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 87970662170764) (lf 3391869) (lf 87970662170764) (lf 87970662170764)) (node (lf 1062944631225090188) (lf 9297933724652820332584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568553951382) (lf 13289119814) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 134152364916786) (lf 16712130743) (lf 16712130743))) (node (node (lf 84626873552489231146975240) (lf 13087604776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 9150449851752004452406) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 134155384815696) (lf 1876131) (lf 1876131)) (node (lf 1056879) (lf 1062977062656868420) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1105927) (lf 3195173) (lf 1105927) (lf 1105927)) (node (lf 10805780625) (lf 9297843639466133225488) (lf 10805780625) (lf 10805780625)) (node (lf 15570878600) (lf 1004411577682149384) (lf 15570878600) (lf 15570878600)) (node (lf 15772246187) (lf 738671706507608084) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957888517) (lf 3277139) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104447402121) (lf 102264782405656) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056162730178) (lf 122606552809508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 9003056033251550101540) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 14161436819) (lf 14161436819)) (node (lf 63225878437907) (lf 9150449844055423057960) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357895706) (lf 15838576735) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 15838576708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 1135001675037114412) (lf 10537361547) (lf 10537361547)) (node (lf 16845856939) (lf 8043735281518988918842) (lf 16845856939) (lf 16845856939)) (node (lf 7852630117) (lf 90169080578056) (lf 7852630117) (lf 7852630117)) (lf 2023663))) (node (node (node (lf 7305658333200028598407) (lf 3408175) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10773096719422698307588) (lf 9297942718657935556624) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410416439435) (lf 14966423564) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127639725) (lf 129752305074196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 9150548914451132366872) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241820741) (lf 12819152934) (lf 6241820741) (lf 6241820741)) (node (lf 68727597867123) (lf 9002812839971183280166) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117108525703317) (lf 774708756306296856) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466533) (lf 95669054717996) (lf 1466533) (lf 1466533)) (node (lf 68725718556701) (lf 14965833784) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 129756465823826) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 12483584058) (lf 86322065875085) (lf 86322065875085)) (node (lf 1417373) (lf 136352327729216) (lf 1417373) (lf 1417373)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663)) (lf 17249018049)))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 1138823) (lf 1138823)) (node (lf 778263) (lf 963886881576763476) (lf 778263) (lf 778263)) (node (lf 565315) (lf 131956025983066) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 90169349013516) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92919001391241) (lf 3440961) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218610196615) (lf 7084252369413516525592) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 9932890132) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 765702101170208804) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361898509) (lf 3195253) (lf 44531361898509) (lf 44531361898509)) (node (lf 1351139264859291660) (lf 116558702215196) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 5839151175) (lf 1044928579018416170) (lf 5839151175) (lf 5839151175)) (node (lf 16712114389) (lf 1098971775351849002) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642899) (lf 1116982328255512604) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 113261375242286) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 1004418178912763974) (lf 876645) (lf 876645)) (node (lf 16980599005) (lf 129749620391992) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 2483134469) (lf 2483134469)) (node (lf 1826959) (lf 1135043458626453624) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 860277697908342792) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 9395896332) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 31338833174537) (lf 7084324427007554584600) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020455122562727954) (lf 1062930883168428052) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132188991568) (lf 7748434241857140441124) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 11142328850567594852366) (lf 7084369471799921393704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5839167513) (lf 1564752) (lf 5839167513) (lf 5839167513)) (node (lf 16577781943) (lf 655416) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 1134999476013858856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524279021593) (lf 8855392018564662329398) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 1099000918718709842) (lf 1892515) (lf 1892515)) (node (lf 974959) (lf 9003002015344788996178) (lf 974959) (lf 974959)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 2617368583) (lf 2617368583)) (node (lf 1335331) (lf 6346436645261274316816) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 945860934235734024) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 8707610881700160389140) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321394720907) (lf 3424599) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044928033423917192) (lf 7896071238244798824472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206034056095482002) (lf 909817291058266148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 765703199876530214) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187346) (lf 837759150552727568) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11289920815357025861650) (lf 8855364989270316662824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439131) (lf 16376389748) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905708437736) (lf 127556637229126) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 12953542813) (lf 9150566947541339553850) (lf 12953542813) (lf 12953542813)) (node (lf 7852564517) (lf 8707601867903835865096) (lf 7852564517) (lf 7852564517)) (lf 1958079))) (node (node (node (lf 13745036271621) (lf 3162419) (lf 13745036271621) (lf 13745036271621)) (node (lf 10773348923200854310916) (lf 9150404794865009737744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906611403) (lf 76972189843468) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 81368424316948) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154239499) (lf 3342691) (lf 3154239499) (lf 3154239499)) (node (lf 102816082649227) (lf 138548666662936) (lf 102816082649227) (lf 102816082649227)) (node (lf 5704818709) (lf 122606687125542) (lf 5704818709) (lf 5704818709)) (node (lf 112434676557187077582389332) (lf 1098969576328593446) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537312389) (lf 878307490654584856) (lf 10537312389) (lf 10537312389)) (node (lf 16443138213) (lf 9150404810258172526636) (lf 16443138213) (lf 16443138213)) (node (lf 139103053766869) (lf 6375997496) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250171) (lf 129757942218856) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 1135009371618508858) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671697289372) (lf 116562057658446) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15638257863) (lf 7748434226463977652232) (lf 15638257863) (lf 15638257863)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 121506840682637) (lf 12886237248) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581247) (lf 138552290541646) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 1098953083654176776) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740061023700435124228) (lf 3359031) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15369347237) (lf 7896161305839299887120) (lf 15369347237) (lf 15369347237)) (node (lf 14765605004) (lf 1004418175020449804) (lf 14765605004) (lf 14765605004)) (node (lf 16980484269) (lf 945837291111743508) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 3309929) (lf 9731956875) (lf 9731956875)) (node (lf 8633913991695816810658) (lf 92369446043676) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135043605) (lf 1099000915765919782) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 11409162282) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 756694358065217564) (lf 1237015) (lf 1237015)) (node (lf 16443023509) (lf 113261241024556) (lf 16443023509) (lf 16443023509)) (node (lf 14832803997) (lf 122608834625604) (lf 14832803997) (lf 14832803997)) (node (lf 70926889558125) (lf 945853783786061874) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335435) (lf 3490065) (lf 1335435) (lf 1335435)) (node (lf 1319063) (lf 1080980469741125716) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 138555109113976) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 747674507715854348) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 3178821) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 9297861658262689251352) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998018190) (lf 81370236256276) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 11006410788) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728584) (lf 3408249) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11611234445) (lf 136349911810076) (lf 11611234445) (lf 11611234445)) (node (lf 65426781003799) (lf 14966734898) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 11945836594) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 864783498371137576) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 136351119769646) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942187) (lf 1004418179181199434) (lf 942187) (lf 942187)) (node (lf 17249050845) (lf 1098993765584617528) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 9463472261) (lf 9463472261)) (node (lf 4362346525) (lf 6862873421732043227152) (lf 4362346525) (lf 4362346525)) (node (lf 14430036103) (lf 12818907144) (lf 14430036103) (lf 14430036103)) (node (lf 16846266603) (lf 7748434228663000907788) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 7822239225953552613400) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361361107) (lf 1004396186398179364) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124990184) (lf 1044925280483213348) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 855780147877691534) (lf 9297978760649094119464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549304248285167640) (lf 14764728412) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 66528440295481) (lf 16375513144) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 954857689941966892) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 131953610063926) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990819) (lf 630578718380752904) (lf 1990819) (lf 1990819)) (lf 2105583))) (node (node (node (lf 11208302727) (lf 3162411) (lf 11208302727) (lf 11208302727)) (node (lf 1351843) (lf 9150341744470226436112) (lf 1351843) (lf 1351843)) (node (lf 14698537163) (lf 1098983321566609416) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 9932570644) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720901) (lf 3440987) (lf 86321394720901) (lf 86321394720901)) (node (lf 32438747504683) (lf 113259898847256) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704933397) (lf 990882084351082532) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 108862791794726) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876947) (lf 10939924496) (lf 10268876947) (lf 10268876947)) (node (lf 16308986035) (lf 119858042454056) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 1004413779524010034) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 134153975529546) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 13087719478) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980074669) (lf 116561118134336) (lf 16980074669) (lf 16980074669)) (node (lf 16443613413) (lf 97865662087176) (lf 16443613413) (lf 16443613413)) (lf 8658067521)))) (node (node (node (node (lf 155659) (lf 3211529) (lf 155659) (lf 155659)) (node (lf 14832345229) (lf 1116999922857476160) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 136353669906516) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 9003074032256896827400) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92918464454791) (lf 3359035) (lf 92918464454791) (lf 92918464454791)) (node (lf 56628003282983) (lf 9150548910053085855760) (lf 56628003282983) (lf 56628003282983)) (node (lf 15839494284) (lf 860277698713649172) (lf 15839494284) (lf 15839494284)) (node (lf 7584210991) (lf 9003074038853966594068) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3375473) (lf 11745222795) (lf 11745222795)) (node (lf 1417261) (lf 7084369465202851627036) (lf 1417261) (lf 1417261)) (node (lf 134705007206549) (lf 1004400584847409194) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549875) (lf 134151828045866) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838675991) (lf 864780749122306076) (lf 5838675991) (lf 5838675991)) (node (lf 31339772796951) (lf 136350985551916) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 120952655151172) (lf 778331) (lf 778331)) (node (lf 14020102025499227619420) (lf 1098976173398458418) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269911) (lf 14631329882) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 122609103093823) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081641) (lf 765688907030675468) (lf 16712081641) (lf 16712081641))) (node (node (lf 2885804043) (lf 3293509) (lf 2885804043) (lf 2885804043)) (node (lf 8486285992611741450374) (lf 7084306412609045069848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184723389923344) (lf 1004411578487455764) (lf 184723389923344) (lf 184723389923344)) (node (lf 70926084186217) (lf 115459727441956) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 720655664502898824) (lf 3187075) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15906218149) (lf 7822194198753371848744) (lf 15906218149) (lf 15906218149)) (node (lf 118211661586583) (lf 1564740) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 115460666966066) (lf 16712130803) (lf 16712130803))) (node (node (lf 3825410069) (lf 11274616867) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023607) (lf 7822284278442500816950) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1099000918181838922) (lf 1925349) (lf 1925349)) (node (lf 16980484317) (lf 1098987168514752580) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 11074117765) (lf 11074117765)) (node (lf 10805813401) (lf 83572547584016) (lf 10805813401) (lf 10805813401)) (node (lf 15637995657) (lf 105012487716872) (lf 15637995657) (lf 15637995657)) (node (lf 16040943787) (lf 1062926485121695756) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3293521) (lf 15944059559941) (lf 15944059559941)) (node (lf 10920940896786378424328) (lf 9297978751853001097240) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 120410953375891) (lf 860285396368900132) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 1044925280483311652) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 119857706909763) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 7822284270745919422504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626206978123) (lf 15571083368) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121032761) (lf 14093533252) (lf 8121032761) (lf 8121032761))) (node (node (lf 3959644171) (lf 13087637548) (lf 3959644171) (lf 3959644171)) (node (lf 12550824091) (lf 105565599039546) (lf 12550824091) (lf 12550824091)) (node (lf 7852597349) (lf 666607516205088776) (lf 7852597349) (lf 7852597349)) (lf 2056431))) (node (node (node (lf 11208417415) (lf 3457325) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 94567664025616) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 765688908842614796) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091627) (lf 9932767252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246853) (lf 3277149) (lf 10537246853) (lf 10537246853)) (node (lf 58827831894059) (lf 9150539907251877609496) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158341) (lf 1099000915631702052) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 127554489745446) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408787) (lf 734172511369134104) (lf 14295408787) (lf 14295408787)) (node (lf 133602945163411) (lf 9150666016837537234984) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605909) (lf 1062947375842844722) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 15838576720) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 954865386523361338) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2072769) (lf 9150548936441364922432) (lf 2072769) (lf 2072769)) (node (lf 1892455) (lf 111059801817096) (lf 1892455) (lf 1892455)) (lf 17249050873)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 778273) (lf 13826023502) (lf 778273) (lf 778273)) (node (lf 1441222253865320480) (lf 131955757547606) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196222757368004648) (lf 666609715228344332) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731907717) (lf 3350935) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120682653817520134) (lf 138548129792016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 765693306889125908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 8707610890496253411364) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 3506545) (lf 13892968591) (lf 13892968591)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364884) (lf 909820589593149482) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980582645) (lf 93463052222506) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282175639) (lf 10940022812) (lf 12282175639) (lf 12282175639)) (node (lf 65424633159703) (lf 7822257252446690033710) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827031) (lf 134155384815684) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 115454224400440) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 2483101701) (lf 2483101701)) (node (lf 1564823) (lf 16644595832) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 860268901815189512) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150666052579048063144) (lf 9395798028) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403029131) (lf 3227975) (lf 10403029131) (lf 10403029131)) (node (lf 31338833174565) (lf 9150341748868272947224) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618231379) (lf 1004418175557320724) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577312605488510992464) (lf 134151425392676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 87970662170760) (lf 3416479) (lf 87970662170760) (lf 87970662170760)) (node (lf 1433647) (lf 95668786282536) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 14966898758) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 557112) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 1080956280485314600) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 9298023804341949300790) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 1062964968028889170) (lf 1925351) (lf 1925351)) (node (lf 1056863) (lf 1099005860212703300) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 1543577607) (lf 1543577607)) (node (lf 12953329817) (lf 6420169578360718196752) (lf 12953329817) (lf 12953329817)) (node (lf 15570878600) (lf 909832137216704520) (lf 15570878600) (lf 15570878600)) (node (lf 9224444023324234301610) (lf 738671707312914452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652990688889487364) (lf 3293523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 128104447385737) (lf 9150422813661565763608) (lf 128104447385737) (lf 128104447385737)) (node (lf 8043744303020015894674) (lf 90166329376804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 9003074047650059616292) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 756694357259911184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289668611578869858322) (lf 9298023796645367906344) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825607806998102042) (lf 15839518828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410315284712) (lf 16375513156) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698127515) (lf 954858789453594670) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 116560715481146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 738665109437841416) (lf 7315693637) (lf 7315693637)) (lf 2023647))) (node (node (node (lf 1122313) (lf 3440943) (lf 1122313) (lf 1122313)) (node (lf 10773348923201055662114) (lf 7084369458605781860368) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129206509461643) (lf 1004400582834143244) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726061) (lf 134150351650836) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 96218878664843) (lf 119856968712216) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852499029) (lf 14966636582) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867109) (lf 91264028966950) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268876933) (lf 878296495538143256) (lf 10268876933) (lf 10268876933)) (node (lf 1466517) (lf 7084369473998944649260) (lf 1466517) (lf 1466517)) (node (lf 1567320846287716436) (lf 122608834625592) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16846315739) (lf 134154512400466) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361557) (lf 13087752250) (lf 10537361557) (lf 10537361557)) (node (lf 2072749) (lf 138551351017536) (lf 2072749) (lf 2072749)) (node (lf 108203214782563847118569510) (lf 129751499767816) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 17248952513)))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 1204359) (lf 1204359)) (node (lf 516111) (lf 14227767331) (lf 516111) (lf 516111)) (node (lf 581699) (lf 136354072559706) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 738667308461096972) (lf 16175145191) (lf 16175145191))) (node (node (lf 10268844169) (lf 3473729) (lf 10268844169) (lf 10268844169)) (node (lf 127005338443943) (lf 7822122132363240767512) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532684431) (lf 14966489108) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 7453250307880231714852) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898505) (lf 3277173) (lf 44531361898505) (lf 44531361898505)) (node (lf 1351139264859242508) (lf 9150539909450900865052) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5839151127) (lf 1062942977796333610) (lf 5839151127) (lf 5839151127)) (node (lf 16980549861) (lf 909820588183814186) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 1134996726765027356) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 116559910174766) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 990900776048754758) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 134148203774008) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 6198790635077291409424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 738665112055087112) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 127552744914956) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3162443) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999399) (lf 94568200896536) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222074355730) (lf 1062972117538930708) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 9002812838871671652388) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 11142328850567594819598) (lf 7822239234749645635624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120885273) (lf 778320) (lf 8120885273) (lf 8120885273)) (node (lf 16577650871) (lf 14093533240) (lf 16577650871) (lf 16577650871))) (node (node (lf 87971199107220) (lf 819749701120606252) (lf 87971199107220) (lf 87971199107220)) (node (lf 11511308765289750265880) (lf 9150539923744552026166) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990891) (lf 1062977062656868447) (lf 1990891) (lf 1990891)) (node (lf 909407) (lf 9003074072938827055186) (lf 909407) (lf 909407)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 4764852231) (lf 4764852231)) (node (lf 303139) (lf 6715371526736136437776) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 945830694914506760) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 93468420816916) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95117487743115) (lf 3211609) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044928033423917192) (lf 105563317338136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1744981) (lf 1004413778584485924) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 8707628905994274553894) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981044251920580612) (lf 864780748316999696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 116559507521576) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 105015306289202) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754200477928) (lf 129755660517446) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14698111115) (lf 864791194952532022) (lf 14698111115) (lf 14698111115)) (node (lf 16980123835) (lf 138550948364346) (lf 16980123835) (lf 16980123835)) (node (lf 6778560549) (lf 91268592222216) (lf 6778560549) (lf 6778560549)) (lf 9445859000902036996286))) (node (node (node (lf 22541129293829) (lf 3195187) (lf 22541129293829) (lf 22541129293829)) (node (lf 11611218085) (lf 7822284257551779889168) (lf 11611218085) (lf 11611218085)) (node (lf 14832722061) (lf 909804096918732812) (lf 14832722061) (lf 14832722061)) (node (lf 139104396091565) (lf 81369229623316) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301723147) (lf 3424615) (lf 5301723147) (lf 5301723147)) (node (lf 129205167055019) (lf 9150666008041444212760) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852433429) (lf 1004411579695415334) (lf 7852433429) (lf 7852433429)) (node (lf 13724936103172250681428) (lf 97867943788586) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 117108525670533) (lf 10939990040) (lf 117108525670533) (lf 117108525670533)) (node (lf 16443138197) (lf 7822284272944942678060) (lf 16443138197) (lf 16443138197)) (node (lf 16980353243) (lf 129749620351032) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 134155988795496) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 927847087293972544) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 117661569302606) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 8707664918298619166728) (lf 15638257831) (lf 15638257831)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 10537312397) (lf 12885450816) (lf 10537312397) (lf 10537312397)) (node (lf 1564859) (lf 117661971955796) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 74772159954952) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740061028098481635332) (lf 3424567) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412490009117514285188) (lf 116557896908816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15839346828) (lf 1062926485121916940) (lf 15839346828) (lf 15839346828)) (node (lf 9298240007368016167084) (lf 1044916484390289428) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956871) (lf 3178861) (lf 9731956871) (lf 9731956871)) (node (lf 8633859947400709554314) (lf 9150341751067296202780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206611) (lf 12819185706) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 120957688315946) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1677910035) (lf 774708756574732316) (lf 1677910035) (lf 1677910035)) (node (lf 134152365310100) (lf 116559775957036) (lf 134152365310100) (lf 134152365310100)) (node (lf 16980353181) (lf 111057050353732) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 1062947375842525234) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597579) (lf 3522833) (lf 1597579) (lf 1597579)) (node (lf 1319055) (lf 14362632278) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 9298276037806919712880) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 93467883945996) (lf 16175145189) (lf 16175145189))) (node (node (lf 1006739467) (lf 3195205) (lf 1006739467) (lf 1006739467)) (node (lf 127005338427527) (lf 6346436649659320827928) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092016033906830) (lf 81370236354580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 108862657576996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512712200) (lf 3449251) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 15906218155) (lf 138548935098396) (lf 15906218155) (lf 15906218155)) (node (lf 65426780905495) (lf 516152) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 11945934898) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 878307491728326696) (lf 3825410071) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942115) (lf 1044946171204460618) (lf 942115) (lf 942115)) (node (lf 139104664527069) (lf 1098999263142838328) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 10000343173) (lf 10000343173)) (node (lf 2214797329) (lf 7084234350616960499728) (lf 2214797329) (lf 2214797329)) (node (lf 15503777927) (lf 14966390792) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 76970377805836) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3490127) (lf 1155085) (lf 1155085)) (node (lf 57728185999369) (lf 100065759117336) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410819158163) (lf 12819136548) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541484) (lf 1062939679261130788) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013707411) (lf 89619861889040) (lf 12013707411) (lf 12013707411)) (node (lf 1071961176664260774) (lf 7084387486198430908456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 189124053729304) (lf 14967079004) (lf 189124053729304) (lf 189124053729304)) (node (lf 8121131113) (lf 13288128580) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959660571) (lf 963864889196724268) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909018) (lf 136351656640566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8929278100447367282850) (lf 6051198663690790535176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2105567))) (node (node (node (lf 13355786375) (lf 3309867) (lf 13355786375) (lf 13355786375)) (node (lf 1368227) (lf 6420241635954756255760) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 1099000913752653832) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314407980) (lf 9932668948) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731940485) (lf 3490139) (lf 9731940485) (lf 9731940485)) (node (lf 32438613270539) (lf 9150512885654113337368) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132995625029) (lf 1044925280483532836) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 111061815083046) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 13087408144) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308920467) (lf 131952670539816) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029609626) (lf 122607492530226) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332443) (lf 14093533264) (lf 8255332443) (lf 8255332443))) (node (node (lf 18143888187405) (lf 1116999922186387510) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980074653) (lf 8855392024062220468288) (lf 16980074653) (lf 16980074653)) (node (lf 15906676901) (lf 9127264264) (lf 15906676901) (lf 15906676901)) (lf 8658034801)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117288054694580748428) (lf 1135012670153392192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441187619047669792) (lf 138552693194836) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66528037642281) (lf 6051198665889813790732) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731907719) (lf 3391803) (lf 9731907719) (lf 9731907719)) (node (lf 30239321546759) (lf 119856431841296) (lf 30239321546759) (lf 30239321546759)) (node (lf 1695823) (lf 738671709124853780) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 6272640672762163413028) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892706443) (lf 3408241) (lf 13892706443) (lf 13892706443)) (node (lf 24741897609229) (lf 100066027552796) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184283858) (lf 93464864161834) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443662549) (lf 801734195918815274) (lf 16443662549) (lf 16443662549))) (node (node (lf 5838921751) (lf 927831143905607708) (lf 5838921751) (lf 5838921751)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 778327) (lf 127550328922180) (lf 778327) (lf 778327)) (node (lf 14020102025499227553884) (lf 9002902918560800620594) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1089541) (lf 3293461) (lf 1089541) (lf 1089541)) (node (lf 1269903) (lf 16107462768) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 120959097626716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803241) (lf 8707628891700623392780) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885902347) (lf 3342661) (lf 2885902347) (lf 2885902347)) (node (lf 8486322021408760414342) (lf 7822176175558769311768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513271052884099088) (lf 909808494965243924) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129722695761) (lf 120957285662756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 3219847) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 130303739076749) (lf 94569274638376) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951430) (lf 778308) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130791) (lf 127555295051826) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475609) (lf 11275624488) (lf 3825475609) (lf 3825475609)) (node (lf 31339772715033) (lf 105565330604086) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990885) (lf 122609640030288) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 990907372917112900) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 11074183301) (lf 11074183301)) (node (lf 10805813393) (lf 8855121781696298680336) (lf 10805813393) (lf 10805813393)) (node (lf 1900742) (lf 122604673859592) (lf 1900742) (lf 1900742)) (node (lf 16846250187) (lf 90169885884436) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740152582149) (lf 3162451) (lf 24740152582149) (lf 24740152582149)) (node (lf 92919941079177) (lf 7084387477402337886232) (lf 92919941079177) (lf 92919941079177)) (node (lf 133605092909203) (lf 1004400584444756004) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986913395) (lf 1062939679261229092) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013756563) (lf 1335363) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 105564391079976) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 15838576703) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955258445950943288) (lf 14764703812) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 1080958479508570156) (lf 6107389979) (lf 6107389979)) (node (lf 16845856947) (lf 9150449853951027707962) (lf 16845856947) (lf 16845856947)) (node (lf 7047258181) (lf 666607517010395144) (lf 7047258181) (lf 7047258181)) (lf 2056415))) (node (node (node (lf 13355901063) (lf 3506477) (lf 13355901063) (lf 13355901063)) (node (lf 24741763391493) (lf 9150359758868735950864) (lf 24741763391493) (lf 24741763391493)) (node (lf 15772246155) (lf 1004396184787566604) (lf 15772246155) (lf 15772246155)) (node (lf 16175177963) (lf 120956211920916) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988677) (lf 3342685) (lf 11610988677) (lf 11610988677)) (node (lf 90068884478223274941366282) (lf 9298113859841822457880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 765703202493775910) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 129753513033766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 756694357796782104) (lf 86321931657349) (lf 86321931657349)) (node (lf 133603213598867) (lf 9298275998224501112872) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 1062972119552196658) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 16375513168) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875818004) (lf 963872585778118714) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953428125) (lf 119859653066816) (lf 12953428125) (lf 12953428125)) (node (lf 7047274567) (lf 9127460872) (lf 7047274567) (lf 7047274567)) (lf 17249050865)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 221199) (lf 1080977167783411747) (lf 221199) (lf 221199)) (node (lf 17248559265) (lf 136353804124246) (lf 17248559265) (lf 17248559265)) (node (lf 13282196226605860044840) (lf 8707529812508821061644) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10268778629) (lf 3375425) (lf 10268778629) (lf 10268778629)) (node (lf 88859811120685952352403462) (lf 6198808653873847435288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100949364644899552838074382) (lf 1004396185324437524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 93469494558756) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1351104630041640972) (lf 9150449837458353291292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 134155184283796) (lf 1004418177033715754) (lf 134155184283796) (lf 134155184283796)) (node (lf 136905641205973) (lf 945849385739550762) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429659287) (lf 13087506460) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123407855638) (lf 102266258800686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 909835982755938374) (lf 1827023) (lf 1827023)) (node (lf 139105067180253) (lf 120952453627960) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (node (lf 1826967) (lf 16912769148) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 666607518017028104) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 108861046964236) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3260743) (lf 11476770955) (lf 11476770955)) (node (lf 22542605918217) (lf 9297915701458217795608) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222141603906) (lf 990873288258060308) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242064) (lf 801730897383931940) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 87970662154376) (lf 3506557) (lf 87970662154376) (lf 87970662154376)) (node (lf 11142112669538808283150) (lf 8855220874082240544808) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798001593970114710) (lf 13557555274) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 13288128568) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954912905) (lf 1116985077504344104) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023593) (lf 113261912113206) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 1062972121699680338) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 1099008059235991620) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 2617319431) (lf 2617319431)) (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 15570878600) (lf 909801897895477256) (lf 15570878600) (lf 15570878600)) (node (lf 1941613) (lf 91269397528596) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 3342675) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92919873962120) (lf 7600923333064909127704) (lf 92919873962120) (lf 92919873962120)) (node (lf 8929188018558074372242) (lf 122606552907812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896947) (lf 93469628776486) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 774708755769425936) (lf 1220629) (lf 1220629)) (node (lf 11289920815357227327522) (lf 7822347321140702724136) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510733439179) (lf 16376127604) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 13288210502) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627475) (lf 11678277678) (lf 12550627475) (lf 12550627475)) (node (lf 1581243) (lf 117660227125306) (lf 1581243) (lf 1581243)) (node (lf 7315693605) (lf 738665110243147784) (lf 7315693605) (lf 7315693605)) (lf 2023615))) (node (node (node (lf 13745036271623) (lf 3457327) (lf 13745036271623) (lf 13745036271623)) (node (lf 88255274378863047984037892) (lf 7822239221555506102288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314768011) (lf 76972189745164) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104396091621) (lf 801722102096216084) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3195235) (lf 3154255887) (lf 3154255887)) (node (lf 129204361732267) (lf 131951596797976) (lf 129204361732267) (lf 129204361732267)) (node (lf 6241820693) (lf 1004400584578973734) (lf 6241820693) (lf 6241820693)) (node (lf 68727597867093) (lf 1044926379994841126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108257235077) (lf 878301993096364056) (lf 117108257235077) (lf 117108257235077)) (node (lf 2007219) (lf 7822239236948668891180) (lf 2007219) (lf 2007219)) (node (lf 1567303803656110108) (lf 111057050353720) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16846315707) (lf 129757136912476) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 1116994973108994106) (lf 121506572230805) (lf 121506572230805)) (node (lf 2072733) (lf 9150666030031676768320) (lf 2072733) (lf 2072733)) (node (lf 16040927463) (lf 134149546344456) (lf 16040927463) (lf 16040927463)) (lf 1157563659344281792)))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 1335431) (lf 1335431)) (node (lf 778255) (lf 14228414548) (lf 778255) (lf 778255)) (node (lf 614467) (lf 138553095848026) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 738667309266403340) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342585993) (lf 3506497) (lf 11342585993) (lf 11342585993)) (node (lf 100616656707719) (lf 85772107743256) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998051014) (lf 860285395295158292) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 8117333094534983532580) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 3309941) (lf 44531361882121) (lf 44531361882121)) (node (lf 11611234469) (lf 117658213859356) (lf 11611234469) (lf 11611234469)) (node (lf 7986667591) (lf 1062972119015325738) (lf 7986667591) (lf 7986667591)) (node (lf 16980549845) (lf 990885382684442666) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 774711505823563816) (lf 14429642887) (lf 14429642887)) (node (lf 855784546461073558) (lf 117659421818926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 827427) (lf 1044943972181205062) (lf 827427) (lf 827427)) (node (lf 141304224719069) (lf 1062958370958917688) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 2483200005) (lf 2483200005)) (node (lf 1318945) (lf 6346364587667236257808) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 1004392885984198664) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 129751768203276) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3195211) (lf 11476885643) (lf 11476885643)) (node (lf 57727112241161) (lf 9150359763266782461976) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 1099000914557960212) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 90164517339172) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422740499) (lf 3408255) (lf 3422740499) (lf 3422740499)) (node (lf 96218744414351) (lf 100066832859176) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120868889) (lf 1826896) (lf 8120868889) (lf 8120868889)) (node (lf 9150697582724241866934) (lf 14764703800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84122707067016) (lf 837764099630121004) (lf 84122707067016) (lf 84122707067016)) (node (lf 1531963) (lf 117659958689846) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1099008066416705644) (lf 1925315) (lf 1925315)) (node (lf 115457138689183988937637950) (lf 9003074085033454960744) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 4765048839) (lf 4765048839)) (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 1004418174752014344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722662957) (lf 765693304271880212) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731940491) (lf 3227993) (lf 9731940491) (lf 9731940491)) (node (lf 127554691580040) (lf 8855301930079440338968) (lf 127554691580040) (lf 127554691580040)) (node (lf 6241820755) (lf 105014366961700) (lf 6241820755) (lf 6241820755)) (node (lf 16846332147) (lf 97867675353126) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046450943836164) (lf 954870333050617872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 8855392010868080934952) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 122607492333618) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754200461544) (lf 134153707094086) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14698373275) (lf 878307492667850806) (lf 14698373275) (lf 14698373275)) (node (lf 1532077) (lf 113262583201856) (lf 1532077) (lf 1532077)) (node (lf 15906709733) (lf 8707610875103090622472) (lf 15906709733) (lf 15906709733)) (lf 2105473))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342749829) (lf 105562780467216) (lf 11342749829) (lf 11342749829)) (node (lf 15906463885) (lf 76972189941772) (lf 15906463885) (lf 15906463885)) (node (lf 16175177901) (lf 945837291111645204) (lf 16175177901) (lf 16175177901))) (node (node (lf 3154239495) (lf 3178857) (lf 3154239495) (lf 3154239495)) (node (lf 129204361715851) (lf 9298275989428408090648) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045637) (lf 1004413778718703654) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 11408965674) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295474325) (lf 13087473688) (lf 14295474325) (lf 14295474325)) (node (lf 1351829) (lf 105564659515436) (lf 1351829) (lf 1351829)) (node (lf 14832853149) (lf 129755190755384) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 134156257230956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805813397) (lf 954868685058244672) (lf 10805813397) (lf 10805813397)) (node (lf 516155) (lf 119860592590926) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 74771354550280) (lf 16040911047) (lf 16040911047)) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p37464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10247fe510b8d361b22884c135220f01a481c5105808a028a41bc927106d440e1728e9686930aa41578601069144061a281110212028a424c84904410ab62d585e30ebe0ab287fc041085d43f60af90fba0ee10ba431c92710c5221e4938886a1f33fa41ac50f7821243d61298134a1e71bfc21790f1915a247a877c13b168543b6417891ea1d701a48729038a1d319b433b85c68ebf01943af50e780e2181c22550e582220434016442f883610ba871c5b9004240e2870c4090e6606541d150df955a1b0286ec4e309fa13e474244d7884e135a72cc4fd09f2396286dc40b021219aa86cc197217d435e1328049215a16ac14350d584ca17f48288011055d434e12290d1838e07ba422c8a31089433e04e90cd84a606e2865c53917d52cee29c8b62958714fc29c8af0955b1a5c34a85c6955710240ca839e934f269c5618aad075a2aaa561c3b907662cea4d3c3bb07620edc5614971a19625c41dc89a6a1970eec1db897aa19317f431a50c780ca431602380a2a1871f0c3e587ae9687106c020815d20ee10ba26bc6ed09ad2b2e5a18acaa183109c28950bf8b2a1ce42218534a17b3d5473a84ef1ee9135e0a984d6a1771fbc81490a90b8d26e64dc8a0d076a260285cc4250ca6171a5d9c04d065e0a1a5a9c04900ca028a5a1cb53076a0eac5a14b5396a60ebc5d94acb95962ad41d48ae0a16f052426c50b58032008405150b3a15242b2858c047030642be00e80a2a15b019415750ab8b26165426950a98c0a18043ee435984c60d62853c24d03714296213814909ad40a63f79028a147109c26b50a18bde016430a8087213f2414408c8f11021427612981c09ecb3d7c7b284911edd426e13385fd0555426607b833ca12f194c06183088697102c1a550958b9e1852849c34721231a8c34f85c68857106c215507d862641f2847ca9301a22c92846caa314a2034455f4e13836206ac709508b9bce047c71950899cca06ac6f34de39bc606ac72f50878f961f043ae50858fc61e3283fc1970a65219e20f864110ce41fa841c03d08614206111822d037541fe13080b105e110c62ea8430a0fb175431f841b04c202a401e82f110ca10c2456c8f1115941ee111822d038120be478882ea0f30eec37f5077915e20c644a88309fb3181c7ec47d18bbe17f482042a78fa21f34153834ca0eb1a3420180f70675243e4998935121d41ce0848132a0e31a3433086b6a0df1f94209506d88361754216506b865638d2834c8bf10a1419e36a84fd027605741ac9065826e20a2831d0410fda1f72830c4230b2e1654225505f835613f40ae505d81620bba43dc6d509fa04ec3808fe906b504de496887a826304dc1138130a0b706ac733412f821604ba82cd0590bb6175c7db50599d9e174c76841c39d4a0adc77141bf837e08940e1505782a6136a1cbc401072d415601b842d0106414e40688a6a0a3178c143504f806e10b2826c42300d60454225436d805a3f841b683a2a097178c1909049809a0a1a823c89710e324f4438483d926a20f2822c2552087065c0e050418ede1db42e3503f84ae40f60848134a0773aac77482b71bdd0a1e1328286a073099c1564fd984ce3f6220cc4050fe6106281bc405083140d62118257026a01ac085844aa0671a34145833c8947165c08a84a2a0631dd42628564a05f012c0a2802ca05b065412a81c0a0571dac0e783c6a0531a543ee50278b26101c3be87dca04b18843aa49078b52241c33450238a0a04ec0af50218ba209e221dc5f300be10ea80fc2b7203b3f24042901b90a62036497880ca0331a6c363475f80e211523adc75f0f861d6a80bc7ef0f5d40564848854a02700c408f80d4a0231fec4524907920e24b447a4fff84ba00ec7ff500f8d5e18f4332500d83c6057a805c63f06261992804c24d0379401e7fd8207028a04a4079500581e607cc0fe823ca00710b433490019152242649189089ff7080c09580f290cb3fec4324801900224743804fff862a09ea7fec73d03420e8a45ec8bd1ff724b44524277807a098418785dd04ed3fe60db81b504793fde2ec80410a0a10c27fac6bf0d7a1f727f9c4f1027a057a7f8c5db04f53fbe39e81a10a653fb642b882d921620b20f4c7510ea61f7206cc1e901b13fae34c86c69fcb089c112834b0fa60e92365c6490b8e009c184466b8d360d2a333c0b701e5166e335859b0ccd1b1636287c50d95001e00380051fc905160a2814304793fa643d892d1231128e35284a29fcf102c1a44fe58daa0d62430c597094520264048860917323c445c48b1925a22f23fdc7fb11613a7631f863d1d3922fe4968864916722cc45f4f1d832e08f2480c63f0c7a3c72469c80111a5234630a87fd8ffa240237dc6150b461bea43fc80110fd22ce3fe88b29187230449188d090cf11844028866868b102c1a24805900a230a42ec92d10b9208e48988229fc7066c0cf802c9fc306740cc802c9fbf064c0c8802c9fbb03dc0924fdb8d8e177c3644fd980e20aba7ebc59308ca128a10ec21d042e1d941e4878f1fab223449e8930882b0ff420a4fd381a20482785ce27062a3c2a7e8ce1b1d660c4c74b4fcf862a39027e6c4df09e63e527e5c7c90f8e07dc100823c9f93097413b4fc79e621abc7974fc580d201b411e4e8b89c213cc7454fc3883613ec2154fc18b8a170c04980990059) (ReplayFast.packedGroup 6 0x22628e0c16f02c600b28dfc2e5079146f63188458a37707548b5417d81da05f410751b98c6241728c9c7eb232546de1a2834b0d3e0c228daceab236717748d8c043235f10a413c91ad90b622ba8d5c0f705ca048c83a91a990e220728d3c2f70ca946967f083a4a3471df42b451a1813e40fa8cfc67f0d894676129812ca33706541d151458d1645128ccc415229a048a1b7c77706dd465e083813486df075c1b783d4a32b1a348c9d151226a1ada8c8c67f231f18c43624845908a24e28c6c09f026140a63189028a317042c09a5189839e1dac1e45187856e04828c2c30b0665460e1718332a303089c11981baa2ff06541d2517d813a43d28bdc065207145e61888ed6a2ef17f481c5175a29a10528b9c1d50acd154e0e485710ec6154a8b8c895126d45be0618484a2db03e43458125058a1ae28b5c4650acd45a63d48516a2cf175c18a8fff202a19a28b2c24d02e6083a8b1c4690189458623284a2a2bf1d944b8868d05ca44b64868871111a44b419d515d81d204ca10ec7650f1e087449888710675456e232915983be1df42b35157887a12828aac15903dd454e21e84a50fa614d235dc0eb02651ad635d87b30d694546122914f8fd610528a6c825113d452e0848fe6a29307240f851478212449a8a2c0f90925450e48886b8a283071c0f8513fa1e210a289ed0f10e0544ee075848ca2731dc42b351378f62105289ac8a1122d44ce3fc88a4906b20f441a513189f23cd2897c3b5081d44b610b83c8a2570724894c763096a1542893c69b1fcd43763528fe6a17b437485e5125824a209c35c512391a622aa890c7630aa1447e487878ea23b08cc0e0511b857e3ac288cc8ad1099445e1289036a22b0184031823ca227200c42651118bbe18d2875c255206d42ee11088f8a167048c35b8827904e245a84cc6990949424e02280f320e3006c051506f8bb243ca833c5df2191417e070802ca0bb1a643605055887a14d2827c0f9024940a634c86c8a04b3a942ec8eb4a047370c6fa83131bc1408634d8346a03f1e342e9878ea00f099c85d5005809640121b6c40906d9400e20d90029ff7012c80346fb8b9a1bea1a4c26706910ab613382ac9fe3102c8494fe584ce42ca43dc26310f53f7613190669fa7106c82a4fc3806a407a565c26721d526e6019905e92e31f8c83840d980720362365c2690d9525161218fd292871dbc81448678162219a4a0c971137124fe2019098927b269c56547d184ce1f4249dc3fd20dd10c620d8430926b106c82749338c824172497c7f50d8d24b61148fe4924f00fc7f8492384ba4082489c0451ff523ce020902291e31cbc812435584c60d52139c25d04e50cee201833a85e3098417842ef84c20bba473c24b1fb910d620e8434873310041cc429584be0a52149c25f05250a5e12f8296867b100c19e433788060cda230c41f08c10f161ff83c48673100c19c427984ba09e213ac25d04e909ee12e827a86b7098c1ad435784c60d5a209c3fd082510461fe8410881f0ff4207442d883610b2451c0411f8510a620d84288973108425c4437883a10da21cc41d087112de21084b6897b108425e45538b1a154a249c5910925153e2c6854e908f228c42348a191462282449c8a31125209e4518826844323cc110484391e6210a463c8f3118d225647988e6904b23cc412483991e620e2007c895001d216e44a885a9037225440d4813912a204a441c8951105200e4788802919b23c4466481991e2206246ac8f111a92446489891090ef244c43b486d922621b22fac9270be9236e49388da923b24d449948e3926a238a447c935111d21ae49a886a91ef24f447b4807927a201a462c93d1189223649e888c910b24f4442490b92162472476c90b11d9238648588e09117242c44548eb924623aa465c9231195230649188c0902f248c40b48dd925e2372464c92f119123d649688f48ff324b43fc48cf925a233a3dfc9410f7d23f64a287be91f724fc3df48f992861efa47bc93b0f7d17d647e85f48b5323dc2d448f591ea16a2427c8fb0b51213647c85a884432134110484b90960882423c84f0441201e4238220801f201c00748039006003a3ffc7ff001d1fe63fc800e878f0ffc1e343c987fe0f222aac58d0aa915462c685508a53163c29444978b22125a24ac5910929117e20f845e88c7107c231445d883e117225dc42109753a2e27d8e8aa1af0b3c86b50d585a243525a9c2cf16a542b613390aca0ff165483f50b984d242e285bc427216d443e12b9072854f044415350578dda415a7fbc41b1fed3ffe2eb8ffea0570ffc815443b883a10ea818c593206119ae205866a868f102c1a3434d88160d32253c597094d0c0e1348302860f09a4183430584d20c122b0c5930ac111e621284788943165c250449f8b2e127a252c59709490e8620483a0874b10241d243a788120e9a269c42709a50f5620383d4855f099c15742ab84ce0aaa158c26705610c26134830889b7109c26d44d5884e1352154c267055114de2ca85368a6b165429a45338b2a14ca1cfc409073d0e8e20483a286e309ac1b8430b84d20c2a225c4230895136621384d88a5f165429745318b2a14c2886c6991fad15a62c985688acb164c2b245638b26158a2b3c5930acd439e21190e69767179c5d950ab884e42aa84bc269212d3fbe2ca8fee9ffb)) (q (ReplayFast.packedGroup 6 0x1b848514c49827604f46708c48a54733cc9968d290812102c2fe82b100a64a8c64c532f827a0572996d32f265a4cce2ed8cf30812102c2fe82b100a6426c1599333006a09e442c8811010e06c46945333881233cc205909b05a631343a587c90fae1bc43ac92fd0fb608e411484a5026a31643189268a66306c4952532f8706355a996c40919e6102c84d82d1198d36e637085c699c3101c20492eb06e21b8c6dc4ccd827604f466692eb19c14cae01b842f20a6021245cd2d51f91213645c884ca653204c043486590ca10b22d4c6d50b514c9e1d983b916e94c960088286a5f3101c204840b060a4be41815323859e4b0a5dec3a917794c862f287a70e454c7e45586d5263b242c37f531b8aae134a98cc50521dd4c5e02c8086a54700fc0d482c125454c5637081490a16428a989c0590352021a988c0a901a94c3e32980c306154c3631f88f4a61719042305309806a00cc64650ed82764bfc87689b8a5ff173497f51d98ba2476449153078bb609e2982c53d15154c0e80d8fc8a603164408182209487290c1d68a469fdb04ec7f652ff8daa4bc297ec40908164bee303807105614be62da801b05614bbe2ee804325dd4bde8f281eea5eb06c404352f390fe09ea978c74709fa1bfa977d2d504f54bb63708722a5d7101c20492e982a61bb41b85183818e460a40bc273102e03525d8cbf707662ec2425c87710954b9e203840b25a54b965c183ab16f54b8e203840b23994b8636a813b25c20d644408137105e24640ae83b90dfd4b861d683ab25bd41e636a813b25c20d644408137105e246483c815ca5c30ebc1d892df82ba43b437f52dd8152035a40bc81710a94b6e430844aa5b34b5413c52d792464b5642c88ad08594b4e05b83029fdb05747f68922a5a300fc0ae8fed04f14b3e36d814109714b3613d92cb8dfe242c42b52c98daa1bfa963c6e1216d4b160bc81bca587102420592c180ca0aa295fc3ff0eca23da95ec885112d4aee3f591998496466295cc04308524ade8d68fc8a56b09a413383468dd7133c29b46e78dd61b9a959c7650f1d4ac61b381550dc20e1a907c02d21ca483a957c03f04e54ab67f3834b05ee0a742e351dd82064772955c19703754aa63e187d30d854a9e05e80b3090d4a9601a82c10bb64a8e04392a1a03609e294fc057006e021c829842aa53b077c3be8564a5371fb43898758a5330414083802ca29b45342095297838e1d941e34447888e188422752958e56063c1cc529384ae106293ac2e5239d40fe12b8109207e49d2948c2c11d614a3e2ee842ea43b071c90e91cea3433acc1618f7aa21f379c7a082c51d4540fe12b8109221e02dc8d0834104d240fc08890370f860f5c1f483090b7e039c946cfe1005a0d7c1d151a187ae0fa48db503fa342443c05b810907ae0fa48db83090b6a42b481f502f816e09a4817528b8e520ecc3a752899c0606ac74052878ae215bc60752858766062c3948398a50738f418a8eb0a50338cc18a8ea29f534a047d4874b1f7d4a063a3874d1f5549fe29e853f180d49f60d085369f9f3ad47e78f7ea4f705440a6823ca4f312fc2975277a33606541ba81bca4eb3f9c939c7c5206d47ae089869923d549c60ea926f88d6159a936c7c10eee1dec7ed85c6a3e70c1c34e91f2a4d703a4098526998422a4c2548c02a4cf1a9408a84a4a4cb0c3c663526383a6458e0879162a3130b948c4526183fe051292fc3c924b6105292ec3c924b7223c44c5259816e4952900d2010859495e04f8134a4ab192418352538d1a0b9418d886910da21c444e833b0426453a928d0470675493e172831b10d221b4438889d06761ecc20a524d849641d43f58871112e104a925c0d11c35487690e81f082230444151834aa493059c0bb802ca48f01140795245897e14ca921c0570529486e352921aa4830d1411983a6a47f1944184523d8ec61e3a0e8d21d03dd05ae0e8816b041d48ee0c68220a473068429a5237832e14d291ac29b236d0876172821ca4670b8c86e5231a1ca0d2a917c427084a158a90dc1150695417e172907524360f220bec585045a064c0c8916502fa417a916c4a3212e4372915c46d03ba159a912c465244948a63f182430cc203448595227831e1cac85d52258f821f14911c567244308bc430521f908a07c290ec8431121486e4478872a4330a2449f52178b9e10b290ac04b0ccd484e422878ca423012c079520f85ea3f9a906c19720a9482e11785668b531ff42d4480585320d1c1a287d32415125605090448927125424985ef100a118a905c233074948260e583c685e70bcc86ec11521b9481e06a9205903622ba901c5f1240318548ffc7fd114d04be074812ea3fb10f425251fb808e445401651f9887a127a8fbd115014547d61178134a3e7194c430516b8ee245aa28ec89503921d8c110851d0aa147c622084a0a3df20f40f851ed832a06f28f5c441094947a621e844ea3cf10540f891e59086227a43fd1ad085d1ffe3188699239106260c4818706b221fc3ff51e383a2074c01651e18fca46628efc7350fb9477634984928dcf1b9c3ee51db8d260cea8ecc6150ffa214a8ebc8510daa23d2402c8051099475607b868d2165474e3f28414a3a303dc09151cf838e1d941e451cd8c920c1278ec5951e39472e3f291c6a3931fd436451c7882a47163c791c3923a) (q (ReplayFast.packedGroup 6 0x46c49c25381a7664e849c68c9d0be217bc67c874d0b32168c9d5934f27024e1426e90f2a76708dc1158157037a17bc2f88cf9035a1f5430587c70eba1d3457c53b18b2a165c68090e71b3531062ca859718a6439c62050f3808643ca67cc5950b2e35d48738cf8a75f1204287538d8b2a165c9c653ad816e0c1a9d5c50b269d4ea62c98597017211e29d3ccb520ae32829d2cc8d089d4e8e3fd843aa7430dfc64e441f883e4e529cfc50726993f0e1bf8cea9a3f015c7e14923915e206c9884669862a0c3c68f441f883e4dbc334830f1a1119a601d8d4d0ba219a4457842d1a6119a66a6885b1245107e9ba8c9d272a4e7c01d8d4d0ba2097469c8d55062a3ffc31e80ab271e19a426e850d083d4e7e9cf93458b264d129cfcd4d09ba143401d8d311ab64e3c6a185d10e8e1b4c879539d82820d6a9cdc49111254e661bf8ceca72f0e146df5395993a0dfc6655349a692229a20fc41f10a22164456842f1b1636549c286d311e919a62c9885910aa206448480d70cd24e4e0f187810b114dae10585930a1a4daa58ecb1d01a22a229c8c64906114e3e284934ea71b17c42f7938b9982439c66c53898e8e1d346c15387801612e29c2c5950b2e17c42f7938399f6439c6c253818b2a165c68290e71b4532162ca859319094d9e32486869247174401d827a8a970b0c49144bb8a9612ea9a4c7fd0c214b761c28ce2a15710ac9a488ae91d30c4c96e92050861239646993669127017c2f98438908f1354855801d0b6e418236cc6d320dd003e36a88310bb2106c479813b0e021bfc12081c90db20d6c1ac85710aa2062c47288e9110e224c4239285001e473a9bfc5950b2614f4609537d8daa1c029bdc06720c14de62ea8428900320044555377827605729bac0c709094dce2de84daa6e317545a14ca3994610ba801c5d520054dbe2c9859726db030c3298478a6d71eac2c45369905a4d9e455842a8203006c07940fd81fa04043fc5365a3861e2a9b1c5950b26415a9b0c3a3074a0d849afc2a10b8d4d7654f8af50ae22bea9adc5d916854d664518ca3994622ba8edc10323b54d5e46e88a6a4a3040c3499250a6ab1fac345824b0952450c20953538fd610428a1d14311394d468e1878c990b052426d4c758b2a164c09c813d0276321463a86ed09b54d3e2ca859326954d3637090aaa697052426a53499062057a9a3cc8518ea415e2139056a68b1eb49a1c20b0b114d063238484a67f176448c891f026e22b4003842ea38f1f943b191c699bf175466f46d98db21d941ad533d8fe21d72832c13b0daa0574832835aa67747fc30953398b9e4cde3a682bd0c294c169828a92a5e31734978429380be0a4a99ac315124d4cce1e5909691ab235444053238ee2158293ec3e30611479e18385b52071029e0538220a35f0ccc1ef830a9aff07542b44d5d815618f42304ccd8bde1852651c83102b9327e39e927c991b112c03384589753448c2174b958aae42da5c8c043251d016e696805b198e177402184dd1999016e6968cc71b26016c638487fa3a60ba6403889680b7016c27d8c98852309148f3405b80b6341c19292e680b7348c64c829100b6355a148c13b0bba010c20d81b904be101c20586d510fe249c13c830d17220a3c148828b172a0b9c174911280b7016c64f85dd008646bc0dc8b910716328a02dc5dd008606e420384052646323409d8d5d17220e2c6bf87a900b52e46203840908162ea45c882e516ed35761988d50991b177402181b9191a357225dc14109754cb62ee804304f54c8e18892f38bba010c97944bb8db612ea984d30111f14b660d58086a5af1774021842ca35f0c34979492b8c7e19a2441c8a11255213e441884e815b1fa4209405ba35e0fea007c25f015a016c00752d58b5a4ade2de8722a3c3092c8f052a38b460d628d7c1e321f9364e6c98373198d364e8d785dd0bb60ddc6c951af9a5a0dd464c804309f6333621788af10b63332679c63f0cc933360218279199a06e266fc42f20021992668c04325b1020602b81a90101333615a8d28991b0ad48d74c659aae13b46a04c618e921bfa62cc3710d9a1bfa62ac27518a340543324c4d8bde310e3578612986b427c30941b9988606e46388cf3061a4be461a830f1a0d06e66328c350372174413d8c65186a06e42e88859115a10b46964c439a5a310c6328c350372174462882c5256e3132628cc4318ca30d40dc85d119e631447e482b325863112628cc350372174496a4c4398ca33cc6968c4325860acc61a81b90ba24b5a621cc651a5a33cc18692f9186a06e42e892fd085a22944588c8d18a2310c1888c6108fe315462c80b10c8212442304c8d915e216c6328c3503720b144914c65986a010c6964c5b835a0572626cc35006a10b2624c5ef0c2522ce4598460987724f469441b98372352261accf3186a4c8c6634c3599e606e497e8452837333cc97e823504521024205909b05a217f416982b30562014c99681b9186a30ec6688c8d261206a46668087101e20b40ae82350fb608e411487d70c6218cc29a84a519be04d45619268986b30d42ee8d2c986b1024679840b21360b44169932d186a0acc6248278986b00fc9848c3498934ccc9968cf30812102c2fe82b1003a426c16992fd046a1f5c42c882f2546313461a8c65007e312429a81ad02ba13742728c5b19c3) (ReplayFast.packedGroup 6 0x1bbc264802ca9a316e4a68550d8fb61f343ec87c52a1954563ed87d92a2702d4059823caa231934183550f817e08f2a86d0a90561542e1c087aeaa130dcc1ea55078bee180416f5505a256171aa81c22f0ac954064ba8512a893109ca2454ff85620b62a7ec1a112ea0e9aa7dc023030547d611191f4a9f314fc5f254f784d209ac500944513d553d62bc8560a9bf0894a6f54f39faa4aca92bc10b24ad40c60ef9030a9e3193418254ef80c6068a818c579206153b60268666a46b17142e1836706ca48d401649df8af215924bdc97b0766277a920c26904ce09ac92054eb86c25382a74c0a129a9539e133826505ad53962db85bd0d4d538e8248287009204c2a70c3a30742067481c54dd8e161f343e294dc82d703a42c2813102664fd40b5820f008e4a62a6fc2330265537633d941ca9b7130429954938ae6524aa54cb8d29522e1aa6cc71b0eb1535e15882d6a9ab05e40df54d3846604d2a68c5bf0d4d533e26284650ac1533604294cb90222202a64c6430d0d44ae133826b074123ee32693ac91c7163c895876311c623eaa63c5f70c6953162b994c3a52e071c0e854c1813e0b82a5fc43d29494f3635093cca97b1f6c3ec8145030552e614c94b8a977012c0c154b986c20e82993c427084614ba972d32725c925d613584270dda171a496c299125925ce4b989750b8d27364e589cd0b8d52de1b083a2a96b0d848cd54b38f8a1f4c3848758a9631bb428954af84d2099ca0b54ad9fc614d2a55c34f0ddd52a629f8abca94f130483f54a5898214baa51c4c11fdd52860ea84d8a93f0754107549d8dee1e32a4dc1170479526604e8130a8eb14d4a3a852ea92f02ec18354958ad208b429b54938f1a211642281eea92349d40e3888f10910f163b283c4a91f189ca41548d8c4e1b12884d17b2211522e0ea857f0acd16062c09172a913223493a4835906a06caa43c3cb06095216011801d022d520e33c86c4a9030d747fe547f83420e9aa3ecb8d07662de2a3dc24714c551e61eb8371070d51de3e287d30ead4576127915c97970ee41d58bcaa8eb066c26c547385320b62a38c4d70ad10e5e0c58396a8df159c2b081d92145312602c9427189151b60738fe0a8d710f435354698e4217aaa33c14f047951960d083a49173010c45c42938be60a4aa1bd4371719518e122893aa8c3238c44c51658b0a4592a2fc1c9243e48f2a2ec03500ae4a869508084a8b70f2c1c354598a0a4bcaa2bd0e7209a0d12a2ac09d1279514e06f928ca8a30eec56f544f80da0aba5a0cab316a20eac5a0544d87ae0c2295ec0b52579512e1068482a893130c01654478afa1ebaa1ed43d184151160ef83d4a88701c481c5441a0a6022aa1fc057283550be086942ea50b1fa41249284978306340c58bc0a87b2bdc29f8c0aa87715e425f850ea317094c8c554398e52062c85d410180220402a1bc53d171150d67ec8450a57b07e40795285a50a4af42095433875a2ae26ebc0331bad50c61d983bb165150be05b8344a85b161428b542b841a145aa14c2330259509e84f8084a84b095c81b5423807a48062f89200a8430164a0d518ba3161a9aa0fc02301e550762c187aea83700dca0d5119a2323fdaa0dc0852833414c49a541782120d12a0ac109049e04d2a09c0410a0a504636a906ea81f425c243540d8daa04ec1ad540ba67610b2a04c5f10c25501e09d93bea403173c9004c558bae3152907d2b5241d4ab684892aca4db1f34936436d8b860db27fdc0231ff54fb639a93ec98c3173463054058b9e46c2040c2bb0101310e2e58c42a80700f421652b98bba4ae27f6c03f1fd94a0e9418f7a82fb08940be51958fd646527f2d2c31fc94f7627c93f0a79f17dc9ee4ac395864f3aa00c03f04f14cd612e9334a67317c499c4c4d8b963132807c5cb201d4c062019300a7ff092c8e8512b8ade44aa897c247225d40ce2019032a7e70c4c9f953fd8fea40da9ecc19d27b14f5e02493d68dd71cd437552718afe49c29fdc24523a545ae2be916aa37715fc8dd50838836420a499c2611265249e12e8926a7c701249f15259865249629fcc15727414b1e28592c6a7ef042c84c4d03a5fe340a9fac223045e04ca9f9c0a90c7e0bba9f8c5d9085d4fbe8db8302a7db17142e18fe3005a111429a53eb88d2043c25052398e7a48e29f4c5f70bf21f721cbc729072d4f9e16b85e305bd4f9605b80b31fcd4f8e16a9050a7c307542b253df845a089410753dd8c86177c2e353db8b0a15fc26c53d9853e0e92948c2c725214f5e16a83f320a14f560dc82b718894f4e2cb810b04794f462c78c16a79f2be429d8c16a79b1a742e353cb816e0c229e4c7c50f9a1eba9e3c7ed0ea94f163f990ea825f093c09753c38e361d6a9e0c3ad07562be2690cdad26de34829dfc6d506b14ef628d92cea777081c05b832524214ee609e813b1ad14ede0058b42a76b16542c993b38dc2136a637c31118dd4bfe9c684330c16113a87cc13b0daa43e497f506984ba249c8348932a76313ec26e93b1269a13946c553b189f613f46ca531380664c4a423c5950b26211a9c5c5950b2e4e2a9c1c5950b2e4e0a9c6cd350b2e16548738cf4a70b081c9084c5b827a139462d482b9fce0ac2406c80d10554e0601f815c99f317bc2f89381276233e4270938499f317c42f78cf927664e849c682c30b32)))) (q (q (ReplayFast.packedGroup 6 0x557431a550b80865042a2ec5d91fa5433e15c91d8a0d300dc8375025a04a176c2ee8f5481070fd404150078a5a15a26f6cded0a0a13bc7d24ded9f3a13c47ca423f856e5172041c7d30f8a1c7404185e30d021d5c1b9837f07da026c11f845293733d149be8f24847f0464a6990cf07463f6449e8ee11bce3d047a18f3500ae0afca8c408388a21a042f5862907da16ac04d81190fa6534c80382530106510ca6b83a51279020e34085eb200e094c11f94d30c5216b41f193cb0f8a1f3438e87af07ee16ac3e983350d4a505ca2b847d00e214cca9580831bea374c6fb8ded1bc241a46e440838e3a172408c89b91c9e3a9475a803309fa020a4dcc5ad0f8a1f3438e87af08fa0f8c9e585c9023200d44dc84dd2a1610bc457885b04f6020c73993b786223972041c42f115e204c0d593b70105542e7a98f491eaa3c048348e66937300d42f5860b0b5a0f8c9e583ed0e3a16cc2d885c90d12542c06f80e7085a00b445781391062216c13d943d141a556c1888f0d13723972a85cf532a163c02ab7cf5509fa399aa95c04b0a1254d288dd11b1be654ac6e9511baade446c748556f858a0adc776556b9be60b0c6e9552b858a0ae46ee551b8da61c02a88c8bd08c153e66fa8dd306223782a6bcf431dc2379c7518367856e0d9aa68cee11bce0adc75153e79bba374c15a8de6a7833db41888f04a6bf0b149505007a9a647d43ed813527a60424a8d4bdb8fb61f343ec87d321c6401a04dc09f013604c2353c64d07c60c121b3c0572ad5026e04f87c501ce037c04d956d283a1f343e986a704ce18041b387af278253e438e870d070606fcaab94d32a524244a6b897b958625ec606436787ea037c353826701ce47d4a69845905a218acaab845100e254ac3d5810906cd279e1a095108d4f039c06f83f52ada0b7c4f394af02124f9c8fa94d30d4d279e04d8bdb231e279a5edd3c105ad279e04d83f50f8a509407380df01d2031ca0e87d30ad615f4a6994d107c60b5c132837f2a524274506943313ce227c44b8843111a4d7c84483b917b627faab6c7c50fa65572ab5c5d7254300d495055699fbe0702a20c935006e51027dec4e109f23ef2aa0c26b2a815566020850520dd54fe376953e902f02a41878816aaa700fc6e6554b8bae09e2aa4c7ab070d54de3258486aa47175482c541d8f9a1f1438f941caa2f3aac18a8e3aaa170c44a545069862241a2a83c2810bd71c742f554f9a7820b82a72ceb11e120c447bd546b9e020c447524f039d4e0c447815433aaa6548a9e0c7cd0f8a542a972d2e51575495e4469188a2871fac8a19150a46b21c48ed51b783de47948a7518b838e0a4256cd2e528662afa4ffc9ff2a9528365f994f915b927fe1dc8a0c93cf554caac87e9082927169e0954907722b1a4bbc97713cd026e04d8109295e1a04342809f026247d4a6980df01ce1164353d55721221c341f191b705360b441b3c7cd0fa6424401692350dde0524958409b8cf6190c1b3809b2a0e462a1b3c67b013e53441b394e50d4e4f3c22c4367813e04c407380df08fe1f4c321867b29a21a04a6989ed0f8a509432b810b24ae128411f946b088254344e28265005a4f3416f83670c1618cca998ac315b127163e986430cf65344340809f29a627b4098847f02161284220950d28d6495c11f868507c612048fa87cd0ace039c06f80c70f8a509432b82db2a6e182c319953315862b6401485c509b6271438f850e938b27144ff4ad98d124f3438695172ab62b62ab3c7eb082549fe5f5853d15b925ee93f8ae892ef25dc1dc897a8d6f1fac35b5565978a0eac57b5563828e060a444c26704ca0b7219cc39911120ce256ccbe929f22b62ab0c84303d5557e3f586b2aabb1c543ac555b8fd61acca36d135229d4d86a9a86eea6bf2b0455e8af523122b4a512c0df28d927b6895936093ab44ac0d09465296e4d7a4e2c9c5144a275492989ecaab3554c8a78c2088ab108c22a555788461142aaac2f501ba0ccaaa9c249048a2a7aaa8c1530a25553e3b281c7108915463b181c90ae21542aa6c1c503d554e63e681d72a720f52422c8450f1d552e58883ab15452f6e5ed81f0aa934f045e349e793ce2602a35c5ff28d5549e1168233018a3f7a185c7db0fb219341859527017608f2aa3c67f2a41551602f8294a2ab15cc8aa54f3a9e6473a444c8771111295e124824114ad550e050951eaa8354e401654d78a6a113422294d6aa7f054c26c48b98bba22e2521d53f14860ee41d98a74aa7f2a0452883ab14f54c0e9818086aa7b15e426d8512a97f1f4ca5f93ccaa7714f45cf54958292143a039c44100e54e7636a939c95331f343e99494941b2a6c1d68a9892ef25ec1d6897693cf28341d589e6aa731f6c3ec814b28cd549e05f95268d4f16ec2e086a6a9a3108ca68553784d654aaa9ac149030554ce6108af72a6314f460a552f8bfe112aa68c42529a250fe08584a0a03b1fa45f84bcb8baa50fa56fc03520392b2656483ad15bd2ec65e58bb0a8431754a10552d898614caa95c4230fa60b5ca9480712a1954a69ec928caa4f19341855429844a50a2a8dc5ab2a3554969ec836ca95b4c9ca5654d3844a534aa91cadd04822c52a80c6e32a01548613482650665547e13e82e0aa3b03ac098551b8b5a1a9a5edc1c9038e2f6aa8cc5d52835545e3e687d30b86) (q (ReplayFast.packedGroup 6 0x12dab0dc5df0bc633a2b0cc591095a57cc2145617817200b2b09c58d0b1e13b43699613086158563c38574ac27448c25b5611816602e4430445d8b22163431e845cac1f0b0ca0040ab8156117ab06c1490059582e2c892d72be612b2255c591095502be45f80af05e2072c3fc56098db60d62a78d4f1261e2182b03c4090e661f727e2cfc50561581639c8534ac07109c26190e4a47f0f4c91f52cd8bb64b320e8c1c703a2473ab00c01b021a0abc33555ff8dd21b943ee55fd8e6a1f74374853689574b5caf984aaabf701a4afcc5fd055d3f567ea83c8abef1f843b291cf1faa1e32afac4b12be7232c45455f18dbe1b743ee55ef848603440f854cf8eea533aaf6c62d0d8157ae3f89018abd31a4c145893eabcf07bc41e8899081d57966958d291fe91cbe397872d0b8d578e31891c8aa3f18cca8f55e18fe6445a8a6c24b2299449612580f90fd61a2c2549124abbf1cc4aeec43d2bb7415411984a4a29b453409255d98c4218a482055d78fda1ebaaeac43d24cd574e3988534811713442b440898116000404455d19ef213cc7aa4941928249f693e82c3057a3a42ae7c64708f1573630187dcab973d0c3c38f4483a705bc0b1840b21ca08f40e991c0ab934ad401690e500ca0d2aae3c2670699571612586b6a767145c9d98510ab87092c20a55c18b8657028bac24b22ea0482ae0c5c5256200b295bc5e5256e1a1a093d175024d564eac98f4f1ef2141473755bf8b5616d434355bd89524aea4a0cf4112823a8aaddc24301a2517aadcc6450d0d56d630e8627208156b63e087cb0ea9497e3e687c10d8d084e17287eb0d1a56b419d8213042e497aad6c87310e2223c44b83c90422453a8eed1db23ba231c43c4161a5fe35320adc161000a056aad0c22d04660312a95c3b507522b1aa91c30f1e1154162e79402810300cc04054db8baa500aa5cc2092a5552de32b952294af091c52b54b58e6a536a80ec7e72039529e39b94b6a94b1cdca5c439787660e5aa32c73529494f7601b93dca8a71cdca5a45818ee21602a21c735294d50de39e9464a83b181ca2146eb83361baa938c77924e114762c6851c8313062c0c4527d9dda0ad47584aed82f2145a4dcc7a9070d250615c8ee08d4f0ed41db8aec813750dc55e408387ea020cab6809b07da02744dc893d011e1f4c4a086a706e60e841d1822520e51a9e041956d013a1a9c4a083e3283a121c84b8f0b295125061f68083013a55b44dc809b011e02544a087d3127a44aca2949b987ea1a9c0418095013626e48d6878120a20a1c38e9504a35b3d0c79a8e331d461754ad091ad1ffd26e6041956d0d4e025404e809b0f0204a40958f431e6a1754a0e80df01d252a4a5e8e6509f6228c455890b24fa3a8c1b982870e3a26e293ec3111dfe193493e4e99862a3a62ad0c42d25ae00f470e5541a00210a2353c6850d4d54167a28f411e6a38cc2e6874709f23fee01e913c924700f4491842c8d4f19ec04d80832b6655b41f68ffb0e3a1c34a6386a72b66190c04e87d3089e550421185ff2a0a24f2353c0832ada023c04e83ed0136099cab886a72122109421189412b6955067a08ea31dc256b479a4ffb81363fec2fb91109ff73fec04d80832b6602741f687d32a82537c1d2893d1e8a3d047518ee10e8e0ae45b4554187ee1eb47fd8657010602741f6809b0f9a1f643e287d31fca537c1d1837528661a2428b943d2ade2834aad95a116b93fee041812b0252026cad98095011e02741f687db0fb21f4c06f80e9089e108caa083871ff6060c01684dd04ce44ac49e8f351e823a8ca028ee0ab6f1d2c3a68f7cab6b3cd479b8ea31dfe3cec79c92d70c8202c42489510ab670124aca4fd1946625f429e8a269e173f44ac28f0b061e38faab7d56f1d3713e427d8e749c5b38b418a83131d3538b671683111c3d56c67398f7b1e6243e47bf55af90c6226aad6c2b919a153f6a7e8feeab572da45b1853d156156a64389032ab4f0924ac155a5887a48e2ad1c53d1805501615c9404ab43183c60654bd808e52f2acfc0652ae123ae47588a8a7474e8c4524cd18bba3342839d0732ae156762ec8428ab37176402085052279566601e9410ab2f38f415c8e22ab2b179c1435593ab2639d427f8e66ab27140c2808f549df33be478c433985ca0ce2ac8c3b715f1563e1d68b3caaf755ec1d483b7178d04b6084812cab1b18041555583ab06559aac5cbaf075e2b7293fd27f17e5562629d8b62ab0f379c7a082bf1dc13be674c83131c393a565958aa707722cc26efc5e3298d1a9e1a086a69bb7377c7638e951bb5377e77c8e95056a377a77cce03056e3be274ac2c105763a5278ccec71c920c3c78c55859fa20c4478542c59ef637d41628eb286730a2c19c5583a26a557a35bc6b7229d55ee5f983b1175d535e5a78b3f075a2da235bd1350d6d4c2e058930a8107020c0984efb85820adc77d513da27a10b2889c05f22253a0e2ec8ed2810703ac0414bdb9cf63a0c2768e7e8107020cabd86c50c5a026ca46904929a60fb408c87d317b6535c1d2909d127956061db83b116e955fe1608ddcaafb0c4477e4bdb8136020cabd948d29a61b1434d87d317b652dc84d557b8cf6020aabcc13d09de2d0aabbd2f31bd155d62208450aae70aec74855718c0240e2aaecf7f0a0a39ca041c08301361f143e984590bee) (ReplayFast.packedGroup 6 0x2f5c3e993cd2956530a6b8c4730006163c6738c0708ba0e5a239c003072e032c2c5858f084e35dc2288d71144e301c26384c5279a127c25284730abe155c113823923f6145a6bbc42700060e5c065858f087a10fc5138c07186213149e685c708e2218411785790acd35c626584bf143e346a6a2c43d241a1f4c24f4cab8b1e2594545843d0996346a653c43f0d42119424f44ab83b200b2001c591072e35642558bfb00061be627c84f509c636342ab8d88800716441cb84ab17f655bc2c88a150006114422c85fb1426032c2c78bfd072e1be426585c7099a35642558c31194e004c0ee85671956363a657c7ed0eb132ae2b581570b222fec2c78bfd0432085437b8c030c5a30046558171163241148db8bde995715fc0c14ca782ae164450a800308a2284c2c78bfd072e1be4266844509562fec3dc8219042a1ed4016804b194e30140bd8b190ae6121c32b8844994f163c2c88bfd072e1be45098a150006114422c85fb0196132c6b685c698ef2d643198c028df316446ac80cb072e000c22c84510bf6163c5fe84ab17f6284c50a8c310ac215a411685330e62300c37b8d99180912ae2c8858f28762ff2001c5910b1e2ff41cb943b000511762bc850e800735640658277072e164450a8a130b1e2ff42c58bfb1966113465380030a6214bc631822d044a08d40cd88210ad211dc8fd40038b1e16445fe839717f6356491c8bb70006025c04c8047008a2b945ac84f5075e12ac2ab8d99180a1be46bb8d7108ba31da001cd5901960e5c2c88bfb089e329c2c78bfd099628545098d97045a065c7f18ae50006159c23b85c70c4214fc6014ca78b2228545098771186230143108d448007163c2c88bfd17f6365c0cb8d59072e113c91c84cd0aae366460286f70df2300c3108633289e15fc2c88ae517f635642c78b190306056472c8ca7195e32ac001843a9b3315f41cb4d979ab2032c1cb844f0b1e16445fe8a15142614d4ae9882118061bdc6c7cc051adb11ac2be86710905351637b8c029a5f12fca3292790a621f2c39c822d1fc6171c23b85689a3b11aca7a4d1ba79a127c252847104663456b0285c6993708bc24d8568872f16442c6858f1936304c5ff839719cf14c429782330fa6129266dd1c5082533268f28412997743a43634cb9887e1a842524cb7808e54d2659c4f91b1d326e2c68a2b0b222ffc2c78c13084e032c1cb8c9b181252fc2528233190d326e0658d5909ba16342c88bff072e499c5d0858f182648e45e18a2b084e4fac6438233029a3f8c0cf84a509b254342288fc1008e2d941458e58990f581482a87d30e6a127c641c4670b8d318e6318d890a0a32ca631c4ed18c514de24f84a10fa608cc29b4c7d893e12843e6822f0ad131a62be8c5698c713c46534c5d8afa306262bc49f09421f349054c3d8ac2158c3e69220986f077c8d14c338af2287a54cca99093d30c63ba87790b8d2e5634c886091db042c25248c1802e00a40c148b5802653ea410c5f90e6a171a3dec04d01e5000e2c8858d000515d605281e301e509de6ac85cd04ee34ba25bc6450c8e1582255c4fd196d117e32385c688bb00f405588bd08590e5e2c8858d0b1e304c21e8bfe852f00740c140cb9a5e356406585c904ed000e45a87fb1182229422f8003085909de2c784f90e8e10a49ab8540815716442c680aa819735642d780cb1a96177c2f18297114a22bc13b88b110b612ac6318c3d08ba010cb098c5718ba155c23e839718664cd461b44ab914e232445288b10b22354c22e84ad023e12ac634847d19b512ae255807919a112ae45588e10b1e12ac2828cd100fe150a255c8a5023222c422e85c9006e36f4457885b0b5e1ef495284ab194a4cb41868575096e02e405b8d148f7b01fc668457599060b2c63e44b784124842255c8af10b630c214bc5c9126a318c61e804320d909de27c88ab11da354c13b8d44819735640658d4a82bf019c22740cb819616bc2e485910b1e0a5c029806709f210a445288ab0ff622c446788ed086e117425b82771b32365c6ce82cb02bd0e5e28490b6852f172414b88a509f210a214bd6190b92057c0238297034a13e421488ab11c2163c2a142cb8a122e5214bc62b0145057e2f1815f199109de2c6961482bf032cb0584ab00864b5c457885b115623b4485883110ba01d42e487bd0b1a086410a821f04ee0484410881d103e218c4438871107a30c419d8c870cc2334464d85052b3615d438081f10b461b540af815b072e002c1dd82970595321e96b88af10b6249c64d4c3186224cb213bd3351935032eb0c80750b921ef42c8858d042a087c3da8ce7008636f4b0592d70956229445788b11062216c3fd8cb90bbe36d468d82771976249c18686b3122a2094090894501960c3c479845f1a3a35b49998da884ef30c42d985b10b2216342c58047029200b4052845f1b5202e406080c3017a321c68e8ff904ee0acc0514d1b8b22163c0298067086e368265ccce725ae22943fd88af10b620c445880750b22163c68d8cb91b4e014c03384371b3d369e02392d7115623842c784f90a8606940518d6b8566334268dc7bd0b22163410a821f0f6a249c18686b3122a20940908945061e032c4798d1b08be35ac1e590971b4d36f6276961c99cf586c6de85e719cd586627c81190b925862b0ec42f224612de2c6858f0da6))) (q (ReplayFast.packedGroup 6 0x2ac2c8858f17fa000c10d86e10dba14ba280c3b30756158c6018bdf0e621fcc3ae421b815616443cf8a151426163c5fe858d17fe000c22784510a02086c0cb9237012e0284ae987c30fa634bc31a8cbb0e45086e3cf80ab0b2216345ff8a151426087c22785011862114403a858f17fa48e45db860b00061bc410a821b0f6a2b942b188eb0e62300c94589290a7e20e45fd81b3097e055c49cc5790a2123ae2c88ae51632163c5fe858d17fe162c29a9279044a08cc11a8bfb02b214fc60181e9297a32922b1c3b3075e31da280c5910b1e2ff42c68bff0e724364310927915ca0a9e601853f17f5087e05585910b1a2ffc2bf821f0156164424682a707c22f42153c58f0b2202ac5fe8a13000616345ff8c2f0f3e285493885c70e7207543dc8219042a1ed41c182a6878f0e5c3c542a78cae1bc410793df049a09443d48ae517be30143c589311272223445083c708260d3c1d583a3176d087e00180ab0b2216340f187b90432085410f80c701e203a45c28a83054e195c24185630bae0c441f08bd1212e0f2468c8d131122081c4128c950242140449a88eb0aed158e0f1858d0702339466a8207191e1404020857711d610c2153c5910156284c001858d17fe30bc3cf8a1524e2171c54c83810b2203c45c280ed01c216345ff927103aa2854509858f17fa33a423f91730ac645642668bd1061200b466182a705ca2e6a54cc0c7000602ac2c8858d17fe30bc0ea879f142a284c2c78bfd042a087c93880e101e203b42e38b85153211fc2c091730ac6456425f84cd17a20c24391802d2bc20a9c5ef924f17352a660558d910bda163c2c88bfd25ae110c4528da10ff610d23cfc0030bca354c00185e118fa02ac00185e50bc216443628c0088e314fc57240ab815609dc23880ab0f8a1f0400186f10f72086410a87b50b1e489423291bb0f3e15e443080cb163e3064603822704664c540de84bd15e11e263f887ef0e4511c6238858d0b1e304a238c27701550e5e8e184148197127c64d88608157000c3c480cb0dc202ac21e85368157000c06580ab0b1a11943878c0881971e2400180cb0bc247a2065c789072e11c461e80ab0b1630cc0654471884e10942118a9881974f340658d1b1862171c23888610472305c3ee4397987a1e2405580030b1a0e5c6044c3d8f1210f42c680ab18ae30243c494650f12315c2c68c69187a28ac51693cd094a08cc2338d1498d331a40014c3d8b1a315c5158a2d0f12000c61e8c7b0a6e127c37093cc98f710f43c44c3d987a000a62bc78908ca10f462b4c3d8bca120a513c46524451e263c480ab0b1e301c5138a290b1a304c0018c7b299e119424185e5279a488461e4c7b8b1a163c60984650b1a163c609843f18ad30f661885c708e2159a49bc22727f91e262c780ab180e16342bc8c12872f141c37c40ab926e1d041cb84dd000616342c78c13187a02ac3c48b1f185e1c8c2f28c5d88ca120a617c6df0dc24f823c4c58f183213742c58573185e1e2434c95f118ba1c8a3c4c58f0b1a304c3dc8219042a305460c86f108ca4dd464340ab872e163c61e8c190b1a304c49b874109ba000c37887b9042a1ed42b58c7b0cae4c843c486cd0dc224c44468c83163e11942408c3717ae553c94b84fb0155320e36f858d0b1e320a63dc3970b1e30f460c858d1826000c37887b90432085463d85e120ba30542b584650afe121c58f80c7190f487c8424c7b8ad624dc3a084dd000630f41cb858f1832163460986f10f721c8c36f86e108ca45842bf8569186e2e7c58f822f17ae443460a95f7210a0b9449c8b8911424fec1f48bea987b16342c783971826000c2be858d0b1e304c3b884dd08ca51bc3708c3c926f163c1cb8c7b163e4f440018715183215cc2c780030e2a306437887b904321ed43c68937126224e4421888d11424fec5f583e907ae2e245eb95ef24ea2a2c81f8b9e98f70e5c2c793d1144e28a42c68c1318f6000a641d1bb182531f63578d4a98f71c6438493cd144e28a423291bb093e10fc618449d8e6241521cbc49d072e08cc001858d145a28ac21e8c8718d317842274c5d8bca17843604c178f9614ac64d449d893a11948fc449d872e08cc3e9849d0a69230e2d985c50e4512f62b9921322a911ce2f08722815716342c78d871b1231ec0a084bd118602aa1cbc003072e47f423986e10df310f467344738fa6137421e947488bf1094641445d884a179422f43979fae1f341cb822d08ca401c25043978fa6415213bc7c50f865772065c5b70b76112468d4003872e032c6ac87b90432163c001845d0df2128c239842718ba10f45cf827710c21a6460a8c63182e1bdc60c8083195615f48ad93c917ae1a1482f8b8898c71f143e9875884ef318c001810f0b1e317421e8a2708e6109c2208149005a12742c5823908ba137485295ff02ae032c1cb843f1862356437c822f0ace15ac13b8cb3043208540bd8175163e2bc463493d10c661fcc5b18beb076a579a634c53f08b9318eab7845c98bb11cc21380031ab20e5c22e86f90196163c24f84a10fa608cc82a8c69144e30649e686f729664f42239cd59072e117437c800318fa35641cb845d0df2000c61e856b18c6055c065858f084610f421f8a271862326c6bf8b1f1aee317222ec003072e163c2398d71087a11746034d778b1e289c10a8c3710c2) (q (ReplayFast.packedGroup 6 0x1dfa6dcc423088636e484055bd8c8619143ee549baa26526aa7ec4430e7a53f2abfc6830cea171aa9ec589190546de8db82550f8640daa96d0910b8e19247f354fba9f6482c23d851081b7478c127823d0266036c7f055118e664a6aa87c5570b1153ee23d8516a9eb190c324914aa9e3128c60954cfa45a304aa5ec1531fdd52ce2618510a957038c19954a389f646caa3fc6e109b1519e398952c8e231f4c3e2875c88eb043c23a47058e0a1c442e3545182ca06f2652c7f31949510e233844aa7c3119c32a41d3849a074c0de53d18986144a9a8cf9509c63e7299dc4290be24cea999c6030e62112a98cc00905dd4c5e1c2875aa5cb160c28b52df8e660e9a963c7f1042947e632491f8a557176498c4e4d8b7a3932945c4230886528c2e352798846110ca2185c6a4ef01042165275809209f405144cf8846110c0cd84cea4df0b3c143525d8daa0d6a267c533099e171a922c03d0b9e17c4a055221aa7a145a90fcec50e8e3b22909d5f50851482e370845c94bb297c1d68a5ca40f2d3c1d68b3ea40b010409d84fb035a4d628fec7c30fa61b228fcd391060a02ec1a5447588ea21828f4d3e52b9120e6054803d107203528efd41d1fb243747fe90e6a38b41dc0ad51b784aa49da8d1c7f52215461634c952ea2273dbc27c8f4aa21b04241a550e982162e52840c7310a650ca632483292795401e3f8862d2215243e48786b29faf0654a274fc18daa23aa7dfd0fb02b53a0e39e947e9cb33dfc72083131e1933567d58cd51c9539463bd83d49c9b0bdc7f84e2d8be24cda6f6c1b1262d36f602b8dbc9827304c8734dbd85764bd26d0c5071b4136d62f482869b530cd49f94da7855e426c0348fe69b431b842ab84d89b3f1ccc8bf4127849603440934d9d86ba43826ccc303021e53c26cbc013008a01248c24d91861e4bba6c7c557258d36362ca91de9b1304248ae4d878dce0dc26bfc83d03d51ade25486b69aef179c1704d718da604f496f43cd879a0dc26b6c43d08a135665d88afc9aa7011cb064d4b98162fec2548a869a5f1f940e485710521346e07c95bc9a331cdc1b083a69a2b45440e3925c9a2721ac4394ce9ab7e4442672c7f5284933561898f1a99870c0c05d950e99770a2c07b868d127e46a40924cb3856a0adc6f34cafaafe3b82655c7150eb53296399875c97b737b45ed41418282582264ac5d104e9323e3e98c87ab3e0e92641c4852b9e1232541ca8325c931f633091c698f74c9c299823d02924a6263bc5d50b9e17647df4c698b9e3a0a62bc3b728a12fde57e83b517ed30f61da8afe986716d42d6863488e312442384c2f8b7216c431a4c298b7616cc31a4c1784d2571a609cfef1fb1300e91c941d286d3006204819928ce2f4639983a295e30d7c1cf4ad9814206fa54cce2d1e423b3c1878e4c9507103456c49df8492092c52649398e2a32ba494c3a905163b82492c42921e23182475c5f107160af430a88ff10ba04dc14a800b06b120e6902842a8f73013c82847b5864656523cfc26101521fe238bc25f222514063ec87c70d8d11de903893488e3544496b42a780860104728421f844a40da10dc7170e0e171a10cc40b0d461f7210acaad0d9107761c181bc81570ddc7fe40038156000c2c8858d0b1e2ffc5fe8a13142a1e7c10f821b088a110c238844d03ba08545728219095605d484042198b2202ac001879f043e163c5fe821b088611c4222844d03ba08545728197043214cc5098a15104216345ff8c3111d508662c7859101562ff4001879f0436110c2388445089a077450a8a130b1a2ffc37085c7043235b439142198b1e16440558bfd00061e7c10f821b088611c458c8445089a077410a8ae50b1a2ffc50a8a131862162c10c87b5208a410c5ef822903d2192c3218483090e15ac0638290842b16445fd8b190de21ee410c82150f6a20e415341dd8b2216345ff8a15142630c42c78bfd03ba2b94387847683bb12fc50a8a1303ba159428681be83bb0774924908088ef16445098a150b8e163c5fe858d17fe12fc7f78bb70c1630c437887b90f6a140423b8c032516249448e892909561c7c0c08c050a2215ac3c64929942a284c61885650ad615ec3c68c0488ef12fc2c58731248a30a411681e90c9615a2238c79f015616442c68bff142a284c2c78bfd0436110c618800308e21cc423b84bf0e0e49142e3822d11d711ac2b4447788e2000c3848591015611c410f80030f72086410a87b508ee2b945fd8b190de220e638a84bd180911de00183830b1e16440558bfd0b1a2ffc238873120fe1334509821b08861e7c50a85c71862111410f8b1900061bc43dc87b5107206fc04b802d08ee159c2b58715180a1d743f98bdf26a24fea41cc4ab012e4202238c21b0b1e16440558bfd088a2854509858d17fe20e4238822309560a9c572809702ea4aaa153c591054d11c62c880ab10722fec601879f0b1a2ffc50a8a130b1e2ff410d84431862000c47585650afa1c8c36e907f08e123ae2c880ab0f3e16345ff8a151426163c5fe821b088630c400186e10b8e49bc00188390f3e1b843918591015616342be8bfe8957077425548398b1e16440558bfd0b1a2ffc25f821b088a28545098459107207740ec802d008e24e241cc58f0b2202ac5fe858d17fe12fc3cf8a151426086c2218c3113bd158e02296168437) (ReplayFast.packedGroup 6 0x640968173132e28a42118427096a238c28f8fb88a3b008428e8019084e05e42884173804228a40b880192c2e109c0b98e8b145a12d474284f71f5d05ce0b98a228a3b28a473c8a2288ab1a2c35b41738032109c0b985108043008451440278a1e0e0c288402180321474b148e76803300840138019146211542118e4288ab031c211842508aa26ccaab8967041a265c12193c5089e1144504860b00ea449450a961b0942276487180f51b3e04844f295a91039006600c8a2912fe14f451a8ba9004e28c44bf8019145239dc01080c70ad6170c2d885bf0b723ae412085830af203ac51c8a2d139a1f8c330945e804f00645148027147614764bf853d1469009e21196332aae259c0139141003228a42c7856b025a28d44ec85390e4e03dcb0c8a23142a160c2c285790d2628e44cb8a2d0fc21d8c121851d11f1009e00c8a290ad6092c51a85392c32288c50a85830b0a15e407c8a39132e286c51640198032078cb11961d12bd0066b0e96230846109c64f898112ee4c9c3e987c30042009c00c8481089e11443638c2f05660b5404f80f3061a27d675188b91e6926060108027003258ac99387c328491ae69a884f909c23e92253c22d0379115605084548043008435c84a7145227d451a853d130225fa4fac6b90042109c38d89f49d77151c6fdd357085527d61bf85129303109c1c0963e8d73288c35c8a292c3a588c51a853f12fd1ae601083811446109c6fd8f7509f23d32010c021130215ac2e185b10b7e16e42118425089e121c228862d0cae19ec33f8a351472273429c853d0fc2288c4bf85850af202744cb8a2d2b76259a010c423146200842274587831e201a096c3fd080645044ec41038fd61ae2010c12d13b2100c305898100420d3c2118425090e161ca1f8a1502063aec48a89f49d77108c2b58451013a39dc4bf8eb90b0615e41208a390a3a28b24fac65713f23aea2c3c65713f2182c211842512ce03dc22880750b0e12a450a84a1093e08bc11987d30f9a27d44868ebb8d661f8c3d68a3893eb10942138569145a03dc20189f90b1e21c483a833d05c60a241ea83a713ea27943b5872b206623dc4d986332c59161e2b586b5122a209444a81250422090c4cb85870b0a15fc51c8a23225228b2096c60b084a586c8a08a15090e195c75d812d12ce587c8924ebb93f2182c4bf82492ab527e6345868d142a586c4ec49819452129eb0e9623094e257e51a897f0a7e3ae451144a788464c9c3e98425084e14c4119822d0f9615a44c087252c4658744af897f1d7658b451a8241084610942538401076628b450a8a31147216340e4868b0ec650e447b8103112e27e44ec4ebbac46108c213853108a2113c31894df2169257eb11897f0b06257c5114eb98b0a265a2c3c587132d39e629c8a349cef288c29d897e997701fc65d4e45884e1c6cb1f4e43889e11440508c2e9bf7108c27084e30a363eb2096c253013a04b26fcd2f72b85286e1fe851d14352ea62118451089e18cc85a4a3b884658ca50dc89f27f527e605691409303108c2138c9f13c9257eb0e853f14691b667648f1b061e392a153c245039207ba015c7630fca1e32010c2a71f222ea436c8a291f222ea4153820b005615ac0bc837502ae265cb0e8423084e327c4c08f25004216e44bb840d07ae0fb48a082b112be1d2c75e8ef313230ad48d94981ac3a108c2138c9f1f023e344bb874b07ae0fb44afc981147627e412094c28db30dd46fd84231cee146c75c8f831f1e010c3a586d8805700ac00c8423084e060c4c8837524b6588c50d8dfb1bf202744af8e430a363aec73c8e449c873ae473c8e429bf337e46fdc423084e3e2c28d8f889bf3108c2138dfb0a363ae4b218df89bf73aec6fd9643858246ca92dc423084e3e0c7c2851b2c46286a7c8c2a71f21430692d92969f2343047c8536981a20a427c8cba914450a9e5d48383054d3ade0d68b429cf3034497942a786ee3c9c73b82a71cc604f473c8eb726d2316a73cc5dd168606b47924e77884e3cb25d4c4271752138427d8e7707060ddc73c4e77975213e42708427217a0dd47c84ba9884e2ea485e8375084e3e2c2718f8c9753109c1c183771cee13947c544bb808617745d484baac831ccc1d04d5d865a4f8a45ec491280622f46ae563f82f2144ab1ed13f0dfd58ee041914aac730b4415756378baa24d2a0cd419010d58d63e587c10eb155162f99544ab0b195cac25557813a555ab19c62d089d586621184252c3145068a0903f1411584e2c18482a28328248a09612ac6303cc785561387d6265a8a0ca092c260fa48a085c30b6216fc2dc89ccac5f09549fe514183c6009c00c80f312ce090c2b5961b084610940688a1501f238e471b849102460f5c40f89f5107a4502b09ca0907d6584ab16ca350fce28c2b09ca09004e0064b09962b87d203cab14c4270e36143a991c425084e4c8ab13c9970ae6288ab12c7f91016021aaf6c7f12bd911563198454ac47108c2139621832e14c2b0fc0752aad58763989326ac371a942118425022a129ab0cc699093d585e0ea922eac2b0d745e85613884a1212b06c7330746089420c50df8b5616dc30d90deac173f6490d549f849a527ab04c3bb076e2b8a9edd3db041d57ae33f95eaabef1794a9655e7abe612baaeec7190eb5571e1f48286a103030423c477f8ab2))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c07b84030b6617044e4898713a6270c4e0858d0ec6072412193fb0d261f942d88897030a23dc392859113da26f2749ce9312c946ae8af89f293f70e4c8e891ab104a27ec48a8970aad341441c341bb9fbe06eaaafc5df0d0d555e5c38abd0a762e22a96c57f01c211b424255298c5218842e355278ae256ea8ccc0d1233154968f1820eaa03030c3298306a9ef0df41d154c3822600b2883c3d5047a0cfc883546383924484a309462a97f12a453140018002002c0ae484d909a10e294ed29d08fa30da96cc509214918662fe82670bc21d4c0f495f10c2f19442e345998c32166430b52c780664b622ffc5ff2b99006600c92c683a700640e9545f803254b206dc01901b5515e00c95f68e0b0064382543f803255fa86fc01921bd48c600c92309c9b00647264d538032354a10dc0190435158e00c856298630064618482180322082255c0190955085600c8214a8730064ae451e38032478a9eac0192bb11cbe00c872ea34b00648d253cf803256d29e6c0192ad1289600c8a24a78f0064a9349ed803227b24eac01913a94d5e00c94bea6a70064a94535180324f320b5c01902d54cfe00c93cea41f0064907529980324a62956c01925594a3600c928ca38300648e0524980324922817c019205d424600c9090a4db0064936417d803205f28fdc01923f52b2e00c8aca955b00645564ff180323fc23e8c0190fa1418e00c9062a08300648204fe180323f827efc0191fbd3f8e00c8fe2805b006401645c78032171a8e1d46323861e428f4c019012a47a409953278dd2156426d459b8f0e166a991c26504ce2502984cf0905723b5a97bc03f0daa4b3296fc3ed13a5260e4b983f513d24a144c149738b8a16cc2e085bb137a4a144b951338836500c01e9132a50b09ac1338aaaa4b70e4c17289db250a0f843c983d71312278492d89dc9fa717547e9528593b60f8c4f452738752278a92dc2450ae234bc18991c69df309941348ef8a48324f4096522f8b0a123282ed05d090d15962b28c82a2db1f34364515584d6099c96f51298b5e44a225dc4e70975040e3468102917b175445e5141807a10aa871c5c521c50db62e2836ca26b4f5466343cd829e0f32634c5dd18d144b63fa901895e31744b0741d983322bc2045c1d90115238e05b88e288eb1a7423a4d3d800634f26bdc0031af531fe0018c7e9b63000c6d850e580320cd41c990e4801f163400751298b6e54020c4c2630311205e01d881693ff10344ff511984824552871c7372a490db639b836c80e7044c03950bb87564a1285ad0dd28ad4176246857f08f13f5617283e113e53eee2e18e911d460aec6e94fb9a7823aaa7d8c26504d2390e7218f049f5f0fac4e04fad84ca09a474b4fa5821621827c8c26b04ce062c0c689a11d0626a2505c26b04ce0ebc1dd89dd2c82282a7c7c26b04ce06141cf4f8da08e0cf27c5c9eb038e2632108c7650fca4acc10891ca9f1326542b88a2a918b1d843b1876529ed164644b8871113e100c07b824b127e0e561ca82208a4f1f94ae193fb12a5125e2c888c5257e201c2938496921f1f8c4874f8384d6099cb20490f921e48f27bcc98b01a2256a659c0c719653dd613582671d062aacb208fd09d73065cae94c17861a09940128269002e58c24ebc22724e50f0e1358267030a0e441cf89bc8727275c60b8a131eea28bc345859104d6099c13494af256a0d144b28eb90fa61f143e680f5045e089c92083d513c627cc1c9903714090e4e200826b04ce09a43f5824b1e563c1477483c107860e441c990ba9eeb099c13490209de71f94ae14ebd9d563ba415a8f3a9d7325944eb8c171d2712a45094e8b818e4662742c7eb2b862274488889f104a092c132826709521a2c827916d22860afc7494e79aabe44d49a94c7d945626542b78a1e936b26144da89a5133e26ec4d5824518f939de0688d2e9c4b389470e82b71b893916119834c88ab092c22a4c17822a1a9460b4e439c760c3c7554d138b0a05fc28b4cb38cae548264fc56b0a2d30be2b8802a843f0e841cf87c3043d2ea63f186610f1528ee123807f036525fe0bc8386906b090441a90d08f27077c4bf44118fca10423c8c7930f621e4251cc2e50d1a44b43594a358bba08fa518c5fd05a642b2516c6d5267e1bfa514c0410bb241e2511c0190e261f2caec93c6942b41d4689831a94132cec5ae49f989ca3ab24f2c5f10ba20ae430a49d98bba173c75847178be61c5a4d9c4f509e6137c7d849978ade15cc60f4981848a090c53f497f84d609a43be83d492ef0914121895c92cf09dc82e495f913a103a471c325247d21fe06383328deb0344379c2e51c4d1ade1b9960c8b8732cc65745bf91ce46a449f45b984fa0b5a2d8c3fd039221fa2b0c7330749147e0688e108a3b00dca0c44b58dea1bcc88c44279ef23dc42768f4e884b020c363421184223f52010c5910041108e1dc82492acd05ce77f8ea306223d0a096ceff1d460c3c71940278fea445a010c6932611006600c84270042588c4bf961d146a14fc0138a228043008428e8e45003205cc51184251472589c25a8a3113f2108c3f18223025a48bc51644b594761472212c0190a3a288c0b989971452109c9918a2d096a15bc7d784f90e2a3eea211c019004214744fc8a2302e6109421396270fc604b4516922f0ac208b40ee9634825b) (ReplayFast.packedGroup 6 0xb9407b8879113e0f6a1f8c21d13960f741f189f301a208741ee83f7004a005c079839304d21bca1f3c3e5072603dc201826b04ce09a40e58f8b131a27ac06882e5072a31b47148e2104420e440c2839f13b90f96125824313190f7603d8a3687b70cec3d995c2871b0e341c88eda872b0e4c172887911220cec3db91be871f08841c78f0e843b01ec34941cba5be2702067c3f31f5d01ee4b2807700f64644517807b07be27cc03d80cf07e60f6c0e5889f229e28120e5c3f307b60e4c34680f7140a453c7c683f307b61d943f183930d1a03dc201914f114226540e383dd000608841ca83e6819f0fa403dc077019e0fac1f881cb07ae01ec3f18a2e80f701ec51783930d1a198410e89f287871a34330821c8397009400b80f30f02048c2d985c10ad63e242329225091240a434340cf80ee1e0409181cb0786033c1fd87931f11033e1f0856b0726253c4e58a0513e6033c12587e5082a489444b925714550f0e03b81cb02460f941e187930afe48948dd87610d2216ec4e046918246092c8e586571fd516ee1c9826504d227ac1728e9f19a23c7a1e1ca05078627244a683e113e2033c13b87f11fa21646050858782e206fa1e1c24b0fca105444c891d112e223444f8699072603dc20182670b1a471c015865707c218c4af689f32312073c81589d104420f0c3a587471ded0f9609189950f020fec3c9826b04d20f943d88761118a1d8c1ea89c9038a4da21f2c78107f60f9450283db04d609a43f291cb26d2195c0e283d50f8246e21f2c78107f61e4c1ed839301ee27044e491cb0cae286c1f289c683971e0413285b30b8209a4343807b1e16305c0638a2f072619847ea8a1480f717142d985c10b76273203bc1cb00f601dc4dd41cb8b0e267c1c9826b04ce09a494289a1039626141f089a305ca3b5c77e838b1dfd072e94289a100f626ec2c3899f12aa0e4c135802504ce09a400b81e301a203cc2c883d713460b947148e21071638aa03dc587133e25541c9802504d2005c1f183f7134603cc37a898480ef25544b782471f22007c00b80a30b0e267c1c980f71292100c132825b04d21a444c283eb07c226944d18d3d1de60b9444f88991bc23c1474b822110d6047c03b807b039a072c18d880310b2552a348c955048e3e442c3899f072603dc2018025002e078c06880f318fe16441eb9491134516460f18781134a0fec69787931355161e1c9895501ee048c20183f307ea0fa41ef8985137626944d1897727f6071c44f8897112a16442c3896f1f221a3e69e88068b0f0e4c20192851a8a26844d4858f0b0d164622d84650aa626aa1fcc39312aa0a2c4ac43f18ffe048a1cac39511f90fbe3b8944687cb18c44b343dd945e25941f28a0487b7090c4ca43c588ca122216ec57128c5048e09182dd145d048e1ee812307c60fd41fb8a13139627cc502896504960e4c1ed82e50f62476c439888f237e071c4ca412387ba048c1f083f3146e0fbc50940cf87260b9407b8ef3112e21c419d868f0d221a2444683c51132247443587650fca092c12d82b30c621b0432b924f06321e2c06785db23ae4c1a1f7c965140a272c4f9824b0fca0f6a091c995146e25941ee812307de1e4c1ef83f1113e149c1ee8a0487e3090c42183f113822804068857122910fc62c880d11a5e28aa1f7d19107f5048e5098995146e2594121812307be28141c98527113e225c43889f3135e071caf4930107cf3e3c4f1412392ca048c012801701e6272c1f383fb0f26265401285c108f20e4c07b800304d6007c13385bb04d2090c0688e271c62388c71c84911c6e112c741925b05160e444d289bb0b6226aa1f3c3fb0f26270c4c78a1913fa39dc50843dd87d200941f5801701e60f5c4b2839304d2272c4f986f513290f6e1c982e524a2105216ece9302470e4c16e868d12ca03dc1ee8123140a28dcae292bb0cae198406395211395048e1ee812305ba0e4c51b899507de0f6c8d589ca87bb048c1ee83f113290f764b282dd02460e4c07b868d04ca09a450289952b8a4aec1fc8657018e3c2c4e5412392ca0f7416e824302460f9c06889fa87cf0f9c4e5412385ba0f741f3877304860e4c07b87df02462074438907507da270417289ea8fbf03444e54773872603dc3f5919913950f9e1f48a0505ba0f961c980f70d1a571465992ba87bb0f7c4e582dd07ce0f741c980f701a24aec1f183d7141d0f760f1839304ca0094134801712d60f941ee80f312ae2574ac2919487cf1e4c16e877307be0f9a3b9c781077e0e4c16e868d01ee48a41ef85810ae21e4c0f186a913860f5c2c889c11d0a26d21f3c7e30726258c4ab87630ae2198488f897085bb0b741f383df13e50f9e4b282dd07ce28bc8d4839301ee272c4f98995140a03443c982432332474451587df0fca1fa440f81c9146e28cc41e877303e219ec2b58c7d0e261eba8d4c96505ba0f9c1c989cb13e62654068879307ba090c8e88a2b146e207c0e48f89107a57ba2c0c9bf0f26272216ec9650b020b74349c3f5146d0b76517858107d20b722c0c96507ce0e4c50989cb132a0b9412180d123b646a48e843e787d628bc4b2839305ba28dc50983e707f227cc4e582e523ba476c22d88730b02223c8c48a2a85bb0e4c1328267140a1f94ae1889f104a239c03a903b04ce01d413289af0c620b722c8c3fb0f26)) (q (ReplayFast.packedGroup 6 0xfc867458f8bb243ca2c0c091005913fe1158527046e1f1c2ca87d5037a13fa293c7c70b2a1f540b8838309ff1d644bd440f89fe362a206cd690a36358a1fcc2c1010d0fc62548bfa87cf415c6a143e5869a0a249c643dd8a2e321428743db90224b1a1e0c05700b24e321cac5cd0ba233b21c7d3631ac10e362c1871321850d463e987c50d421a7412d8758866f51cc14c94a504fe0a040ec909124610bb633786790b8d0bae33886810e5d0b962548c0a852b01148fb425b8e321c242e3421d95622da429f8b5c842310143fa95fe8397339449e4185a83a48e209fcbfd15ca18b4ad14123864a080c33340ff821e044c92440fb827a13bc25c40cf8bb213fc3c38801086101ee3a3842900ef22ac453890b0ffa1bea02ac0770726099c02a807b07d20f7c4f580fb04d6099c74192851f0627bc4bc853d13ed01ee02a807712ca0994012826704d2005c03d80ff019e0f5c1f5898b01e63de409f924a81ff01dc132826704d203fa067c07b00ee0e4c4b282b3003e09941338017019e031c1878e910516496c7d89285023e0a52067c0cf00f6015403b8265004a099c134801702460f840798e1b027f388c15a812c82470e4c13389eb12f24a1407dc92913b5033e03b89650566007c1328267002e069403f80fa80f701541c9896501ee01ec091848f04d609a44a589d3137e16041f083d70b1a261c1f289c11a5e15c40e487e50a4e16c406480cd1bf2227c44c8895123a154c8908c2f10ce13c43698efd0312419202ac07707262594132802504ce09a400b8055019e078c07986f5030a01d403f8973051604fa0c2c269072601dc4b280cf004a015400b81e301e61bd403d83bf07f60acc00f8267030a0a2c6ee80a3278a3b841d889d0830b09a41c9807712ca033c0128055002e078c07986f50566007c132826712e6069407dc0a327cd033e02a807707260994133826901f6033c17280ff9dae3a5c15a8efe819f033c4c340fb80ee259402a8185072603dc12580ff018e04844118825113a0f6c77980fa830b0e4c132826900ea01fc0c2828b056e440c4b9418584ca099c09fccaf1d2103fe02a807707260acc00f826704d2005c07f8ed71bba0b9405181a5125225ca07fc05500ee0e4c159801f04ca09a400b828b01fe3a5c6e982e5014606944b940ff80ee0e4c14589650496015403d82b304d6007c1348017056a103c44f8897111a03fc0518de11bca0b941e081ca81ff0efc20683fb0726099413481a5250a05c44b989e905ca56148c4821113c215aca4f405580ee0e4c4b280f700f60fa41f983e500aa26744c68527113e209407f8121018e548432b867f13321a34aad860b264503fe1c9826700fe25b494289291311015602a83e9140901564b283e907e60f9403b839300aa548432b93230c1619fc517868d2ab501564b283e907e60f9403d8a37018e071c03b839312ca03dc201825b0fca149c8f08291113e225c001857310862094446880703d604848e79297027e00cc02a807f05d60574414894f0ff101ee1fa807b00ee0acc1c9801f04ca099c134801707c60fdc4c3898b05ca3b5c74b828b056e06144c4407b80ee09940128267002e078c1fa83ed07c603cc4bb807b038e3e2c4ad89bf1ef203fc9258e2310460ad44af407b80ee0acc1c9801f04ca099c134801707ea0f8c03d895712b60b9476b8e9707f20adc0c2d2850146378203dc78107ea0fb41f1807b104a00940f1801701e601dc1598393003e0994133826901ee03fc37a8185043a3a441458973034a01fc14ac0a31ba508761fa878101f6225c438839301ee099c0e58337127e0bb43469167139e19ec77741cb872603dc412840304d6099c14582b712e626f40928e83000648ec4e341859c36461c71140ff872603dc01281e3002e03cc03b826504ce26fc7bc924b128a0adc711407b804a078c00b80f300ee0e4c1328267113e01ec07b80fb249603441ca8e2313d60ad420740fb839644bc20783a9130501ee44f88910726255c4ae80ff12b501de1c9807b00ee25ac1f683e307ee0fd44ae895b12a6255c12281c701f6224444f80ffa26e46fa07dc07700f625ac1f1895b04d6099c42180ff01f60d444ac8e83250a3e0c4b089510a7a25a207fc07700f625ac1fa895707260f8c4ad82e504d609a477e40fb84b601dc03d896b07ea255c1fb895304d209941358947004a005c07983ed12ba09141c983e312b60b940e3818501fe03ec10e80d31006220442f87f910a2099c14a838d260e09e42ce8359071e3c641c58edc871f01dc03d896b07ea255c1c983e312b60b9413487a91e190e3603b807b12d60fd44ab839307c6256c1728fac852b099413382690cae0c547478ef907164a8c14a421d9c3238a40f58157007e04ec4dc87f91c5e2144aa5418580ee01ec4b583f712a60f8c4ad81c707da0fd44ab839507260b944ae8245080609ac1338269030a256410e8ed91a160e3a10ec3930806099c134821d071a088210ec26704d233bc1c58d0e830b01dc03d896b07ee254c1f1895b038e0fb41fa8957072a25741228393080609ac1338e83073e25840c2858f044101de10e807b072603dc03b8123004a005c1ee83ed07c60fdc07983e707e2261c4c582e50b76570c44b8871111a0cec8c487b7132646fc0e2916a8b770fdc3f587e91332266c3178caa87b7) (q (ReplayFast.packedGroup 6 0x22b4485842918c236521c7cd2b193a06b42738c9d071e07742c9871f02f205fc9ae44e7865e0e3c0b08d4d09ce0ae42e881dd09ba50049688859027220bc9da856e871f0cbc6a684e70ba2077426e856b1a560b0c40181571fda14548d8838e900732741978d4d09ce34ac16187d50f8e1d5c2e881dd09ba46c46ca874902f22be2273cd3109ce01049ca44e7865e35342e781dd09ba10bc45387fd19964fe440184e7100e4ce41bd8d5e900f0cbc9d08d4d0b9e077426e90ee90070cbc0b0480199ba35746d546919fee229409b813b0d211ec60d4935a8d231b54a0385d91fee4d6c45583b3263915be9c0837727711556188892a87f3338c9978c90865f165469583f9100e200422684b900a6200c1979315070a15bc2aa869100864b5c45281370f62317c625852718811ec616092f48d234e0c62782b5036200d404345559016204c09b88af25ae4e0c6b08d8b0a4f0e2c0a0432f900212e400d8691089a201c1fc8d2b03ba15ac11d822b0a1e1ec429385550ade0cbc09a817f242115be0ee84dd19ae4e2c61f81b105764a7a2aac8010972201c2ca859721ce006c029869100961134695826d0aaa15bc9988c4e9007200c0ee4801900e07742b585950b2620041fc81dd1b0a201c69584dd046e1f541d18d63101a33641c28da30e96176436a963c901b334415a82c119fa28c4629480787f234ac0ee84dd0ad616542c993b30272007425c8d85103e32b225cc5950b2e1ffa1fccd2b03ba13742b582370b2a08ac3ea859307f24d8c1d184b9037a4ecc09c801d100e32a46b081ad158e0e2c67d85fd1462208c1578c4f19ae0acc9c0880d2625201e2ca81dd0ad6164c25c93b302720fe49b18d2b09ba201c40f8ca0900f16540ee856b0b2612e49d9801d004604e41158237037a1f541fc9363074634ac26e8597100e207c648882319260e2c56381b118724f8c64180eb24e9208e2fe9638903f06b440ec04126b1201e2ca81dd0ad6164c25c93b3027208dc3ea83f926c60e8c69584dd0bba334415a82c11d6e324c5188c3889730fe464286cd275634ac0ee84dd100e12e46ad48098e9641ba403c3f90faa1f1c9d58759046e4d8c1d184331a5635846ca874b08a234ac5188cfb07162f1a25cc74b0bb258f21fcc1dd0ad6144428782370faa53dc0ee856b0a22143c69584b9070a201c26e837d14620fe46718cd7199e30fc9de803711c90fe61fc8d8b18be0b0466843f983ba13741fc8d61189e4ef40d88059058200d499488d687f3077426e804325ae229445788cf10264ef462581b100b20fe2403c1dd09ba34046608cfb06fa4b5c67b88a5119e4ef225cc1dd0ad6143c288843306fa12e421d86fb081a362c1c588072a8a217c45692d725b912e60ee856b0a1e14443fd88a5116e234c1be843303ba1374404840d1ac235a4214842b0b3a001425c4809916e234c45d880907164ef4aa28807856a4b72401c56b0b2a164c400d05706fa143a3ffc5fb08951f7e82b8d9a8f674f9401647b18b2a164c2cb801b003a1ebe9b984788f2701047df4773808242aa37dc51b08751bd66608ceb19b2335c6358ce321061bce28d93a28d2719243d483270d0d1a462b585930b2e17ec830801b190518be01d92cc88ef047c23b456f83ba137411d822b25e60c3409a817f01e515560ee84dd1a0a33b46ca8c670bba0adc8d8454d82da00b2293c56b0905148e36986d507cb0f9467144ff8c7a18fc66e936f1989139e64f81dc89ab16542c98d6520ae36921f3c5950b2635bc82b8db687cb4d8c667420f87ce34920eec20f03ba05846a682370b2a08ac26a83e50a4625ec3a684ff037a139c1c282b919a5148e11b8595045607044bd44ff8b2a13ae050897a85cb0ae466541dd85ca0772274c6250b8d0b96172863309cd077610782370b2a08ac0ee897a87cb0f9460642e9876e2ef2172c4e905ca0acc10782e90ad6123424193a90e2a30ca274c2e90f8e19ec3ec86c689cf0f945ae44d5841e1c5417443e5841e0f9427583831939103e6b28d670922358a1f2c20f269a13dc1c18cb485cb0ba43d4820f85d215ac3e787c70b2a164c2cb87af07ca573c01184d5041e0b946dd84e71b290b96274840e841f083c3e387cf0ad60ba43d7867b0d0a0f942cb847f163608ec1158bfb170e148c17284fe8a4708ec1158c8101a213fe0998a8685d3083c27f82e9181d13fe2c9899709fe15b459344ff8b26265c59043e5841e0f9427f85230a9a149c2b785548a4736b427485228aab164c2cb8bfe8a9b124426f854c8a4736949a785228a9b13d46dd88471b45149e2cb8b1889ff13fc6d7934f1b66148e2818c9c89ff13a46d943e5841e13fc58d82e9181e19ec34286570b2630246058b870a9a165c5fd868b0fb208ec1f683e317ca2f5410991931a2a2e7424882e307c913fe10782e9181e19ec34287d9047616542c585930b2e30b45c383ed07c62c6c5fd8c09180e302c5f28bd503921a2c8a887eb0ed6345444f889704260b8c44a88f7173a155429183e485d3083c58d85930ae23022118c0f90d161984859420f8a4e13fc9a6820f09ee137c65a420f8b2608c41078c0884630fdc607420f89fe08dc11581dd0faa0ddc1d183e107d615ac1188527041e03a42ca858b0b2e2a1c5f28bd517f6301c5dc8ae9048e0ff43f295c3039e03e40c782e88b77) (ReplayFast.packedGroup 6 0x17640208505085e22ac48588af1062229409b81dd046e1b54955813b11e60d6c3808241243908de0f38d310bb20104282842f1156242c45288b10ff60f04172844d1a7e0fe49b784d50c7a08dc38085a3128a1244147c461001210e211bc1e7014e34c42ec80410a0a10bc0ee8d47046e078c1068c750ee508de1fc936f0cae229c46488af10b634c411b8487265a0c9433083c105ca113469f936f090e135402286671a6a0464440423785ca08dc159828f26de121c82583e483cf34c42ec80410a0a10bc45288cf0da655e407d853d2ab1029e69885d90082141421788af10b64cd40f384af014e031c32b828f26de121a147ccc506e63432053c25f1a6217640208505085e22ac48588af1062229409b82370b161b54955813b277e23cc1c8835b0e020904200828f03ca473c89980a7112112be0f38d310bb20104282842f1156242c4578831114a04dc37883c105ca113469f88e5128a22f444e8a310712501c26a936f07f315bc68b41e79a6217640208505085e22a448488af1036229409b87fb117e1bc42cb83c105ca11340ab8d3f03ba351c2ca858b0b2618fc054907d20160c4c9f9900307fe1d9435586b101ae035419a80f70f02078c0f381e5095223142c48bfd244e2514289940711264d8c67b42e5846e34c402081dd1a8e353490b88a912120b949b7847b111e058415e8d310b9e34fc6888c791b021abc80542e59a721f643e382e50d8234c40208d4d242e22a448488a70ffa22bc41885cf19f208dc0ab841b03ba351c2ca85230a4e1844257938d04be0ae467584ff0cc612d467693b12a624e7c1fc44af85ca148c2938d3f1a6201046a69217114e23244578831114a1fec67c823705660f049cd84911a064ec421c84af00ca00042438119034a4412293cd3f1a6201046a69217114e1ff411b86af0c1e33ac4f281608a470b941e080490fb21f1c69f86c11a6201046a692171152242445387fd0b9e33e411b82b30836165c6aa86af201e18f43318611061a0a1c2d585e926f6356c69a84b50922285a172c23705660f0417284b9865a56ca172cd4d046e0b940b0429383ba351c6df847b1b5908de11b88a31a6108de1e0829309721d04293852305aa055c11b8595045606f4ad545278526229c3fe88a5026e240c6988d4d19f2173c3098ccb1a9a0f040ee8d470a9e0b3c6ad8d2b1a064e7c1bd8d430a4e34922a7c3c1009234fc357854f2b660a1c2f48dbe8a9f165c69f823b04562d6435d94be8973229c3fe8d310972353467c909489730a4c1e084b90a460b545b44523915e20c445287fb120634c4020815703ba351c676939f19c613bc1fc81a50782113466c85952b561bec1698cc089730a4c4578831120634c402081dd1a8e200c676939f19c6316c6694293914e1ff4455890b115e20c445287fb1a621f1c3ea86f10bb212e469a89470a462394149875907820b540248d3f03ba351c3ec823b0a9e11ec3da8fe7118a34e49cd8cf48a9f34c42ca83e72b56069495542938782251c29193e3061a0b542f18d310bb222a448482930b4217b42d186652ab21aa43a08634852734c437889470a460f049f1830d0a0a010420d82930b4a169c80184b5041d0a4e32b8d310bb21bc445788311156242c4a3852311ca0f0416a85e3114e1ff425c8d350a0a229442e81dd0b16164caac87010e821f843c1880f0c7a18e431f8395113a0a4caa284030e5223e444a854f16c9227667f936f19e1203e4528d31083626b447a4523928e240c45387fd097234d469885d9114a106c1e08523129233ac27f889d05a6330412f880e913b34c448185232ab21d042ec86f11156242c45788310b2a239467195ab26c6069444e494992061fec69f83c103ba351c2cb847b19ba12449cd8cc105a62d624a3c8a70ffa34c46a68cf9212a1d2469544b99a6217641e0937b00ce12e42f68d4d0e8e18524a2cc2b1a6214142ec86f11156242c4578831114a04dc02088e51b364d8c6b186d52556003c9bf955892570b545d9490399a234c2472cd310a0a01040ab81dd1a8e164c2598ff32a36144c9c948d7807a41ba469d4051a61231603282d322ed22de0ee8d47046e08ac3ea8593258a24e42c481710379203e2f988f4900f316c6bc43c1988e1f5469587c7101e1d6411b822b0382201c160859503622b0c8d98d951a56201c1e092a4901f22ec4038d2b03ba351c9cf82c1006a33446c588b71952203c4168c5a917707749b58d46916f36f46f69382913b4aac667488f83ba11f46a34807900e332a440c491095d21ce22885fb0c69219e0d592aa90bf16bc31a48478b2a164c9d3482383ba351c671938f1921163e0ee8d472762163c6ca8cbf09c24e3c6dd458fa76207746a384f909c632a49c78d8a841f16542c98d5b0b1e1b54369820e900f34ac62381b1100e1f543e383810eb2208c3a58af890470e046ad480d8daa0e2ca038fe918c1201e11b822b0381200e1c087d50f8e1d62349c66f0d8d163e698906f1ab515be9b18d0c8a030c5445c44e78bca1a4a1eec03500ae0adc04343958a0243221c7ca0916d10cbe671851b271507760ee8383071d07761978d4d27120e3c9fc81dd09ba15ac1ca8cd31b0635cc1ee86cd0b1d0e560ee838f065e35349fc839519f215ac1ee86cd09ce4cdc97f44e7865e0e3c9fc8d4d072a077426e89051206)))) (q (q (ReplayFast.packedGroup 6 0x193c23c480180721f861c58fdc8fbf30c42b347dd95ba2b1c5588929158111b6255846d01891f660ed81d700591f563fe85988f9f06640aa47c79fd611fc87447b38812065411e478f82ca05d4872472984a6042411e46f5904252b2373d0b90c92121a25fc4bf1a391b060e487e30ae248f48b89120851f15cc147435b8dee15cc3c841e580da01a411e405d8bb200f436a841d027614147fb92ab0c2e2294455824120de079409b890b280e0d6c380818b0eca1f843c794f3123a1e7c02e884888ef00dc23b46bb8b9a3f02334c063011e01841f2463d8a0a46ca31cc0491b6918662ec90fe8c2f1414479907727e1184e2fe8a310d7e49b42e3873705c9045608a90988c2302fc11e45ff8bb600fc96490791242216ca0045e98cfe44ea2d3c7310eb91696202960d08c2107c30b45a18b4206c40d58e528b4337540d68dc6801f003c8834211801e08422cbc00f23ed0a5600782948b2b003c30c4593801e17fa2c7c00f2935162e00795bc83a7003c0e940db801e036a2b7c00f1985153e0078c7a8a4f003c6c34219801e0862291c00f180113fe00795fc89df003ca8944d5801e57fa25ac00f2be112be0078fc488c3003cb034437801e3fe221ac00f27d1107e00786e6881f003c930440d801e40ba200c00f24f50fe600791fa87cf003c88a43e5801e40121e0c00f12850e5600790a88723003c7f24359801e418a0f4c00f03d10cbe0078ff4828b003c0a242e5801e1f7211ec00f04790a4e948956a82d7093c0b5428f8fc2527211dc2451992434a115c24d27be06f2107cab12b122d720f3c72f0eb1077625191f282c3003c13387950f3a19c485485c681f70f2c1ae882a801f07746a383c11a6234fc00780fb018e00f420f844d041e079c32b822b192233649c788bd02c241b466e86f5114a4dbc46288bf1b523312115c3c1001e03ec20f844d1a6200f40ee8d47045632b49c7838506f2366c6ba858f1b46358c36d8808845734c4115823b0b1e1384149422b845634c407d803d03ce41b445287fb0782003c20f844d03ba351c14786fb0876211c9c78379081908ee1158d3101f600f40f3906d114a233c9de829306fe098c69880fb007a079c69f906d114a22f42ea800f083632c46498cbf26de17cc36a930d192d08ae1e0800f01f6107c16a93e30bc6079c32b80c7047608ac0328395116e04cc93a428f801e324c1bc8cf6846f168423041e7841e003c07d841f0782079c6488d5d1979079e10781dd1a8e079c23d8fc283cf07746a3936b03ce083c1e0800f01f6107c4008d311a7e03ec8a088a5119e1fec0ee8d4726d64e3c10783c1001e107c226837f2732336441186d327360cbc11b420f801e327469880fb051e4bcc186830f062a22ec6848d55001e03ec20f8d31007a07746a387cf0faa177c32487ad0d0e083c6ad874b2bc90a3e0ee8d471a62177407d803d085a22bc42d8fff26d6079e26e81dd1a8e4e3c69893451f7903ee07d81e703ba351c9c78d3109c2350a0b0c00f1a62138441140fb98e60a3c6a680fb11a60582147c28f0782113469a428f81f634c4021928f114a04dc3fd81dd1a8e223c0f3938f051e369417286fb19fd0b960ee8d47271e223c6d283c1008a1f641338065146223141c481411aca051c3d9428f81f634c4021928f114a1fec69f939b19ea34fc69880fb00864a3c45288b10ff61244053813703ce0f043ec823b118a0a3c7f34237a70e08da147c3c114620e240328267008a02dc0168139028e0d6469241e7801e327207dc00f1a620f0407d85cf0baa17646a681e7192224ac65e41e78782079c16a8bb3272d079e0ee8d47090233aa07dc88f001e34fc69881dd1a8e03ec6a68c9d274233e49c78cdd085222943fd81e7271a1244197843483cf34c407d8d4d001e4e8421488a70ffa33e499b8cd281f70f04226888f008a003c69f8d310fb203ec51888c50712079c66c8cdd1922208c2148491114a04dc45881412616333c6628147016e50e20f3c3c1118a0b4c3ec823b20963f9a07dc3c1089a0a3c07d81e719b10a3e0f38cc081f7223c1e080fb051d0a4e00781dd1a8e4e7c1c28cb4851f34fc6988cdd085240449cd41e7878203ee19593e2801f34c40ee8d4703ce13bc07d936f08f6223c00792f30cd231bc644400f801e34c40f384ef008203ec21588a5117e223c0ee8d4708f64dbc25983c105ca113466286f519d631ac9f983351189003e1c08d310082079c09e84ef01f610ac457883102ba069442d881b114a223c22d800f05ca106c1e08d210526322c1898fff0f3e02a406a8ced00a6046493a93e281f734c40f384ef008210ac4578831100e34c402081e709de10ac457883107820b942268c5b1aea34c40f384ef008210ac45288cf11621fec69f851b0922029c07d42378a36124421b41e7801e356c0ee8d47273e350a053c5a50b460a3a007c1e7014e34c42ec80410a0a10bc4528237001e349211bc8b10ff60f04172844d1a7e07746a385950b2609ac1a7905707ce366c23d85df09aa0e449cd83f91a02192451885fd06c2171a053cd310bb20104282842f114a22c41e082e5089a16542c980a703ce08dc0078391111e4d1a1c8cd3f0b2a164c26a930b081e12443ef400f9a6217640208505085e22ac48588a5026e22bc36a92ab02764efcaac8401001e4dfa11bc0a71a62) (q (ReplayFast.packedGroup 6 0x3aa26aac257221135465348dd29a9b1904459c0b1092222cc9cd4d479fbe00b40a281bc9a8739847888f2125563c8a69fc4090b8e27a420f94e08e2f107438b4979892225e269cd59115b903ee186813127c63c2c13488f929be34e404780950c3a34fc3e187c50fea1fbc1d288c50212036c1fd80fb074534fe80c86c7118a1f4c34a9487074d34e6186813127c63c2c51890db13491b0e3f890df25521b0c3ab869504b531c66388d51062a331a69ac5ab26492dbe289855715d90c1618283030b5a004c1434b45968a2d541d68b6e9a633c6469883131d3134c670e83111c5534ae1b983a29a4b51ac7a94d2186ba0e9a68ecd071aa20c446634d17a64e144a688c5f90e7d343eb0083049a1b18c417045bb8be216ea684c30d25c6342233bc66d0cee410461f44718c8211c2685cea319a23cd2212c7ef08493426683926518e134167808e3506263d4a61acc350111340e2e785cb1ea5340677f8f43062638ca67fc09f237933f60208e4e99f70e8c67187c30fa63f6a67cceab23623d2a67bc24714b133d6277938499e30904aa74cef916a4e12676c64710c133ae1eb939099c727a41d14cdd93d2466a66cd36d0909283e1198227037927ce50789f299af54241fd42198bf217f466b821892cf187435e85df28be259c3354cd791c64082669c04520e2334a4a3c947008a06fa669c91318dd333e9f18ccb86fe06fa664d0b9090d3316282935a998719542e34cc199520b5a65fc4c30a61240e4818ce88dd74fb426786ea997b177c63d49039206444265ac08f232d32ce560953b174932c65a4876516d532be0bc838e995b012c0df4a698bc641224fbc0e90cf60fec2ef861d190629a404789f68ef717642ee94b71da91dde1ea87770ef532a62fe84ae994312d426a8512993f0d741fd4c9d86820b5a60bcc1711f654e2360c6610d81325e6a9805b0801324e39e9352992352f47fe4c8b8bf65812644c7d7046a14d2642c6551041320e0738a69159123569ce88d5259d31e63bb83d493871f2c63c456f938615ba4e3d255138e4b8c082823c99034e144a34c7fa70a016a63ec7a90bca31ee2c5868698c319446304c798caa27a228ad2e90a2931d63be944498e7121c246846b0b1131be02292bd052931b6340867113d131ae92c8ac981be03a401683fb03ae2b222d9c5c10b661a1a633c409045a08cca6f80db24b2317a630c3d30609317e1ea83fa98b711a44304c538f8245b2627c7f308c1312e873845683cb079415443cf8f960f3c1d349f7a3ea0f523cdc79b13ed310697c82271881311ea3784d29883525c2da84ae987f27a41724c398f960f3c1d1400f86ba003a616c25b0ead0d1e20583471fce01a45754c2b80d20aba60bc08307f50d961b283d4930b0a9419a839308160f2c17d83d11fc2003a4c1c01b13050396072898498030fec1e5919a97cf45741fd4bc7866a0e4c20582e5069627a430282ae977b1a6c19a839308161fc439782e497770eac5a24bb187c2093c194813295d70e541574a7da94e0aba53bca7d14920eac53b4ac986c60f52534c6450eee171a4c1c011130528ce6c687390b8d28ae7ef95c094370e0c9b04a1997ca2b7429d8bea937f2ebc4df8bf2942f48b487341a38dde100426081a2942b1c14a3b477b8ef6171a509c36f07aa1df42694a11836206b46e84a0f9c2606b46e04a0985fe171a492c5cd124928062de86e693fb155c9b649fb8802428a4fbc7a505c927ce7098dc493e3083433349efaa1e121a244d097091127ae5f38aeb07562eea4f4c73b0e6e171a4f2d3051499278661889dd8956159a4edc5bd06e1193e32782e493a70cd41c983cb05fa274612d8386939f47e41a349cd8c92171a4e4c0fb070d249636a8924881f0cd41c9840b06123f8c4e141f5881e07fc0fa8962938f0f4405f939093870f4411e49c189aa171a3ccc7990f460b924dfc3b315b926f604194c8937708a411c81349373162c3438083132526ae05d8116934b540424349a38fe2096c39787568d771d2435d499d816a03ca4cdc5e726cd266698b8ad893270d64343498f851206e420f839d0b16171a4c6c73d034213bc946498b88ce439a4c4c289037208f47f084ae930f037c9a94985855e478c7f0823c93070074a1c49798baa25deaf3893492e3130c266858892cb02dc4b2921092db06ac4519053011125ae05b8653212e4a7423c496989e612b4af9842a92cf1afc31884d51825259605b83e503fa01b42064963834608f24b0c24d1e39257e9ee87470fab1f54453495d9fb2114a1acc72f06b1256e3ce84b480ef1d1c27c807727b925662e7940a92af095c09949558c6653024a9c25b28ed254699e875b0bca1cba4a7d1e3047925360a3802c9297538c2f1948292931a2c8a148039862200a4a3c05501e60da67ef900886030da4180802c928b29ac53483ad14dd250e20383e307a61fdc21a492baa2e3db2481c799086923e611482390265239694c80c50059234e071848901860cca467c1ad1dd238ec7b788011e5523263e187d30d8d1f860d687e091772ec45648d58916f3c0c7ae489d9d5e3c1c1888f7691230c349f192550259223e2ed940091034a047a1459b9212166a423cfe30a6120ae06f802c90471f5c3e48758902b086c0f3480f818202f421b48078b8e1a4e34a86928f3f4c443cf88149007) (ReplayFast.packedGroup 6 0x614741494b813603961868cff129603926afc607215a439c60985c72516132c2c44d5d845a03147f04d5989ae42f26aac4091fc200b411e814f074d30b6399858b185932fe7758f691e0e3d846a68f58976b2d541d78bb484330f84813858881cb039410c8cad8fe21c443644c878fe247f400c85e50ead320e5588b4f07562cfa59ecb4d07562cf24b1c3e712c5319e1fd835d23350a4e149910e944b2894a144c398036112a4bbc3fb187225da072c0e5043211625f3c4ff2c0a171a564c0431c3926ee2e79349085123560208e0e8f9f066c65f41db818a478c0ed83fa8c271b543698f8489773c54723830f1d7d039604e88d501be04a40958045043233fc309826700ca4b0c0168145080203948e481cb8d36567a072c0df005a039424080e908fe0864629867b19fe0c341fd8ac90796075c3e781cb1e6a3ce479f8f251e7a12ec751461399ca039446a90db24b203a4022821923fa314c33d8cff061a1aa41fd808f159209ac1ea822d074a072c30948d5a932537c10c91fd19fe23544dd869b190d26ee46a8095011e537c10c91fd239226ec1d24a35a83a113a4fbce411d6a0c3c78649bb84ce039433d830d07464a341ae810517cd259e7198f411e6a25049228ee091ab33fc0e582190f8f3a8c79a8cd112821ca67ec844e8c273b847a08ea30fb23cd228dcfe101b64f941fd835d18cd08663168218879f3aa477382b51e710ade7558f4b1cda3af4a51421981ca235428d80e901ca0c3467f851b195a086404e91f51376534c39490f5020e45dc92c847f0bbe04641fd848122b2187464182b71f1228da15bcf4f1be23abc51a8eea8433146c0748cad0a36039418683fb0c2647d4a698219228e187415b835d13ee0f5413383ce856f33fc08c82ab0396379c7518f35146a3b8210cc0e50a361afc3e3866f08fe32b4309830d07f6101c35e85df19fe1aa408c826924b2238c08490db0432517c5e38967096a0a8c81281cb1bce3cec79c8f35056e3cda309c30d07f603942ef844d08fe19bc3099147118a18740478d551eea320a309c4070d7a177c13492590c26436a6aaccff0396354677f8f3b1dc23ce46a68f368a37039428d88d58d7e509228dccad29be04c467f851b228e231446a8d510f9652641d292409aa3039467f86bf0d7a04c447c82e5013a490439e897b1fa205aa46accff026232b428d9147118a537c9fa830d07f623541e794992481271e71a8ea5061e3c0246ac30d07f60f54096835d28a9146e098844d29be146c072830d049e36244e3451b81ca177c324826919fe04c447c86bd0d7e0c341fd83bf07960f4c21a82e505da27a404e84b509aa072c79e8f351e6e3c947a2851b09c22352656c67b01cb03943624b01960e2c041d68b02992f081c3314c5f80de065c225479b8f36405a4f3c1450802144a4bcc3fb12ef0d741ea4971a2f23a424acd5f528051f6602185f105722562331c37518bd15763ec83fa86d716ac2db872286cf11e42ae848c81cb18b407240fb995a4f32072c30d19fe03ec53480e51d6603947a98d511ed90ade248897681cb0adc67f80e5283a1134a6988c9228e3f64313861d061a0d9c84b90b906d60e8a1b3c2b719fe0394a0e90190fde1134a0a80fb0d364f9403882670c3a43a42258c1301ce120c4b8802c81cb0adc07283670cc525ae1dd83b5162d198e8a388c519fe18746aa909b061a03ec53486a91d2e2324a7c8ea501d218fc2ea893511522424331878107f60d74a7040e5861a03ec9fb86270c3a0394a80896b26da425c85c81092062132c8be897a81cb0c3415b80fb06ce33fc5348eab0d5204644bc80e51ba50d9e1b382b719fe451c8bb8053118a0c3407d8a6902323494a7c9519058205ca497c2530e5244221b3c30d056e03ec05b89e727ee189c30e83672a0225ac9b690b901ce1344a1c845086cf0d9c15b845101cb0c3407d80b713ce24bc14481b904ce187467f812b025223144c18c97119203949e583c107f50d9e15b85d70c3a04641b38f4b1bde3d5c02c941b11670b0479d4367861a03ec05b89e7125e0a240dc826719fe01140958129118a28c44c1925f0d8e261407287ef07f50ade15b830d19fe03ec5348d5906ce04647488d2500ae546415d8172856f0d9c1868cff01f629a46928367056e175445980fb061a33fc53486a9023211f444e84f3242522ce07d830d19fe29a46ac8367056e3a7474b94f9089a22ca6acc367061a33fc07d8a691a4a0adc6a8c6a925ae0464afa436786ce0adc13480fb061a4b9c05b90db25a623eca808c9719fe29a46a88d591d49356e222802c9ab303ec1868cff14d2175449a88af102600dc7488dbd1d4525e67528ea712f23aa26a8c30d19fe35421b3c2b704d203ec18692e7016e436c96988fb2a02325c6ad811906ce00d42eb8ee31ab224d26adc0fb056e0c3486d88fb04d24b9c05b92d32a02325c6f4804325ae3566457885b0b86552a64bd0e9125e03ec67f8045025604a4226809d011e2324a56802d03ae08f47f0893d1e723cdc248813e856f0c3467f80fb14d23ee41868cff01f629a475580fb061a33fc53490db25a64eb431b8c97023237bc77482b700ae54647a54c97816e09a40638045025604a4226808f1d563d2c7748f57005a097496b85d7083617cc1e58c97114a23d479586db1ecd22ce74888b71166))) (q (ReplayFast.packedGroup 6 0x41ac7338f551dc620047934d95879e0cac6ca443b887639ec2728f94917b38cc79d8f351e6e3d0c45e8f389b2b1b141e780e524ea232402a8049089a006ca56862d12f61b141e780e524ea232402a8049089a006ca5691eb070249d400e801b1b1333942de92209b070f3c02486c51192039402a869b1306483c011928d14620c7c8104d619d4e3aa47488eab1457353474b45f39dde3d7437d8f72879f0f3cb178d830d8a17cc46283cf0122025c22680e500aa28ac0db81b502ca00b4a8a84ef0f921b1a515c325119248dc18686c50c4e18743168a0f01c628aa6a3c70f1a8d133e0728055099d351e1c392e90a2528ae063805b119245fc0d2925f01ca01540168d470272088c5158aad0b8e195423e8d89070e1c8c26e8d6129ae362c979881f1c9d362e77182b51d49362609c81a506ee054c57690bd071e3584174c2e9175a0ec45f44d619ac23cd497985d51686394a6c1c3331b0617ce36288c9079e1a6c0488097241e039402a85f31b0f28c46b7c66b1a731e3c50745f380464a321e7c3e9079d10ee27084fb1cfd0f3e362844d1a7218b449e80e500aa0f3c02288c90146006ca56830d0d8a18b479a8ea315864bca1e7cd391ade0c3419986c5089a2314316893d1dc23cec79a8f431d463cdc719805f0be622e496b88bd114a0f3c3fd8653018610e421d848f0a3235e269ccd6f1a713616910897a9b070f7c98784869a731b1420488c50c4e187446480e507420e941168225052a165c1998d391402365a6b7c6c5089a189c30e862d1192039402a869b130604540518013008a0ccc17b85c71ade19ac1198d7d8a6a35e6672897a9adf260c0518047146248e41b083870e1e25ea67fcf551e4e3a9497b8e6686cf0d9c2434ce5890e11e4671c579091931161d1912b1fc105ae6728c4481cb05ac07580e496ef338c133839e81cb2ddc07294df19fe23241d14cff82d603ac67f4b0387722c0a69cc3cb066533fe5bb826b01ca05aca6f813111921b141d288c500ca451c17a809525192abe5b08b4d07722aba573c3b7076a2b9a672cd39076a0eec5f94c45969e2da41dc8ab096e315a496c87de938b44ac8d240e599fe03924dfc9c5137d0eae1d58bb88cfb2d84ac78b4c884b0d64382882281cb05ac072867d08492d2e3828758967b56ac10e94ad0a662b162229448829f053c11e40e581ca03ac0b54a3383720aec62240e581ca2dc24e5cb3d155d039667280e5139651522f4c1b9056a331a2abc3b507522b12072c16b16ee54845198a3101ca1aa408c94990c3a5234316808f012a1134464925f29be14d49fb85e9090e2d2c2b58d7b27ae0c7c1c0837f06e6155c31b846f18e600b426e81390e2e358c6aa47179cf6391c7cd8f811e2a3bd47ce8f93007202a42e986d50e2d155e2b585c70d9a1bbc2ab950f08f213740528bb51aaa175421488af1152206c4848cf31c5600f406a4d559c9235f47d58f9f1d0201747c34bb59cf6391c7cd8f811e2a3bd47ce8f93007204ec31f85d30e2d2d2e199936d0af225ea3abc7f10ead2d1e58b83b116192ce65a38b39075a2d2a571cbb515c52eee5dd8ab699b71f9466d4d35a96a171a49dc7e526ca24ea68cc5bd0ca234441724cc39fc614ca28dc51b20fd133e5568cc2805300a42674d178a2210049d94cb582d603acaa34c6b9a2e145a5bbc67f02d52dc6a8e816a9467467c0b549cb82d618b48cf416b82d60394597863101ca05ac597809f08b125ce55e8b8d07722dfa361ca3305c9186e20487ef0cee1b1a0b5c2b302d6272c361861b0bfa2dda497cfd7125d186e4e582b302d61b0c5b8913519ca186c0d280e529a235941c4897304a652648be8a0f29a632d4277804b129a0e7a5bcc2ab1a6a0aa2361c9cb02d643dc6bc82b3283a272c229461b939605ac1598b790d86186c5bbcfd721391b0e5bc8267139605ac15982930d862ecc5bb4b7daae6374a5b8ca6920a250a45b84b798c5a35e25bbd4292b2a2dc602790cc939702740b5494b84ce1f2c4f483908a371f2c51943a796ee2df44948b7082d7360c0b5869b074e534c6ba8b790566252cab880110036146a4a5c7d30749239631385c6874f35d45bc83a70342252a1d3c16b0d360accacf87d316f234641d3826b291e2ab20b5c16b0262039c06f8d750a362de2365d41d08a1146e07289cb129652a491c844528923fba0b5c16b1aea2de4072844d1add05ae22c8095011e1b1436591c9264647f46298b790a360a946358b790b6a4c8ca6f816b07f60d7467d416b81ca35d40b594a88d974c8c5bc82b30d960254047840922f6042406d9147239247f41fd82fb25191b2e3628095011e47f45bc94830d9604ac09480df1aa91b2ea6f93f51a3234841d385c70d960d7c32388e48a3710241d282330a36537a5bccce516f203945bf4d838cf610926c0cea325e63cd25bccd7516f135e615986c51282179ca714d758c5a32b255cc3b507522ae25bcc0e5157a2e345bc90bb05120a2c86d8b728d2f1a5c3644d73848a104a0b4c16902f600b2642c7cb190935be91c809a9ad311ac2414b89970e2e3429c8b889acf05d40b2802c9acb56045c183a916f5358e2ea95410cc935867cd92f31d8d070e0e18dfe954f2a9c5c183b5157d2a9e1db83bb157515768f1855c92a72cac55383ab16511a5e34a869712a50e560dc8394830b) (q (ReplayFast.packedGroup 6 0x36c340894698d71bbc5154947a83a181c1338947109a0fec8ef8ffd05f615344bd47558eaa56cc0af927494573cd49778ea28eab1d544d28019127a3cd475192ef19a20c34920894109ce4e44863945a8eab269402a8755008e431c1ba8fe1073d251e303884d23be139c1c3484d86ba0d84a1f83fa8eab1d543f8c941286e56aa3aac0190eaa0ddc27391df089d1d562d889a500aa00641c3835d06c20e6c1ce8d8520aa42fca1f93910eaa344c28b87ad07f51d56a548a0d043a04b47218717876e49a20c2cfef2a7e061227bc4f71ccd1a5e7ad8eed1ed63c246a68f628b6300548574565a83a181c85a43cf98da0bf6041879884bb1b54750420598d625ea0e5c4dd1ab104fe86389468033039408a82fd027e11ec0e580550cf200643f886c9134a19bc62991fd0d32573c22786990fe2039402a8067230a1d5426585b1045a15920e5c115089e081408a81cb05fa56cc3378679079e28aa09fc1cb022a47f462982fd040a56cc337867901ca2694354825d24aa4e4434d8bbd0cd647241198d21027d097612e80e500aa04543f8869684bb072c17e82052b6619e408a80e500aa1aa438b813f0fea08543668a2b1ac2097410892ee84bb09747a88f471e923b8c7808f4b0ba210742f7849100be19044264a2b822a1aa4072820505fa56cc0e5813f23921a6402a86790fea0854033952f128240dc10e82252969251e4d2804713891c5e08a81cb040a0bf4ad9866f0cf20f3e51589412b55072e08a91fd18a60bf410280e5134a015486392c303960f3c1729255067e1fc44a38717213210fcaea94fb12f51c5e17e8717128f039408a81cb134a081417e83cf24aa0cfc9c8866f0cf619e402a848510c2251c2274965a5f22592180c269060119a600d866882c31a040b0458d848a16326b2cbe728bd357e5f3945692971f0c4a549f1864a27c2620c33f188126f607289bc8c2f010430b45558bae1552514c5051451355695a92309a8f16b472648e9807a23a24eac73d13a9350e2de91289a7f2f9c9564cfb97ce3fc2519ca331a5117a62f48d2886430c84a7644bf8ef212fa4cdc32313350bb664082ec996b12a48a24a0b876a282a0cdc19b28cd022e3ba808a990332d402a4be7a95e01525e3c0990126027c02a802c872b0a241ca45b19b72574a25ec2410979008620180208b1b16342d844f189e235c2057c261015d28d602495c6945753f491c4967a2564a324a3c3e11abd0f3e08a83cf21ba28d238bc0e5022a2694ae78717089d23ee7328f351d4651647a2471781ca015430390e71826132c17644ff8946507223cce4f1cba0c3c70843cf822a0bf4337948f089e50748738c1306ca3f62108c9c719a2565c1879308827f24f44b3411581ca0bf410295b3154e0394226861d0c5a0bf435e85df0d7e0814ad989a500aa0454202903704460894113909905da1a4c366821109fe12d420f8cfb146219ac18383cf013604fc56188911c86271c7b28479008620221e7c47b1006159208ac0e5089a187431682fd0d7a177c35f82052b66269402a82ed0d26045438b83071a7e24f41e747178816260c25a841f0146011c1c34115ab661afc2ef86bd01ca015430e82ed022a18b44d2847b2b9e200c38b83071a7e490449e809b1a52363238bc40b13062f1c26a9502822b0394226861d0c5a015484c8115046608e4a4b8d3f17ce490404d42058cfe0bf20fdc20503f60a5223ccea71d2228ac754447187762a021e7cea31c663cd479b8f3b1dfe3ce4054847086cb3ff4152897485fb0f3c1b287ef20321b1c23c88fb0d8a113446482fd246e024431680e500aa189c55681cb0fb64f8c92f917f128e02d4059843721d6350c0b9870d29ba55bc38b44798d8a232417e83cf0c5a0d943f786c7039640649f186a921d6121ca808478934b004c838494780aa491c8e0894686cb1b144d282fd012e0f3c313861d01ca4af492f8c81016e02e4267962f016e497c070836507f5350e2de8b8922520f546a34a09a51a514c50449a585fa58bc4d24b6fa54e045a4d2c6c516de231446482fd079e4f8c31686a9134a11e6785917f08f2334e6b294d6934b0f3c4d24b6f8d8a232417e83cf225a2dba63fcea51ea60c5471a4bb59c9e39cc18a8e1096df024430e80e500aa35bc5188fd703a6319a17ec6c5079e4f8c07282fd154f0114051801b018e31fc66944799d4638cc7a18f3508f23bfa377caa71d2911e62ee92d72002402a17ec6c5079e4f8c17e8f0b089a18b446484790fea40dc1128535013511e678586c50c5a026ca54923909ba2a0c6c042fd879e269436283cf089a189c30e862d1192039434d89830146011ca0793e300aa0bf41e585c7070e1c3c370852f12f50f3e1fa83cf06fe0f3c195847911921b141e786270c3a497c072805506e64f5c1c0848d13de1bbc63985c68e2f0ba41c74479879e0cac1e783810d8a0f3c6ca80911b062314024844d06e60c7c5079099090e2bb42b5851309ba232491b81a5061a1aa45b78479014a008c26d86cd0e2e2ed46bd8d551ac618fc78d8f0f2556397a5dacbb51ac618fc72e881f02763c4c3a59558976b2ed46a18e8d000a20225dac81f02763cc238bc801176911e618680e500aa1aa40168479027218dc38b8d631b62355440f8d439cb6385c6a18e8d1d12097c05485d900be44ca38bc7171003) (ReplayFast.packedGroup 6 0x1fec61988170df6339437a90a31e7904fe00c808b134a360c6ca8a1b235a368c02a8259027e2aec85885572ade1c54384871918e654a42e38443089d2aee0458d83090e16c44d2805500321c6c9e18ce31046113455d84a508ce08bca9483f91a860e1a55dd36d1af63c2c55ccab916ea0ebc55d413f8116121c2468d830b6201543998939027e327c384871b18e654a46cd4c9f993e0e1a6d1c487091a286c917857f1b4623e4aab87312bbe41745c585bd0d5e51d422687549b473c2c1f090969b371d6c2278da108863fbc12d8467274936560458d8d82d646b26c1c04927c6057e0af80a29b032bdc29d8c1491ab00f446a4c2d807600fc70a4bb199fe4bcc2178eb5263e3a825d6c7312ba652b4a6f89a4967b11bca944a1b92562db2394ca310e51281604d94a90a5e141c24649fda532255a4e5c9e90749254e2468ce513dd23e675992ef1ea523ae24389fd0919217e9418754902f16dc42f45579396155c5d683af15d11b6e7a28e650a0a3cd2191d2c90dfe1b4c79642b9aac6286a099c5cf0db623aa06dc3870dda42f2045c0db07d2022c099832301b60c3447c94df0572113c31087510ea6162c12d8265137a28aa15cc3230266022c06d844d065a1c6c08c830d0886254c134826726460ae41c1881716b9254e384943e8117036c196808a91af38cc7a28f3513d6235a045c1330eb6177c226832329be1884631809501b60c343a08a2b12a626f421283f32a521b3431784dd2ade29dc0c1858908f6022a4deca0522aa49cc4d749538c8e1924a7a87c7918a1ed2191c13306461c2402a80db12a6113c09983230e361c2402a80db00ce49d4a1f84438886181c4a0820e864704cc631875b0c4200642ef844d0c16015406d874100ea0c8c4628b3d0f8e09b493a806300c21584ae984a5137a55bc85886750e5e1d647e58a77928657424f5d1311e8926f64de8a7713d62f942ab912516ad1f1e59e813301b61d6c3e3956f07e642c259ec1330eb6036c26e832d0f8d27e67198f451e6a566479247c78c421d044fc43238b622694191943913f2011cab7432380920c8c3e349f980aa0c3431786cd287d274e5f88cdb184526f61078be518160b344ef95af2acd254e310943e928713e427a8f4e8c5f18bc70d8eb511ae3a92317d2ef1c6a18bc7aa492993f2393a40bd2ef09f6393a1c8cd090f31036e00c80db0bbe11340998621102e26f494989430e2a1fb449c963508c20e4439686712a520e4c50289af1252278a4a1d5b30d0e4d9c32394f51b0245ec4a1481781b6177c22695b302661d0402a88170f021c543f689392ada4f54812846107221cbc32386490f6a35846c889c7008613e489e481781b600642ef844d2b6604cc34393672b7253242de86471b02205c4a1c7b51ac2271c66882b51b2a388a40bc5b1258628c446290c703d2118491c8fe72ade40943f99221041e08bc5f289792aae0ed40f189c70f2611e215cce351d4a3c0415c8816909b16bc34344b990c24cca06dc133195656cc09980190b6656fc25c88f929be023c04a93c32526036c426864904b651dc88691f924aa525ca2d8bb1116921362b095b30e8208464a08d811b1a254c4e3821113b2386c74892032805036e94990ad2072585408480db07f512e600c95bf0b6656cc09989a50b624f0c25c8941109a192492a939104b6516ca3b804728712136ad980191b0635ec227843d041d12e62d889a5003256fc2d995b30266431c9618065215a40e461680a30f8a1fcc01784b913a64e4225cd0dd1fce360c6c08d8d045e089c1198d7b17a2529c1618ea513b210b445788311c9e21341bb81e327b636447f98eac85730ae47a84133928612e412b813307da00641f485b3012a33a4ad9903f2b7e45eca1287c329be04144a08b3c9b2b0c3c76b494389720fa44a14d85ab6e3d043a38f44928712e44a183ed0032361495b95bf19d256cc6ca4943934a250a6c8ceb51e1a39046c88f549b2b00646ca8d9b24d243748bd89410439366e72194a89b2b56dc09694a89b0b006425c83ed19d256cc4d28d85128625046c18d951af5365e22e84849b2b113c21e95aa9b0b006425c83ed2b7e33a4ad989a500aa431c032903907ae48b49c88d811b0636149344d8d9c7a3ac4a9187549b0b53ec22795b7090a141c6094d839c862db26c0c12d145535ee5b394bf16b135c69a884a49ab342441a54ceb9c6a00e47334b6d9d564bbc7a54947807a386a4a1c3e919d5248e1dc8b6c912304449074839a15a181417e95be89db3ad42768eac8f8f2d4c88047b59ac24bbc7a38f491dc63d2c6a68f0085733b8c15c8ea48eab3d449778eb0897300643aa8891127a12e404a87c70f6a56cc186911129be322c08c8ac31e6a38cc41c8efe8f8f23e451591110bf2177ca63830d0f3233a225cc4b9134a224449e80190eaa44442ef94c70bfa16dc2ef87c7145633ec186894323f1224600c8755222217f42fc85df298e10241d2822d044a08cca6f859706962694024816b0f8f224451547558eaa04643e380490f6a56cc1868947127a3cd47198f411dfe173c4914349a586019496081090691251e3e385e72b6609943aa867513d2251ca6f83a4928f113ca6f8607294e50fa3e3c947127a1f1a690c2a50b8d251e3f8806504ce10243aa8019012a113ca6f8607283a529c0848d65287e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a4095808f008a00b42008cc313512fde1c380df04d6052c016469781be259a0a7c1290256023c0728045176616ccadf847f01be00b48bd8fa50802052c4a08cc3070e112c95b8d610d2e13742e891b319f23b8c7a48f011a9a3d1a0a5c14b029d26a6289897a930b14b42274755800a0c34072833106561d5239dc15f000a03ac5d6815f000a046439d893d1cca3d0479a8f3b008220e47a186af2bea41b241cc0e517663a8c668883912811cee0af808f000a011406f89670e7a1cec0ec89a900591cee39d873d0fa61f2c0af800501be04a4095804522f6452c4c2909703ba4e924d4d32313512eee0748004935326dc4b7853d13512ec66bd8b6c975b102461d41fd808a07cc0fe859691f346cc751475594562db43aa88f90d5e03525a8d1b51e95057e002804502bd1f263eb87c90eb92cf62898517080215e426d4aeb8bca162c3ca8686959b360460543498692505a474c8e91dfd2aee1e58f0a95733d2c88992f2854b0a94a1f4ab38eb6318c55d4a299e6a193e27d8e648c97192c3274a1b88f615e49b68332940b33ac020803d1c21275e25089d7093d28062308aea93fb051caa8430b8942127c933822704660c2a4ddc7330fe658344a587590dc654a23cfc79f1ccd255e7348e6b2736395a4a9cd8524d1252e20487330b15251e8128bb09247010c61648d78f6e472a45ecf5309f639ca42fc409187d20061da83a915991fc679a8ea313d64bca3cfc4e51e991a46b059266812b02547a88f7d1ce228a479745a597762b8a24ccc991a46110e282869084bb0bdc690424f8e66259a09fc043128d036e2da85ad1401036639d917a81ab0354559892316a1035662b8bf6812b0af4045cedf1dc6395c5148ef080bb52c4910401984b6318a002c0050f8a1f4c0458019284a40dc02e8055044a0fa42fb844d1b0614d406a8c630e36096caab864d1e150066002808b003202542fb80d90106036c13293e31bbe0fcc631871b18e6096a06dc00501b2537c04a85f7011646b46c68c63137a54dc12d40d9800a025400c80d91bbe0e0463140d9812a113402a80050bee022c6ca8c6304b61934325869f1e161f1a04ac0d929be001438887d30116023c04a8bad0c72235c695893c812b03640478095089e001404194df0e221f4c04591ad127a123424387f112ce323ca53849920e6304c0119555049e0b2c6d08c9e81b30014388844f00ce028c0248d94800b001402e80d907d24f8a06cc00500ba1134045801901b2509494994df12ae23b43e18c33020a35f206cc08b143600141f491ad00ba1134202801900aa26942d880d50c4218a43f98419044a089c1eb95d3094a35ec06c85a514624fba06cc7411e163f9caab88c509ba1c6c2b08d8b0c5e4bcc6c8852704b903564d2805501160fa48d6805d089a006461980d50e9651347858d91013617844108a0480bb0fb4202808b089e019c02e80d904ca012405193f529be095c4ab89fd06e60dfc1f583e927a604140aa82870b5a254a06cc44f10be1d3406c83e901a903669e187f3194a169c7ec927d041d03565c684871e160f5c84b405d811626ec8d64005811634f406d8119012a023ca6f80d90e8204fc132844327c6113431095d3091a121c2b58211215a0dfc45e831f07020dccab7855700ba55bc18688010baa1e7c214800d000a04e4457922110361b3406a906f1c81200673381ad10011e7e20d881f1cae39a47088e5d00be00f43cf405d9a9e38fc7a98f5d1efe39cc02e8f30917b0c347a18e331e6a00f42ea842d115e206c9888803863e3bfa221c13f01b20e043ad413f81b60364a6f808f012a022c09f952106660f7c2218621090e084498790ad2219110e9e1875b2bba113c40184430e121b9a09fc08b235a036c06c94df011e025409f8621137a121c10890ad221a540478586fb95722cba108c733294e2cf44b3413f8e824f0c3ad95dd089e110c384848721723c2c8a59557283a300c10840d981b6537c04781190116006409f894b061a0a145d68c33102e18d422690c90bf2322c47683a5127a3d0c7198f351e6e22f4770803d0baa10b41bf88a5115e39943fd881b01b21bec06a8f3f1e7a0294672931a975b0a14132844f137624f42438d2b16eb1cec39e944313d126ee1c088d6929704fc06d93f5011e0254045801920a218e4143844f0b56121c46b893d1296030c8b1914b18064e924a5c93d07121bbc8288d8504ca259c016873d03b20d7c8ef909707c60dfcad895332b56198461e8bf891af36147a18f351e763d044f588d70d5e168c4dd44479e863cec3578f40827f036c0478095011646b449e8487088e0ccc1ef865301864c3c4b3910d0e7a252c4bd813f1af12aee22688ec888f022c243893d29be1bbc78590970ca6030c1ae94811af22ddc4bd813f91da1134a3440db811601544d285b1027e2aec22380db009249d45a9806700c601845d68561094a2dd41bf8557070255ba5bac71b06fe362206dcabb027e0c342d889a500aa022c19983df090e194c9879439008e200c3a086212a52096c36680db0c5d200e9e1875b089e110c12d44478e820c3402a8d2914560a1493a806700c2111c22788bd094a200c0f489eb06e627e255dc13f02d60c342d889a500aa022c00c8f431c663cd4515803d0baa0124142927516a610b403380611dc222942278f37094a) (ReplayFast.packedGroup 6 0x6bc33087e30b822d64225868b00d601bcaad86b3169e245412b903f047a2cd40e293008b831c6c6318451135e2ac42e08fa529f62842423cdcf1c0e060466890511bb119a6334875b0de21c6c38a820f0e621d743f98b6715622d745b58b4f0cc20924ab388991276247465887910ae60f8458246f5915e002c99445c1935e1702334c669135e2ac46f38451023218a40d58f3519a21bd46bd811f06a2110421e820f108e168482489f2908f06040b69051005a584470e46f59d8239f402782868cd3298c31494e31a1517061a88d6d1f4a110410784690a9b06042a645b19806426a2afd0c929a1155e88885fb08a114be2f888f48a471b8c848450b9df63b22271cfd929a112ae9a88fa488db19846ed44198a163fba1c6c6710719104e7ec944f2ba510067f78fd90a5e14c4302944e8557198435a419f98060aa4a0e82ab033e58121e6c6611e8509c6084949684734d4424f421baace104c80e8c20843316f442642018b0612320feca85149214f454441f798462a542548c0483c3306429d8afa82bf011c10081f70b2d053e0a7815f0a7214f4574415f95c214ec5f4414f97da2b6c29f8be282672c7c29d8a9e825712342368588822b177c310899281bb2b34ac18a18811f3b442718eca80c71f8c6074025887e117a002c005004a03ac047813300c61f5c22682350a6a001411c87db094a009408a8d3b029e03c4858871b1045023e0318005018e0094195805a80c70014012806301d60152031c005004a03ac00280450146019406e813300c611343a887530c42009412d864b06560c3404740dd800a011405180610266018c2f0802501ba04542268c33102e1bd46b88133022a0094186815f000a0cac0124063804a0014031812b07d203c412c408f864a1ed2031c005004a03ac0028133004a037422680450b62028c2cb806500c607f4858832b061a0f7c19281e10f6a15e42af40638432023c00280450146018c0328597004a0cacab78741061a07ec10d841906c2155c515421b8ac20f3210cc133089a023c00280450146018cae985970e82009418684dd0a2e144c2ad9057065607ee67f894725e633f206ec0dd13490756255856882bf2db40a7d53313ca12a49348bfd0a7a2b92047c005004a0cac01283e9004a0c340b58a2a804b04cc0028115089a0114534815f029e0754047826904ce009448981fb04321d4c3a89037138a31f450f8a290df6349427d8e5d1c9e0c447394219aade287a0fdc2071181075611a81b925ce574caab8d3b1a66341c68e8d4d08fe34da047c133000a29a42008271011e04cc0af81fb0ea61d4400281d50c4218a408a825b0e2a1c244dc864b133e148c5188d59206e00140a780e909060fec60b821883f709c4047800503aa04cc534804501be00b40a2814b070d053e099815f0c421134002814f044a08a409595d300aa26942d8924703fa07ec9d9851724e2086a0a7c15f0e360014099815f022a29a426e8903029e1704423812913ce19a422684191f0620e44b89635156626a44b194ef136a11f4840855f8abe143a4dac269137a35424d4c2690e62574c94d822d192d25c61c985c504d2488428b943b0ad611f42408583136a1ed44f1828b12af25c477749038e8234b46c98cc70086355ca088d22829f00144238129011e01140a74847800a269468992468cd304cc00280452586019446281d50146279c63191e882bf04cc0028a6902be10060958aa682bf00140228133089a0454614827101be19a40ea808f005a1004423815f12f50a5661985df12061e8c3434271826600145348aa683ab08bc094829482bf00140ea8129011e057c26e8133022a30a440b8c3314d2113402280df005a04e40a284010f9e279c28885e108fa12046ac93ad1ac21ed4ad593c104e209bc692842b114a35443fd8eb712ad07560998005022a30a46198045134a16c405192470b0a0754334c4051759075622680450cd20f9c28b81d50bc21bd49d9415f8266001408a8c29008a4b0c03290c9118a028c2f08109029f279c415413382be053c099800502561062206c5571aa104ce0af800501d600140af81290256053c3a0804513524f0c20681832ac654d40a28d41037234b46a48d23026634a2206c14f000a10349e195dd20922504107943716ba320c51449a99776057a4d0c6af1ce525be38d851683f3080c0fc823c90731c6c689440d800a011403280a301d610323aad4f1283910360a78005008a0194051844f025204ac03292c3008a3f64a0e840d03321c448f4440da83a099c277823d005a075c0a894ce88131f4c4e14349a5723a8a0a7c15f029e0fa43aa414f881200140af808f029e0d2496081290256039441c840507da10340a2837f128226842d9896e9343267c0024839927a20e21a4c1290256102c206834890730014094812b1a523cd420689a104ca4c8c41c896e9343001409581291a5205144cf44099eea00140af812b025210240a7499f808a20aa204c08f008a10240a2882a8e7750c41d78b7a8d2f010487e414f82be001406f873b02be0fa4002903f07ae4b4c20283ed284a1f0c3e2814f13520e04022808f0d2e4b044a0896f025204ac0168401198656aa4b7c99f136e25bc4d083b302e51a5ea1287c30d2d26a6002815f0e761014094812b011e01145fb826501be50943e18405000a)) (q (ReplayFast.packedGroup 6 0x1fb416695d70b060fbc57484d30d710b36099897d12721cb433895288493005414340dda11218a409993672abe086432b80d301ba302c6118acd0e621d643f98bf10d72052485b9271164654d4a5d85732386013c16640ddaabe18a4a6493670432195c30580dd0e62577c3ac87f304921ae40a490b724e254d4a5d804f0db20b3627c84ba84932fec5f2868b2b4d03760ab86470cae429435c8063181e037493884b7186e2c6c2b58cf117a90376607806318121d8c06e95e11636090494381c91089037650c82491cf2037434684a31739037650c80dd09fe1edc3458cdb17f615b45ff413381a6069c49c87310e6604cc1d781ed977214ec5df413381a624e43988acd0f961c5430581a703da575c2b583f707c60fb4a198a190fd6559c44d88630266055c0d592891c0a0b3427e83151636462c5ea413382662c6c11d8bd4826714ec099823b17ad07b649c872d01a6422433883f7118254a20cdc6611be9034e38d8c632c6a069c069819b03da0ed41d78bf1189e2f120f6c8391646308c38d882318c60e340f6896f0a2615e42598c1b05ba2fc43f9875919421cc415541ed90722c8c120871b18c658d40ab816d030241440f6856b0af2306c0e481ef107e20f441b888711324fec5f887f30eb211843988bc51782305494a8a3b05162a4481f8ba283db28bc241850f08a2123405c802d088a11040f687af098a54a21c6cc2310722c8c12086210c521c6c32b82192abe4d9c3238451071a25bc155856b0af21cc460d87590ec61fcc4e9438d88661c6c0b6818120a20e3424085090db212ec3aa85d9207638940688958871b055c1208a2f18c658d428784850966031c1c68bf10fe61d6423087250e622f0460a84db0a522dc446c81c51afd0e360ab8a2f08220b7444f8c1b108650ecaa68b7081a7034c0cdc19b034d070e381859d0df9066e49c87310e5a1c6c1c682ab07da54a41bf826714165342069c6290e36208c63184dd0c161d040d3883901a61464398819b287615043ac88e111ba1fcc455891b2bbe070c1da8bf517be2c545f786610d1615c448741c389ba070c28593670c2600bc0c0842b0cbf416c6ff4613aabe191c2d984dd20a2170424084510ac2356a2e0c4bb2b3a1b622b0c50f090a14b406f825909dd142e7018fab27ba3e6a27fcbf5180a1a2cac141c38cc2197c38184291f39034e38d8c632c6a069c069866103860ed41d7835997ea313c5e441c3834e034c330865f0cae422441c8b27048230640c68a370c4218a438d874102ae05b40c0905108a210cc0e181ed2a521cbc40a87f317ea559c44d889f11b6210c1ac856b0af20a9c60f43598a1e123425986ed017214a4622872b179107b62de846b0ca6136c698847d0a1d070e2288157048213742438483018e52e42b585790eaa307c0e181c9085207b4455883f121620dc381850b03650ce6228903b13160ce2069c8390e36318cb1a80d3076a06bc0d881ad075e0d6458a8c4f161d0d661d7871b09ba1d041ac8a111c1238342ec8a2d06ea37f21acc3af076a1884314871b0b660864aaf93670556191c22884ff17ea0d645e444ff830205b438d87e309fe15ac284954f0eaa0dd4b208bab07ae2eba27fcc632c6a143c24284db018e2dc44f09159038a08b4117807103d60d342b0883b172652245d543598fe6252a19cc45120760c3e27f90e681a720e431086290e36318cb1a84dd0e82034c4ca830f1c063eac7cd81ab20d23a0436686d50da6171c7c38fa320ae14246b4430f964e137430582192abe4d9c155864702da060482884510672120428484bb0db21d54712803d20de1b4c761830f1e2d0ce63f189950a1e136c5b889e122b208bc0388b13069a1d9451c8b0a81a71c6c26e874101a6380c7d58f9b035641a474086d506ea3e1a069c8390c4218a438d963509ba1d042d982192abe4d9c32382ab02da060406990511832063422883390902142425d86d90eaa17647fd8e248673306463196350a1e136c5b889e122b2488c116822f00e22f746028561069a1a2c5e48ba70e560ce2155d221002a27f4ab440d384821374305816d03024144155845104de120428484bb0db21d541ba8e2501a6184c837426f82ae1f8c287848509b6031c9158b7113c248440e28071023207ac0e1884110da244418e86b304de1edc345896910890aae12086b5122a210c155850908a21d5481d42ab82ae143c26d8b71038a4dd40f541a788b22ac40d3821d2b560d64155841987da05aa155c1a715620874ad583590e3e2d9c689858328762c1428b8b650482055c0e482ab07c60fb45a48b4f0ed6086c68a889f06265582155c55705550d665b38b6919d22dac33082ab0e960ecc0d88a11167e106470642ab89ba380c0d58e810302414476391b31f35069e33481a70eb61c6c10787310eba1fcc0558c82834f182c3348ab1035a06c40d789af034e298c1ac820f0e6224e45b582ab06a2577a155cb671af62d64827882705550d66310862916ce26bc38d8d13108e58d46318823160a35ec2e08b6506b2213633087e32a4d17062bc8a26834f1884314860b0cd22ac40d681b1035e2d9c0d387311ada24e45ac8b6b0d1619843f186b3122e228420a8b4f080a1fcc3ac8c7b070637420d3c9af041e1c6c6318823034e0d665b58939071a0d620d3c20f0e36208c2288ab1034e) (q (ReplayFast.packedGroup 6 0x102c07280551e163f9c1a3846f846634d21e0c0d30c3a189c1cd8371098a039402a8c03127a1fd481b83d7044a52d455685c70782473436343c18cde3c2a1cdc371098a034c072846f043a25ec51984110c4e187420085b10d364f9426c833f12ca0e1c91f945b25d20e6c1ce897505ca07e41e087f5193d136634d8fe7044e4ff40b5446f86e2131406980e508de56ac20884d922ee138c19f89650a170e1c27fc5130a2e15e482b44e38c3a12da26ccd13020111be07286270c3a133c49e8bad1fde300c39e943706ca0a8c1e0846f2856327a267c0e500aa1fd481b8225296a201a237c05502fe060412c898c86e313140698d291d463d142ed84d906e208744bd94d10b621a6c9f28f4501ca4e148448e6509fa2ba21a3c69b0d7e1914324858b0e7a0d1a1b8c0e500aa189c30e83710b8e11bc35e86bf09aa4eba237c4cf02e50dc61b886450ca205ca1b8c5bd0c3a189c337817308de02dc1c3945b060627f41b88517041a160c8968c9e89b33a8c6f38d29098a034c0728055110204b435e86bf0bbe192479d908b13ca08fc3618ee118c248fc2fe840106ca5802267d3cb016e4e14a2d44c5898a0e04262871b01a6136431680d288df03940bf8181270a199c23784ce89b34cf43988293041d1316069862d0eb512fe17285930e7d12ee4f483a0896f42d422844ad80e21142236cdfb0a890d36ab78741055620e436683fb077e11848378e75069a3cca230cf551cce41947934433836206b46e444198436096a208c5c316f9037606e8e731e623d4c9558f7e8117408c15d808a879b538484d43af9bea374c18a8dc2871b3f3c63f84f9027e41bc36a8ea1058237921acc0370082372a1a6c13b10390ce62f087510ea61c5463d42dd86e60b367328f351e8a4aac792426f8bc218d2124c66115fd069e50081a72bf108eea94821b8c9a19440f441eda472104a0d7c14b06e1069e3f98c9e8267160c38f851681a7116406981330337178c43941338266034c0d3819b0bc243246ed81af03da086c1dd8c210cc2309210dc1a701a6066c2f0855e83db2bdc3308afa835f034c0cd85e10c6a17ec2fc8817034e28cc38f897b28ea1dc43d08434833704cc06981a703362bdc57c81af15f619840f6874b1c1a0b0476a41ed8266066c57b81af079a2bea0d7c0d3033606bc20c89eb15d106be069841909ba034c099819b035e14642a188e11156142ca5b84291e6906be0f6817f153e055c57b8af90fce0f8c1f68add2866086c8f281ae83db144c1c385170af6415a0d7cad3038e08ec0f5856b018e1224698419b835e04cc06981a703da0eec0d88c21033630920f6c1af0266034c61981a703da09bc12441ed81ba16840f6831128b6378a137c45106ea3ff42714249aa660f34612853d183107b606e85a1062a0c444f993cb1bc505160a294ba835f034c1f6816b07c6069c22881af29a23f647fe8375211106be0d394d1142e5072099c1a71466034c14a40dd94224a22069c4590492034c0d78ae901ba04cc57d8af70cc2069c45e8ae915ee19840ab81ed02f6414413741ed8cc2182c0f6426f9bea0b04759424981a606bc5748133034e28cc2ef95b9299207a4ab785df2b7253240f4955f15d22bec57b86610c160924af0927115ba2bd453b856d238e120409889de8493055c5748afb15ee19840f6ca9f0ae607b412483d715a509263f186610eca28e4aa78ac1048640fc52641ed95ba50cc46b955a835f06bc38d80dd0266034c57d8af70e8207b4289896f096620e42bc8a9f0d822bd20f6c4dd0a8e23844558af70cc2069c0c090511bea0b0476a93dd1d9d06be38d8c632c6a137406e813301a62bec57b86610c161d040d385df0432557c9b395bf1072151c46f88cb035e2a7c32385df0fc619844be860b055605b40c0905103da143c26d8b7113c24564915822f15a61d9451c8ac1069a0a8ca958add207e484424241ed8cc215ac2bc833915ea2134487868b0959037609980d315f62bdc33081a7146603747a18afb15ee198430585df2b720864aaf94c903d207b439895df0b162b943f9868b1cf22b720f6c5df15d207b45ed81cb214609241c341eda14a1ae206ec13301a62bec57b86610e821c6c06e84dd05ba151a06ec71b18c658d426e813301a62bec57b86610c161d04aaf88390a8e238445580dd035f12fcaef8af526ba2b94345890e81bb2bec54f955f0c8e56fc2ef93670432137457b87e30cc225f430581a7055605b40c090510b82120422883390a1e09bc26d824328664564526903f15a62b043b28a3881a7034c09981a7146618a431080dd076a06bc0d881ad075e0e340f682cd1b920e141be8ffd08262f242368bc4859b1cc4b1a8c630eb20d643f98bf1175e19847fe8375142107b61d783b5059a28441c1963518c607b21c6d5b90432557ca6481e906b207b439887590fe62f945d78ffd06be0d747f7834f179a531426c9271162907b650c87f308c207b206ed0890706037484442cd959a1984607853b1831037606e80d302660b3428c838d13d6302a1c6c74113d6303c2a0866105bb2384455850a859b1d0456682cd0a7630643308fab09f23e6a166cc0f0cc2380c7d58f9b06ea41a436a8f8681bb18a409981a7146656e4a6481e901b904ce09989390e66069c166952b07da2b72166c9390e6204cc39687cb0e2a) (ReplayFast.packedGroup 6 0x5d4504402f811645dcafc800f0bfa3f5c0e08227037e00bc7f387d306ea466a017c08b0bfa00bc31a85e1001e41ec519892f20ce205cafc8fd70382089c13381bf0f7225940cd81bf090e123406182cb24923fbc5c4419b91023f3c3a58375071900be04591772bf2003c2fe8fd70382089c313802f0d3617f413386bf1aca263c39b919a805f003c04585fd1fae070411391770d363f9cafc824d04ce00bc464861b1801022e00781bf0f723eea017c459001e09540e08193205a06fc3dc95f91f75003e22c819b0bbe003ca71800f033603942ab929303d9003e0cd808b2b2a00bc00881a1034e1ee43a0800f08a20b741558731087a0c1460990d50a5a34aa155c08b08a2066caca801100aa06840d387b90c42003c5979557089628cc38d8351022a16f415543058a3250dc37d832e85bb177c20283ed0fe640dc19c94c92abe1d64113864709710816abb8dd2811701540d0808b03db069c0cd800f08a20d5c97e83390fe22cbc55e83b516fd022e0d081a70336177c007840513760fb404594c909c608120d3c557033506860cd800f0c5a187435e86bf013652a45978a3303423eec3dc8ca105d906862ef819f068e10020cdc19b001e0684aab81a703da4354a8886b720a200448bb871b09ba00bc3dc8a690c421d04228844b245a0d741a6843313f107b60d3819b001e06845978a332aae1c6c63184dd20a200543dc8a690e820aac02e8ca12c820c144fc41a1834e066c39881ed21aa068469541ed834e066c00781ed165e28cc16e432f9e6a4224514846c85bb1cc400782dd065e27ac5c342dd94d20994310875304b6192c24341ed8336069c3dc800f0e360cbc00790891579069e0cd81a7001e555c5978fbb03da1142108ceab116637ba0f6c71b0c4201c4225941d1fb24374916873305f60b74a2d41a78336188400781a703da08120d3c19b0e6224e43148621088a0d5c13392fd033e104c2008ffd19220d9434f82112a7e30c40f4846b24e2121ca5d81a684231cc438d87590fe658d40cf84010c52188420983650d3e32440d092fd04ce111449c8839034e060428482110ac200b21abc00f040b3eec597419b840a066c102800f165e3eec86485e106ad0dc609880e710550d5e3f88b8d07762af2102c451001e03945368b2f2952026c21e820514d241440098ce50d261fd437782e6840b003c102941d225a31aa102d437040a53421aac50909150cbe39894370eb20c163f986fa85bb06044b342058e760e6c55f41dd8ffa0376357859881170ce463182690115034e21a85c68117192408a407d947a29941dc8a5e801f003c22c4079a366374a007c4c501a6003c8288a690f72004400a807d011656ac519861d00f212dc8bb4079870208142f180e500aa037403c832f0d7e1a4c4f440dd92f60e0410280790a260cbc3728d10811701f400787b914d21314069808b21aa0dcc7fe408ba86e0e04ab780790d7a1afc0458433127a101481b8ae9044a328485f82ec81173b846f38f3521123d14173805728b901e603c8e5908660dcc3a5808b156901f60079051005e005400987b914d2178c26280d301ca015416e95ab12f627945618a330c3a01f486a838903ba081428982e70866036c2e389e9061225d4366832f077e037423085d5085e229409b835710123cca0eec61d12f61c3c0ee407d81a6131400782dd0c3a56ac51980e513ca414400a87b914d2178c02a8381040a0b9c03e83050d7a1afc324885e860b25ec464805d07410b9e8458f3a80fb0f4403e42dda0a2004453485e305ba17f486a917708023ff41b286ed0dcd0b763dc82dd070201e216ed4370a7a01f649e83d7060901e684482dc80db1b1c3fa893d1dc238cc6f38f351e7642247a18057023e3f4a007c4c501a6039402a83710bc2102c14485fd037201e403e897b001e1c3c03680db0b8d01f614481b90bc217f420085b1068e220405584d880f3102c14481b906e2178426285fd01a6039402a84112b5625ec4f28ac30e1e2ab42e384cf09c60e2403c86bf075e114203cc17329f20e0c1bb81b1058201f403c91df1c9e3a8474b8ea704c604ec20e815d105204dc3fc82e706a9138e2fe8da6899f17f405b81dda1721144873941d209a0772208c5b10d3610447f380ab2bf510462f085fd08021b8414481b90b620d1c85c84110f124062208c5070905102e2628fbb2b56034c30e821d06e21784a1b84dd099e24f4a6883c191f23cd21d7c05500e2439ca0e84a316ea192a1cdc3bb07622b1a1b8c4c501a60dc41cd83af043a25ec51984110c4e187420085b1068e3c2c20583650781102e785841109c616c21a3c69b01ca015435f834713810ebe1cd8371098a034c0728055075e56ac51984110c4e1874007869b00da0f4415180db0b8e27a41b094a7070e08940cc817f03024ff401682fb07f61fbc33b93cf0f350f4634d893d0fea34641e0406d8d3618747f3840b046601a453e400f8c3a189c0728055213640e400d806d294e171c20583030ca20f841eb83d104b2003a205c61d05da3c2a1e0c93d2c0251321d7c39b06e2131406986270c3a0f0420585290a7a100419f84c11aca3f3c3a58ab503620eba29ed4370cd624dc49e45298c4e187420580e500aa1044200833f0982171c6b284e385fe13647fe873d05460dd4028896689b344b449e440b8d36)))) (q (q (ReplayFast.packedGroup 6 0x32ea2bdc7970dd21dfa2b7c0c51fc510d621a91108ac331a42ed85d11f6911de05484768abf135485244279366109a2a0c1970a661f0c2a045579fde25ea2a1cb270ada2c8214bc011052d15063e587d30d8514f65918a5909522c62294c7cb0fa61f5c3614523876e2a8a037cae717c20eec037439b8736199228dcb1b01a22a1a26ccc310ad1133e01b8057283113162628b0085d30ba433e44c5968e0edc1d48b10875b2f945dc83ad181913067a18f351d46140471944b793d245fa256c2d7001d11c61fd837518e902ee05d861088df34b46688cc6802b0054a0f4305891a0c14243446da92e15ba230c0ed01c23f7a222c4ef2421017602e8458884b11d461c405d8c6201740cfc67f001d01f60cf807c80bb463c02e43c78fca0f1a20cc32d070d087631f821c8827334470d44119ce639741898e1088173d2c6688eaa8803334475143ef9e6a3b849228f4087cb03444ff8b0d15360ecc58b43d18c7e337a1d7c3ef26d90e6e800842c872308cc6ae438d94d629bc1dc8a3e86bb03c49174359848629321a6c57118390d263d6916880bb0174362434786923cd210ec5d718a209ea0d3caaf0d4e2ba41dd8be8833f067c1da8470833f291c1db8a5080df2b9c56b406d950e2a2c29c8a9280bb189c036800f00ba066c03794530d96039402a825d224d01bea1a806d8c5a01740df817102f205940ba80e500aa003c03687d307ea01bc1c7862708a241fc2228aad005a132c2c480e3091901be02e8347037d01b602e81bf06fe01740df817902ca05d40728055001e3eec1c786c70f8609dc91b907f088a00b4a55832511d50176316800f00da0fa402e8a0d043a0edc1da8af880bb01b400783e9127a01740cf95aa80bb01b400783e9127a11440cf861d0c4e039402a800f119201bca0e80710d360d340c0805c80df3eec1d083a505060d840378fe10b8e11d43ff405d801e069c02e941d00e21a6c1a6828300a101767dd83a103b20dec02e41a781de038c4b380711389067e0078c030e7a1a6c088834d02570a0c0c080ef00a101b603681a7043a25ec313800f07d228cc07288c907ea11441ac848d06fe0d72036c00f07d2069c10e8a3312f6189c072805511920fd42288445087a0d64246835d050601b434d8695155a2dbc375831f07e604aa036c00f034e25ec10e80e507ea189c51983e9119211441ac848d06ba0a0c222806d033e0d34afc406d92f650dc036435d801e3eec1f989ef08010d6621e844500aa03bc07880e304b200b47f18cc312ce05440148fd91a8e163a0d3c1a7001e23241868451283a3f64038869b069a0a0c515434d92ce008c90741a781ca069c1a695ab1ada56ac0b6818100aa003c2288445005a038c243848d06fe286a1a6c1a7068f0dfc7dd41a7801e0fa430e862701ca01541a395ab286e069c3ee869b0696351c23741a7ab56187431384dd01ca0154354800f061a0d342e38637034d0d3638784c10a250d1e7a18fbb09ba003c79a83590baa10bc45489090baa1aa41868cf310050c16232858885570edc29c8be483db14d4ad094ac834f197c6b19288832738040d58e7c81f72b8c40085a4805f10cc844400f801e06fc07d8193005d06866c28b6883270e0c3ad402f801e06fc07d802f16d20e0c6c2416f832e48e4b0282ae81f7003c0cd90f5001e068415580fb02de07b40cd81bf00aa0e0c63188610c8e04520b7c0fb0556068400781bf03da066c83d8305278a46740b7824d12c207040c9829482df01540b783832c6a318c08a86710cc505be2ef864926ce1cbc3f6875915d610d438240fb801e06fc3dc802f02de03ec0d34103a8da040a07dc00f033643d400781a1068e06fc02a80fb00aa48441a89610868f003c0b781bf0f7200bc0d38305801e066c87a800f00aa0c1407dc24d01c203ea182c02f055635ec00781a1278a182c1a3416f801e06fc0cd8269060a0b2c1a6824d02de4f340618486869b0684314800f060a06849e282ab04d200bc1a6835d2a02194c90d86a50e5e17f42128c670d210d7600781bf060a066c1658486869b4f141a643579d5622e47a5434d8c1635ec1a3cb67160a2d3c4a48b58865f09a420c42ab8c5a06820f6c229046a07020d0c00f033645f400781bf005e07b40d091110bf205c42ef94c719d21ee41558391165d0aae88890d90bbe531c0cd82aa83db003c0df802f03da32ba155c47f10c2040414ac7ff08a107b600781a10d7a1afc2ef81972086322c11480e500aa0bb433781ec8343003c0df802f034232bc1ba8ffc834f3c2c59741a1801e069c0d081bf0f7200bc59794d702e5069e00781a7060a0aac9718294860b09a40cd81bf233a427402580b71fbd0aae007802f033606fc3dc81a705960aac657819521b218d42f083048557068400781bf0f7200bc15590d90c6a17841978b3116562ca41d689f4865f220463f8fcf0e9613e40bc8b60860b454c6bd892b05bb2ae475541a7834e0aaa165c269009602dc9738fdf07c90aae017800f195e06fa0d3c0e5001e06fc0cd90430452093490a81a70c4e187413486490d7e1af42e381ed89aa146a0d3c19722a62324475907e8343003c0df802f208a32ba0cdc2272239022e52e8a64805f116404584ad001e022c2fe8fd70382089c13381bf2bf245dc01790e10c52066c2918c6283371ccc2fe82671fce) (q (ReplayFast.packedGroup 6 0x11624cfc005026126561a884a485e318fc178498f8f86263a4c9cc63298d263e175843491ab248c46a498da77a448c5c8498ba1824fea193c32726cd26263f682eb0ce22d2a4bed47d157925c67e68f9709c23e824b7cfef0a66245497d414da14642940a681bc92d300ec7e44965867e259229ac0352605112622485348f1308bc3c44963aaba3d4a042c085213e33324b0c0b723e50d8e0118363272125661f180830652452a4a6c09d1579252e01990a09293174c2e58f7c928f14ac30186e50e7d1856a138614928747040de4253832251420e5c1cb070d03661cf80d92335027604e825329a607021d3c3a71659023e276808e893334a424c8d56927718fc98c493799820b823bdc77b20b124be133807100591dde1bb8776925331dc4948fb50ba63eca494c5cb0b9a3eda48bc39f074618148844911a3423d0a46fc7cb0f822baa41bcbc9161e15c45e146e38796276ca43424793be1b8c1238a7e8f933d4c8d98eb28f1308cc0aa859c8e6f15c45b2435984820d62365c8c50d951b8e4ef8adc8d2b31547d9468399c64db4243436586ca3d2a328c9d91d4a17447a846118046130c66146099d6246cc7a845a59eaa46cc75a4565938e15068d98d6088ef0a6490d4413887a08e21abc4131c690cb653f85a517e10a7614e8f4e80f301e46f4429da3663aba107cde9023e38d2014c20f06ae18cc193832d00aa19d4341872f05c2026423b829d21ba1c4422793a50052170223bc20f065a0d5c31982e10132024c16c8331064e015423b85410eb6113c2db86e125f63fbc1b68c8d0182458a23bc20f065a0d5c31982e101320b64198832700aa15043ad844f0dc6244497d436589f639b21abc20f06ae0d941c18ad886cb0d5c10782b3065a0c3402a838313ea150438786e10d2a1ad40d68ae886af083c1598331064e0cb4186805506ae02840df907b03360b5c22884770c2201c43a58331064e53a40b28175005a031423d8a7718190d5e33f832d041e0acc186835713ea18443a583648a8319d441b943e86cb0fa41078331065a0c3402a89bf24d2569433a868312f61e243668736854b071ca49420f854a0cc4193832d041e11342a086210e820c3402a8675287e0d9412d86cd0f6a1944317847b128515061078005054a19fc88885f920ce45fc196830d07d2245a25bc8df096d083e15285410c420cc4193832d00aa159433a943f0d9a18843168741061a01541b2825b18c618246bd95df0e6e083c0df816502ea20aa39bc4dd0c5d182679d8eab1bde38ec774803b04e6406c6de4565854a15043108327065a01547dd8675287e0d9612d8c6306c9150615285df0cfe1e5a1b2c3650e6e138a1b2c36509c63f9c11994a686cb53ac84d42a580aa0a9422c875b0bca19d439787110f9219fc193832d061a096c02a8609000a113c394941d0aca0d942a0491b9ed63aac1618f3a854b0154196832708b20fa43418675000a0c3415284b7122f210451542a5889e1ca4a0e82a523bd24563e98fe6837702440dd4395872a0ac2488c7330fad18263048941087e2ec214ec625053a0b62487c7092a5120de41b82d90c0e113a484c1790f41240e353815491f30dac97684d891d746148e448df908e337246eca3308dd236e19f89aa904f54acac542a58d0619d441383610549236623d84d90b112056397875d0c42205246bc56f0a61232e29c8b1e917b18cc3ad42318fc608c2459cbe71ab120fe26b883e866f2f9c19b4113822647c2454c0e124c515ee322857a913734246384887845e3102326c09f2a390d0e3268342892f09ac4a641a38466068a0edc01b03b50ffe1ff84968dd716bc375440f881e0c1a439c7d3190921b664386c490bf099c4c4484784d6263a40fc4fb103d211627d8eb6846312a4118436586ca50da420d57b29ad20fe0a88a128a87150c58d483d978e1142185d2690616352a41bc5df09d120ae41086d8869b0d34592482786c227a41d290911c89208622086fc900f2e2c53684a9170915be11682330add200e0a986ed0f6d200636c844a8fe356fc10c8d648fbb191caaf44779e6a38cc77f8de71e8a11dc79d47d787220e8a03dc5cd09f201ea3dcc1ad0362373a1a1c343292d1ede87287afa1223f9a2c0c0970b0114a63e185288f43113c22c806721891e7e00282928f370a4c8648fba8f2f21cc22c407381260a7c0ce80728f1327a42e393510c4a0a8421f86088eff27a44f643b1876e0ec453a476ba78e0702350c43f0d42127a30dc4a3283a186a3afc59d0eab4d44430473b8da61b54796470399f60d141178c788ac315846348ed10b9a3b3237ec59d09491ba672786e799a2399a36cc02d0b3a316a363cf5525e63ad2361cf511ce23df49558f2e8d8316742b184a0813f027c35bc09d00091ad672792f31ccd19a6287867709b50dbe67d836f0cd11a9e28392ec8d2b24a445c879e8d23208491b467d8a72292a185c53f0b41045e987830a80d701ac08b4677a92a145a334d0e5068919963328a86869b0d346124665952a15b45474663981a2c942b98c248cbf37a495c8dd28ca700dc0208dc68ca33ad49778f548c37128424f81132ae1184e45c8f468c233ad445c8f548b871d7c15844df89be3d322e0d0e51fcd16c67ec928b21cd16962548bde8b43293457284a915ed11de2ec84768b3b043ca61458f848e) (ReplayFast.packedGroup 6 0x4a82203c11926bd10160948405061a003a202c12905c2039c09494f9020e042c0848105044e08bc08c8d2500b60acc202805900ae22dc3ff84071d2232a424ccc91125d101e15985dd288206c40b94405aa32506c2ee8eb2827b2bc442b890b0e92140c3c381c280b717a464c805b018e12646968407080a4bac1bb8d4118ca355c09e85d91fee22ac48586972a36078c3c083fb061a0dcca2c8cc6893332646968499198e226c4a392f289331264696405b9a5a364c02d8499870212622f8c057006e173c2f8861492ff18fc1cd495b894a14f21e6c5fd079925663f58d7292a338fc08f8f6c928f13ec69640a3813e028a49ec5cf267524c67be86d51e5d021602c8084921b1e5c479c5e308b1212e201884b206523a6346833c91bb16dca2982ae8a97399c46e8e4f00861bc4ab78b91115e216c2a58e6491bb173437887472ade23742e6913e91bb4b241b98e628b8b16f42e248db84522542437c9a5221120867c1886e8faf00dc6de41f1990207c200fc01f10411ebe3198998859702741654739813e1142224c73908910ca603488da84cf03941944235855e16dc13385ab0f5e0aa20d1c2350345076e00981da822b18b408a479b85661e6a375d12b0fad1b0602286c08b63099c2d845c58b8a1baa401c26b1005208600888208f6f2f9c3db44458bd2111246cc5e919e9233e38995d690df1ccc9a94847919248da274c62b09d10ca604f864d106e4d9c1f18329026120de2ef845887871f8c1e14823856600123edc24d2a4919962f280290d0d15b66a581f70ada19945ff84a918351f461c3945b25d11e8e716909f1b791e2e163874d0362428229ac1b1058214d21b7c34d06de4d7221ccffd108e50da11bc8b10ff60164248823708711da611983a318551d1687383a0833b06741cf470381c200b226fc4f309bd1bce34f87028d7f432461984ba8d7b2c0c58346b381c60154349c0911acd17a62f4837f198d17a613685e919a234b230cc567216d0d4e3b48353241116ee32680288aeb4f8c6f380370bc6176420d837f1cca141430c88a5115e22ac418890b0b761a4c15982d11dc2097c02b932b02320b9c02683731e4a04ec47985750ff11a4e31a83730e824b2479245bba7c601722c3c7db0f8a1f4c35e8cbc856f13ec2798e6e84370adc56c821b0eb606fc1c0824d23da1d0448d8f6b1d5639b401f85bb23b23ba42f690ac856f2b6410d81bf013a09340de809703221c448f682b70eb60e043948940856f01544158d7a84370adc12681bd037e1d4c3108097013a283c11a80551fbe0fcc9e287510e2a096c325821b08c2076a15bc587141e09348f683e1013a28c42268c63104612949eb956f056e0e1c6a58d43035d1876853809d00aa11821fcc09d00aa0fe49e64343893e0d0c25044d5a896121a1d3cf0b074d06e60dc846f813e11620dcc6850f46027c228809f037219c42ef85830bf64b9428785c7010613541bf88dc837309940dc861d0b06027c228850f001e020c159863308de251c3cc461d8ce2177c04f80e529a618744e5915518511876a7389ca8373099c14481b9079e4354072809f04ce1f4414481b90bfa137408c813105fa25644c782b10566014c81280792542506c75244b79d8a1abc760441f855e16dc0d74003a2be000c33087e70d1a1d9420f874514710eee25b83b507762f3a25bcad5076e2b3a20fc7650fce4afc48689310d661d243c542298c6212dc30e80e5005218b411486bf0d7a177c02a800f27c611340028a310122025cb17867b05da157426a841f096a1a4c7518f371e6a3b8479e86f325ad1a4e4bf838705d205c446c8426896f187407280290d7e1af42ef8055001e001434984b6845319fc31882291912113400742298c5a18c420282350452003c5d681bd27c617a4657481980ae0464a8c47ef8582528a3cfc5db006a0b0413c476f856a50020b1c09d02c600523a7c81920250976132828505060bd41b6825c873717541cd47038ede469a336d4ad0c2318446ad46438fd21d3a30fc27d127913ae7a18e3311d23cd2268c2d90009132601d80351b85117e159879e83e31a6421e844f093e5194313861d08bd046e10b811b03e1131e02381bc86df0ecc41b4363a43e1d343a58ed282f705ec028434b85c2003a069c7ef0bc21e5433686bd12b6034a18cd5b3001d075e0178ae88243179c5f38121139e42444de870d06e60dfc34d86a30c86486c4dc81d727c628546c292691e76233c73641d78e1a1eb41bf81bf02ab564c017851715d104862f3812100920dcc1f1805d13361c0a090c5e702420f8c4de41218bce0dbc17d921b137235541a581d706c608cc1f1899b06fe0f840aa812105da1344264953c824335542f3836f06c6075c1a582332b2a0dfc0aa83e3133619241e98bbd07ae0f841c08be7044e03d417d82e3243626e413686570c3e0b7c03a84c72a7a580c129943301360c646c289e510de20948478120898f133426384ea937326e44dd83e3065126e65d985e7137a4f944e080e50f7a26e41f089ce9383179c5d9821926ce26e467d49bd8d3653224ddd63b17660fdc3de942f13730b3c16884588c7318e400749b78de21d6a4dac6332785269608489a4936722f44d7c005001d26ae04f800e935322f4007408d813a0234002499f813a46344cf49a5813a001409a4295852a))) (q (ReplayFast.packedGroup 6 0x169a0a3c147241d234611a8094919b1f143e994d88bd313742f490bc89ef0adc27b43099a1e0c2236cc0e500aa1b6245bcf7f06223c32459c0352aa518f679a8ea31e8a18f4732489ba38a420a443c5c10c4521be05b92468f3b119c11c4393866a0e4c8484795a45a3662230c4610379034e3ca879d01a610d20b0c16105b121a616c82e100ca0e52425cd3d1095219669e92be909334f442442219a7a08823dfcd3d0f7d1c7669e88fc8e1b34f447b448b996a346c22d80c70915140e281955689d71c3438e9350887710ec275484f909e33f4752484f808600fc7334815892e3112381c437000912c60ca84b08dbf1b7c02a8702901f003c319834a8fff122c84b8f0a82430484ad947b187d62c223ccd199042e4da23bbc229195907e60fc83fa896b178425a85c68b2717943ce86710b26171a3b8c5cf085d057e0af90b08edb17649f8906f114e168c46841bb8022006c0dd4061849a027402a823300c2043c4a144c7832e093425884c720851d5e22b941d01291d56319800e8e73192c6a94705a2c2150a36fc09f24d51b766f388671e690eae1d58ae88213042414c94a5066e44341a288b3013e178c64e469f91d2411c4ac43e595060f945214245961209141218a6a835f2d5c5af8b4d1a36298202dc05b035d107e02d841e87f3016c1fc469780b62cf2325c05b101d02ee02d80ba81a7016c069414580b60512311c05b126d0f3e02d83ce886b016c21a455f80b6157a19cc05b067112fe02d84be82bf016c0af432f80b60cba30ac05b13cd052e02d814a8bdf016c63d45ed80b6237a2f4c05b13f507e602d81f88ba3016c325411580b604522e6c05b18f916a602d8d168b4f016c3cc42fd80b60bf22cfc05b18dd07d602d81f483cb016c0f2459780b6165a2c9c05b0b25162e02d858a8a9f016c2a7452780b6149a277c05b09dd12d602d84b4895f016c257447380b63c7221bc05b086d0f9e02d83e683d3016c0f442e580b60b9211ec05b04790c1e183838105c10c1e2cf863300b6167c31884730dba1b7c96a80b7064a0e049e58307193a0f5c3fb82e48b3f0c9400745958e1208ea134c05b0682165211dc05b04d208ea2a1c543250e265c604416180b605822b2d3c521c21ccc1bb859f0eae15922cfc62d0acb43841ba8733032a34ac1bb821b1272327a090c2cf0241006634f80188a971c3438e85c68a0718cc2d344b180b609344a74479832a074a236d183239d0b3646787130ee21db43344095812a250215ec2bd1ce102561bf838106e6025215dc0250ea9025615982bb000a069404a82cc857b152c73a42bb857a561c16382bb1dd90af66ee8df3057a561a219c05b0bbe1d4c3a886230b161c1463d4405a5f63fbc873434380b61e9c23d85e10a0e143426e8481133e01541a187530ea2162c40a434384520c0c159899f0cca00a456c8649068611341c08405080f00bc55e44059c8611e44e3835700f2047c4b643438566267c02a845105aa0b4c04c831791ae159404d43038b7633a2180c77707f508fe9339501068504a62ea88651265041e16890c8820b016c23640858096123202cc37f065601640948119010a29a416882b3020a10cc4a641059dc2379c7a18bcb1e690216094845880b30464084810b02520c3411f8265009a4a640838301020a01648738c932839016608c810902520c3411f8265009a4a6408383010466089c1af891706fe0acc1198119021204a4186823f04ca013494c8107060209c41af8bd107120e04042830300b237cc2f78dea86073dac2f78f5680b304641818f7d1ce23d6c7978033280e0164a664303813a03942f78f5d1e6e3d7c73486af03521d2457e408584e2021431b831704c6167c7948f2f1e560c0c6f24317880e0c5c6fa8def1bd637dc6f28949189a10742d44317880a3db47ab8f3b1ede39b44a48316880f3dec7be89311ce23d6c7978949280e10744274405880a25242e68f7e880b0c0c7ae8f371cd21abc0d48c3486070c0c7a18f7f1ce60c5e0d4874912950c0e3578c43189223fc01981371cea001c7314085a75a04e4042430180b60e041388139044e08bc5bc8887095e4bec15985ed06fe0dcc042c0851bea37cc6f78deb1bee37946f089490c7e107462682630b5102164948301060602147338e73284239a2181cf7f1ebe50847aa40858066021428288670f623c92042cf351e8e1d2404243019efa39c479788671ea109c61688a68820f08fc1c0830d047e013409488f3050e0b7c3128451047e09940269299020e04a4085809d089609c49e882db805e55bc574427186fe08fe1868129001e0b5c085830d080a08fc4438271020e3ff43ff873884e30424186840504e204144438303020e039c180423f880a04a4063823f1d563acc75886af020a0424083830d0bd20b8c08580e50c2a0c5c16d8869166e48d45ad423f879604140848129020e0c3420285e9023208fc6fa8df31bde1abc30a8ddd2812241446684b08797175c2e88f7a847f0c3420282710b6a04a411383cb047e101c02b85031ddd101e20383ca847f0c3409481190d2e185411f8ee88d2f1abc0828109020e0c342f480e50c2a0b6c5b3461584e216d4113850385c221ba1e5c105021204a4083830d080a17a413885b50606042c1e5850300b2015c7ad8eed08963ff444345e98566479c88d45038232) (q (ReplayFast.packedGroup 6 0xfdc49482e91cca2e243c9815b181e3e747ca8f991f363bd4414865b08421b4c12f852e8c3b027402a8051049a06ec3ed80e106d1014604b83f30476014404b861c8377027402a81ba8b3f11a42434147810204ec1c581468407080c0b1859f001d1f967a88e671eaa3b8c4068f268faf1f5c1bf83810fca12043bb95930a2e1f9e6c28c0c86df35441b78cbe8fcb1b143ebc63114d11e9e01b80431ba51b6645b8eb48be31a6436c406180c2066a10dc17104350afe15f85f08d6f1adc849433984520ce22e2c7350b89126646a84988de7010c45941078bc6041a339c6730de5007e00e801e834708940d146bf98521afa0dcc7a903711d2627c88088a6325bc2984723918623e208dc243023503660ca80d88b3f1adc2cf43ef87de38ca383c6090e9216922b0c561217a0ba47328f352af23cf22e7c4650c3516e610c95bf1b2d13b646e8722896f12dc76344df84aa317c0e044158d1a16fa1fcd3fb23ca446218dc0d106350a2e34c828b1fd507ce32792b882c703c40708369049a07cc0b183f88763173c482423b84fe012400741a789be3dc42708f4e82f710548a783b0802f18cc22c40118096013c008804702f500460c0801080271c1c11d401187ea16ec326804b009e0ccc1868047002e004c00882a1091a036c18289ef1ace0e0c1f491af145613b40d385b9053226fa276d51f2bd635ec19683b50b41069e03e81a7041e4bbc27641d18ae6074237fca230b06233a37ec23506891bae3e585ff86ea0e8a293c527070d0e9e19983a68bb7192c6b344f58fda0bac17244c3890a121c3d685888933248c70f80391ca90f9e18692ee847b092c01540c1a54e030411e408da86e1264a56401b80360044489808d257a0f9a205cf3926163bfa1cbc7e90fce2e02015c7e5072e00aa204d41d2b1a12921becce726ae130c37e436588121baa165c7d727b903fe07f8a0e85430a8473682cb035a3cea165c37d1d560b2c7b782a11cda3d2c0208365081620b40ae813b06ee3caa205c8ab17210df616587a685bb14641ed42cb85960a8473684fd16a20a847368f3b05963aac27e874b0bfe3cac1358f4b2c8637bc20586f105663af40028065146223143a38479172222bc455885b1216249c0e1830d0f02327a165cf4b054239b479d81ad25560dcc79542a186fe102c0a4c1491ece0a842708f4a854305247b38eab1e760a847b786d30bb61d2c37f891f115a246a150ceab1e7605247b3837d1e563d2c4c68f572c8611346f742118bb61d2c965879e82933aac0a48f6904223db479d83831ede13d43a587870386247c4568f4b008610c2108c2290bbe05247b48eab1e9613cc16585fd23660acc10880050e52419c3658047036a4384150856505ee200a165ceab1d7a46ca0a4c38302920b2c7b78eab1e7601547a580432226177c8d9880905ba120475e86cd1c8617f44e642cb813a027ca5c813082933d2c1c18f6f1d56052427c91b325e60acc1088ebd061a24ac7dc8005008e17f456582ca92372e447a5440b9236102a3ebc8af10261f5a3dcc7490ed91e9e1c08f6e8867027c5a941938f72064a1a1c7a708660d0c95b491789ba564c85b8426920b38b48ff877091ff192c92442a393022c5212ec2a304b923de024926e91cb3c947a294131e6922a616888de90bb0b4c00247bb87263f9a3a7c4651a891d1612d8d670eb611340df46538086194a2dbc041007e375a1d8c7e90fca309a1ccc059026905460a894a080130c54004436d825a0d1a17ad0e70a5610120edc5df1aed022e04583b10731045e9338116828f202c42e81372546490a088c6310222003c2db87c30d9235bc51885fd0d36260c07280550c4e025c0ed41118d9216dc3e1869b1ade17f417a8111028e466a17ac6310b6e1fd417a900710810bd636485b70f8618c480380e505ea0db40cd81bf0cd6449c7ec9237064a0b9c0bc806c86db361c36442f58d9216dc3e1869b0222466c8bf85fd028f1d140a38a0f224e0bd417b80970d360444072805506da23920a3c047028d1d1634d811101ca0154364819b037e449c17a8d668d9318c4301c00500b916de1149018896b4f1400243dba442428a1ccca6515020ea453d42ff93920fea176d2d110b2002c1ed42a192ea2dda145c2290d91076ea298d3912ce171c17f9126833f0a2c49f87bb0731047e3a885d10969002608f85d712d22b7c42c80090e9d06660cc88f7233d06660cf88f703b616dc0cc860305b20a843a282ed1ff91d1616c82a10e8a0bb61b082ed0d891d161c3817f12f5180e0cf88f703b60f84072805504fe0a041b9819d1152112c22b82cf074212ec33792a888973ff422586030e8922a619b80e500aa36648fe88a926a506660cc81db8b6e009c4df4199870623dc36283e1033e23dc19b91cd0bca23fc1bb838105c2009c072805507ee19bc5bb823303324f7c23d81db178d23fe47b819f07020b840728055008a03848fe935290db0e0443445b791ee039402a886d0b6e16f42d789a290db039402a88f710d9067e002819f11ee1b1247ed609156e0ee45aa48f78c6200141f9800e904f209c641419d853e0672424d1ef10911ebe05086330f5e0b82253c223094d23ce462806504ba3f9a46fd3e3001d223e133914a8e8f09548f645a38e8e00fc44791d910ae168c48592f08bef444467485f90bee) (ReplayFast.packedGroup 6 0x19943f385130052105c4c280ba83db01542b7853302ee179435341e58fea086423d87c30132007402a804f0902000caaf844d01b6105c0f6869712f5031604c847b03aa007402a85bb0f5a120481b911703ca088c114955f089a0b4c10c80db0b1603145e3827703b2344213bc7cf11ae133426141e58f5a16ec23d81d50126089412881e504ee578c10c95bf044602640278027089e4e9414587cb0a561cf42b485890686144a145c2250446007402a847b09020b942e685330fce15ec01483d3018909de00e80550f5a11ec24087d30b0e113ca97853304ee19e410a94b50996130a13bc5cd02ed079623d81d50b761eb4027802713ae0a2c4309157089a1f4c26385cd0a161f9a0eac7f3096a40dc0498633044e113c3ae87110971053699f871082931fcc230404f8b76013a065c7f303cd013e027850d0b061424013847b0902032c00e8055136626bc159814d008e024c0a481d5089e08a4aaf93e305a6036c18b41d5889a075447595bf191907562268fef06fe134497d91a302ef254c1504149808e007402a86a113ae128c1bf844d09a24bec0a483d7239905261c885ff0f861f4c0a49036829b032c4d782b3009e14344d9801d00aa16142c18509004e11ec2408837237a11449b394c92b7e08641bf82d7029240dc3e1814d08260db404d89c713ee46cc3a5908f1c3505362288071106e0a54202853304661fc20a4c071044a089c29892da8197013c2c1850902ee4f14b17825502ce40dc3e187c520fe016eadf809d00aa11ec240882b274a557c18180db01421daa027c02708f612041f487ad009e02740ba93c52c5e059402a83832b7e08643f385df06061d7c05084df08a1009e3d684dd004e0fa423d848107d616240278175278a58bc87591b704aa0e0c10c87c30f82016c2ad814d208a48dc239844d1a7202840f281a080b7027402a856903aa024483d404f87d6162414b88b51182013ca12903706fe0f5c17a8223044a089c9c8805b0ad21f3432286eb2bc63f9caaf95bf29fd016e6a9855903b6016c16b94c90bde1fc41ca873d0abd013e1f588c1116a0a5c2c487c30f821f143f987f50432032c96c95351aa6013c098834b029209dc18540cb8ad2032c0ea822d008e14cc14a40278b761eb426e847b064e19bc64088db0cf2009c3fa8589206e55bc1118722864f1eb419387f3206e089c2d982192b7e55bc2f285cd05760ce439893a486870e046af8868864f1eb426e92b72add0ade15b84f71e9d056e1bb883102b6055c74d4029958a12ba001c01d005218cc31887a9256e53a42c3834304320e042f0832707060ddc23f85ed00aa0acc20382a11a161ba40d68afb15f22bdc2d08861082643741178cb307aa000c5694407803a00a431883830c661ea495b834307021784193847f080e113416987b4880f53a420343438c62007402a80290686189400e8055005216e49a0854a85db175c0d582ed2a95148e54d8523152d149e1178227141e165a28ac7130fda1bfc478898889db30341db8b5c847316b42de8647047110d664a932d255e3a1a213c4dd2a6a109a20fc8cb16490bf63ba8779083d0bd6858800e85b7025c048809d00aa3f7c6a981bc81b30364960426b8182121a0dcc6af054103a67d4875b16d1007623780e90d0a027c3aa80e90f5203a417a81b904d6027c07283e307ee020c3e187cb086a223c2fc809d003a0dfc16d401d85ae0ac400e82970a4d0bd617e80e884d70bd4074809d07ee0bf40dc8c6d04ca09ac460838685eb1ea4074c09f01ca1934adf85870b66267c07380df0eaa444444782f5070203a412b942523ea1f0c9a9862285eb039432695bf013e267c06f80e7090216cc04e845101d2095ca1294d323ea40d43e1854f0c22099eac981d681d3027c4cf84510c9a161c07295bf0bbe56e43aa9111111e03a43ee8fa504ce1fdc2f782f523ea335c16b42db813a0b6a26bc4fb21f64e0215dc2bb1ae112be3e7883c894301fc1da8de6881b08fc3238029081908fe014849f0d3a08fc206d55f089d08fe2508233044e08fc3d6802906922364242423f8d4200a41fb849f0942089c3e290370f5a08bc89c810f0466499c11f80550d02130c11c88d90f7a491cac99181294e12bc311840c898f179c2f7424995fa092455f44618e5e1d72212ca4f14a628fc52283c3148107060e081bd012223fa1aec3e900520d74230845b09062d3c5828579084a2d92230c02906ba1aa46bd8b4f160a10845b2843b07ea2daa21dd3fb28c2154a212c4870906031c2c18d2f16d510862bc8c5c85d70bac861441faa52421a1d3c3770a2908ae115836b813a05c4126805508c10c2615988d084570fcc115817100a206fa115c1710b0a08aa174c5b5084906ee04d866d2951016e686800e80a30fac02883f707c2283c12681bb013a015426381bd014247b4174821b06120e1c02d841f102e068604a81a08613086c1b58fd704de10ea174cd75049a06ec02880a107ee18741f082e9041a283c04e8055098e094c8f681e3074e338496a836b0612108421dc095071d10861148f0b19a610ea1d3ca0f0cd6094c8f681a5070e1b8c26b81cb0ac208a41d342e9941e47b451882af083e16ac3028387267a13b2028c051049a06ec8f681e3013a01540d28ad9037e283c263828711be565431c90d70b5e57740a685e907d6))))) (q (q (q (ReplayFast.packedGroup 6 0x198428d884d08aa0c6c18e8c0917f60b8c136877d03be456c4bc83ab1c6612040b9405b950e018c5f2824b00aa302c574805b1a960f8458d8d9d06a22ee400f8069173a03dc09380eb10c1049e0588c07031e11942348c091ace072456c884b16b901a61a8801f24ce128c21f846908ce1d1202dc3e11636302c0318be50fd62a1c0348b9d07be2e1c8cc8799024e03e403a8bfb00b61c12034cbe50fd60f8458d8a8701ee46641ef8b8680c7018c1f48b8680c7578458d8a8700aa302c03183f106a205245ce83ed181e213460482fd08ca488c2b583c307ae2f52031d5e10a362c6c54393c515d201a43f98c0b00c61ccc5dc8149173a1a3407b858f24522d740828c0e8293578428d8b1b150e4f14574806918160fb4607884d181208c48b08bfa80c7015449c8063181e21343308231181247545fd82fd02910556543905f170d05265ce86a505c9050e1758938825313bc05d8332820b18cc65540eb821e359c50740b1832e1272057c6332bb9008601083f307ea0cc4192832b015e1aa4058809f00aa00140db81b509de1a4a058c77b061a564c42786b50d8e041413d945910aa3d3c2cd8f52815f0114002830d01c6069404f80550ef6024424182a11ace00b457695930272352c35a8b4308ca150c7a7402188fa03ac02a80e301de0cac198877b07e60fa4192830d0542050c01080af066a02c400280651ace0522058c7a725de3acc74b81291d5102be15088c5283a1e9c9778dd31d2e3aa4753842d016208dc4524021804211343da402188360a843bd87a725de374c7598e971d6a3aa474889351d3a098405881292006015c452839b0f0a1e0c05787f911624c2c2548fd32836295c0c3828d00421b3c47a414386560cc43bd8325061a3a947a98f011e92050c480821d016209ec42888bf11620bbc9858335095212447a3844d283a37a468f8ee2829328c40328967073a0e1a0a1c32b109e010c19583310ef60c341ba8143056609d4428813702920b4c7938f551e6a3b8c1c58006829300d40218de8828700d40218de9013e1acc0024105861a3acc74b83d11d49032e21e823e818b1924082406986b233da02dc71507ea26a2027c6ab0f061c72014c2a900d21022013c01d0b7601541f680c5206e1f0c3e287f30fea56fc014838306ea009c02d80050132013c10f83a310ba050c4158176809f009c06290370fe61fd41f685bb2b7e00a41c1805b000a024c04c83eb0f82007402a80cb0fba177c22682d326ce013c4ee836e819700a41c18d85004e031481b87f30fea0fb42dd95bf00520e0c02d800501260acc04c837f07d61f0400e8055009e109c14e834d0cc648ac2a6405ba36e028488890ad0341009e2dd8027001d00a606283ed0b7640dc3fa95bf0fe61f1400e805500522b640df84a7141e094c888809708e620ac9d2402987d60fb42dd80c5206e1fd43f9801d00aa26bc013805b0006199495b80290a22113c2dc924709de14b4174405b8b7626bc01380cb0b7626bc01380c5206e1fcc02d80292b261f9a02dc5bb135e009c15983eb018a40dc3f983ed27c600a402d40cb8052145a062c5bb04aa031406583831365032e1f6822504aa16ec4d78027018a0dd420b80cb04a2088c0a487dd0bbe113416995b926ce0e7c027856706dd05261f68225044e09542dd89af004e03141eb8375082e032cadf814906fe024c128801d05b20554158922d02ed05562dd89af0132007402a83a30fa605dc415886102da11ec21387e6819709542dd89af004e03141bf8093044a007402a82290cf2578c88580cb05b2529ca864149870603162dd8255135e009c06280290a2e0e0420b801d00aa03142dd8255135e009c01485170bca000c28886e101960fb416c82270fe256fc2e1845d04461f7ca6482510872136c00a848481971fd410a40c58b7609544d78227044a0fb400e8055018a179400180cb0fea0854629910b0702529c43440cb8006179495b85ed0fe21fcc652886c818b16ec1f6825504a226bc01389b3056655bc0148ae900b60b546c286631e7e06b4737405baade18f406285a4804f076c00e85bb07da1164228800304521f742c3821926ce032c013848500b6099c06dc20719dd016ea7385170cee0dfc1ba820700961d7c2e082d70202112c97d4027803a1164001805b045216ec1f680cb05661204013804f03ae036c2c2802f078216941ab874b2119036e00e84590006016c11485bb07da032c0ed93672b7208642c387dd08a20b4467d81550ad6120401381d70af2161428982a1005e1684430843d045e13fc26d83d502721094173820f01362a7c40f851e8197076c0df8255033641ec816837f0fe2188a062c29d0e96198a02dc1db29ce016c33a89a90702203a02dc1490006032a014c7ad009e11ec2dd81d5005200142538a0f2c5e09540de809708e640dc0c887c500b500a60149037044e0312014c04f15b211ec0ea801d00aa16ec3d684810f861fd410c80290006557c2ef93e3089a0b4c0f280db047233ec1199485074a51e2014c7ad0b761fd4adf87c50f860264049804f15b211ec0ea801d00aa009c2278029274a2004430822f046607b42f28377120507b601187e70af216140f68d852a6627945928c25109a30720f6c055037500a622787f50f860264027847b03aa007402a87ad004e120421e81ed0c92) (ReplayFast.packedGroup 6 0x2572163c2a1013a039406a86ef0d5e19847388f7d1ea223f4acd423f813e534c04e80e516ce08fc5e886ef16d23ea433088fc847f027464140fb813e534c04e80e502320b7c04a839f01f61bec5a089a70cc208fa040c09f14d209c415982970102176415882a91b920afe2218de48563395c2218ede8553046402b881912c64caa040c09f02323c9c6f48ee31cce04ec92e94cb01010a5e04f8f7f1bee3bc440c8f54851f0dcc1c0837f049b399404f8f450dba3c920ffc01d013e095c1cc899e83bb077445340bf88ce12aa052c1a91989003600680a5201a03ca05ac0b5017e0cca069c1ff07e6039402a8051849a05c4069805082ff05fc1c383e1074d01460b88050851b3cc471883131df908a6033918e83ff019c8c7800483eb019c8c781110d9507c602a89dd22e604020dec3af090d06ee291896b0d7901de03b866112bd066603386c482fb22a42fe82d10bc60124002852722f6019451888dd072623ca0b1c765051d04b62f280670f52139cadf830081a705f40de4067845219fc03380d32b660172069c2b30cfe019c3eb91fd0cde19e407280550d52116446d802711ee028406989bf07dd034e47b83730741019e8fe866f0cf2039402a844f01a6058c1598d0d01420b6404c80670c0e171c09690e3004617c44ea90e6825b19bc33c80e500aa181c2e3802711b619fc97d869b03320a340ff812c8333181c4b293e50b8a42d2096c0270cde039402a88db0cfe0a340cc81bb025a0cfc10581f522de103a0ddc69b01ca01540dd809b2952008ca9681f10b0a33642e0428d86ae0f94685416381a647f433f866f0cf6039402a84590f42236c01381630e520e0c0d0416382e2319a069c67b0cfe47f4146866f089e034c0b180e500aa236c0138459135e0a5c4d78c6710810a5e253916500a1058e8fe80e500aa1aa47518f411e6a1f647708071283a3f648d18d0b0526117c50780970962319a069c67f051a113c629866f0cf619e407280550d5211fc2408459135e034c0338045141e3a8c7a08f351e7e27740b18b950fb2150c2d88ee081a7120423f87770cfe314c337867901ca015422c8027135e0adc033804513ba058c00a80d324f24eca146c44f0cfe19bc33c80e500aa0acc68680a105b20264033860711b6009c1468d0b033200542f893a513aa26fa146c66f01ca015446d8d0d01420acc33f84990d520a34685865101ca1aa40cc8297085a3d4471a874d035a423214bc8af114e216c3fe94011d621d342cc428d9cca38447338e712a0a1d343ea41a185b20682145c56d065a00ac1e3876517b109ee7ae88931ddd09de27c854684eb3a6c70584fd1b9909a60f4826e84cf1c2c10c4237846e3d0a130cb2f0cc22daa128d6410d7d08fe7bd8df51dde0afc7a942379ef60b1c6fa41e183c2303a118c7eb072e2e0a116c2e116d108963a8870904d21da43dd421d83620ef210ac005042a1e3c0028a0f042b0d143dd94531461084e8fa903d0c45081e04f82d683db0cb438b8d7a83d71e6c26041e5870e0f5c97441df8eb606820edc6f304f5075633e8a50839f14ec29f8a8c839b49a42d083b3178a2edc2548a78819b0334adf41918d3a21820c3c1ab1cc9055620f8b1a815b190c44180ac829316f42338412824f4edc72741258f3a13a2075c0b90f79035e2db8e5481a713b45f240cd9852034a034c7332135018e80a827a80b7016c1fb806880b701a40f1805b17aa302c0318be50fd62a1c1258c0f0eca3bcc44f8899104a231c48e812715d2033410b81cf039a30240a4857f02aa1bc45d483c70f1a195c2bb80eb11de4aec092881b0062035a0aad635291646ec22d8cb517f505267798899123a1d943f580c70292346c8ba86f117f601fc5ae86332b5a46ea0a4cba901e22e1a066c05b17aa303c03180690eca2f945438ef3112e22341e482e318160fcc5c381550cc22e7422a80cc824f086c03440eb878a0fc2066d0dd17f501a658d805b17aa018c5f28c0b150e454444b888d00d2303c94b91cf05c6227c42187651132247446387eb04961d04075856b0b12462c95990d1210a407c2a480cd0cb24b8496481871232123c23288b1081503ae0318be5150e016c5ea8b1b1816454444b888d00d2303c8e782e307f616ec44f8843252e1d9444c891d118e092c02a8127029203ac3788719185e0f1c604865d0cb230c4653818798161fac1fe8a87143a28840c34149838e055c1bf887f03d5049e0938c0b150e018c5f2805b17aa01a41fd8b1b22a2225c4468c0f239e0b8c2dd9297069e227c3b28899123a231c3f5824b07fa2874510805501d61bc41c08c2f078e302432e86590292061e6a58bfb0d16346c07c91430e1a02a436b849282931c2438c846526a2159ca378655045a11244e840eba2a2225c4469297069e1d9444c891d113e210c3f5824b01d6462c8689085203e3cfc06692e0824f018c02d806907f616ec1bf8b1b150e018c5f28c0b00b62f548a8889f1086071c125815703d6225c446806908da303a075c419070e09f4ae58b5d076a0ea457490e1177101a60318be51816016c5ea8a871636071c3f580550e2a0fd45c3851b26d2346c2b58bfb00d2575c32b84f524a61a945ce406998161d841098d1524662e7202dc06300b606941f0806907c6303a034cb1b150e2f94605878127f6226443583df170e)) (q (ReplayFast.packedGroup 6 0x21ac3468b9d21ba0b8c18d806c8227019c2dd810f8f524ada062c5bb00ce031408781a700b5043e2dd80670f5a11ec10c814d093e043c209875a821f11ec2dd80670f5a08640a68861021e08bc08995bf090217942f6835f03d2130c22c821b02d226bc1bb809907310316013806702921eb423d821909460534aef886109a6428c11382330afe031441f83fa8293019c0a4875b02860f54209c44d1351052603385e50bda1ea41d086e10c8e052462343c580ce1a1ca648cec80331a8c00c4393843605c406981be867f0cfc7384345a4ce0c7217cc74b0a890b6e31886030c4e019c20b841300ba024422681b72c4248dc1c982db078a0be41a2441380ce104c0df44178c62019c0078413889a211a0cbc1972302454a051c05d081e028c0cc844d141e4262207c6c903311036b088294881356944bd40a381461a6400f839d021e2e5434c801f01460e74325805c81471a6400f8067231e017402380a286cf004490780231029030624380c106cd101e18687fe867f268415040d7867e34fa039c24b00e5016632986f301ad01564278ea500b23c0200cc0550031020e02a8580803b0074041400d803a0032028c05500a1101600e890882fb00740be428b803a0a2a0f8c01d03e104b602a812c839b00740e6414980aa0522092c055024903ae00e80ea83db00740f6414d80aa053211cc055047101ae00e806a8803007429340db803a036a02dc01d00b5032e00e80ca82ef00740bb43f180aa14520a1c05502850fbe02a85b8838301540e043e580aa152a101c05504050f5600e840c87a30154487435d803a0d721b2c05506c9023602a808c879f01542ed43cd80aa1e721bec05506f903fe02a80fe8547007415141e780aa079a1e4c05511fd0f1e00e8b1c878b015439c43c3803a21ba08fc055023d0efe00e8cee876700749dd41af803a06ba0afc01d02bd048600e8120848b007412243af80aa164a1d5c05509d50c0602a8300874f015423c42bb80aa0aea0b4c05502d10e9602a84e8874700744ad43a1803a19921cec0551acd0e6e02a8994848f0074123439980aa1e22196c01d06590e5e02a882a872b015425d4329803a0ca21c9c0550d210e4602a86c0871b01542ce438b803a16821b8c0550a510dbe02a854c802b007400a436d803a1112012c0550049022e00e808a86d300741c6435f80aa13621acc01d12890d4600e908e8203007408041cf803a073a03ec01d00f907de00e81f6822b015408a434d803a14f21a2c05510e50d0e00e8d4a867300744f24331803a27c2193c01d0f790c8600e8320863b00746bd431780aa0da2189c01d1339096e02a825a861701541a8430380aa54a2091c01d02450bf600e94be85eb00744c042ef80aa482a175c01d100d074e02a81d285cf01546a942e580aa158a163c05518610afe02a872e8563007452142a9803a51ea14fc01d25790a5e02a933e852b0074923428f803a4842140c0552491099600e926884b301548204257803a199a126c0551fc108fe02a8fde81e700740794223803a0962109c01d1491081e00e8a4e805b015401641ff803a296a098c0550b8d04be00e8a54821700745334109803a29ca073c01d14e1037e00e8a5280db007403640bf803a298a04fc01d1499027600e8a5080e7007452c4063803a29fa02ac01d00a9016618880630aa900760ff809f29ce0074098823f013a26fc02c812f0446267c10987d31f4a11fc47680bf0216039c0ff8109026220ac039862b01be076202cc2130e7a01640ff809f040e0a7c14a412f84261f4c3e5809f144a529c0ff810902620164326812f017e3e94233950112f20f3c27485ea842707fc04f93d9144a0e8c1af8370826301640ff809f04ae509409894e704261f0c0738986847f07fc02c8954829751c463a40bf83fe027c51294a7017e1dfa00ec01d03fe11bc0a582d11e6a07fc159809f1dc23d0c40c8de682973cd40ff82b30801037e0ff809f1112181c32680e701be00b442f90e3029615742259507057508de79a8ea5058237a2112ceb5058237da0a2c4dd02b2051473241ff8c9a26aa0fecc29186643244e541d5855e1cf44b341cf83fa073c0ea8a4883f3399479a8f431e4a04ec9b8419d9e6a3bfc1e88f428103361404088e51cc90206ab787e5033a01040408e74833b02540ce8e711dda3df43f08f2e833b0ec43dc8ef0828f01a42fe822480d301a41e6413583322d9a08cc787182103ee0e48bd281cb3544b17884081131adc007408381c2096427740819cae39c435d8e6280b3007404f813106560e041bf8373011201647328f251e823d148768de680b30074040809f02620e04195805907da0dfc1b980830113027c0988a6904e20acc1268297011239cc7988a1125563d4a044c297013e174c0448e671cae0aa46e44089813e04640448de91dc6051c7934089852e174c04f82b105520afa041c09d0eb626fa040c059003a027c09894d307020cac1b980831a563ff41cf90c304e211f47d28c4a80b3027c098801d03fe0a3c1c0832b00b2027ca6981f9077e0dfc1b98081026a47d408c826501f608dc159828101120394496819d0efe39444b0844b08ad02267398df51e623dfc508813b24ba532c04440e5877e0a8404e80e512921d6c54188bb1f8e1abc3308e7110f63df211bc09f29a608fc11b82c717a2) (q (ReplayFast.packedGroup 6 0x2440508041034a3dec04a89111a061dc43a680a3115e22ac7bf883111c213c417c88dd02ba3dcc28c813907b5028e7a98e7306f63cc409d81a509f62072046ce73008200141598f4329463acc16782d51dde0ec47bd406d91463d4a033c4f909c23dfc6c78f7280bb01740cc405fa69642dc39a923680bb03c4051806701ca121c207862d01a608a4354808d02221b2c02e917f089a024404b811f246e3d0c7198f371e6a3b84036815529b600f4064841d00be097c06888a512fe1fe477f8139018600b2078d62f081d028e207962f00ce039424380a319c64db420784dd091a08a435480f10a1a023408886cb140a45fc08f8d01033903c616d840f01e2047c0fa806701ca121c0ca81c100ba2aac0db84fe823f18b4114884081e3019c07284870146338c9b6840f09ba1aa408f830d00ba024479a83c901e2399208fc06701ca121c0518ce326da137411486a911be3cd469881210339034e069805c81e301040ce40e59aea017411480050332017422680d30452023408886cb22fe03c414a83c301720392078c05d0332023411481110d9645fcb17809100ce1aa4186832b064a038c1ce884f10823cd47a1897f1dfd03b638a814281c32b741158b14817b038407880ed04062f1c09c801b00ea0bac106836b0706001c1fb81f707d60cb405e8e651ce6031433088212ac902f61b5838b01c2078c0d6811f0ee63cd2035c0bd00d5048601e8ac8823f3cd46f3897105ce193a08ac743009d044e1708293026902a66fa8eb307ba3bba018c63f015200c40439625101622fc47a835305e1043e21e837c821b1aa411840cd82e20c5a028c5ad00a1029e141823a811b019c4644073800e0c12030c73d011901462de83cc80871d4c08f403b85ea01cc151401d8e961b1a003c0a700a2010c03085bb000e019c001826702c1001e01380510ce21eb434080a7008601842878677000e189416c86010c0a169a003d0250f020acc26e8259026225d436686e50b4a1c0448c891f124204dc456885b08523a9479a8f27042209e46f480070076024c0508bc7071238d40d1801c814f0dfc030834900a3009c1508061014e010ca7485bb00ce56fc02882b3065a031479a8cd11d460e047a2857502ed031613283b90715029e030804329d2019c02887f70b760864adf80c5087a029c066827f098e0e5c39f81d905a210cc22c40cd80ce031421e80cd00c2010ca74824700a2195ca99833924fe32cc0bd868d2ab6225c305887124320b62053c067018a10f402887f700c2010ca7485bb05661f4ca648587098e17946bb8099014e026c6898d8506a20d5a066c06700a21fdc02185bb021a1a94066410d80ce0144030804329d216ec10c82b3021e201408985df000633ec3f8829b05a204341b789bf0c79044e2dd811302421162089c0430b760184028810f100a019c3fb82192b7e0b8404c81130b5a162c3db87f10e7e05b411794b327a21614096411380a2019c1d08176821f019cadf864926ce266c1d0955f1aee0b6419b809306820ca408783fb05fe0bec1b7410f8b0a05fa066c0670432031421e90dd245a11dc1e984be814f120433b847f00ce0864062843d072e19a43e681f080a3010c4da8060808701842dd804300a2019c2f2871f299101462dd804300ce01842f280cd0d0e4d9c08785bb0086019c0308267014e113c15085e5135e003c0288405012e024414a840d002a283c3db82e9063a300c184410f80ce56fc2f2936707de161428689af004e129c18040cd80861c7c03040a780ce17b414b826903d20332021c5bb00c21374033810f0bbe26bc007899311be113415081130aca045439486470c9208e46a88d61063a362c0218b91056a22947738ef11dca1fec45887490922029a089c5bb021e019c2fb410f8b760c64087806102261d6c5b484dd0195044e22f81790691043e030875b0b76019cadf89af001e06840138fd7012245ec15781d302f2327a065c707078103161ea8239074101862dd8067054201841a18027018a032c087820b2add043e033857f0b760fdc0fb82190cae1bc4990821b07c2091c14540cb80ce0fdc10c95bf034e29dc15b81510bda0bbc30c40c58542019c03083430b76031423f8481002a069c53b82b728fe17b402581f0818b0a840338061004e0d3417a85bb065a0d0c32b80c50bbe032c2b587ad0b1207dc9b391d3113224743c886f108e255ba065c067090a29dc3d487dc818b0a840338027069a0bd42dd832d089e03140d38a770bda1b841d783ee818b019c32b856b0f5a07dc8e98899123a0d6c3c889b704c901862dd8067018a0184065810f14ee30346c285df022608641ea87dd2b7210f462341138b7603140878067019629dc6068d850bbe182c0138c0b17ca2e1c32b83f70ce22c6c17a8149087a0dc4aad86892bb5043e033810e8197018406280270b76019c3d6847b04324adc1ea84a30196044c96c956e80c3031401385bb00ce1be403087ad08f64adc1ea84a3022655bc0a6845912f6028430d81de829b16ec03385df2abe0644adc8c9b2685044e2dd8067256e195c6068c0b173a36145f2868d0c16557c0c8844d0336091caad40618df2031401385bb00ce069c6068b87022636142ef8be502922c6c1fb82190fee0f542c395b9078a12fc03085568293182c0338c0b0cae0bd48a888992ab6) (ReplayFast.packedGroup 6 0x15463f88810202386c0678133176a06b444d80d101ab037c33080d48267040470d8c7f002e033c84188ab121622042ea83831f9e1d2c96483751d41033e0678c7e820331fc08080cf89f213ec0678fce82030c344d782b3236631fa078cea1062a38c2067c383176903163a5819c81632bbc33081a280ab015400380b102660dfc003805501620c3406283e3091103161c0837301e102c61fb830d002a040402a800701620b9424140b187ee0c3405883bf00aa0adc05883f7061a0efc0eb40b180aa001c00b878109ba1c7c062814b01620514a35889d0db21e9c21880cf11561b5448581c325ca0dd43a58f24828b0ecc28b413387c6101a062c0550e3e0514003805507c6101c062800700aa04cc1ba8ffd0e3e430c49c83ed07ee0c341e18153937e05ca062c00700aa0fdc18680b1020200540a580c505ca584a0a5c71f028b0dfc28b40c5861a0fdc0588015000e01541f694330e3e4f240a2860b02660b340c083b30b8205cc090927f19660e5c0628102828b0c341a540fbaafa3a82058c007040101561fb830d0542160c05883bf08fa03ec0ae86a100aa2ba4193847507ca55ba07dc0b1061a0fdc2c183bf018e15f4150856b000e005c02a832701660fb41f181452c220eacab78b1b03462f9435880fa828b0fdc111815102a605840a280c50f5626ca02ac0b1061a0fdc2c183bf054201540a887ab2add015605880c70afa160c150856b000e005c1fb80551636068c35883ed07c62f9407dd18b01f60a4202ac0b1061a0fdc2c183bf000e052c00b8781061a1eac1f194b70f2a015428286d88297005c1868e4f06220f8c3ca8e5c823703140b040b18162001c3d587a506fe0c341f1837301e21e540de40f19a02104472c828d08863412058c5830542001c1868f0b0f5602c40ae83e30f2902c60038f0b05420c341f1879502a214fc4d980f08063225c446889f104a239c9ff80312329022e1b98f248033003c1f494d501160a4c2fe909b0162006411b84e30f4e0bdc1978303044a1b343a440b1852617f41d68191046e13e4112408b801e0fa40158840809f0fa41f98ccb1f7600ac26281bf07be055ca6a83e91f760fd40d0802b168a0eb40458b6916721f8c3b286f704860a92015c3930056013c05840ed81fe0aea058c1a1007602fc5a78b0516d61fac38a80ed0f4a32ac3ac856b0c1618a415f87990206450c5978b350d1619cc2338b58809f00ac0a68b6b0e2a03b43d28cab0eb218a439682bf05760144226819a80570e4c00382a1169e0ff401d81a10fc61e040a680b116c62c148a8889f112e21c405f802b0b9e45842328d9f166a2cfc00b868d01ee0cec0c7872b04c2219411082e30e1a0d745a481c50ec2052a015c0bf0342454444f8895108622841fe87e30e6e2d9408d802b238e16342a88525009d02f60a182a080bb017405e40c580ba03120e9c05d0689073602e81fc8383017412841af80ba07320d3c05d03d9068e02e8c0a80b7017402d41a180ba2d9a0cec05d0491066602e8b8a83230174137417f80ba06ba0bec05d03d5041e02e810682f701741d1417780ba24320b7c05d132505a602e879a82c30174196415d80ba0e2a0aac05d03ed054e02e834c82a301741a1414d80ba0c720a4c05d1175050e02e82ea826b0174619413180ba50f2096c05d1599048602e9532823f017480e411180ba531a078c05d04c903a602e90c881cb017431a40d580ba081a069c05d15f9032602e8bf08187017455040c180ba2e8a054c6131d4d028e16185a2811b1abc00b4085852608b2036c24d073d019e02e827d01a9005e7a980171efe0e0c01940179e86005c77784f900ce2644759401789f23d0c3a5805d00ce3acc01980171bea019402391b325e6542c1598911061a3cc4002844d1462159424b8171036a06dc95393eb18660db40608436802f005c033c37f0065005e03a801705c23d0c75983cb006a0b147bd80330f461d343c5834b1dde2da47ae80711fb2507438880378e660d9a00bcf431ea6005c26e80372c863aca01bcf53006e005c26e842b1156242c0198067070a3dfa033c0330bb21d2c96483791e61005e7a98037002e17242f185e1085a3acc7bf88af10b61e7c7a140179ea600cc00b8f77091a021424184f30172019c0468ae880cf0174019837f1d663ddc279807502e203cc02d830d0f364ae200bc05d00ea11442fd8f530066019c4a8837f00da3acc0d292d7115e204c05480171ad61e5a00bc45100e211f402580171fb20c3c2b280e303a9019e7a9803300ce06941bf8eb30bba51041608f4280cf3d4c019806d090e019c109808d83623d0a036c03306fe082475983e7077d00ce0468df51ce63d0c01980a31dde36f440988af00d9028e02e808d1ce637d47a18f5301461fbc75981070e8239cc0468df503523d4c27d80331d75028e22c808d9ce6028c7a984fb0119028e02e80a101862d9c7a98e730146113415088a3114a0bf41a287fb118a09ea051ce731ea613ec06187c90186028405180e8818701747398f5309f6024405081a51e86030c22688a3240a22bc798885b01923acc2ee82b5265a2074abc8eef061a04e47b98a310bfa05bc376856504de0f6a064ce731ea6228c45588e1114a1fec7a192051e62113427d81a5014605f47bf85f305f2054c37682dc81873d0c7398f5309f6)))) (q (q (ReplayFast.packedGroup 6 0x58d432a81e6803b0dd400e804d001605e404d8ffd12f9007600583eb02f2022415984dd07da0e0c013837f002e197c1a3801d03620672058c02709050146232843d00a24fac29b84cb099a0e945e3845281470b6400682de810318ec3b18767120d01ee21e962080f310f43e7808308a101de0268de680db038c2cf4061a7f622843f583fd0ae2471c08a823c80bb001c098812100ba06bca34810e80bb001c7f780610a0e234a012c02509050156026800d001656dcab7805525e63d547a880a31ccd01564278e4f1d6a3a940d693f1115623842a3404d9e6a013402a800b25e501560068ea2809b3cd4006800709ba28a427c84f3009a3eac35c8ec91f4e015404881b7036a3cd41ce80bb09de335497740559e6a057ca5c82b30a02392a026c383145100361c0800c8093175406f400d801a4f8c6c2800d27c61d6c0058b8c801b0dfcab7832b001a0dfc13e804d0092100414282a102a2303465c80e51b090136002839307ea55bc150807302a1003618f837306fe003421982cf00ca0154507804c801b145c26e832b061a01240038081089a0a842f182d527ae05bc0e0848719c6160c0068a35000a100422d81a5094a05ec0fc815502c20ea421d8bc280ab10cc16780d8809b3f9c37e87d323350106071826a807f0a84005801b033100f6005808d033100e600d82a0805b002c0cc401b811a3d42006c1a106ba2cba005c00700360c344d782b30072002c26e80db00aa003415b956f041a1ba427d8d2507860c1a005c039002e006c006800b005a409401e8375076652e436c81731a4a1d2c9bc90f1064500f6186800b001a006c00b8055136626bc159863d0dd216940d680c4805b002c0068039002e00b41d986d902e622743a587871a4a01dc0e1402d8016003400d8017005a117c14e863d109e182406585a50eda3a9409e8e66805b002c006801b002e01540168005056618cc28b829d0b4a18f43a58118805b005c005801b00aa145c01780b08017006c1868383005a00bc4d783770566003403c884f002e1ba400582ed1d4900b6186801b00720e0c0068045000a00b4159885d089a18cc1bb803d090602e414a806d07c20fac84b8152807b00e4006847d06621504692402d8036113c00282b305420034427802d007201141988123061a0f0c471801b0542005c02a84d500ba126c8dd843d0b520784330812c805b005c00694e502e634943b8874d03b9006e01e830d0072001c00b803f008a006c011802d016e01040068173034a213c69284fb0baa10bc457883126ee01343c0807b0db20ddc07d407b8e96566a026c30d0072001c00b800d007e011400d8023005a02dc69285d5007a213c02084fb085e229c3fe88af10b605cc1728a0f053e013403d80a1002e1754186801b001a08d44ab876f26723ac42268d6080f71d1c0ca8976809b00e401f8045061a006c36f80238046033400a4041801a049a01fc1bf007b00341868039076605c40258313051e02cc21b800702e653e40d28017001a34942ea8935115623841c186d90e9609da006c37f070200fc1868d271cca3d1436d8f350bb2106c0208ff7114a22bc4558137116220c4485803d018e013400683731e4a098c95586d50276185ca06937d0312078c12081c701d60c8479c8eff0816190423180fd0ae2212201fc00700720e041b98017061a55bc01f8055135e0acc03d827127c600bc4d9819d0186002c08040c38e963d52005c5d51686002c09d851d1bc901ee01f805507020dcc00b830d2b6e1d6c040819d086600ba01fc03907020dcc18681bf141e333c050808121ae03641b5919b0642245201cc007007201ec00b80cf1f9e174c63f84f9027e00fc12a80c3085e22ac48592c901e22aec8db825318b100fe03d80391f9e005c01f807b18fe04fc01c8fcf09f2005c2e980cf034a0344186842f115e22ac48592c901e22aec1ba83fb176a078c0ad40d1800e01ec63f8007002e00e403d8fcf0ba61e0427c813f085e22ac48581c3000e030e00b807b00723f3c01fc74b250100e61c1807b01a2001c5da801706ee03c409d81a5007e386c01c8c7f0baa13ec651403f80f6001c5da801706ee03c409d803f002e175c06881a509ae31fa03dc37f007b0c3403d93e3037e00f203dc07b199600f203dc03d034a0c3402480a1000e024431c81df050e1d6c6c2892921ae23741568389074e0dfc15e83731ffa1b0c03d90f902763d544228f4480f755bc7938e3116860f1c09c922080ef247c4569378807b0354068830d000e01dc00293e308660acc6c2803d1c663cd47a094231dc100f601e8f551ea23b8c1b986bb1e4d00f600b803d1c7a3904711807b09f2198449e403d802e252401e94db01863df49008ef08187229c3fe88ab1216005c27c92c901860dcc79740c38b32198403d407781a20c3403b88df05a2035406880c306fe040673a8dc91cce39941658e5680ef0c3400782b3000e034406180d5002e0dfc73a8dc91ce201dc73340d587020342061c0c301a3001c06740c3800e04cc1c0810102ae015400b80d501a2030c02a956f285a02c2099c381020200e40ab81ad061a26bc0178f3505664f8c2198d851e82480477040c3954a19840614101800e38cc0d6801700aa0c340808e410e9626cc0ce4101800e005c71a80cf1c6617541bd8e3101bf04ec42240cf802e) (q (ReplayFast.packedGroup 6 0x4bbc7714023812201140118391028500c604a801980ae00c400c800b0f6100c6018803b00162ccc02bc3e9003100ee00c803b07d2002c0ff403b80162cbc55882a900320684150814d06ba2d740ac8057003a016c07b803a80b7071c1ec8b4880af0f6486e8b4905c6074201dc1a105420d745ae8ab10552100c3469119107621c4347833d031606341448b3f286e2d8a00ccab100160684597803b16d214fc00c8b5c807700c4558803b16d6007c582800b165e0f7c5a481c707f2016c00993c28077002c1f98b2e8063002c1fa8b2e805b00342294027805a0fcc030803b005a16ec00b8b69003e0684005801d017e26b44d88b05006205341ae80270e9e0e3a018c0f70fd6040cae1874d0b961834926869f229a015c018402785422d7400b81a10d5e05345b48b3b003e06149038026805b002c597802d020a002ca748b8905420146050814300a21be40cb843d00bd00b6027859100162e3c030800b16fe01840058b09003a00b402794e9170e15cc12280a127f6227c44b884310e22b640ab81ef042e23a4144837f095901861f4804b009f002c597404b87d200dc021c00b157900de9e283e9092a002ca748b88804b06ac03b401d803a00dc5cc401d80162dcc025801d174a0184585800b16e64fec44c891d004a2e740b18078804b010c560800b16e60094025c3f5174d009600e80c1174a108c44f889910862254463891d00c22c2c29f8b9d009600945d0404b81ce001c06084210af201a200ec01d166a18cc06087eb0016013c5ce80710096042408589b707e60f7c3ad8383025e2e5c56c81c70eca12f404f404b80c2002c5b98071174e03043f595c3113e210c125804f173a2c2c2b9804b15820564868807987be2e5a038c00b07ea2dca027c3f1000e03043f58ba701ce570c44f889910862254463891d009e0184585802517421084034c48b1735018600583f316e500962b88024809f03043f580e72b86226448e889f112a210c2b585850af22c2c5d08025854e055c012404b803a1ebc59a4043803a53a459a401d8566007401bc3e900162dca012c57100950076073801f166a007400f8025166a00dc59a8013009a1d5a01bc3a900262e4c3ad837721c10096012801f01822cd40738ba50496183c1db9355173614e45cf801d004f10f426e920d0e9e01ec392805f015a1bc4ab740258182001c00f800b166a2e745b980e7174a092c30783b726aa2e6c1f9842100da0a845858ba1004a01e40138b9f0e4e02b403086f125ca2e9a012cb35003e039c00ec00509422b0200cc35d0541004e319800b00260014226809105420064631801d079e283c1cd8042803b004c00c8c630c660a84226800b000e121c24f8021028500660098633089a003400586290ea61d441e885950ba208543e34013803200bc0df8755000e0fcc1fa86210c52114401b830b00261c2438d81e9004a0b1c2c440138eaa0fa400c81bf000e004c1f9802f08a200dc185822321ba55bcb1a93e1060600742438861065603bc117823325620e3200ec01d15d218540958396806f057415040138c66003c18f80190b2a18cc1f4801f002606fc3a0802f05c6002c1f9956f064a18bca2d81a30d8e2a7456886d11a29004e00c81bf001618cc3a084dd0026233428989b302560c7c0fd87d109fe27f44488c0280330dfc319800f0016001c1c1963518c601a41f9804f07d20ccc5158019018e0c0c32a846b08ce11f448b803702fd01a626e86330706318c00780110016188431480070e82182c1f4883929aa05b45158205003e50cc0d8837500e217040348fbb03422aa41ae810280e3002c26e86c7064a18bc366873b21720d52027c6330016003c1c18a2b000e0fccb1a86210c520c94664801980221cb415c94530032013a01bc63306fe11447dd8fd90d9601c401b40418b7606dc04881b500820e72021c6330c4218a40df800d089a3ae402183872ade13fc0a8404386ee0cbc02181470f6901fe5708aa315fe262c56a406b8362061a031c39d037d009e0b38281010655d200fc01f02c20a8200fc063004e2d3c00f807500fe2b740df830b0111007e0058b7f004e0fd45fa806b05ea018c5a7801f00b615cc0408add02b2029c5d78827031606cc41a8833179a21c4442819f05e62e62053c53b2b4a2faa040c30b010206fc044c16502ea0e5a040c0970102089c129838c81030e6c22695dd0eb61c2415d401f804e007c9e194d501fe11341cd401f80ee209cad280270e36002c5bf8007104e0c2c00f806d049e029c1b7850a80d7002c5bf83f31629012e3b18551210a12cc3788512804f0a8401380c88053514cad2817929aa03b439084ff001a0e1a013c161169e002c5f9802700522104ad2819517d6529c155874b219653540768721001a1b1a014c1610052128c23492670882575403b8075004e2fcc8658be5050206fa014c06300ee0474013822b007606940708bf3023e2d3c3078a0714060584003800b1732005c201868d00960a2401485cf127e56945f7887510f221dc5f581c910c61c9c11082c90f7e14842eb85f50101012e03b8075169e05dc7dd402780c62d3c0b58add00fe01da00ec49b00d500561f5804b04ae03cc00e83bf01660c4c21b800f04aa1ecc00a837f110e1f14875401d8706012c1f580f30172009c12b8179011200743f988cd015e) (ReplayFast.packedGroup 6 0xfa004c5bb001209f40088377007e009400b80530092010a008c00904fa01641598025006a014c01180430352029437a8ff6801300040098009070217840df8169003100260008013026a0024142810706e60e540df861f00ee39947928f3510ce3d12004c01f07ea0f7c1f9800100260e1c1a781bf0032013c012400187d2004400480010eb60e1422f801b003100060088031000209f418f837323be00b2000c0090b7600043ad8377008600fc9028052802300243ad8383001216ec56c80330e2206fc015800d009a024404b80570086172c02a805f027201e2004c073004e05ac13e807300ae016c3a6801d004e00c4144816b05c201d42dd8017056600441f980632a6a558c004803f00ba0e247fe8141039e053c43e87fd0b32037420a405d8b76017400b406380e6016c02b84dd00a60e0c1ba8023124a00fa013c05b034a0074aa18071004e0a4c04a837500d9016e039801d00b605ac2dd827d05c201d40188289002e015c021874d035a2b84069809d0d1a1abc2df405b834a0074aa1802700e2015604a9543052601b41bb8054803b01cc00e80310b76005c02d805708be0064030805d8372052200ec01d00e616ecaa1806302ca01c402b874d010a1c0c05a8082803b01cc03d80310b76016c22f8043003a006403083ad09f6014a02dc32b0c3e019c142828300d209f41ef83f300b6006400f81bb00fa50cc1fa8373076a0edc03783bb0fd645440e38ffd06ca2bfc34580f9112e2bcc22d83fe803b16ec00b807300f600c402b845f008651a400c82e100c2015415881490e1e1ab435781ad0e9a017400e8ae101ea3a2c199407b80e616ec00b81bf00e2015402b80430b960ddc01f813b00f321140294031814600c2039c02506fe009403b8e65070200947a28f3510ce022a038c00d1995000602680010225009e19a8026803b035c00e4001800212da036c33501b101ae000836280d3097400e40658002023a031c78f0039018619b801c80bf483c00e405d9a7e007202dd0dd0039015e0008eb080a7000475240438002393a01fc0011d4100d60008dd2804b0004751402380023ad2004c0011d59000e0128e648003001c01f80010006003c00b85d70012038c00080190016000c13688b913ea37a429a805300c500260008019034a000c00480170bae002c13684c91f92216442b881111160e0c26088b901860ef46f48dbd0712015c7ec8ee280130004011826d00860e1a000c00300020acc6688de88003001c00b80350016002400083d7054248b40a14001806a0cd4005800100b60ecc02f405b85660024136800305ae00d414c82e100163344009862b02fa0a841078358806b00041c1826d00060b5c1598cd1006a552c42b888b10b22044005805b00ad0026004805d066a0c94186805f8566334401a954b10a222fc2eb826d13ea3c0449d853480bb00041c1830d05663344136800305ae00d4aa588571116114402dd2fb071227d4061821c80af27d46f680a880130acc66880091c69000600b805b0bae01ac01a82b304da008c1c3800b04e621644178811010e000426e88ad24ee015c2f082b709ca552400992ed1e99016e15986e68013002415040438006010a02bc26d00060b82027c3b5076e01fa021c1bf0085008e1ba83770045010e001826d00323eec14985e1002603a2011c26d000e1dec005800303b62164456802325e609d4b1b89628047002c00181bf04da008c0218019117a013c55f800b018623ea027c00b069e0f7c1f483f507e623ec061807e8087416c6f381ad1b9900fe00592ef0047000c13682368007008c01f800b01422cbc001803f036e05940da826d000e04a4041403f8086002c00180230032024c01f83ed07d6005402780730179013e0118cd1000e013a01fc02319a2001c021801904da015c169803e80af002c2688f350c6625ca027c00304da0dbc2cf82a10d062a640a140438006008c00c826d012600e415083e90006008c00c801b00ea01dc08d8409137d00e62dd836f01c601b4341833280370e0c45e40038046006c00180a1009d000e00d800700ea01dc001800b03320cfc0d680428037008c6688003000e006c05080390341006e011800319a201d403b80550032026402b800704da0a8400d805c80af008c136800309a20c3421a88530ffa01543a08cd1000e113c15086070036096c2cc86370d2900ee003807500ee046c4df806d03b22f1a001c02300ea09b401d80190026000c1c3807719a2011400580c31719011603a8077089a0a841f4862b023626fc1b08124800700ec02b80130046006416982a100060764226804502364fac5e3404585a60ddc10f4003854200ec02b80130046006400589bf00060fa40a1400387da0fac00180450162123423483e90529015e011800b03e63cd2022c3eb0bc211344eb812508ca1c3c2c4403b804602840d282a1089a004c0e9802680470acc0058823004601d4136804500ca015c0038077058600ec51885fd118a004c2268487054248e40c89267079e072c02d4057800e0114005802300ea09b402f80570075017e199800b118a0a8486e814280b71a0c0a84057858601da022c04500164bba022c26d1b163cd2011c04d00460b0c005803ba5de3d42011c2b5008a0acc226801300160014150802301c608fc01d81cd0bc2008201dc00b0e52))) (q (ReplayFast.packedGroup 4 0x2c00b4005803a0a82000c0050002002c0168033001e00940098021089a0a8491c801d0052007a002c001001e002c0188007001a0022000c00b0076001401c94d50026007c00082a08077116401cc0a1000900060008050802b000400a4035800226ca019c001135d00c60008198805b000446f402b8002140a013c00112f900860008cd2801f0004007401f80022e2200ec0010285006e00094a88033000404d401780022e32008c0011579002602b808d0541001600282b30012009479a800d05a2379c7708625000e005c2ea80111e8a0e1401784ce8023000401285751e6900260048001001625ca004c013000b00040058199000e111c00080a30512002c0cc800906d22a0c030868d127e21c444b80111b0a1d3400240118002002c1b48199021a570c5c140098eb6000400382a1007a00161c0805680030fa400083830021000600480010542004c00280a105a600ea002c00900020a8400885e1009a113400980050222283c25281a6802300240088047009a0004006801300822174002809307e600e465b818300ca07641d64011801200341c380010026004405080448023002400683df00020a84026844d002616ec0108333022e069a004c00906fe00241c180090b761dec012803500a6008c3a593dd09f222ac48592c906ea) (q (ReplayFast.packedGroup 2 0xdfc005802f0021000e0058013000e0e0c00c80ab0012009c001400980160042003c00b000200cc0098009000e01ac31580190036005c00e801f002a05f43a58022803f00040f28512803b002c013804c802f002c0008033286e56947fe885d003a012c1ba81928027000400587f3006600d438d802a8013) (ReplayFast.packedGroup 1 0x800b000e000c87587c504aa094c0078097072e0012003c003006e0002001c003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37464 : (runProg 6 (evenMask 217) (s37464,get4 s37464 0) p37464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z710,Z4534,Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5832 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6822 u92 92) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z162,Z3560,Z162,Z162⟩,⟨(R u90 Z905 90),Z4857,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1970 102),(R Z6076 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2796 102),(R Z7116 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1069,Z5060,Z1069,Z1069⟩,⟨Z2154,Z6272,Z2154,Z2154⟩,⟨(R Z2990 u26 26),(R (R (R Z7401 u24 24) u88 88) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z505 90),Z4116,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5370,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2384,(R Z6488 u92 92),Z2384,Z2384⟩,⟨Z3177,(R (R Z7568 u92 92) u98 98),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3394,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z741 15),(R (R Z4659 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5869 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2681 100),Z6917,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u100 Z187 100),Z3619,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z952,Z4918,Z952,Z952⟩,⟨(R Z2025 u104 104),Z6120,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7202 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3849,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1108,(R (R Z5183 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u44 Z2198 44),Z6348,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u90 Z3011 90),(R Z7451 u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4202,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1389 u92 92),(R (R Z5499 u48 48) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2514 49),Z6595,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3216 94),(R Z7674 u92 92),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z759 15),Z4736,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),Z5968,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2719 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3665,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z984,(R (R Z4962 u48 48) u112 112),Z984,Z984⟩,⟨Z2112,Z6172,Z2112,Z2112⟩,⟨(R Z2906 u104 104),(R (R Z7231 u92 92) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3884,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1168,Z5244,Z1168,Z1168⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z6378 u24 24) u88 88),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3071,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4270,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1464,Z5640,Z1464,Z1464⟩,⟨(R u113 Z2536 113),Z6713,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4777,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),Z6022,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,Z7080,Z2768,Z2768⟩⟩,⟨⟨(R u102 Z282 102),Z3729,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5010,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u44 Z2138 44),Z6210,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2946 113),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4026,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1265 90),Z5296,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2342,(R Z6412 u98 98),Z2342,Z2342⟩,⟨Z3124,(R (R Z7542 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z669,Z4450,Z669,Z669⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5730,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2569 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z715,(R (R Z4540 u48 48) u112 112),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5843 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z6846 u98 98),Z2645,Z2645⟩⟩,⟨⟨(R Z166 u36 36),Z3577,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z917,Z4887,Z917,Z917⟩,⟨(R (R u102 Z1974 102) u104 104),Z6096,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2806,Z7143,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1074,(R (R Z5084 u48 48) u112 112),Z1074,Z1074⟩,⟨Z2169,(R (R Z6296 u24 24) u88 88),Z2169,Z2169⟩,⟨(R u90 Z2995 90),(R (R Z7408 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4138,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1341,(R (R Z5404 u48 48) u112 112),Z1341,Z1341⟩,⟨(R Z2397 u112 112),(R Z6547 u98 98),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3198,(R Z7588 u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z745 79),(R (R Z4680 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5907 u92 92),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2687 100),Z6933,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z964,Z4922,Z964,Z964⟩,⟨Z2040,(R Z6132 u98 98),Z2040,Z2040⟩,⟨Z2859,(R (R Z7207 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z380,Z3863,Z380,Z380⟩,⟨Z1112,Z5195,Z1112,Z1112⟩,⟨Z2215,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2215,Z2215⟩,⟨(R u63 Z3025 63),(R (R Z7492 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,Z4230,Z579,Z579⟩,⟨Z1399,Z5591,Z1399,Z1399⟩,⟨(R u49 Z2524 49),Z6623,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3221 94),(R Z7685 u92 92),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z764 15),Z4744,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨(R u113 Z2733 113),(R Z6980 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3690,Z249,Z249⟩,⟨(R Z992 u24 24),Z4988,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2119,(R (R Z6179 u24 24) u88 88),Z2119,Z2119⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7237 u92 92),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3907,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1179 u88 88),(R (R Z5254 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2295,(R (R Z6390 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3086,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4294,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1471 u30 30),(R (R Z5649 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2541,(R (R Z6734 u24 24) u88 88),Z2541,Z2541⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4786,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z6035,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2778 u38 38),(R (R Z7086 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3741,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1032,(R (R Z5038 u48 48) u112 112),Z1032,Z1032⟩,⟨Z2142,Z6227,Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4042,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1273,(R (R Z5308 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨(R u63 Z3137 63),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z689,Z4466,Z689,Z689⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5736,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2576 113),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z726 15),Z4630,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5852,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2668 u36 36),(R (R Z6887 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z176 100),Z3595,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z926,(R (R Z4898 u48 48) u112 112),Z926,Z926⟩,⟨Z1978,Z6104,Z1978,Z1978⟩,⟨(R u63 Z2824 63),(R (R Z7174 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1083,Z5125,Z1083,Z1083⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6304 u92 92),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3002,Z7421,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z539 79),Z4164,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6563 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3202 u30 30),Z7622,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),(R (R Z4712 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),Z5947,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2692 100),(R (R Z6946 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3642,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z969,(R (R Z4933 u48 48) u112 112),Z969,Z969⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6140,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z2873,(R (R Z7212 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3873,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 Z1122 94),Z5206,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R Z2237 u108 108),(R (R (R Z6364 u24 24) u88 88) u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4239 u48 48) u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1403,Z5605,Z1403,Z1403⟩,⟨(R u113 Z2528 113),(R Z6647 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),(R Z7758 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3488,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u79 Z787 79),Z4749,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z5994,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2744 113),Z7040,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z261,Z3701,Z261,Z261⟩,⟨Z1000,Z4995,Z1000,Z1000⟩,⟨Z2128,(R Z6186 u92 92),Z2128,Z2128⟩,⟨(R u49 Z2917 49),(R Z7256 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3974,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1247,Z5265,Z1247,Z1247⟩,⟨Z2318,(R (R Z6394 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3099,(R (R (R Z7528 u24 24) u88 88) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),Z4306,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1481 94),(R (R Z5683 u48 48) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2545 49),Z6746,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z877,(R (R Z4809 u48 48) u112 112),Z877,Z877⟩,⟨Z1911,(R (R Z6046 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u102 Z2787 102),(R (R Z7092 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3756,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1048,(R (R Z5043 u48 48) u112 112),Z1048,Z1048⟩,⟨Z2146,Z6236,Z2146,Z2146⟩,⟨Z2965,(R (R Z7319 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u90 Z497 90),Z4056,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1287,Z5320,Z1287,Z1287⟩,⟨Z2358,(R (R Z6455 u92 92) u98 98),Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4494,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 Z1542 94),(R (R Z5747 u48 48) u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2598 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z734 15),Z4646,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5859 u48 48) u112 112),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2673 u36 36),Z6902,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u100 Z183 100),Z3615,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z948,Z4908,Z948,Z948⟩,⟨Z2015,(R (R Z6114 u24 24) u88 88),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R Z7190 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z3842,Z353,Z353⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5168 u48 48) u112 112),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2189,Z6335,Z2189,Z2189⟩,⟨(R u90 Z3006 90),(R Z7432 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4178,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1366,(R (R Z5460 u48 48) u112 112),Z1366,Z1366⟩,⟨(R u49 Z2509 49),Z6579,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3212 94),(R (R Z7649 u92 92) u98 98),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),(R (R Z4720 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),Z5960,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z974,Z4939,Z974,Z974⟩,⟨Z2107,Z6159,Z2107,Z2107⟩,⟨(R Z2884 u24 24),Z7218,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨(R Z1151 u24 24),Z5235,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2245 44),(R (R Z6372 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3061 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4248,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1413,(R (R Z5634 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z6670,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3239 63),Z7783,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z810 u112 112),(R (R Z4764 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R Z6002 u104 104),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨Z2755,(R Z7058 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R Z273 u38 38),Z3718,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5005,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2134,Z6200,Z2134,Z2134⟩,⟨(R u49 Z2930 49),Z7294,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,⟨(R Z1259 u26 26),(R (R Z5288 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2327,(R (R Z6399 u24 24) u88 88),Z2327,Z2327⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7535 u24 24) u88 88),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4356 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1528 94),(R (R Z5698 u48 48) u112 112),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2549 49),(R Z6757 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨Z147,Z3542,Z147,Z147⟩,⟨(R Z888 u26 26),(R (R Z4834 u48 48) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,(R Z6056 u92 92),Z1923,Z1923⟩,⟨(R u102 Z2791 102),Z7101,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1059,(R (R Z5052 u48 48) u112 112),Z1059,Z1059⟩,⟨(R u44 Z2150 44),(R Z6248 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2982,(R Z7341 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u90 Z501 90),Z4074,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1322 90),(R (R Z5348 u48 48) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u102 Z2379 102),(R Z6464 u92 92),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3164 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4508,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1546 94),Z5752,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2622 113),Z6809,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z711 94),(R (R Z4537 u48 48) u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5833 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6827 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3561,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u90 Z907 90),(R (R Z4879 u48 48) u112 112),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z6079,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u102 Z2798 102),(R Z7117 u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3797,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1070,Z5062,Z1070,Z1070⟩,⟨Z2155,Z6284,Z2155,Z2155⟩,⟨(R Z2991 u26 26),(R (R Z7402 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z507,Z4118,Z507,Z507⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5371,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u102 Z2391 102),(R Z6492 u92 92),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3182,(R Z7569 u92 92),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),(R (R Z4660 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5870 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2682,(R (R Z6918 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z960,Z4919,Z960,Z960⟩,⟨(R Z2027 u104 104),(R Z6122 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3854,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1109,(R (R Z5187 u48 48) u112 112),Z1109,Z1109⟩,⟨Z2203,(R (R Z6350 u24 24) u88 88),Z2203,Z2203⟩,⟨Z3012,Z7488,Z3012,Z3012⟩⟩,⟨⟨Z562,Z4206,Z562,Z562⟩,⟨(R Z1390 u92 92),(R (R Z5503 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2515 49),Z6600,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3218 94),(R Z7676 u92 92),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z760 15),Z4738,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),Z5970,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2727 113),Z6962,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3668,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z985,Z4980,Z985,Z985⟩,⟨Z2113,Z6175,Z2113,Z2113⟩,⟨(R Z2907 u88 88),(R Z7232 u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1171,Z5245,Z1171,Z1171⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R Z6380 u24 24) u88 88),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u44 Z3074 44),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4282,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1465,(R (R Z5643 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u113 Z2537 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4780 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z6023,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z7082 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3735,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1023,Z5011,Z1023,Z1023⟩,⟨(R u44 Z2139 44),Z6212,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2947 113),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z486,Z4030,Z486,Z486⟩,⟨(R u90 Z1267 90),(R (R Z5299 u48 48) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2343,Z6416,Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R (R Z4454 u48 48) u112 112),Z671,Z671⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5732,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2571 113),(R Z6781 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u94 Z716 94),Z4546,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5847 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R Z6847 u98 98),Z2647,Z2647⟩⟩,⟨⟨(R Z167 u36 36),Z3585,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z922,(R (R Z4890 u48 48) u112 112),Z922,Z922⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6100,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u63 Z2814 63),Z7159,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1075,(R (R Z5098 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2172,Z6299,Z2172,Z2172⟩,⟨Z2997,(R (R Z7409 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z518 15),Z4142,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1343,(R (R Z5412 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2401,(R Z6548 u98 98),Z2401,Z2401⟩,⟨(R Z3199 u30 30),(R Z7591 u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z746 79),(R (R Z4694 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5918,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2689 100),(R Z6934 u92 92),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3637,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z965,Z4924,Z965,Z965⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6135,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z2862,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2862,Z2862⟩⟩,⟨⟨Z390,Z3864,Z390,Z390⟩,⟨(R u94 Z1119 94),Z5197,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2229,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2229,Z2229⟩,⟨(R u63 Z3037 63),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4234,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1400,(R (R Z5594 u48 48) u112 112),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6624,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3222 94),(R Z7687 u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),Z4745,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z5980,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z6981 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z250,Z3691,Z250,Z250⟩,⟨(R Z995 u24 24),Z4989,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2121,(R (R Z6180 u24 24) u88 88),Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7251 u98 98),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3911,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1180 u88 88),Z5256,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2300,(R (R Z6391 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u44 Z3087 44),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4298 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1478 94),Z5650,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2542 49),(R Z6736 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4788,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z6036,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2779 u38 38),(R (R Z7087 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3745,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1037,Z5039,Z1037,Z1037⟩,⟨Z2143,Z6228,Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z492,Z4046,Z492,Z492⟩,⟨Z1274,(R (R Z5309 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2348,Z6439,Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4470,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5739 u48 48) u112 112),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R Z2593 u98 98),(R (R Z6797 u24 24) u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z728 15),(R (R Z4634 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1629 u30 30),(R (R Z5853 u48 48) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2670 u36 36),(R Z6889 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u100 Z177 100),Z3596,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z940,(R (R Z4899 u48 48) u112 112),Z940,Z940⟩,⟨Z2001,Z6108,Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R Z7181 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1086,(R (R Z5134 u48 48) u112 112),Z1086,Z1086⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6311 u98 98),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3003,Z7422,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z543 79),Z4170,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1356,(R (R Z5439 u48 48) u112 112),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6566 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3203 u30 30),(R (R Z7643 u92 92) u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),(R (R Z4714 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z5955,Z1765,Z1765⟩,⟨(R u100 Z2693 100),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z970,Z4934,Z970,Z970⟩,⟨Z2083,Z6147,Z2083,Z2083⟩,⟨(R Z2881 u24 24),(R (R Z7213 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3874,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1125 u88 88),Z5207,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2238 u108 108),(R (R Z6366 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z586,(R (R Z4240 u48 48) u112 112),Z586,Z586⟩,⟨Z1404,Z5606,Z1404,Z1404⟩,⟨(R u113 Z2529 113),(R Z6652 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3234 63),(R Z7766 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z88,Z88⟩,⟨(R u79 Z789 79),Z4750,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5996,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u113 Z2745 113),(R Z7041 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z264,Z3703,Z264,Z264⟩,⟨Z1006,(R (R Z4998 u48 48) u112 112),Z1006,Z1006⟩,⟨Z2130,(R Z6188 u92 92),Z2130,Z2130⟩,⟨(R u49 Z2920 49),Z7291,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3978,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1254,Z5266,Z1254,Z1254⟩,⟨Z2319,(R (R Z6395 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3108,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),Z4310,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1482 94),Z5688,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2546 49),(R (R Z6750 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z139,Z3538,Z139,Z139⟩,⟨(R Z885 u26 26),Z4812,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1912,(R (R Z6048 u24 24) u88 88),Z1912,Z1912⟩,⟨Z2788,(R (R Z7093 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨Z294,Z3763,Z294,Z294⟩,⟨Z1051,Z5045,Z1051,Z1051⟩,⟨(R u44 Z2147 44),(R (R Z6238 u24 24) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2966,Z7331,Z2966,Z2966⟩⟩,⟨⟨Z498,Z4058,Z498,Z498⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5323 u48 48) u112 112),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2367,(R (R Z6456 u92 92) u98 98),Z2367,Z2367⟩,⟨(R u127 Z3154 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,(R (R Z4498 u48 48) u112 112),Z702,Z702⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z5748 u48 48) u112 112),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2610 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z737 15),Z4652,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5863 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,(R (R Z6903 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z184,Z3616,Z184,Z184⟩,⟨Z949,Z4910,Z949,Z949⟩,⟨Z2016,(R (R Z6115 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z7192 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z357,Z3843,Z357,Z357⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5174 u48 48) u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u44 Z2191 44),Z6339,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z3007 90),(R Z7433 u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4182,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,(R (R Z5484 u48 48) u112 112),Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z6580,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3213 94),(R (R Z7650 u92 92) u98 98),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z755 79),Z4732,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),Z5962,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z978,Z4941,Z978,Z978⟩,⟨Z2108,Z6163,Z2108,Z2108⟩,⟨(R Z2885 u24 24),Z7221,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1153 u24 24),Z5236,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2246 44),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4250,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1414,Z5635,Z1414,Z1414⟩,⟨(R u113 Z2533 113),Z6672,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3241 63),Z7839,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z811,Z4768,Z811,Z811⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨Z2762,Z7066,Z2762,Z2762⟩⟩,⟨⟨Z275,Z3719,Z275,Z275⟩,⟨(R Z1019 u88 88),Z5006,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2135,Z6203,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z7295 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z482 u26 26),Z4002,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1260 u26 26),Z5289,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2328,(R (R Z6400 u24 24) u88 88),Z2328,Z2328⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z7536 u24 24) u88 88),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1529 94),Z5700,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2550 49),Z6762,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨Z152,Z3553,Z152,Z152⟩,⟨(R Z889 u26 26),Z4836,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1958 102),(R Z6063 u98 98),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),(R (R Z7108 u92 92) u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3774,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1063,(R (R Z5053 u48 48) u112 112),Z1063,Z1063⟩,⟨(R u44 Z2151 44),(R Z6256 u98 98),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2986,(R Z7342 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z502 90),Z4080,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1323 90),Z5350,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2380,(R (R Z6467 u92 92) u104 104),Z2380,Z2380⟩,⟨(R u127 Z3165 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z706,Z4510,Z706,Z706⟩,⟨(R u94 Z1550 94),(R (R Z5819 u48 48) u112 112),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2623 113),Z6812,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z712,(R (R Z4538 u48 48) u112 112),Z712,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5834 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6828 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3572,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u90 Z908 90),Z4883,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z6080,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u102 Z2799 102),(R Z7131 u98 98),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3799,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1071,(R (R Z5069 u48 48) u112 112),Z1071,Z1071⟩,⟨Z2156,Z6292,Z2156,Z2156⟩,⟨Z2992,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,⟨(R u90 Z1334 90),(R (R Z5393 u48 48) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u102 Z2392 102),(R Z6536 u98 98),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3188,(R Z7572 u92 92),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),Z4662,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5871 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2683 100),(R Z6920 u92 92),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z194,Z3632,Z194,Z194⟩,⟨Z961,Z4920,Z961,Z961⟩,⟨(R Z2028 u104 104),(R Z6123 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),(R (R (R Z7205 u24 24) u88 88) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3859,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 Z1110 94),(R (R Z5188 u48 48) u112 112),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2205,(R (R Z6352 u24 24) u88 88),Z2205,Z2205⟩,⟨Z3018,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z565,Z4210,Z565,Z565⟩,⟨(R Z1392 u92 92),(R (R Z5504 u48 48) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2518 49),Z6608,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3219 94),(R Z7677 u92 92),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z761 15),Z4739,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),(R (R Z5974 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2731 113),Z6965,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3680,Z244,Z244⟩,⟨Z986,Z4984,Z986,Z986⟩,⟨Z2115,Z6176,Z2115,Z2115⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7235 u92 92),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1176 u88 88),Z5246,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z6387 u24 24) u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3080,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z618,Z4286,Z618,Z618⟩,⟨(R Z1469 u30 30),(R (R Z5647 u48 48) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2538 113),(R Z6719 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4782,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1899 102),Z6026,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),(R (R (R Z7083 u24 24) u88 88) u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z284,Z3737,Z284,Z284⟩,⟨Z1025,(R (R Z5032 u48 48) u112 112),Z1025,Z1025⟩,⟨(R u44 Z2140 44),Z6219,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2952 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4034 u48 48) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1268 90),(R (R Z5303 u48 48) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,Z6420,Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z676,(R (R Z4456 u48 48) u112 112),Z676,Z676⟩,⟨(R u94 Z1535 94),(R (R Z5734 u48 48) u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2572 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 Z717 94),Z4548,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1606,(R (R Z5848 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2652,Z6883,Z2652,Z2652⟩⟩,⟨⟨Z173,Z3589,Z173,Z173⟩,⟨Z924,Z4892,Z924,Z924⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z6102,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u63 Z2815 63),Z7172,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1076,Z5116,Z1076,Z1076⟩,⟨Z2181,Z6300,Z2181,Z2181⟩,⟨(R u90 Z2998 90),(R (R Z7410 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4146,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1344,(R (R Z5413 u48 48) u112 112),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6555 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u30 30),(R Z7596 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z747 79),(R (R Z4696 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5922,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2690 100),(R Z6936 u98 98),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3639,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z966,Z4926,Z966,Z966⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6136,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z2870,(R (R Z7209 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R Z400 u88 88),Z3866,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 Z1120 94),Z5201,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2230,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2230,Z2230⟩,⟨(R u127 Z3045 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4237 u48 48) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1401,Z5601,Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6628,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3223 94),(R Z7740 u98 98),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z785 79),(R (R Z4747 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1854 100),(R Z5982 u92 92),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2739 113),(R Z6999 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3694,Z258,Z258⟩,⟨(R Z996 u24 24),Z4990,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2122,Z6182,Z2122,Z2122⟩,⟨Z2912,(R Z7254 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z3955,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1181,Z5261,Z1181,Z1181⟩,⟨Z2303,(R (R Z6392 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u44 Z3091 44),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4300 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1479 94),(R (R Z5659 u48 48) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2543 49),(R Z6738 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z864,(R (R Z4795 u48 48) u112 112),Z864,Z864⟩,⟨(R u102 Z1906 102),Z6043,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2781,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z291 102),Z3746,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1038,Z5040,Z1038,Z1038⟩,⟨Z2144,Z6232,Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4050,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1277,Z5310,Z1277,Z1277⟩,⟨Z2354,Z6443,Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,Z4486,Z693,Z693⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5741,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2594,(R (R Z6798 u24 24) u88 88),Z2594,Z2594⟩,(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z730 15),(R (R Z4636 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5857 u48 48) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2671 u36 36),(R Z6891 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u100 Z180 100),Z3613,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z941,(R (R Z4900 u48 48) u112 112),Z941,Z941⟩,⟨Z2002,Z6111,Z2002,Z2002⟩,⟨(R u127 Z2834 127),Z7186,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3831,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1095,(R (R Z5144 u48 48) u112 112),Z1095,Z1095⟩,⟨(R Z2187 u98 98),Z6319,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u90 Z3004 90),(R (R Z7424 u92 92) u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4174 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1361,Z5447,Z1361,Z1361⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6568 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,(R (R Z7646 u92 92) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z752 79),(R (R Z4716 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z5958,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2695,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z225 65),Z3645,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z972,Z4935,Z972,Z972⟩,⟨Z2084,Z6148,Z2084,Z2084⟩,⟨(R Z2882 u24 24),(R (R Z7214 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3875,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1129,(R (R Z5218 u48 48) u112 112),Z1129,Z1129⟩,⟨(R Z2240 u108 108),(R (R Z6368 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z593,Z4242,Z593,Z593⟩,⟨Z1411,Z5607,Z1411,Z1411⟩,⟨(R u113 Z2530 113),Z6667,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3235 63),(R Z7767 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z790 79),Z4753,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5998,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2750,(R Z7043 u98 98),Z2750,Z2750⟩⟩,⟨⟨(R Z270 u38 38),Z3704,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1012,Z5000,Z1012,Z1012⟩,⟨Z2131,(R Z6195 u98 98),Z2131,Z2131⟩,⟨(R u49 Z2921 49),Z7292,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,⟨(R Z1256 u26 26),Z5267,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2321,(R (R Z6396 u24 24) u88 88),Z2321,Z2321⟩,⟨(R Z3118 u108 108),(R (R (R Z7530 u24 24) u88 88) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4342,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R (R Z5689 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R Z6752 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨Z141,Z3539,Z141,Z141⟩,⟨(R Z886 u26 26),Z4827,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1913,Z6052,Z1913,Z1913⟩,⟨(R u102 Z2789 102),(R (R Z7094 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1052,(R (R Z5047 u48 48) u112 112),Z1052,Z1052⟩,⟨(R u44 Z2148 44),(R (R Z6240 u24 24) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2976,(R (R Z7333 u92 92) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u90 Z499 90),Z4060,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5341,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6460 u92 92),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3162 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4500 u48 48) u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z5749 u48 48) u112 112),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨Z2619,(R (R Z6804 u24 24) u88 88),Z2619,Z2619⟩,(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z738 15),(R (R Z4657 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5864 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2679 100),(R Z6905 u92 92),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3617,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z950,Z4914,Z950,Z950⟩,⟨Z2022,(R (R Z6116 u24 24) u88 88),Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z7194,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z360,Z3847,Z360,Z360⟩,⟨(R (R Z1102 u24 24) u30 30),Z5176,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u44 Z2193 44),Z6343,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u90 Z3009 90),(R Z7445 u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4186,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,(R (R Z5490 u48 48) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2511 49),Z6587,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3214,(R (R Z7651 u92 92) u98 98),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z757 79),Z4734,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),Z5963,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z979,(R (R Z4948 u48 48) u112 112),Z979,Z979⟩,⟨Z2109,Z6164,Z2109,Z2109⟩,⟨Z2886,Z7226,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1154 u24 24),Z5240,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2252 44),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3063 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4262,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1418 u26 26),Z5636,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2534 113),Z6703,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3244 63),Z7842,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4771,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),Z6007,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,(R (R Z7068 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z276,Z3726,Z276,Z276⟩,⟨(R Z1020 u92 92),(R (R Z5008 u48 48) u112 112),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨(R u113 Z2940 113),Z7305,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4006,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1262 90),(R (R Z5294 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,(R Z6402 u92 92),Z2330,Z2330⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z7537 u24 24) u88 88),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4426,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1530 94),(R (R Z5704 u48 48) u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2551 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨Z153,Z3555,Z153,Z153⟩,⟨(R u90 Z901 90),Z4852,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1959 102),Z6071,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2794,(R (R Z7111 u92 92) u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u15 Z315 15),Z3787,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1064,Z5054,Z1064,Z1064⟩,⟨(R u44 Z2152 44),Z6260,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2988 u26 26),(R (R Z7398 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z503,(R (R Z4106 u48 48) u112 112),Z503,Z503⟩,⟨(R u90 Z1324 90),Z5366,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2382 102),(R Z6485 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3166 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,Z4522,Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5824 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z6816,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u94 Z714 94),(R (R Z4539 u48 48) u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5839 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6841 u98 98) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3575,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z913,(R (R Z4885 u48 48) u112 112),Z913,Z913⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z6095,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨Z2801,(R Z7134 u98 98),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z331 79),Z3810,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1072,Z5071,Z1072,Z1072⟩,⟨Z2168,(R (R Z6294 u24 24) u88 88),Z2168,Z2168⟩,⟨Z2994,(R (R Z7407 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z513 15),Z4126,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z5399 u48 48) u112 112),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u102 Z2394 102),(R Z6539 u98 98),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3194,(R Z7576 u92 92),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R (R Z4678 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5872,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2685 100),(R (R Z6932 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z962,Z4921,Z962,Z962⟩,⟨Z2029,(R Z6131 u98 98),Z2029,Z2029⟩,⟨Z2855,(R (R Z7206 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z379 u24 24),Z3861,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u94 Z1111 94),(R (R Z5189 u48 48) u112 112),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2209,(R (R (R Z6353 u24 24) u88 88) u92 92),Z2209,Z2209⟩,⟨(R u63 Z3024 63),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u44 Z575 44),Z4212,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1393,(R (R Z5505 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2522 49),Z6619,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3220,(R Z7684 u92 92),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4740,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1801 100),(R (R Z5976 u24 24) u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2732 113),(R (R Z6972 u92 92) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3686,Z247,Z247⟩,⟨Z990,(R (R Z4987 u48 48) u112 112),Z990,Z990⟩,⟨Z2116,(R (R Z6178 u24 24) u88 88),Z2116,Z2116⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7236 u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3895,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1177 u88 88),Z5247,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R Z6388 u24 24) u88 88),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u44 Z3085 44),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4290,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1470 u30 30),(R (R Z5648 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2540 113),Z6731,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4784,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),Z6028,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2777 u38 38),(R (R (R Z7085 u24 24) u88 88) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3739,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1031,Z5034,Z1031,Z1031⟩,⟨Z2141,Z6223,Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z489,(R (R Z4036 u48 48) u112 112),Z489,Z489⟩,⟨(R u90 Z1271 90),(R (R Z5307 u48 48) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2345,(R Z6424 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3136 63),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z682,Z4464,Z682,Z682⟩,⟨(R u94 Z1536 94),Z5735,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2574 113),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z719,Z4550,Z719,Z719⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5849 u48 48) u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2665,Z6884,Z2665,Z2665⟩⟩,⟨⟨(R u100 Z174 100),Z3591,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z925,(R (R Z4894 u48 48) u112 112),Z925,Z925⟩,⟨Z1977,Z6103,Z1977,Z1977⟩,⟨(R u63 Z2821 63),Z7173,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3827,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1082,(R (R Z5123 u48 48) u112 112),Z1082,Z1082⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6303 u92 92),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u90 Z3001 90),(R Z7411 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4158,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1349,(R (R Z5414 u48 48) u112 112),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6559 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u30 30),Z7604,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z35,Z35⟩,⟨(R u79 Z748 79),(R (R Z4710 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),Z5939,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2691,Z6944,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z211 1),Z3641,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z967,Z4930,Z967,Z967⟩,⟨(R (R Z2053 u36 36) u38 38),Z6139,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2871,(R (R Z7211 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z401 u104 104),Z3868,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1121,(R (R Z5204 u48 48) u112 112),Z1121,Z1121⟩,⟨(R Z2236 u108 108),(R (R (R Z6363 u24 24) u88 88) u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4238 u48 48) u112 112),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1402,(R (R Z5604 u48 48) u112 112),Z1402,Z1402⟩,⟨(R u113 Z2527 113),(R Z6632 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R Z7755 u98 98),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z786 79),Z4748,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R Z5992 u98 98),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2743 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z259,Z3697,Z259,Z259⟩,⟨Z999,Z4991,Z999,Z999⟩,⟨Z2125,Z6184,Z2125,Z2125⟩,⟨(R u49 Z2914 49),(R Z7255 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3959 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1235,(R (R Z5264 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2316,(R (R Z6393 u24 24) u88 88),Z2316,Z2316⟩,⟨Z3093,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),Z4302,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1480 94),Z5661,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2544 49),(R Z6741 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3533,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z876,Z4797,Z876,Z876⟩,⟨(R u102 Z1907 102),Z6044,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2782 102),(R (R Z7091 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3749,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1046,Z5041,Z1046,Z1046⟩,⟨Z2145,Z6235,Z2145,Z2145⟩,⟨Z2961,(R (R Z7318 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,⟨Z1280,Z5312,Z1280,Z1280⟩,⟨Z2355,Z6444,Z2355,Z2355⟩,⟨(R u127 Z3152 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4490,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1540 94),(R (R Z5743 u48 48) u112 112),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2597 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),Z4637,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u94 Z1648 94),(R (R Z5858 u48 48) u112 112),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2672 u36 36),Z6899,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u100 Z182 100),Z3614,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z943,Z4904,Z943,Z943⟩,⟨Z2003,Z6112,Z2003,Z2003⟩,⟨(R u127 Z2837 127),(R (R Z7188 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z3832,Z349,Z349⟩,⟨(R (R Z1097 u24 24) u30 30),Z5146,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6328,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3005,(R Z7428 u92 92),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4176 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1364,(R (R Z5450 u48 48) u112 112),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6571,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3211,(R (R Z7648 u92 92) u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z753 79),(R (R Z4718 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5959,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R (R Z6950 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3647,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z973,Z4936,Z973,Z973⟩,⟨Z2104,Z6155,Z2104,Z2104⟩,⟨(R Z2883 u24 24),(R Z7215 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3878,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1150 u24 24),Z5219,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2241,(R (R Z6370 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z602,Z4246,Z602,Z602⟩,⟨Z1412,(R (R Z5628 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z6668,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),(R Z7768 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5999,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2753,(R (R Z7054 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),Z3706,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5004,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2133,(R Z6196 u98 98),Z2133,Z2133⟩,⟨(R u49 Z2927 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,⟨(R Z1257 u26 26),Z5285,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2326,(R (R Z6398 u24 24) u88 88),Z2326,Z2326⟩,⟨(R Z3119 u92 92),(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4354 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z5694 u48 48) u112 112),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2548 49),(R Z6754 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨Z146,Z3540,Z146,Z146⟩,⟨Z887,Z4831,Z887,Z887⟩,⟨Z1917,(R Z6055 u92 92),Z1917,Z1917⟩,⟨Z2790,(R Z7097 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1053,(R (R Z5051 u48 48) u112 112),Z1053,Z1053⟩,⟨(R u44 Z2149 44),Z6244,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2977,(R Z7340 u92 92),Z2977,Z2977⟩⟩,⟨⟨Z500,Z4072,Z500,Z500⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5345,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6463 u92 92),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3163 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,Z4506,Z704,Z704⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5750,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2621 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z739 15),(R (R Z4658 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5865 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,(R Z6907 u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u100 Z186 100),Z3618,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z951,(R (R Z4917 u48 48) u112 112),Z951,Z951⟩,⟨(R Z2024 u104 104),Z6118,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),Z7198,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,Z3848,Z366,Z366⟩,⟨(R u94 Z1107 94),(R (R Z5179 u48 48) u112 112),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u44 Z2197 44),Z6344,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3010 90),(R Z7449 u98 98),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4190,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1388 u92 92),(R (R Z5495 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2513 49),Z6591,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3215,(R Z7658 u92 92),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z758,Z4735,Z758,Z758⟩,⟨(R u100 Z1797 100),Z5964,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z980,Z4950,Z980,Z980⟩,⟨Z2110,Z6168,Z2110,Z2110⟩,⟨Z2896,(R (R Z7228 u92 92) u98 98),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z420 1),Z3882,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1167,(R (R Z5243 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u44 Z2258 44),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3068,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4266,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1447,(R (R Z5639 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6712,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3247 63),Z7852,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4773,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z6008,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2766,(R Z7070 u92 92),Z2766,Z2766⟩⟩,⟨⟨(R u102 Z277 102),Z3727,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5009,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u44 Z2137 44),(R Z6206 u104 104),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2943 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4024,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1264 90),Z5295,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2339,(R Z6404 u92 92),Z2339,Z2339⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7538 u24 24) u88 88),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4428,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R (R Z5728 u48 48) u112 112),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2568 113),Z6777,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3264⟩⟩,⟨⟨⟨Z158,Z3559,Z158,Z158⟩,⟨(R u90 Z904 90),(R (R Z4855 u48 48) u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1960 102),(R Z6075 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2795 102),(R Z7112 u92 92),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3793,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1065,Z5056,Z1065,Z1065⟩,⟨Z2153,Z6264,Z2153,Z2153⟩,⟨(R Z2989 u26 26),(R (R (R Z7399 u24 24) u88 88) u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4108 u48 48) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5369 u48 48) u112 112),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u102 Z2383 102),(R Z6486 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3175,(R (R Z7566 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u94 Z709 94),Z4526,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5828 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6819 u92 92) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37464 ok37464)
